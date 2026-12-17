/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.DL.Imperative.CFGProps
import Strata.Util.NameProofs
import all Strata.DL.Imperative.CFG
import all Strata.Transform.PassiveVCBracketContractCorrect
import all Strata.Transform.PassiveVCGenCoreProgram
import all Strata.Transform.PassiveVCUniquifyInitsCorrect
import all Strata.Transform.ProcBodyVerify
import all Strata.Transform.ProcBodyVerifyTypeCheck
import all Strata.Transform.StructuredToUnstructured
import all Strata.Transform.StructuredToUnstructuredNondetCorrect
import all Strata.Transform.StructuredToUnstructuredScopes
public import Strata.Languages.Core.StatementProps
public import Strata.Transform.PassiveVCBracketContractCorrect
public import Strata.Transform.PassiveVCGenCoreProgramProps
public import Strata.Transform.PassiveVCOverapproxSpec
public import Strata.Transform.PassiveVCStructuredCFGFacts
public import Strata.Transform.PassiveVCUniquifyCorrect
public import Strata.Transform.PassiveVCUniquifyInitsCorrect
public import Strata.Transform.StructuredToUnstructuredProps

/-! # Declarations dominate reads in the CFG the structured passive VC phase converts

For a structured body, `procObligations` converts the CFG `verifyCFG p g0`, where `g0` is the
lowering of the renamed body (`uniquifyLabels`, `uniquifyInits`, `stmtsToCFG`). This file shows
that this CFG satisfies `DeclsDominateReads`, has distinct labels, every transfer target a label,
and its entry a label: the inputs of the graph facts of the passive CFG. The bracket that
`verifyCFG` adds declares the parameters and `old` snapshots at the entry, so the lowering's
facts relative to those names lift to the bracketed CFG (`bracket_ddr`).

It also defines the event order `EvLe` (events matched up to definedness growth of the condition)
in which the lowering's runs match the structured runs, and shows that it keeps a claimed
failure (`claimK_of_evLe`).

Key definitions: `KeepsShape`, `structuredParams`, `EvLe`, `structCoreParams`.

Key theorems: `uniquifyLabels_keeps`, `ListRelI.shape`, `bracket_ddr`, `lower_facts`,
`procObligations_structured`, `lowerStructured_ok`, `structured_convert_ddr`,
`obligationProc_structured_ddr`, `claimK_of_evLe`. -/

namespace StructuredToUnstructuredCorrect.S2UTrace
open Imperative Imperative.StructuredToUnstructured

public section

/-- The entry of the lowering of a loop-free list with covered exits is one of its labels. -/
private theorem stmtsToCFG_entry_mem (ss : List (Stmt Core.Expression (Cmd Core.Expression)))
    (hnl : Block.noLoops ss = true) (hcov : Block.exitsCoveredByBlocks [] ss) :
    (stmtsToCFG ss).entry ∈ (stmtsToCFG ss).blocks.map Prod.fst := by
  let lend := (StringGenState.gen endPrefix StringGenState.emp).1
  let gen0 := (StringGenState.gen endPrefix StringGenState.emp).2
  let r := stmtsToBlocks lend ss ([] : List (Option String × String))
    ([] : List (Cmd Core.Expression)) gen0
  have hcfg : stmtsToCFG ss = { entry := r.1.1, blocks := r.1.2 ++
      [(lend, { cmds := [], transfer := .finish .empty })] } := by
    simp [stmtsToCFG, stmtsToCFGM]; rfl
  have hr : stmtsToBlocks lend ss [] [] gen0 = ((r.1.1, r.1.2), r.2) := rfl
  obtain ⟨-, he⟩ := stmtsToBlocks_fwd lend ss [] [] gen0 r.2 r.1.1 r.1.2 hr hnl
    (by simpa [coveringLabels] using hcov)
  rw [hcfg]
  simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton]
  simpa using he

/-- Every name the blocks of the lowering of a loop-free list with unique declarations, none
    under the reserved prefix, declare is declared by the list or is under the reserved prefix
    (`NoS2U` fails). -/
private theorem stmtsToCFG_defs (ss : List (Stmt Core.Expression (Cmd Core.Expression)))
    (hnl : Block.noLoops ss = true) (huniq : Block.uniqueInits ss)
    (hns : ∀ y ∈ Block.initVars ss, NoS2U y) :
    ∀ y ∈ blockDefs (stmtsToCFG ss).blocks, y ∈ Block.initVars ss ∨ ¬ NoS2U y := by
  let lend := (StringGenState.gen endPrefix StringGenState.emp).1
  let gen0 := (StringGenState.gen endPrefix StringGenState.emp).2
  let r := stmtsToBlocks lend ss ([] : List (Option String × String))
    ([] : List (Cmd Core.Expression)) gen0
  have hcfg : stmtsToCFG ss = { entry := r.1.1, blocks := r.1.2 ++
      [(lend, { cmds := [], transfer := .finish .empty })] } := by
    simp [stmtsToCFG, stmtsToCFGM]; rfl
  have hr : stmtsToBlocks lend ss [] [] gen0 = ((r.1.1, r.1.2), r.2) := rfl
  have hwf0 : StringGenState.WF gen0 := StringGenState.WFMono StringGenState.wf_emp rfl
  obtain ⟨-, hd⟩ := stmtsToBlocks_defs lend ss [] [] gen0 r.2 r.1.1 r.1.2 hr hwf0 hnl
    (by simpa [Cmds.definedVars, Block.uniqueInits] using huniq)
    (fun y hy => hns y (by simpa [Cmds.definedVars] using hy))
  intro y hy
  rw [hcfg] at hy
  simp only [blockDefs_append, List.mem_append] at hy
  rcases hy with hy | hy
  · rcases hd y hy with h | h | h
    · simp [Cmds.definedVars] at h
    · exact .inl h
    · exact .inr (not_noS2U_of_mem_genRange h)
  · simp [blockDefs, Cmds.definedVars] at hy

end
end StructuredToUnstructuredCorrect.S2UTrace

namespace Core.PassiveVC
open Imperative

public section

/-- The output `out` of a pass on `ss` keeps its calls, loops, declared names and free
    variables. -/
@[expose] def KeepsShape (ss out : Statements) : Prop :=
  Statements.noCalls out = Statements.noCalls ss ∧ Block.noLoops out = Block.noLoops ss ∧
    Block.initVars (C := Command) out = Block.initVars ss ∧ Block.freeVars out = Block.freeVars ss

/-- `KeepsShape` of two lists with the same head, from `KeepsShape` of their tails. -/
private theorem KeepsShape.cons (s : Statement) {rest rest' : Statements}
    (h : KeepsShape rest rest') : KeepsShape (s :: rest) (s :: rest') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by rw [noCalls_eq_cons, noCalls_eq_cons, h1], by
    rw [Block.noLoops_cons, Block.noLoops_cons, h2], by
    simp only [Block.initVars, Block.definedVars] at h3 ⊢; rw [h3], by
    unfold Block.freeVars; simp only [h4]⟩

/-- **`uniquifyLabels` keeps the shape** (`KeepsShape`): only block and `exit` labels change. -/
theorem uniquifyLabels_keeps (env : List (String × String)) (ss : Statements)
    (st : Std.HashSet String × Std.HashMap String Nat) :
    KeepsShape ss ((uniquifyLabels env ss).run st).1 := by
  match ss with
  | [] =>
    simp only [uniquifyLabels, StateT.run_pure]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | .block l b md :: rest =>
    obtain ⟨l', st1, heq⟩ : ∃ l' st1, (uniquifyLabels env (.block l b md :: rest)).run st =
        (.block l' ((uniquifyLabels ((l, l') :: env) b).run st1).1 md ::
          ((uniquifyLabels env rest).run ((uniquifyLabels ((l, l') :: env) b).run st1).2).1,
         ((uniquifyLabels env rest).run ((uniquifyLabels ((l, l') :: env) b).run st1).2).2) := by
      rw [uniquifyLabels]
      simp only [StateT.run, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind]
      split
      split
      · exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩
    rw [heq]
    obtain ⟨b1, b2, b3, b4⟩ := uniquifyLabels_keeps ((l, l') :: env) b st1
    obtain ⟨r1, r2, r3, r4⟩ := uniquifyLabels_keeps env rest
      ((uniquifyLabels ((l, l') :: env) b).run st1).2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [noCalls_eq_cons, noCalls_eq_cons, noCalls_eq_block, noCalls_eq_block, b1, r1]
    · rw [Block.noLoops_cons, Block.noLoops_cons, Stmt.noLoops_block, Stmt.noLoops_block, b2, r2]
    · simp only [Block.initVars, Block.definedVars, Stmt.definedVars] at b3 r3 ⊢
      simp only [Bool.false_eq_true, ite_false, b3, r3]
    · simp only [Block.freeVars, Stmt.freeVars, b4, r4]
  | .exit l md :: rest =>
    obtain ⟨st1, heq⟩ : ∃ st1, (uniquifyLabels env (.exit l md :: rest)).run st =
        (.exit ((env.lookup l).getD l) md :: ((uniquifyLabels env rest).run st1).1,
         ((uniquifyLabels env rest).run st1).2) := by
      rw [uniquifyLabels]; exact ⟨_, rfl⟩
    rw [heq]
    obtain ⟨r1, r2, r3, r4⟩ := uniquifyLabels_keeps env rest st1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [noCalls_eq_cons, noCalls_eq_cons, r1]
      simp [Statement.noCalls, Stmt.allSubstmts, Statement.isNotCall]
    · rw [Block.noLoops_cons, Block.noLoops_cons, Stmt.noLoops_exit, Stmt.noLoops_exit, r2]
    · simp only [Block.initVars, Block.definedVars, Stmt.definedVars] at r3 ⊢
      simp only [r3]
    · simp only [Block.freeVars, Stmt.freeVars, r4]
  | .ite c t f md :: rest =>
    obtain ⟨st1, st2, st3, heq⟩ : ∃ st1 st2 st3,
        (uniquifyLabels env (.ite c t f md :: rest)).run st =
        (.ite c ((uniquifyLabels env t).run st1).1 ((uniquifyLabels env f).run st2).1 md ::
          ((uniquifyLabels env rest).run st3).1, ((uniquifyLabels env rest).run st3).2) :=
      by rw [uniquifyLabels]; exact ⟨_, _, _, rfl⟩
    rw [heq]
    obtain ⟨t1, t2, t3, t4⟩ := uniquifyLabels_keeps env t st1
    obtain ⟨f1, f2, f3, f4⟩ := uniquifyLabels_keeps env f st2
    obtain ⟨r1, r2, r3, r4⟩ := uniquifyLabels_keeps env rest st3
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [noCalls_eq_cons, noCalls_eq_cons, noCalls_eq_ite, noCalls_eq_ite, t1, f1, r1]
    · rw [Block.noLoops_cons, Block.noLoops_cons, Stmt.noLoops_ite, Stmt.noLoops_ite, t2, f2, r2]
    · simp only [Block.initVars, Block.definedVars, Stmt.definedVars] at t3 f3 r3 ⊢
      simp only [Bool.false_eq_true, ite_false, t3, f3, r3]
    · simp only [Block.freeVars, Stmt.freeVars, t4, f4, r4]
  | .loop g m i b md :: rest =>
    obtain ⟨st1, st2, heq⟩ : ∃ st1 st2,
        (uniquifyLabels env (.loop g m i b md :: rest)).run st =
        (.loop g m i ((uniquifyLabels env b).run st1).1 md ::
          ((uniquifyLabels env rest).run st2).1, ((uniquifyLabels env rest).run st2).2) :=
      by rw [uniquifyLabels]; exact ⟨_, _, rfl⟩
    rw [heq]
    obtain ⟨b1, b2, b3, b4⟩ := uniquifyLabels_keeps env b st1
    obtain ⟨r1, r2, r3, r4⟩ := uniquifyLabels_keeps env rest st2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [noCalls_eq_cons, noCalls_eq_cons, noCalls_eq_loop, noCalls_eq_loop, b1, r1]
    · rw [Block.noLoops_cons, Block.noLoops_cons, Stmt.noLoops_loop, Stmt.noLoops_loop]; rfl
    · simp only [Block.initVars, Block.definedVars, Stmt.definedVars] at b3 r3 ⊢
      simp only [Bool.false_eq_true, ite_false, b3, r3]
    · simp only [Block.freeVars, Stmt.freeVars, b4, r4]
  | .cmd c :: rest =>
    obtain ⟨st1, heq⟩ : ∃ st1, (uniquifyLabels env (.cmd c :: rest)).run st =
        (.cmd c :: ((uniquifyLabels env rest).run st1).1,
         ((uniquifyLabels env rest).run st1).2) := by
      rw [uniquifyLabels] <;> first | exact ⟨_, rfl⟩ | nofun
    rw [heq]
    exact (uniquifyLabels_keeps env rest st1).cons _
termination_by sizeOf ss

mutual
/-- A statement's image under `uniquifyInits` has no call and no loop, and each name it
    declares is declared by the statement or is not taken by the state before it. -/
private theorem StmtRelI.shape {F : String → Prop} {R R' : Renames} {st st' : UState}
    {s s' : Statement} (h : StmtRelI F R st s s' R' st') (hwf : st.WF) :
    Statement.noCalls s' = true ∧ Stmt.noLoops s' = true ∧
      ∀ x ∈ Stmt.definedVars (C := Command) s' false,
        x ∈ Stmt.definedVars (C := Command) s false ∨ x.name ∉ st.2.1 := by
  cases h with
  | initRen hc hk _ =>
    refine ⟨by simp [Statement.noCalls, Stmt.allSubstmts, Statement.isNotCall],
      Stmt.noLoops_cmd _, fun x hx => .inr ?_⟩
    simp only [Stmt.definedVars, HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars,
      List.mem_singleton] at hx
    subst hx
    exact fun hm => by rw [Std.HashSet.mem_iff_contains, hk] at hm; cases hm
  | initKeep hc =>
    exact ⟨by simp [Statement.noCalls, Stmt.allSubstmts, Statement.isNotCall],
      Stmt.noLoops_cmd _, fun x hx => .inl hx⟩
  | set | havoc | assert | assume | cover =>
    exact ⟨by simp [Statement.noCalls, Stmt.allSubstmts, Statement.isNotCall],
      Stmt.noLoops_cmd _, fun x hx => .inl hx⟩
  | exit =>
    exact ⟨by simp [Statement.noCalls, Stmt.allSubstmts, Statement.isNotCall],
      Stmt.noLoops_exit _ _, fun x hx => .inl hx⟩
  | block hb =>
    obtain ⟨h1, h2, h3⟩ := ListRelI.shape hb hwf
    refine ⟨by rw [noCalls_eq_block]; exact h1, by rw [Stmt.noLoops_block]; exact h2,
      fun x hx => ?_⟩
    simp only [Stmt.definedVars, Bool.false_eq_true, ite_false] at hx ⊢
    exact h3 x hx
  | ite ht hf =>
    obtain ⟨t1, t2, t3⟩ := ListRelI.shape ht hwf
    obtain ⟨w1, -, w3, -⟩ := ListRelI.inits ht hwf
    obtain ⟨f1, f2, f3⟩ := ListRelI.shape hf w1
    refine ⟨by rw [noCalls_eq_ite, t1, f1]; rfl, by rw [Stmt.noLoops_ite, t2, f2]; rfl,
      fun x hx => ?_⟩
    simp only [Stmt.definedVars, Bool.false_eq_true, ite_false, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact (t3 x hx).imp_left .inl
    · exact (f3 x hx).imp .inr fun hn hm => hn (w3 _ hm)

/-- A list's image under `uniquifyInits` has no call and no loop, and each name it declares is
    declared by the list or is not taken by the state before it. -/
theorem ListRelI.shape {F : String → Prop} {R R' : Renames} {st st' : UState}
    {ss ss' : Statements} (h : ListRelI F R st ss ss' R' st') (hwf : st.WF) :
    Statements.noCalls ss' = true ∧ Block.noLoops ss' = true ∧
      ∀ x ∈ Block.initVars (C := Command) ss',
        x ∈ Block.initVars (C := Command) ss ∨ x.name ∉ st.2.1 := by
  cases h with
  | nil => exact ⟨noCalls_nil, by simp [Block.noLoops, Block.allSubstmts], fun _ h => .inl h⟩
  | cons hs hr =>
    obtain ⟨s1, s2, s3⟩ := StmtRelI.shape hs hwf
    obtain ⟨w1, -, w3, -⟩ := StmtRelI.inits hs hwf
    obtain ⟨r1, r2, r3⟩ := ListRelI.shape hr w1
    refine ⟨by rw [noCalls_eq_cons, s1, r1]; rfl, by rw [Block.noLoops_cons, s2, r2]; rfl,
      fun x hx => ?_⟩
    simp only [Block.initVars, Block.definedVars, List.mem_append] at hx r3 ⊢
    rcases hx with hx | hx
    · exact (s3 x hx).imp_left .inl
    · exact (r3 x hx).imp .inr fun hn hm => hn (w3 _ hm)
end

/-! ## The bracket keeps declarations dominating reads -/

/-- A walk along a relation `S'` that steps outside a relation `T` only into a label `X`
    without successors, and ends elsewhere, is a walk along `T`. -/
private theorem walk_back {S' T : String → String → Prop} {X : Option String}
    (hS : ∀ u v, S' u v → T u v ∨ X = some v) (hX : ∀ x, X = some x → ∀ v, ¬ S' x v) :
    ∀ {a b}, ReflTrans S' a b → (∀ x, X = some x → b ≠ x) → ReflTrans T a b := by
  intro a b h hb
  induction h with
  | refl => exact .refl _
  | step a m b ham hmb ih =>
    refine .step _ _ _ ((hS a m ham).resolve_right fun hm => ?_) (ih hb)
    cases hmb with
    | refl => exact hb m hm rfl
    | step _ w _ hmw _ => exact hX m hm w hmw

/-- The label of the exit block the bracket adds is no label of `cfg`. -/
private theorem exitB_fresh {cfg : DetCFG} {ens : List Command} {x : String}
    (hx : exitB cfg ens = some x) : x ∉ cfg.blocks.map Prod.fst := by
  unfold exitB at hx
  split at hx
  · cases hx
  · cases hx
    exact fun hm => Strata.Name.freshName_not_mem _ _
      (Std.HashSet.mem_ofList.2 (List.elem_iff.2 hm))

/-- A block of the bracketed CFG is the bracketed block of a block of `cfg`, or the exit
    block. -/
private theorem mem_bracket {cfg : DetCFG} {reqs ens : List Command}
    {lb : String × BasicBlock String Command Expression}
    (h : lb ∈ (bracketCfgSpec cfg reqs ens).blocks) :
    (∃ lb0 ∈ cfg.blocks, lb = (lb0.1, bblk cfg reqs ens lb0.1 lb0.2)) ∨
      ∃ x, exitB cfg ens = some x ∧ lb = (x, { cmds := ens, transfer := .finish .empty }) := by
  rw [bracket_eq] at h
  revert h
  cases hx : exitB cfg ens with
  | none => exact fun h => .inl ((List.mem_map.1 h).imp fun _ h => ⟨h.1, h.2.symm⟩)
  | some x =>
    intro h
    rcases List.mem_append.1 h with h | h
    · exact .inl ((List.mem_map.1 h).imp fun _ h => ⟨h.1, h.2.symm⟩)
    · exact .inr ⟨x, rfl, List.mem_singleton.1 h⟩

/-- The bracketed block of a block of `cfg` is a block of the bracketed CFG. -/
private theorem bracket_mem {cfg : DetCFG} {reqs ens : List Command}
    {lb : String × BasicBlock String Command Expression} (h : lb ∈ cfg.blocks) :
    (lb.1, bblk cfg reqs ens lb.1 lb.2) ∈ (bracketCfgSpec cfg reqs ens).blocks := by
  rw [bracket_eq]
  cases exitB cfg ens <;> simp [List.mem_map_of_mem (f := fun lb => (lb.1, bblk cfg reqs ens lb.1
    lb.2)) h]

/-- The labels of the bracketed CFG: those of `cfg`, then the exit block's. -/
private theorem bracket_labels (cfg : DetCFG) (reqs ens : List Command) :
    (bracketCfgSpec cfg reqs ens).blocks.map Prod.fst =
      cfg.blocks.map Prod.fst ++ (exitB cfg ens).toList := by
  rw [bracket_eq]
  cases exitB cfg ens <;> simp [List.map_map, Function.comp_def]

/-- The bracketed CFG has distinct labels when `cfg` has. -/
private theorem bracket_nodup {cfg : DetCFG} {reqs ens : List Command}
    (hnd : (cfg.blocks.map Prod.fst).Nodup) :
    ((bracketCfgSpec cfg reqs ens).blocks.map Prod.fst).Nodup := by
  rw [bracket_labels]
  cases hx : exitB cfg ens with
  | none => simpa using hnd
  | some x =>
    simp only [Option.toList_some]
    exact List.nodup_append.2 ⟨hnd, by simp, fun a ha b hb hab =>
      exitB_fresh hx (by rw [List.mem_singleton.1 hb] at hab; exact hab ▸ ha)⟩

/-- A target of a bracketed block is one of the block's targets or the exit block's label. -/
private theorem bblk_targets {cfg : DetCFG} {reqs ens : List Command} {l v : String}
    {b : BasicBlock String Command Expression}
    (h : v ∈ (bblk cfg reqs ens l b).transfer.targets) :
    v ∈ b.transfer.targets ∨ exitB cfg ens = some v := by
  simp only [bblk, tailB] at h
  split at h
  · revert h
    cases exitB cfg ens with
    | none => exact .inl
    | some x =>
      intro h
      simp only [TransferCmd.targets, TransferCmd.jump, BEq.rfl, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at h
      exact .inr (h ▸ rfl)
  · exact .inl h

/-- A successor of a label in the bracketed CFG is one in `cfg` or the exit block's label. -/
private theorem bracket_succ {cfg : DetCFG} {reqs ens : List Command}
    (hnd : (cfg.blocks.map Prod.fst).Nodup) {u v : String}
    (h : v ∈ (bracketCfgSpec cfg reqs ens).succMap.getD u []) :
    v ∈ cfg.succMap.getD u [] ∨ exitB cfg ens = some v := by
  rw [CFG.succMap_getD (bracket_nodup hnd)] at h
  rw [CFG.succMap_getD hnd]
  cases hl : cfg.blocks.lookup u with
  | some b =>
    rw [lookup_bracket hl] at h
    exact bblk_targets h
  | none =>
    exfalso
    rw [bracket_eq] at h
    revert h
    cases hx : exitB cfg ens with
    | none => simp [lookup_map_key, hl]
    | some x =>
      simp only [List.lookup_append, lookup_map_key, hl, Option.map_none, Option.none_or]
      by_cases hux : u = x
      · subst hux; simp only [List.lookup, beq_self_eq_true]; exact List.not_mem_nil
      · simp [List.lookup, beq_false_of_ne hux]

/-- The exit block has no successor. -/
private theorem bracket_exit_succ {cfg : DetCFG} {reqs ens : List Command}
    (hnd : (cfg.blocks.map Prod.fst).Nodup) {x : String} (hx : exitB cfg ens = some x)
    (v : String) : v ∉ (bracketCfgSpec cfg reqs ens).succMap.getD x [] := by
  rw [CFG.succMap_getD (bracket_nodup hnd), lookup_bracket_exit hx]
  exact List.not_mem_nil

/-- A walk of the bracketed CFG ending at a label of `cfg`, through labels satisfying `Q`, is
    one of `cfg`. -/
private theorem bracket_walk {cfg : DetCFG} {reqs ens : List Command}
    (hnd : (cfg.blocks.map Prod.fst).Nodup) (Q : String → Prop) {a b : String}
    (hb : b ∈ cfg.blocks.map Prod.fst)
    (h : ReflTrans (fun u v => v ∈ (bracketCfgSpec cfg reqs ens).succMap.getD u [] ∧ Q v) a b) :
    ReflTrans (fun u v => v ∈ cfg.succMap.getD u [] ∧ Q v) a b :=
  walk_back (X := exitB cfg ens)
    (fun _ _ h => (bracket_succ hnd h.1).imp_left fun h' => ⟨h', h.2⟩)
    (fun _ hx v h => bracket_exit_succ hnd hx v h.1) h
    (fun _ hx hbx => exitB_fresh hx (hbx ▸ hb))

/-- A walk along a smaller relation is a walk along a larger one. -/
theorem rt_mono {r r' : String → String → Prop} (hr : ∀ a b, r a b → r' a b) {a b : String}
    (h : ReflTrans r a b) : ReflTrans r' a b := by
  induction h with
  | refl => exact .refl _
  | step a m b ham _ ih => exact .step _ _ _ (hr _ _ ham) ih

/-- A command declares at most one name, so its declared names have no duplicates. -/
private theorem definedVars_nodup (c : Command) : (Command.definedVars c).Nodup := by
  rcases c with c | _
  · cases c <;> simp [Command.definedVars, CmdExt.definedVars, Cmd.definedVars]
  · simp [Command.definedVars, CmdExt.definedVars]

/-- In a command list whose declared names have no duplicates, no two commands declare one
    name. -/
private theorem nodup_pos : ∀ {L : List Command}, (L.flatMap Command.definedVars).Nodup →
    ∀ (i j : Nat) (c c' : Command) x, i < j → L[i]? = some c → L[j]? = some c' →
      x ∈ Command.definedVars c → x ∉ Command.definedVars c'
  | [], _, _, _, _, _, _, _, h, _, _, _ => by simp at h
  | a :: L, hnd, i, j, c, c', x, hij, hi, hj, hx, hx' => by
    rw [List.flatMap_cons, List.nodup_append] at hnd
    rcases i with _ | i <;> rcases j with _ | j
    · omega
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      simp only [List.getElem?_cons_succ] at hj
      exact hnd.2.2 x hx x (List.mem_flatMap.2 ⟨c', List.mem_of_getElem? hj, hx'⟩) rfl
    · omega
    · simp only [List.getElem?_cons_succ] at hi hj
      exact nodup_pos hnd.2.1 i j c c' x (by omega) hi hj hx hx'

/-- A command list in which no two commands declare one name has declared names without
    duplicates. -/
private theorem nodup_of_pos : ∀ {L : List Command}, (∀ (i j : Nat) (c c' : Command) x, i < j →
    L[i]? = some c → L[j]? = some c' → x ∈ Command.definedVars c →
      x ∉ Command.definedVars c') → (L.flatMap Command.definedVars).Nodup
  | [], _ => List.nodup_nil
  | a :: L, h => by
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨definedVars_nodup a, nodup_of_pos fun i j c c' x hij hi hj =>
      h (i + 1) (j + 1) c c' x (by omega) hi hj, fun x hx y hy hxy => ?_⟩
    obtain ⟨c', hc', hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc'
    exact h 0 (k + 1) a _ x (by omega) rfl (by simp) hx (hxy ▸ hy)

/-- An element of a concatenation of three lists is in one of them, at the shifted index. -/
private theorem getElem?_append3 {α : Type} {a b c : List α} {i : Nat} {x : α}
    (h : (a ++ b ++ c)[i]? = some x) :
    (i < a.length ∧ a[i]? = some x) ∨
      (a.length ≤ i ∧ i < a.length + b.length ∧ b[i - a.length]? = some x) ∨
      (a.length + b.length ≤ i ∧ c[i - (a.length + b.length)]? = some x) := by
  by_cases h1 : i < a.length
  · rw [List.append_assoc, List.getElem?_append_left h1] at h
    exact .inl ⟨h1, h⟩
  by_cases h2 : i < a.length + b.length
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)] at h
    exact .inr (.inl ⟨by omega, h2, h⟩)
  · rw [List.getElem?_append_right (by simp; omega)] at h
    simp only [List.length_append] at h
    exact .inr (.inr ⟨by omega, h⟩)

/-- The transfer of a bracketed block is the block's, or a `goto` the exit block. -/
private theorem bblk_condGoto {cfg : DetCFG} {reqs ens : List Command} {l : String}
    {b : BasicBlock String Command Expression} {gd : Expression.Expr} {lt lf : String}
    {md : MetaData Expression}
    (h : (bblk cfg reqs ens l b).transfer = .condGoto gd lt lf md) :
    b.transfer = .condGoto gd lt lf md ∨ gd = HasBool.tt := by
  simp only [bblk, tailB] at h
  split at h
  · revert h
    cases exitB cfg ens with
    | none => exact .inl
    | some x =>
      intro h
      simp only [TransferCmd.jump_eq_condGoto, TransferCmd.condGoto.injEq] at h
      exact .inr h.1.symm
  · exact .inl h

/-- The commands of a bracketed block. -/
private theorem bblk_cmds (cfg : DetCFG) (reqs ens : List Command) (l : String)
    (b : BasicBlock String Command Expression) :
    (bblk cfg reqs ens l b).cmds =
      (if l == cfg.entry then reqs else []) ++ b.cmds ++ (tailB cfg ens b).1 := rfl

/-- The commands the bracket appends to a block declare nothing, when `ens` declares
    nothing. -/
private theorem tailB_defs {cfg : DetCFG} {ens : List Command}
    (hed : ∀ c ∈ ens, Command.definedVars c = []) (b : BasicBlock String Command Expression) :
    ∀ c ∈ (tailB cfg ens b).1, Command.definedVars c = [] := fun c hc => by
  rcases tailB_cmds cfg ens b with h | h <;> rw [h] at hc
  · cases hc
  · exact hed c hc

/-- **The bracket keeps declarations dominating reads.**  For a CFG `g` with distinct labels,
    its entry a label, and no walk from a successor of a block back to it, that meets
    `DeclsDominateReadsExt D`, bracketing it with entry commands `reqs` and returning commands
    `ens` gives a CFG meeting `DeclsDominateReads`, when: every name of `D` is declared by
    `reqs`; each command of `reqs` reads only names declared by earlier ones; the names `reqs`
    declares are distinct; `ens` reads only names `reqs` declares and declares nothing; and no
    block of `g` declares a name `reqs` declares. -/
theorem bracket_ddr {g : DetCFG} {reqs ens : List Command} {D : List Expression.Ident}
    (hddr : DeclsDominateReadsExt D g) (hnd : (g.blocks.map Prod.fst).Nodup)
    (hent : g.entry ∈ g.blocks.map Prod.fst)
    (hacyc : ∀ lb ∈ g.blocks, ∀ v ∈ g.succMap.getD lb.1 [],
      ¬ ReflTrans (fun u w => w ∈ g.succMap.getD u []) v lb.1)
    (hDr : ∀ x ∈ D, ∃ c ∈ reqs, x ∈ Command.definedVars c)
    (hrr : ∀ (i : Nat) (c : Command), reqs[i]? = some c → ∀ x ∈ Command.readVars c,
      ∃ (j : Nat) (c' : Command), j < i ∧ reqs[j]? = some c' ∧ x ∈ Command.definedVars c')
    (hrn : (reqs.flatMap Command.definedVars).Nodup)
    (her : ∀ c ∈ ens, ∀ x ∈ Command.readVars c, ∃ c' ∈ reqs, x ∈ Command.definedVars c')
    (hed : ∀ c ∈ ens, Command.definedVars c = [])
    (hbd : ∀ lb ∈ g.blocks, ∀ x, BlockDeclares lb.2 x → ∀ c ∈ reqs,
      x ∉ Command.definedVars c) :
    DeclsDominateReads (bracketCfgSpec g reqs ens) := by
  have hBe : (bracketCfgSpec g reqs ens).entry = g.entry := rfl
  obtain ⟨⟨_, be⟩, hbe, he⟩ := List.mem_map.1 hent
  simp only at he
  subst he
  have hE := bracket_mem (reqs := reqs) (ens := ens) hbe
  have hEd : ∀ b x, (∃ c ∈ reqs, x ∈ Command.definedVars c) →
      BlockDeclares (bblk g reqs ens g.entry b) x := fun b x ⟨c, hc, hx⟩ =>
    ⟨c, by rw [bblk_cmds]; simp [hc], hx⟩
  have hlift : ∀ (b : BasicBlock String Command Expression) l x, BlockDeclares b x →
      BlockDeclares (bblk g reqs ens l b) x := fun b l x ⟨c, hc, hx⟩ =>
    ⟨c, by rw [bblk_cmds]; simp [hc], hx⟩
  have hdown : ∀ (b : BasicBlock String Command Expression) l x, l ≠ g.entry →
      BlockDeclares (bblk g reqs ens l b) x → BlockDeclares b x := fun b l x hl ⟨c, hc, hx⟩ => by
    rw [bblk_cmds] at hc
    simp only [beq_iff_eq, hl, ite_false, List.nil_append, List.mem_append] at hc
    rcases hc with hc | hc
    · exact ⟨c, hc, hx⟩
    · rw [tailB_defs hed b c hc] at hx; cases hx
  have hreach : ∀ l ∈ g.blocks.map Prod.fst, WalkReachable (bracketCfgSpec g reqs ens) l →
      WalkReachable g l := fun l hl h =>
    rt_mono (fun _ _ h => h.1) (bracket_walk hnd (fun _ => True) hl
      (rt_mono (fun _ _ h => ⟨h, trivial⟩) h))
  have hdomW : ∀ d l, l ∈ g.blocks.map Prod.fst → WalkDominates g d l →
      WalkDominates (bracketCfgSpec g reqs ens) d l := fun d l hl h =>
    h.imp id fun h hw => h (bracket_walk hnd (· ≠ d) hl hw)
  have hdom' : ∀ (l : String) x, l ∈ g.blocks.map Prod.fst →
      (∃ d ∈ g.blocks, d.1 ≠ l ∧ WalkDominates g d.1 l ∧ BlockDeclares d.2 x) →
      ∃ d ∈ (bracketCfgSpec g reqs ens).blocks, d.1 ≠ l ∧
        WalkDominates (bracketCfgSpec g reqs ens) d.1 l ∧ BlockDeclares d.2 x :=
    fun l x hl ⟨d, hd, hne, hw, hdx⟩ =>
      ⟨_, bracket_mem hd, hne, hdomW _ _ hl hw, hlift _ _ _ hdx⟩
  have hentD : ∀ (l : String) x, l ≠ g.entry → (∃ c ∈ reqs, x ∈ Command.definedVars c) →
      ∃ d ∈ (bracketCfgSpec g reqs ens).blocks, d.1 ≠ l ∧
        WalkDominates (bracketCfgSpec g reqs ens) d.1 l ∧ BlockDeclares d.2 x :=
    fun l x hl h => ⟨_, hE, Ne.symm hl, .inl rfl, hEd be x h⟩
  intro lb hlb hr
  rcases mem_bracket hlb with ⟨⟨l, b⟩, hlb0, rfl⟩ | ⟨x, hx, rfl⟩
  · have hl : l ∈ g.blocks.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hlb0
    obtain ⟨e1, e2, e3, e4⟩ := hddr (l, b) hlb0 (hreach l hl hr)
    have hReq : ∀ y, (∃ c ∈ reqs, y ∈ Command.definedVars c) → ∀ i,
        (if l == g.entry then reqs else []).length ≤ i →
        (∃ (j : Nat) (c' : Command), j < i ∧ (bblk g reqs ens l b).cmds[j]? = some c' ∧
          y ∈ Command.definedVars c') ∨
        ∃ d ∈ (bracketCfgSpec g reqs ens).blocks, d.1 ≠ l ∧
          WalkDominates (bracketCfgSpec g reqs ens) d.1 l ∧ BlockDeclares d.2 y := by
      intro y hy i hi
      by_cases hle : l = g.entry
      · obtain ⟨c0, hc0, hy0⟩ := hy
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc0
        subst hle
        simp only [beq_self_eq_true, ite_true] at hi
        refine .inl ⟨j, _, by omega, ?_, hy0⟩
        rw [bblk_cmds, List.append_assoc]
        simp only [beq_self_eq_true, ite_true]
        rw [List.getElem?_append_left hj]
        exact List.getElem?_eq_getElem hj
      · exact .inr (hentD l y hle hy)
    refine ⟨fun i c hc y hy => ?_, fun gd lt lf md htr y hy => ?_,
      fun i j c c' y hij hi hj hy => ?_, fun y hy v hv lb' hlb' hw => ?_⟩
    · dsimp only at hc ⊢
      rw [bblk_cmds] at hc
      rcases getElem?_append3 hc with ⟨hi, hc⟩ | ⟨hi1, hi2, hc⟩ | ⟨hi, hc⟩
      · by_cases hle : l = g.entry
        · subst hle
          simp only [beq_self_eq_true, ite_true] at hi hc
          obtain ⟨j, c', hj, hj', hy'⟩ := hrr i c hc y hy
          refine .inl ⟨j, c', hj, ?_, hy'⟩
          rw [bblk_cmds, List.append_assoc]
          simp only [beq_self_eq_true, ite_true]
          rw [List.getElem?_append_left (by
            have := (List.getElem?_eq_some_iff.1 hj').1; omega)]
          exact hj'
        · simp [hle] at hi
      · rcases e1 _ c hc y hy with hD | ⟨j, c', hj, hj', hy'⟩ | hd
        · exact hReq y (hDr y hD) i hi1
        · have hjl := (List.getElem?_eq_some_iff.1 hj').1
          refine .inl ⟨(if l == g.entry then reqs else []).length + j, c', by omega, ?_, hy'⟩
          rw [bblk_cmds, List.append_assoc, List.getElem?_append_right (by omega),
            Nat.add_sub_cancel_left, List.getElem?_append_left hjl]
          exact hj'
        · exact .inr (hdom' l y hl hd)
      · have hce : c ∈ ens := by
          rcases tailB_cmds g ens b with h | h <;> rw [h] at hc
          · simp at hc
          · exact List.mem_of_getElem? hc
        exact hReq y (her c hce y hy) i (by omega)
    · rcases bblk_condGoto htr with htr | rfl
      · rcases e2 gd lt lf md htr y hy with hD | hb | hd
        · by_cases hle : l = g.entry
          · subst hle
            exact .inl (hEd b y (hDr y hD))
          · exact .inr (hentD l y hle (hDr y hD))
        · exact .inl (hlift _ _ _ hb)
        · exact .inr (hdom' l y hl hd)
      · simp [HasFvars.getFvars, HasBool.tt, Core.true, Lambda.LExpr.boolConst] at hy
    · have hN : ((bblk g reqs ens l b).cmds.flatMap Command.definedVars).Nodup := by
        have htl : (tailB g ens b).1.flatMap Command.definedVars = [] :=
          List.flatMap_eq_nil_iff.2 (tailB_defs hed b)
        rw [bblk_cmds, List.flatMap_append, List.flatMap_append, htl, List.append_nil,
          List.nodup_append]
        refine ⟨by split <;> simp [hrn], nodup_of_pos e3, fun y hy z hz hyz => ?_⟩
        split at hy
        · obtain ⟨c0, hc0, hy0⟩ := List.mem_flatMap.1 hy
          obtain ⟨c1, hc1, hz1⟩ := List.mem_flatMap.1 hz
          exact hbd (l, b) hlb0 y ⟨c1, hc1, hyz ▸ hz1⟩ c0 hc0 hy0
        · cases hy
      exact nodup_pos hN i j c c' y hij hi hj hy
    · rcases bracket_succ hnd hv with hv | hv
      · rcases mem_bracket hlb' with ⟨⟨l', b'⟩, hlb0', rfl⟩ | ⟨x', hx', rfl⟩
        · have hl' : l' ∈ g.blocks.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hlb0'
          have hw' : ReflTrans (fun u w => w ∈ g.succMap.getD u []) v l' :=
            rt_mono (fun _ _ h => h.1) (bracket_walk hnd (fun _ => True) hl'
              (rt_mono (fun _ _ h => ⟨h, trivial⟩) hw))
          have hne : l' ≠ g.entry := fun he =>
            hacyc (l, b) hlb0 v hv (ReflTrans_Transitive _ _ _ _ hw' (he ▸ hreach l hl hr))
          intro hd'
          have hd'' := hdown b' l' y hne hd'
          obtain ⟨c, hc, hyc⟩ := hy
          dsimp only at hc
          rw [bblk_cmds] at hc
          simp only [List.mem_append] at hc
          rcases hc with (hc | hc) | hc
          · split at hc
            · exact hbd (l', b') hlb0' y hd'' c hc hyc
            · cases hc
          · exact e4 y ⟨c, hc, hyc⟩ v hv (l', b') hlb0' hw' hd''
          · rw [tailB_defs hed b c hc] at hyc
            cases hyc
        · rintro ⟨c, hc, hyc⟩
          rw [hed c hc] at hyc
          cases hyc
      · have hv' : lb'.1 = v := by
          cases hw with
          | refl => rfl
          | step _ w _ h _ => exact absurd h (bracket_exit_succ hnd hv w)
        rcases mem_bracket hlb' with ⟨⟨l', b'⟩, hlb0', rfl⟩ | ⟨x', hx', rfl⟩
        · have hlv : l' = v := hv'
          exact (exitB_fresh hv (hlv ▸ List.mem_map_of_mem (f := Prod.fst) hlb0')).elim
        · rintro ⟨c, hc, hyc⟩
          rw [hed c hc] at hyc
          cases hyc
  · have hxe : x ≠ g.entry := fun h => exitB_fresh hx (h ▸ hent)
    refine ⟨fun i c hc y hy => .inr (hentD x y hxe (her c (List.mem_of_getElem? hc) y hy)),
      fun _ _ _ _ h => by simp at h, fun i j c c' y _ hi _ hy => ?_, fun y hy => ?_⟩
    · rw [hed c (List.mem_of_getElem? hi)] at hy
      cases hy
    · obtain ⟨c, hc, hyc⟩ := hy
      rw [hed c hc] at hyc
      cases hyc

/-- The targets of the bracketed CFG are labels when those of `cfg` are. -/
private theorem bracket_targets {cfg : DetCFG} {reqs ens : List Command}
    (hcl : ∀ lb ∈ cfg.blocks, ∀ t ∈ lb.2.transfer.targets, t ∈ cfg.blocks.map Prod.fst) :
    ∀ lb ∈ (bracketCfgSpec cfg reqs ens).blocks, ∀ t ∈ lb.2.transfer.targets,
      t ∈ (bracketCfgSpec cfg reqs ens).blocks.map Prod.fst := by
  intro lb hlb t ht
  rw [bracket_labels]
  rcases mem_bracket hlb with ⟨lb0, h0, rfl⟩ | ⟨x, hx, rfl⟩
  · rcases bblk_targets ht with ht | ht
    · exact List.mem_append_left _ (hcl lb0 h0 t ht)
    · exact List.mem_append_right _ (by simp [ht])
  · simp [TransferCmd.targets] at ht

/-- The entry of the bracketed CFG is a label when that of `cfg` is. -/
private theorem bracket_entry {cfg : DetCFG} {reqs ens : List Command}
    (h : cfg.entry ∈ cfg.blocks.map Prod.fst) :
    (bracketCfgSpec cfg reqs ens).entry ∈ (bracketCfgSpec cfg reqs ens).blocks.map Prod.fst := by
  rw [bracket_labels]
  exact List.mem_append_left _ h

/-! ## The entry commands and the returning commands of `verifyCFG` -/

/-- **The commands `verifyCFG` adds meet the conditions of `bracket_ddr`**, for a procedure whose
    parameter and snapshot names are distinct and whose contract reads only them: every name of
    `bracketDeclNames` is declared by an entry command; each entry command reads only names
    declared by earlier ones; the entry commands declare distinct names; the returning commands
    read only names the entry commands declare, and declare nothing. -/
private theorem reqs_ens_facts {p : Procedure} (hbn : BracketDeclsNodup p.header)
    (hcr : ContractReadsDeclared p) :
    let reqs := headerTypeDecls p.header ++ oldSnapshotDecls p.header ++ requiresAssumes p.spec
    (∀ x ∈ bracketDeclNames p.header, ∃ c ∈ reqs, x ∈ Command.definedVars c) ∧
    (∀ (i : Nat) (c : Command), reqs[i]? = some c → ∀ x ∈ Command.readVars c,
      ∃ (j : Nat) (c' : Command), j < i ∧ reqs[j]? = some c' ∧ x ∈ Command.definedVars c') ∧
    (reqs.flatMap Command.definedVars).Nodup ∧
    (∀ c ∈ ensuresCmds p.spec, ∀ x ∈ Command.readVars c,
      ∃ c' ∈ reqs, x ∈ Command.definedVars c') ∧
    (∀ c ∈ ensuresCmds p.spec, Command.definedVars c = []) := by
  intro reqs
  have hA : (requiresAssumes p.spec).flatMap Command.definedVars = [] := by
    rw [requiresAssumes_eq]
    simp [List.flatMap_map, Command.definedVars, CmdExt.definedVars, Cmd.definedVars]
  have hdefs : reqs.flatMap Command.definedVars = bracketDeclNames p.header := by
    simp only [reqs, List.flatMap_append, hA, List.append_nil, bracketDeclNames]
    rfl
  have hmemD : ∀ x ∈ bracketDeclNames p.header, ∃ c ∈ reqs, x ∈ Command.definedVars c :=
    fun x hx => List.mem_flatMap.1 (hdefs ▸ hx)
  have hearly : ∀ (L R : List Command) x, (∃ c ∈ L, x ∈ Command.definedVars c) → ∀ i,
      L.length ≤ i → ∃ (j : Nat) (c' : Command), j < i ∧ (L ++ R)[j]? = some c' ∧
        x ∈ Command.definedVars c' := fun L R x ⟨c, hc, hx⟩ i hi => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    exact ⟨j, _, by omega, by rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj], hx⟩
  refine ⟨hmemD, fun i c hc x hx => ?_, hdefs ▸ hbn, fun c hc x hx => hmemD x
    ((ens_vars hcr c hc).2.2.2 x hx), fun c hc => (ens_vars hcr c hc).2.1⟩
  rcases getElem?_append3 hc with ⟨-, hc⟩ | ⟨hi1, -, hc⟩ | ⟨hi, hc⟩
  · rw [headerTypeDecls_eq] at hc
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hc)
    simp [Command.readVars, CmdExt.readVars, Cmd.getVars, ExprOrNondet.getVars] at hx
  · have hc' := List.mem_of_getElem? hc
    rw [oldSnapshotDecls_eq] at hc'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hc'
    have hx' : x = q.1 := by
      simpa [Command.readVars, CmdExt.readVars, Cmd.getVars, ExprOrNondet.getVars,
        HasFvars.getFvars, Lambda.LExpr.LExpr.getVars] using hx
    subst hx'
    have hm : (q.1, q.2) ∈ p.header.inputs.toList := (List.mem_filter.1 hq).1
    have := hearly (headerTypeDecls p.header) (oldSnapshotDecls p.header ++ requiresAssumes p.spec)
      q.1 ⟨_, by rw [headerTypeDecls_eq]; exact List.mem_map_of_mem (List.mem_append_left _ hm),
        by simp [Command.definedVars, CmdExt.definedVars, Cmd.definedVars]⟩ i hi1
    simpa only [reqs, List.append_assoc] using this
  · have hc' := List.mem_of_getElem? hc
    have hxD := (reqs_vars hcr c (List.mem_append_right _ hc')).2.1 x hx
    obtain ⟨c0, hc0, hx0⟩ := List.mem_flatMap.1 hxD
    exact hearly _ _ x ⟨c0, hc0, hx0⟩ i (by simpa using hi)

/-! ## The body: free variables and declarations -/

/-- A free variable of a list is one of the list followed by any list. -/
private theorem freeVars_append_left (a b : Statements) :
    ∀ y ∈ Block.freeVars a, y ∈ Block.freeVars (a ++ b) := by
  induction a with
  | nil => intro y hy; cases hy
  | cons s a ih =>
    intro y hy
    by_cases hinit : ∃ x ty e md, s = .cmd (.cmd (.init x ty e md))
    · obtain ⟨x, ty, e, md, rfl⟩ := hinit
      simp only [List.cons_append, Block.freeVars, List.mem_append, List.mem_filter] at hy ⊢
      exact hy.imp_right fun h => ⟨ih y h.1, h.2⟩
    · have hn : ∀ x ty e md, s ≠ .cmd (.cmd (.init x ty e md)) :=
        fun x ty e md he => hinit ⟨x, ty, e, md, he⟩
      rw [ProcBodyVerify.freeVars_cons hn, List.mem_append] at hy
      rw [List.cons_append, ProcBodyVerify.freeVars_cons hn, List.mem_append]
      exact hy.imp_right (ih y)

/-- A free variable of `b` is one of `a ++ b`, or declared by `a`. -/
private theorem freeVars_append_right (a b : Statements) :
    ∀ y ∈ Block.freeVars b, y ∈ Block.freeVars (a ++ b) ∨ y ∈ Block.initVars (C := Command) a := by
  induction a with
  | nil => exact fun y hy => .inl hy
  | cons s a ih =>
    intro y hy
    by_cases hinit : ∃ x ty e md, s = .cmd (.cmd (.init x ty e md))
    · obtain ⟨x, ty, e, md, rfl⟩ := hinit
      simp only [List.cons_append, Block.freeVars, List.mem_append, List.mem_filter, bne_iff_ne,
        ne_eq, Block.initVars, Block.definedVars, Stmt.definedVars, HasVarsImp.definedVars,
        CmdExt.definedVars, Cmd.definedVars, List.mem_cons, List.not_mem_nil]
      simp only [Block.initVars] at ih
      rcases ih y hy with h | h
      · by_cases hyx : y = x
        · exact .inr (.inl hyx)
        · exact .inl (.inr ⟨h, hyx⟩)
      · exact .inr (.inr (.inr h))
    · have hn : ∀ x ty e md, s ≠ .cmd (.cmd (.init x ty e md)) :=
        fun x ty e md he => hinit ⟨x, ty, e, md, he⟩
      rw [List.cons_append, ProcBodyVerify.freeVars_cons hn, List.mem_append]
      simp only [Block.initVars, Block.definedVars, List.mem_append] at ih ⊢
      exact (ih y hy).imp .inr .inr

/-- A list redeclaring no name in scope, followed by `b`, leaves `b` redeclaring no name in
    scope when the names the list declares are in scope too. -/
private theorem Block.NoShadow.of_append {D : List Expression.Ident} {a b : Statements}
    (h : Block.NoShadow D (a ++ b)) : Block.NoShadow (a.flatMap Stmt.scopeDefs ++ D) b := by
  induction a generalizing D with
  | nil => exact h
  | cons s a ih =>
    refine Block.NoShadow.mono (fun x hx => ?_) b (ih h.2)
    simp only [List.flatMap_cons, List.mem_append] at hx ⊢
    rcases hx with (h | h) | h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h)

/-- A prefix of a list redeclaring no name in scope redeclares none. -/
private theorem Block.NoShadow.of_append_left {D : List Expression.Ident} {a b : Statements}
    (h : Block.NoShadow D (a ++ b)) : Block.NoShadow D a := by
  induction a generalizing D with
  | nil => trivial
  | cons s a ih => exact ⟨h.1, ih h.2⟩

mutual
/-- A statement redeclaring no name in scope declares no name in scope. -/
theorem Stmt.NoShadow.initVars : ∀ {D : List Expression.Ident} (s : Statement),
    Stmt.NoShadow D s → ∀ x ∈ Stmt.definedVars (C := Command) s false, x ∉ D
  | _, .cmd _, h => fun x hx => h x hx
  | _, .block _ ss _, h => fun x hx => Block.NoShadow.initVars ss h x (by
      simpa [Stmt.definedVars, Block.initVars] using hx)
  | _, .ite _ t e _, h => fun x hx => by
      simp only [Stmt.definedVars, Bool.false_eq_true, ite_false, List.mem_append] at hx
      exact hx.elim (Block.NoShadow.initVars t h.1 x) (Block.NoShadow.initVars e h.2 x)
  | _, .loop _ _ _ b _, h => fun x hx => Block.NoShadow.initVars b h x (by
      simpa [Stmt.definedVars, Block.initVars] using hx)
  | _, .exit _ _, _ => fun x hx => by simp [Stmt.definedVars] at hx

/-- A list redeclaring no name in scope declares no name in scope. -/
theorem Block.NoShadow.initVars : ∀ {D : List Expression.Ident} (ss : Statements),
    Block.NoShadow D ss → ∀ x ∈ Block.initVars (C := Command) ss, x ∉ D
  | _, [], _ => fun x hx => by simp [Block.initVars, Block.definedVars] at hx
  | _, s :: rest, h => fun x hx hD => by
    simp only [Block.initVars, Block.definedVars, List.mem_append] at hx
    rcases hx with hx | hx
    · exact Stmt.NoShadow.initVars s h.1 x hx hD
    · exact Block.NoShadow.initVars rest h.2 x hx (List.mem_append_right _ hD)
end

/-- `verifyStmts p body` is the parameter and snapshot declarations and the `assume`s of the
    preconditions, which declare `bracketDeclNames`, followed by `body` and the `assert`s of
    the postconditions. -/
private theorem verifyStmts_split (p : Procedure) (body : Statements) :
    verifyStmts p body = (ProcBodyVerify.paramInits p.header ++ ProcBodyVerify.oldInits p.header ++
      (Check.assumes p.spec.preconditions).map Stmt.cmd) ++
      (body ++ (Check.asserts p.spec.postconditions).map Stmt.cmd) := by
  simp [verifyStmts, Procedure.contractWrapped]

/-- The prefix of `verifyStmts_split` declares `bracketDeclNames`. -/
private theorem verifyPrefix_defs (p : Procedure) :
    (ProcBodyVerify.paramInits p.header ++ ProcBodyVerify.oldInits p.header ++
      (Check.assumes (C := Command) p.spec.preconditions).map Stmt.cmd).flatMap Stmt.scopeDefs =
      bracketDeclNames p.header := by
  rw [bracketDeclNames_eq]
  simp [ProcBodyVerify.paramInits, ProcBodyVerify.oldInits, Statement.init, Stmt.scopeDefs,
    Command.definedVars, CmdExt.definedVars, Cmd.definedVars, Check.assumes,
    HasPassiveCmds.assume, List.flatMap_map, ← List.map_eq_flatMap]

/-- The names a list of commands declares are those its statements declare in its scope. -/
private theorem initVars_cmds {L : Statements} (hL : ∀ s ∈ L, ∃ c, s = Stmt.cmd c) :
    Block.initVars (C := Command) L = L.flatMap Stmt.scopeDefs := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    obtain ⟨c, rfl⟩ := hL s List.mem_cons_self
    simp only [Block.initVars, Block.definedVars, List.flatMap_cons] at ih ⊢
    rw [ih fun s h => hL s (List.mem_cons_of_mem _ h)]
    rfl

/-- **The body of a checked structured procedure**: under `StructuredPre (verifyStmts p body)`,
    the body reads only names of `bracketDeclNames` it does not declare itself, and declares
    none of them. -/
private theorem body_facts {p : Procedure} {body : Statements}
    (hpre : StructuredPre (verifyStmts p body)) :
    (∀ y ∈ Block.freeVars body, y ∈ bracketDeclNames p.header) ∧
    ∀ x ∈ Block.initVars (C := Command) body, x ∉ bracketDeclNames p.header := by
  have hL : ∀ s ∈ ProcBodyVerify.paramInits p.header ++ ProcBodyVerify.oldInits p.header ++
      (Check.assumes (C := Command) p.spec.preconditions).map Stmt.cmd, ∃ c, s = Stmt.cmd c := by
    intro s hs
    simp only [ProcBodyVerify.paramInits, ProcBodyVerify.oldInits, List.mem_append,
      List.mem_map] at hs
    rcases hs with (⟨q, -, rfl⟩ | ⟨q, -, rfl⟩) | ⟨c, -, rfl⟩ <;> exact ⟨_, rfl⟩
  obtain ⟨hfv, -, -, hns⟩ := hpre
  rw [verifyStmts_split] at hfv hns
  refine ⟨fun y hy => ?_, fun x hx => ?_⟩
  · rcases freeVars_append_right _ _ y (freeVars_append_left body _ y hy) with h | h
    · rw [hfv] at h; cases h
    · rwa [initVars_cmds hL, verifyPrefix_defs] at h
  · have h := (Block.NoShadow.of_append hns).of_append_left
    rw [verifyPrefix_defs, List.append_nil] at h
    exact Block.NoShadow.initVars body h x hx

/-! ## The lowering -/

open StructuredToUnstructuredCorrect.S2UTrace in
/-- **The lowering of a renamed body declares only its names and generated ones**, and its entry
    is a label: for a call-free, loop-free list with covered exits, unique declarations and
    none under the reserved prefix, every name a block of `stmtsToCFG ss` declares is declared
    by `ss` or is under the reserved prefix (`NoS2U` fails). -/
theorem lower_facts (ss : Statements) (hnc : Statements.noCalls ss = Bool.true)
    (hnl : Block.noLoops ss = Bool.true) (hcov : Block.exitsCoveredByBlocks (CmdT := Command) [] ss)
    (huniq : Block.uniqueInits (C := Command) ss)
    (hres : Core.StructuredToUnstructured.initsAvoidReservedPrefixes ss = Bool.true) :
    (Imperative.stmtsToCFG (P := Expression) (CmdT := Command) ss).entry ∈
      (Imperative.stmtsToCFG (P := Expression) (CmdT := Command) ss).blocks.map Prod.fst ∧
    ∀ lb ∈ (Imperative.stmtsToCFG (P := Expression) (CmdT := Command) ss).blocks, ∀ x,
      BlockDeclares lb.2 x → x ∈ Block.initVars (C := Command) ss ∨ ¬ NoS2U x := by
  obtain ⟨bs, -, hemb⟩ := Core.noCalls_projectStmts hnc
  have hnlB : Block.noLoops bs = Bool.true := by rw [← embedStmts_noLoops, hemb]; exact hnl
  have huniqB : Block.uniqueInits (C := Cmd Expression) bs :=
    (Imperative.embedStmts_uniqueInits bs).mp (by rwa [hemb])
  have hcovB : Block.exitsCoveredByBlocks (CmdT := Cmd Expression) [] bs :=
    (Imperative.embedStmts_exitsCoveredByBlocks [] bs).mp (by rwa [hemb])
  have hiv : Block.initVars (C := Cmd Expression) bs = Block.initVars (C := Command) ss := by
    rw [← hemb]; simp [Block.initVars, Imperative.embedStmts_definedVars]
  have hns : ∀ y ∈ Block.initVars bs, NoS2U y := fun y hy s hs => by
    simp only [Core.StructuredToUnstructured.initsAvoidReservedPrefixes, List.all_eq_true,
      Bool.not_eq_true', List.any_eq_false] at hres
    have h := hres y (hiv ▸ hy) Imperative.StructuredToUnstructured.s2uPrefix
      (by simp [Imperative.StructuredToUnstructured.prefixesReserved])
    subst hs
    exact Bool.eq_false_iff.2 h
  have hg : Imperative.stmtsToCFG (P := Expression) (CmdT := Command) ss =
      embedCFG (Imperative.stmtsToCFG bs) := by
    rw [← hemb]; exact Imperative.stmtsToCFG_embed bs hnlB
  rw [hg]
  refine ⟨?_, fun lb hlb x ⟨c, hc, hx⟩ => ?_⟩
  · have he := stmtsToCFG_entry_mem bs hnlB hcovB
    simpa [embedCFG, List.map_map, Function.comp_def] using he
  · simp only [embedCFG, List.mem_map] at hlb
    obtain ⟨lb0, h0, rfl⟩ := hlb
    simp only [embedBasicBlock, List.mem_map] at hc
    obtain ⟨c0, hc0, rfl⟩ := hc
    have hd : x ∈ blockDefs (Imperative.stmtsToCFG bs).blocks :=
      List.mem_flatMap.2 ⟨lb0, h0, mem_cmds_definedVars' hc0 hx⟩
    exact (stmtsToCFG_defs bs hnlB huniqB hns x hd).imp_left (hiv ▸ ·)

/-! ## The structured branch of `procObligations` -/

/-- The names a renamed local of a structured body must not take: the parameters' and the
    `old` snapshots' names (the list `procObligations` passes to `lowerStructured`). -/
@[expose] def structuredParams (p : Procedure) : List String :=
  (bracketDeclNames p.header).map (·.name)

/-- A successful `checkEntryScope` on the names `bracketDeclNames` gives `BracketDeclsNodup` and
    `ContractReadsDeclared`. -/
private theorem checkEntryScope_ok {name : String} {p : Procedure} {u : Unit}
    (h : checkEntryScope name p.spec (bracketDeclNames p.header) = .ok u) :
    BracketDeclsNodup p.header ∧ ContractReadsDeclared p := by
  unfold checkEntryScope at h
  simp only [bind, Except.bind] at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  rename_i hbn
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  rename_i hcr
  refine ⟨by simpa [BracketDeclsNodup] using hbn, fun x hx => ?_⟩
  simpa using List.find?_eq_none.1 (Option.eq_none_iff_forall_ne_some.2 fun m hm => hcr m hm) x hx

/-- **The structured branch of a successful `procPassiveCFG`**: no parameter or snapshot name
    is under `s2uPrefix`, those names are distinct (`BracketDeclsNodup`), the contract reads
    only them (`ContractReadsDeclared`), the body has no call and no loop, it lowers to a CFG
    `g0`, and the bracketed `g0` converts. -/
private theorem procPassiveCFG_structured {p : Procedure} {avoid : List String}
    {r : Option (PassiveVCGen.PCFG Expression × PassiveVCGen.Naming)}
    {body : Statements} {o : Bool}
    (hb : p.body = .structured body o) (h : procPassiveCFG p avoid = .ok r) :
    (structuredParams p).find? (·.startsWith Imperative.StructuredToUnstructured.s2uPrefix) =
      none ∧ BracketDeclsNodup p.header ∧ ContractReadsDeclared p ∧
    Statements.noCalls body = true ∧ Block.noLoops body = true ∧
    ∃ g0 pcfg, lowerStructured p.header.name.name (structuredParams p) body = .ok g0 ∧
      StructuredToPassiveCFG.convert (P := Expression) (verifyCFG p g0) = .ok pcfg := by
  unfold procPassiveCFG at h
  simp only [hb, bind, Except.bind] at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  rename_i hfind
  split at h
  · cases h
  rename_i hscope
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  rename_i hnc
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  rename_i hnl
  split at h
  · cases h
  rename_i g0 hg0
  split at h
  · cases h
  split at h
  · cases h
  rename_i pcfg hpc
  obtain ⟨hbn, hcr⟩ := checkEntryScope_ok hscope
  refine ⟨Option.eq_none_iff_forall_ne_some.2 fun m hm => hfind m hm, hbn, hcr,
    by simpa using hnc, by simpa using hnl, g0, pcfg, hg0, ?_⟩
  change StructuredToPassiveCFG.convert (P := Expression) (bracketCfgSpec g0
    (headerTypeDecls p.header ++ oldSnapshotDecls p.header ++ requiresAssumes p.spec)
    (ensuresCmds p.spec)) = .ok pcfg
  revert hpc
  cases StructuredToPassiveCFG.convert (P := Core.Expression) _ <;> simp [Except.mapError]

/-- **The structured branch of a successful `procObligations`**: when the procedure's body is
    structured and `procObligations` succeeds, no parameter or old-value snapshot starts with
    `s2uPrefix`, the bracket's declared names are distinct, the contract reads only declared
    names, the body has no calls and no loops, the body lowers to a CFG `g0`, and the bracketed
    CFG `verifyCFG p g0` converts to a passive CFG. -/
theorem procObligations_structured {method : PassiveVCGen.VcMethod} {prefixes : List String}
    {p : Procedure} {avoid : List String} {vc : PassiveVCGen.DefVC Expression}
    {body : Statements} {o : Bool}
    (hb : p.body = .structured body o) (h : procObligations method prefixes p avoid = .ok vc) :
    (structuredParams p).find? (·.startsWith Imperative.StructuredToUnstructured.s2uPrefix) =
      none ∧ BracketDeclsNodup p.header ∧ ContractReadsDeclared p ∧
    Statements.noCalls body = true ∧ Block.noLoops body = true ∧
    ∃ g0 pcfg, lowerStructured p.header.name.name (structuredParams p) body = .ok g0 ∧
      StructuredToPassiveCFG.convert (P := Expression) (verifyCFG p g0) = .ok pcfg := by
  unfold procObligations at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i hr
    exact procPassiveCFG_structured hb hr

/-- **A successful `lowerStructured`** lowers the body after `uniquifyLabels` and
    `uniquifyInits`, which passes the lowering's shape checks. -/
theorem lowerStructured_ok {name : String} {params : List String} {ss : Statements}
    {g0 : DetCFG} (h : lowerStructured name params ss = .ok g0) :
    StructuredToUnstructured.shapeError? name ((uniquifyInits {} ((uniquifyLabels [] ss).run
        ({}, {})).1).run ({}, Std.HashSet.ofList (Statements.varNames ss ++ params), {})).1 =
      none ∧
    g0 = Imperative.stmtsToCFG (P := Expression) (CmdT := Command) ((uniquifyInits {}
      ((uniquifyLabels [] ss).run ({}, {})).1).run
        ({}, Std.HashSet.ofList (Statements.varNames ss ++ params), {})).1 := by
  unfold lowerStructured at h
  simp only [bind, Except.bind] at h
  split at h
  rename_i ss1 st1 hL
  split at h
  rename_i ss2 st2 hI
  simp only [hL, hI]
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  · rename_i hs
    refine ⟨Option.eq_none_iff_forall_ne_some.2 fun m hm => hs m hm, ?_⟩
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact h.symm

/-- A name `bracketDeclNames` lists is named in `structuredParams`. -/
private theorem name_mem_params {p : Procedure} {x : Expression.Ident}
    (hx : x ∈ bracketDeclNames p.header) : x.name ∈ structuredParams p :=
  List.mem_map_of_mem hx

open StructuredToUnstructuredCorrect.S2UTrace in
/-- A name of `bracketDeclNames` is not under the reserved prefix when no name of
    `structuredParams` is under `s2uPrefix`. -/
private theorem noS2U_of_params {p : Procedure}
    (hf : (structuredParams p).find? (·.startsWith Imperative.StructuredToUnstructured.s2uPrefix)
      = none) {x : Expression.Ident} (hx : x ∈ bracketDeclNames p.header) : NoS2U x := by
  intro s hs
  have hn := List.find?_eq_none.1 hf x.name (name_mem_params hx)
  have hpfx : ∀ n q : String, n.startsWith q = q.toList.isPrefixOf n.toList := fun n q => by
    rw [Bool.eq_iff_iff, List.isPrefixOf_iff_prefix, String.startsWith_string_iff]
  subst hs
  have h2 : ¬ (s.startsWith Imperative.StructuredToUnstructured.s2uPrefix = true) := hn
  rw [hpfx] at h2
  exact Bool.eq_false_iff.2 h2

/-- **Declarations dominate reads in the CFG the structured passive VC phase converts.**  For a
    procedure `p` with the structured body `body` on which `procObligations` succeeds, whose
    checking list `verifyStmts p body` meets `StructuredPre`: the body lowers to a CFG `g`,
    `verifyCFG p g` (the CFG `procObligations` converts) converts, meets `DeclsDominateReads`,
    has distinct labels, every transfer target a label, and its entry a label. -/
theorem structured_convert_ddr {method : PassiveVCGen.VcMethod} {prefixes : List String}
    {p : Procedure} {avoid : List String} {vc : PassiveVCGen.DefVC Expression}
    {body : Statements} {o : Bool}
    (hb : p.body = .structured body o) (h : procObligations method prefixes p avoid = .ok vc)
    (hpre : StructuredPre (verifyStmts p body)) :
    ∃ g pcfg, lowerStructured p.header.name.name (structuredParams p) body = .ok g ∧
      StructuredToPassiveCFG.convert (P := Expression) (verifyCFG p g) = .ok pcfg ∧
      DeclsDominateReads (verifyCFG p g) ∧ ((verifyCFG p g).blocks.map (·.1)).Nodup ∧
      (∀ lb ∈ (verifyCFG p g).blocks, ∀ t ∈ lb.2.transfer.targets,
        t ∈ (verifyCFG p g).blocks.map (·.1)) ∧
      (verifyCFG p g).entry ∈ (verifyCFG p g).blocks.map (·.1) := by
  obtain ⟨hfind, hbn, hcr, hnc, hnl, g0, pcfg, hlow, hconv⟩ := procObligations_structured hb h
  refine ⟨g0, pcfg, hlow, hconv, ?_⟩
  obtain ⟨hshape, rfl⟩ := lowerStructured_ok hlow
  obtain ⟨hfvB, hivB⟩ := body_facts hpre
  generalize hss1 : ((uniquifyLabels [] body).run ({}, {})).1 = ss1 at hshape ⊢
  have hk : KeepsShape body ss1 := hss1 ▸ uniquifyLabels_keeps [] body _
  obtain ⟨hk1, hk2, hk3, hk4⟩ := hk
  have hnc1 : Statements.noCalls ss1 = true := hk1.trans hnc
  have hnl1 : Block.noLoops ss1 = true := hk2.trans hnl
  generalize hst0 : (({} : Std.HashSet String),
    Std.HashSet.ofList (Statements.varNames body ++ structuredParams p),
    ({} : Std.HashMap String Nat)) = st0 at hshape ⊢
  have hwf0 : UState.WF st0 := by subst hst0; intro n hn; simp at hn
  obtain ⟨R', hrel⟩ := uniquifyInits_listRelI (fun _ => True) {} ss1 st0 hnl1 hnc1
    fun _ _ _ => trivial
  obtain ⟨hncS, hnlS, hivS⟩ := ListRelI.shape hrel hwf0
  have huniqS := uniquifyInits_uniqueInits {} ss1 st0 hnl1 hnc1 hwf0
  generalize hss' : ((uniquifyInits {} ss1).run st0).1 = ss' at hshape hncS hnlS hivS huniqS ⊢
  have hfvS : ∀ x ∈ Block.freeVars ss', x ∈ bracketDeclNames p.header := fun x hx =>
    hfvB x (hk4 ▸ uniquifyInits_freeVars_subset ss1 st0 hnl1 hnc1 x (hss' ▸ hx))
  simp only [StructuredToUnstructured.shapeError?] at hshape
  split at hshape
  · cases hshape
  split at hshape
  · cases hshape
  split at hshape
  · cases hshape
  rename_i hex hlabels hres
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hex hlabels hres
  obtain ⟨hcov, hlab⟩ := StructuredToUnstructured.loweringShape_of_checks hex hlabels
  obtain ⟨hddr, hnd, hcl, hacyc⟩ := stmtsToCFG_cfgFacts ss' hncS hnlS hcov hlab huniqS hres
    (bracketDeclNames p.header) hfvS
  obtain ⟨hent, hdecl⟩ := lower_facts ss' hncS hnlS hcov huniqS hres
  obtain ⟨hDr, hrr, hrn, her, hed⟩ := reqs_ens_facts hbn hcr
  have hbd : ∀ lb ∈ (Imperative.stmtsToCFG (P := Expression) (CmdT := Command) ss').blocks,
      ∀ x, BlockDeclares lb.2 x → ∀ c ∈ headerTypeDecls p.header ++ oldSnapshotDecls p.header ++
        requiresAssumes p.spec, x ∉ Command.definedVars c := by
    intro lb hlb x hx c hc hxc
    have hxD : x ∈ bracketDeclNames p.header := (reqs_vars hcr c hc).2.2.1 x hxc
    rcases hdecl lb hlb x hx with hI | hS
    · rcases hivS x hI with h1 | h2
      · exact hivB x (hk3 ▸ h1) hxD
      · subst hst0
        exact h2 (Std.HashSet.mem_ofList.2 (List.elem_iff.2
          (List.mem_append_right _ (name_mem_params hxD))))
    · exact hS (noS2U_of_params hfind hxD)
  exact ⟨bracket_ddr hddr hnd hent hacyc hDr hrr hrn her hed hbd, bracket_nodup hnd,
    bracket_targets hcl, bracket_entry hent⟩

/-- **Declarations dominate reads in the CFG the structured passive VC phase converts**, when
    `obligationProc` succeeds on a procedure with a structured body whose checking list
    satisfies `StructuredPre`. -/
theorem obligationProc_structured_ddr {method : PassiveVCGen.VcMethod} {prefixes : List String}
    {p p' : Procedure} {avoid : List String} {body : Statements} {o : Bool}
    (hb : p.body = .structured body o) (h : obligationProc method prefixes p avoid = .ok p')
    (hpre : StructuredPre (verifyStmts p body)) :
    ∃ g pcfg, lowerStructured p.header.name.name (structuredParams p) body = .ok g ∧
      StructuredToPassiveCFG.convert (P := Expression) (verifyCFG p g) = .ok pcfg ∧
      DeclsDominateReads (verifyCFG p g) ∧ ((verifyCFG p g).blocks.map (·.1)).Nodup ∧
      (∀ lb ∈ (verifyCFG p g).blocks, ∀ t ∈ lb.2.transfer.targets,
        t ∈ (verifyCFG p g).blocks.map (·.1)) ∧
      (verifyCFG p g).entry ∈ (verifyCFG p g).blocks.map (·.1) := by
  obtain ⟨vc, -, hvc, -⟩ := obligationProc_ok h
  exact structured_convert_ddr hb hvc hpre

end
end Core.PassiveVC

namespace Core.PassiveVC
open Imperative
public section

/-- Events matched up to a growth of the definedness of their conditions: the same kind,
    factory, label and metadata, and every value the source condition has in its store is the
    value the target condition has in its store. -/
@[expose] def EvLe : Imperative.Event Expression → Imperative.Event Expression → Prop :=
  Event.Matches fun a a' => a.factory = a'.factory ∧ a.label = a'.label ∧
    a.metadata = a'.metadata ∧ ∀ v, Expression.eval a.factory a.store a.expr = some v →
      Expression.eval a'.factory a'.store a'.expr = some v

/-- The initial-environment parameters under which the structured path runs the CFG core:
    no reserved prefix, every function declared. -/
@[expose] def structCoreParams : Core.Logic.InitEnvWFParams :=
  { prefixIdents := [], declaredFuncs := fun _ => true }

/-- Events matched by renaming are matched up to definedness growth. -/
theorem evLe_of_evRelI {ev ev' : Imperative.Event Expression} (h : EvRelI ev ev') :
    EvLe ev ev' := by
  cases ev <;> cases ev' <;> simp only [EvRelI, EvLe, Event.Matches] at h ⊢ <;>
    first | exact h.elim | exact ⟨h.1, h.2.1, h.2.2.1, fun v hv => h.2.2.2 ▸ hv⟩

/-- `EvLe` is transitive. -/
theorem EvLe.trans {a b c : Imperative.Event Expression} (h1 : EvLe a b) (h2 : EvLe b c) :
    EvLe a c := by
  cases a <;> cases b <;> cases c <;> simp only [EvLe, Event.Matches] at h1 h2 ⊢ <;>
    first | exact h1.elim | exact h2.elim |
      exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
        fun v hv => h2.2.2.2 v (h1.2.2.2 v hv)⟩

/-- **Matched events keep a claimed failure**: a trace matched by `EvLe` to one that ends in a
    failing check of kind `k` and id `a`, every assumption before it holding, ends in a failing
    check of the same kind and id, every assumption before it holding. -/
theorem claimK_of_evLe {k : Bool} {a : AssertId Expression} {e : Expression.Expr}
    {tr tr' : List (Imperative.Event Expression)} (h : Imperative.WP.ClaimK k a e tr)
    (hr : List.Rel₂ EvLe tr tr') : ∃ e', Imperative.WP.ClaimK k a e' tr' := by
  obtain ⟨evs, arg, rfl, hassm, hfail, -⟩ := h
  obtain ⟨evs', last, rfl, hevs, hlast⟩ := List.Rel₂.append_inv hr
  cases hlast with
  | cons hev hnil =>
    cases hnil
    rename_i ev'
    refine ⟨ev'.condition.expr, evs', ev'.condition, ?_, fun c hc => ?_, ?_, rfl⟩
    · cases k <;> cases ev' <;> simp_all [EvLe, Event.Matches, Event.condition]
    · obtain ⟨x, hx, hrx⟩ := hevs.exists_of_mem_right hc
      cases x with
      | assume c0 =>
        obtain ⟨hf, -, -, he⟩ := hrx
        show Expression.eval c.factory c.store c.expr = some (HasBool.ttVal c.factory)
        exact hf ▸ he _ (hassm c0 hx)
      | assert _ | cover _ => exact hrx.elim
    · cases k <;> cases ev' <;> simp only [EvLe, Event.Matches, Bool.false_eq_true,
        ite_false, ite_true] at hev hfail ⊢
      all_goals first
        | exact hev.elim
        | (obtain ⟨hf, hl, hm, he⟩ := hev
           obtain ⟨hl', hm', hx, hv⟩ := hfail
           exact ⟨hl.symm.trans hl', hm.symm.trans hm', rfl, hf ▸ he _ hv⟩)

end
end Core.PassiveVC
