/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.Transform.PassiveVC.StructuredDDR
import all Strata.Transform.PassiveVCBracketContractCorrect
import all Strata.Transform.StructuredToUnstructured
import all Strata.Transform.StructuredToUnstructuredCorrect
import all Strata.Transform.StructuredToUnstructuredNondetCorrect
import all Strata.Transform.StructuredToUnstructuredScopes
public import Strata.Transform.PassiveVC.StructuredDDR
public import Strata.Transform.PassiveVC.StructuredTyping

/-! # The bracketed lowering of a structured body meets the CFG conditions

For a procedure with a structured body on which `procObligations` succeeds and whose checking
list meets `StructuredPre`, the bracketed lowering `verifyCFG p g` of the body meets `CFGPreN`
(the CFG conditions up to the annotation of bare reads), and satisfies the CFG gate
`CFGInitEnvWF` of the structured core parameters from the entry environment with its store
emptied.

Key definitions: `BlockRW`.

Key theorems: `stmtsToCFG_rw` (every name a block of the lowering touches is free in the list or
declared by a block), `structured_cfgPreN`, `structured_cfgInit`. -/

/-! ## Every name a lowered block touches is free in the list or declared by a block

For a loop-free list, every name a command of a block of `stmtsToBlocks` reads or writes, and
every name a branch guard reads, is free in the list or declared by a block; every type a
command declares a name at is declared by the list or is `bool`; every block has empty
metadata. -/

namespace StructuredToUnstructuredCorrect.S2UTrace
open Imperative Imperative.StructuredToUnstructured

public section

/-- The commands of `b` read and write only names of `S` and declare only at types of `T`, its
    branch guard reads only names of `S`, and its metadata is empty. -/
@[expose] def BlockRW (S : Core.Expression.Ident → Prop) (T : Core.Expression.Ty → Prop)
    (b : DetBlock String (Cmd Core.Expression) Core.Expression) : Prop :=
  (∀ c ∈ b.cmds, (∀ x ∈ Cmd.getVars c ++ Cmd.modifiedVars c, S x) ∧
    ∀ ty ∈ Cmd.initTypes c, T ty) ∧
  (∀ x ∈ b.transfer.guardFvars, S x) ∧ b.md = .empty

/-- `BlockRW` is monotone in the names. -/
private theorem BlockRW.mono {S S' : Core.Expression.Ident → Prop} {T : Core.Expression.Ty → Prop}
    {b : DetBlock String (Cmd Core.Expression) Core.Expression} (h : BlockRW S T b)
    (hs : ∀ x, S x → S' x) : BlockRW S' T b :=
  ⟨fun c hc => ⟨fun x hx => hs x ((h.1 c hc).1 x hx), (h.1 c hc).2⟩,
    fun x hx => hs x (h.2.1 x hx), h.2.2⟩

end

/-- **The flushed block of pending commands**: its blocks declare what the pending commands
    declare, and touch only names in `S` or declared by them when the pending commands and the
    transfer do. -/
private theorem flush_rw {pfx k : String} {accum : List (Cmd Core.Expression)}
    {tr : Option (DetTransferCmd String Core.Expression)} {gen gen' : StringGenState}
    {entry : String} {blocks : DetBlocks String (Cmd Core.Expression) Core.Expression}
    (h : flushCmds pfx accum tr k gen = ((entry, blocks), gen'))
    {S : Core.Expression.Ident → Prop} {T : Core.Expression.Ty → Prop}
    (hacc : ∀ c ∈ accum, (∀ x ∈ Cmd.getVars c ++ Cmd.modifiedVars c,
      S x ∨ x ∈ Cmds.definedVars accum) ∧ ∀ ty ∈ Cmd.initTypes c, T ty)
    (hg : ∀ x ∈ (tr.getD (.goto k)).guardFvars, S x ∨ x ∈ Cmds.definedVars accum) :
    (∀ x ∈ Cmds.definedVars accum, x ∈ blockDefs blocks) ∧
      ∀ lb ∈ blocks, BlockRW (fun x => S x ∨ x ∈ blockDefs blocks) T lb.2 := by
  have hone : ∀ (l : String) (t : DetTransferCmd String Core.Expression)
      (B : DetBlocks String (Cmd Core.Expression) Core.Expression),
      B = [(l, { cmds := accum.reverse, transfer := t })] →
      (∀ x ∈ t.guardFvars, S x ∨ x ∈ Cmds.definedVars accum) →
      (∀ x ∈ Cmds.definedVars accum, x ∈ blockDefs B) ∧
        ∀ lb ∈ B, BlockRW (fun x => S x ∨ x ∈ blockDefs B) T lb.2 := by
    rintro l t B rfl ht
    have hd : ∀ x ∈ Cmds.definedVars accum,
        x ∈ blockDefs [(l, ({ cmds := accum.reverse, transfer := t } :
          DetBlock String (Cmd Core.Expression) Core.Expression))] := fun x hx => by
      obtain ⟨c, hc, hx⟩ := exists_of_mem_cmds_definedVars hx
      simpa [blockDefs] using mem_cmds_definedVars' (List.mem_reverse.2 hc) hx
    refine ⟨hd, fun lb hlb => ?_⟩
    rcases List.mem_singleton.1 hlb with rfl
    refine ⟨fun c hc => ?_, fun x hx => (ht x hx).imp_right (hd x), rfl⟩
    obtain ⟨h1, h2⟩ := hacc c (List.mem_reverse.1 hc)
    exact ⟨fun x hx => (h1 x hx).imp_right (hd x), h2⟩
  unfold flushCmds at h
  cases tr with
  | none =>
    simp only at h
    split at h
    · rename_i hempty
      cases List.isEmpty_iff.mp hempty
      simp only [pure, StateT.pure] at h
      cases h
      exact ⟨fun x hx => by simp [Cmds.definedVars] at hx, nofun⟩
    · simp only [bind, StateT.bind, pure, StateT.pure, Id] at h
      cases h
      exact hone _ _ _ rfl hg
  | some t =>
    simp only [bind, StateT.bind, pure, StateT.pure, Id] at h
    cases h
    exact hone _ _ _ rfl hg

/-- The reads and writes of the head command of a list are free in the list, and the free names
    of its rest are free in the list or declared by the head. -/
private theorem freeVars_cmd_cons (c : Cmd Core.Expression)
    (rest : List (Stmt Core.Expression (Cmd Core.Expression))) :
    (∀ x ∈ Cmd.getVars c ++ Cmd.modifiedVars c,
      x ∈ Block.freeVars (embedStmts (.cmd c :: rest))) ∧
    ∀ x ∈ Block.freeVars (embedStmts rest),
      x ∈ Block.freeVars (embedStmts (.cmd c :: rest)) ∨ x ∈ Cmd.definedVars c := by
  cases c with
  | init x ty e md =>
    cases e <;> simp only [embedStmts, embedStmt, Block.freeVars, Cmd.getVars, Cmd.modifiedVars,
      ExprOrNondet.getVars, Cmd.definedVars, List.mem_append, List.mem_filter, bne_iff_ne,
      ne_eq, List.mem_singleton, List.append_nil, List.nil_append, List.not_mem_nil,
      exprFV, Strata.Util.OrderedSet.mem_eraseDups] <;> grind
  | set x e md =>
    cases e <;> simp only [embedStmts, embedStmt, Block.freeVars, Stmt.freeVars, Cmd.getVars,
      Cmd.modifiedVars, ExprOrNondet.getVars, Cmd.definedVars, List.mem_append, List.mem_cons,
      List.nil_append, List.not_mem_nil,
      exprFV, Strata.Util.OrderedSet.mem_eraseDups] <;> grind
  | assert l e md | assume l e md | cover l e md =>
    simp only [embedStmts, embedStmt, Block.freeVars, Stmt.freeVars, Cmd.getVars,
      Cmd.modifiedVars, Cmd.definedVars, List.mem_append, List.append_nil, List.not_mem_nil,
      exprFV, Strata.Util.OrderedSet.mem_eraseDups]
    grind

/-- The conditions on a lowering of `ss` from pending commands `accum`, under the names `sc`
    and the types `T`. -/
private abbrev RWSpec (k : String) (ss : List (Stmt Core.Expression (Cmd Core.Expression))) :
    Prop :=
  ∀ (exitConts : List (Option String × String)) (accum : List (Cmd Core.Expression))
    (gen gen' : StringGenState) (entry : String)
    (blocks : DetBlocks String (Cmd Core.Expression) Core.Expression),
    stmtsToBlocks k ss exitConts accum gen = ((entry, blocks), gen') →
    Block.noLoops ss = true →
    ∀ (sc : Core.Expression.Ident → Prop) (T : Core.Expression.Ty → Prop),
    T HasBool.boolTy →
    (∀ c ∈ accum, (∀ x ∈ Cmd.getVars c ++ Cmd.modifiedVars c,
      sc x ∨ x ∈ Cmds.definedVars accum) ∧ ∀ ty ∈ Cmd.initTypes c, T ty) →
    (∀ x ∈ Block.freeVars (embedStmts ss), sc x ∨ x ∈ Cmds.definedVars accum) →
    (∀ ty ∈ Block.initTypes ss, T ty) →
    (∀ x ∈ Cmds.definedVars accum, x ∈ blockDefs blocks) ∧
      ∀ lb ∈ blocks, BlockRW (fun x => sc x ∨ x ∈ blockDefs blocks) T lb.2

/-- **Every name a lowered block touches is in scope or declared by a block** (`RWSpec`). -/
private theorem stmtsToBlocks_rw (ss : List (Stmt Core.Expression (Cmd Core.Expression)))
    (k : String) : RWSpec k ss := by
  induction k, ss, ([] : List (Option String × String)), ([] : List (Cmd Core.Expression))
    using stmtsToBlocks.induct with
  | case1 k =>
    intro ec accum gen gen' entry blocks h _ sc T _ hacc _ _
    unfold stmtsToBlocks at h
    exact flush_rw h hacc (by simp [DetTransferCmd.guardFvars])
  | case2 k _ _ c rest ih =>
    intro ec accum gen gen' entry blocks h hnl sc T hT hacc hfv hty
    unfold stmtsToBlocks at h
    have hnl' : Block.noLoops rest = true := by
      rw [Block.noLoops_cons, Bool.and_eq_true] at hnl; exact hnl.2
    obtain ⟨hc1, hc2⟩ := freeVars_cmd_cons c rest
    have hdefs : ∀ y, y ∈ Cmds.definedVars (c :: accum) ↔
        y ∈ Cmd.definedVars c ∨ y ∈ Cmds.definedVars accum := fun y => by
      simp [Cmds.definedVars]
    have htyc : ∀ ty ∈ Block.initTypes (.cmd c :: rest), T ty := hty
    simp only [Block.initTypes, Stmt.initTypes, List.mem_append] at htyc
    obtain ⟨hd, hb⟩ := ih ec (c :: accum) gen gen' entry blocks h hnl' sc T
      hT (fun c' hc' => by
        rcases List.mem_cons.1 hc' with rfl | hc'
        · exact ⟨fun x hx => (hfv x (hc1 x hx)).imp_right fun h => (hdefs x).2 (.inr h),
            fun ty h => htyc ty (.inl h)⟩
        · exact ⟨fun x hx => ((hacc c' hc').1 x hx).imp_right fun h => (hdefs x).2 (.inr h),
            (hacc c' hc').2⟩)
      (fun x hx => by
        rcases hc2 x hx with h | h
        · exact (hfv x h).imp_right fun h => (hdefs x).2 (.inr h)
        · exact .inr ((hdefs x).2 (.inl h)))
      (fun ty h => htyc ty (.inr h))
    exact ⟨fun x hx => hd x ((hdefs x).2 (.inr hx)), hb⟩
  | case3 k _ _ t md rest ih =>
    intro ec accum gen gen' entry blocks h hnl sc T hT hacc hfv hty
    unfold stmtsToBlocks at h
    exact ih ec accum gen gen' entry blocks h
      (by rw [Block.noLoops_cons, Bool.and_eq_true] at hnl; exact hnl.2) sc T hT hacc
      (fun x hx => hfv x (by simpa [embedStmts, embedStmt, Block.freeVars, Stmt.freeVars]
        using hx))
      (fun ty h => hty ty (by simpa [Block.initTypes, Stmt.initTypes] using h))
  | case7 k =>
    intro ec accum gen gen' entry blocks h _ sc T _ hacc _ _
    unfold stmtsToBlocks at h
    exact flush_rw h hacc (by simp [DetTransferCmd.guardFvars])
  | case6 =>
    intro _ _ _ _ _ _ _ hnl
    rw [Block.noLoops_cons, Stmt.noLoops_loop] at hnl
    cases hnl
  | case4 k _ _ bl body md rest ihR ihB =>
    intro ec accum gen gen' entry blocks h hnl sc T hT hacc hfv hty
    obtain ⟨next, restBlocks, genRest, bodyEntry, bodyBlocks, genBody,
        accumEntry, accumBlocks, genFlush, hrestEq, hbodyEq, hflushEq,
        -, -, hshape⟩ :=
      blockDecompose' k gen gen' entry blocks accum bl body md ec rest h
    rw [Block.noLoops_cons, Bool.and_eq_true, Stmt.noLoops_block] at hnl
    simp only [embedStmts, embedStmt, Block.freeVars, Stmt.freeVars, List.mem_append] at hfv
    simp only [Block.initTypes, Stmt.initTypes, List.mem_append] at hty
    let sc' : Core.Expression.Ident → Prop := fun y => sc y ∨ y ∈ Cmds.definedVars accum
    obtain ⟨-, hr⟩ := ihR ec [] gen genRest next restBlocks hrestEq hnl.2
      sc' T hT nofun (fun x hx => .inl (hfv x (.inr hx))) (fun ty h => hty ty (.inr h))
    obtain ⟨-, hbb⟩ := ihB next _ [] genRest genBody bodyEntry bodyBlocks
      hbodyEq hnl.1 sc' T hT nofun (fun x hx => .inl (hfv x (.inl hx)))
      (fun ty h => hty ty (.inl h))
    obtain ⟨hda, ha⟩ := flush_rw hflushEq hacc
      (by simp [DetTransferCmd.guardFvars])
    have hfin : ∀ X, accumBlocks ++ X ++ bodyBlocks ++ restBlocks = blocks →
        (∀ lb ∈ X, BlockRW (fun x => sc x ∨ x ∈ blockDefs blocks) T lb.2) →
        (∀ x ∈ Cmds.definedVars accum, x ∈ blockDefs blocks) ∧
          ∀ lb ∈ blocks, BlockRW (fun x => sc x ∨ x ∈ blockDefs blocks) T lb.2 := by
      intro X hX hXrw
      subst hX
      have hsub : ∀ x, x ∈ Cmds.definedVars accum →
          x ∈ blockDefs (accumBlocks ++ X ++ bodyBlocks ++ restBlocks) := fun x h => by
        simp only [blockDefs_append, List.mem_append]; exact .inl (.inl (.inl (hda x h)))
      refine ⟨hsub, fun lb hlb => ?_⟩
      simp only [List.mem_append] at hlb
      rcases hlb with ((hlb | hlb) | hlb) | hlb
      · exact (ha lb hlb).mono fun x h => h.imp_right fun h => by
          simp only [blockDefs_append, List.mem_append]; exact .inl (.inl (.inl h))
      · exact hXrw lb hlb
      · exact (hbb lb hlb).mono fun x h => by
          rcases h with (h | h) | h
          · exact .inl h
          · exact .inr (hsub x h)
          · exact .inr (by simp only [blockDefs_append, List.mem_append]; exact .inl (.inr h))
      · exact (hr lb hlb).mono fun x h => by
          rcases h with (h | h) | h
          · exact .inl h
          · exact .inr (hsub x h)
          · exact .inr (by simp only [blockDefs_append, List.mem_append]; exact .inr h)
    rcases hshape with ⟨-, hblocks⟩ | ⟨-, hblocks⟩
    · exact hfin [] (by simpa using hblocks) nofun
    · refine hfin _ hblocks fun lb hlb => ?_
      rcases List.mem_singleton.1 hlb with rfl
      exact ⟨nofun, by simp [DetTransferCmd.guardFvars], rfl⟩
  | case5 k _ _ c t f md rest ihR ihT ihF =>
    cases c with
    | det cond =>
      intro ec accum gen gen' entry blocks h hnl sc T hT hacc hfv hty
      obtain ⟨next, current, thenEntry, elseEntry, restBlocks, thenBlocks, elseBlocks,
          accumBlocks, genRest, genCurrent, genThen, genElse, genFlush, accumEntry,
          hrestEq, -, hthenEq, helseEq, hflushEq, -, -, hblocksEq⟩ :=
        iteDecompose k gen gen' entry blocks accum cond t f md ec rest h
      subst hblocksEq
      rw [Block.noLoops_cons, Bool.and_eq_true, Stmt.noLoops_ite, Bool.and_eq_true] at hnl
      simp only [embedStmts, embedStmt, Block.freeVars, Stmt.freeVars, List.mem_append] at hfv
      simp only [Block.initTypes, Stmt.initTypes, List.mem_append] at hty
      let sc' : Core.Expression.Ident → Prop := fun y => sc y ∨ y ∈ Cmds.definedVars accum
      obtain ⟨-, hr⟩ := ihR ec [] gen genRest next restBlocks hrestEq hnl.2
        sc' T hT nofun (fun x hx => .inl (hfv x (.inr hx))) (fun ty h => hty ty (.inr h))
      obtain ⟨-, ht⟩ := ihT next ec [] genCurrent genThen thenEntry thenBlocks
        hthenEq hnl.1.1 sc' T hT nofun (fun x hx => .inl (hfv x (.inl (.inl (.inr hx)))))
        (fun ty h => hty ty (.inl (.inl h)))
      obtain ⟨-, hf⟩ := ihF next ec [] genThen genElse elseEntry elseBlocks
        helseEq hnl.1.2 sc' T hT nofun (fun x hx => .inl (hfv x (.inl (.inr hx))))
        (fun ty h => hty ty (.inl (.inr h)))
      obtain ⟨hda, ha⟩ := flush_rw hflushEq hacc (fun x hx => hfv x (.inl (.inl (.inl (by
        simpa [DetTransferCmd.guardFvars, exprFV, Strata.Util.OrderedSet.mem_eraseDups]
          using hx)))))
      have hsub : ∀ x, x ∈ Cmds.definedVars accum →
          x ∈ blockDefs (accumBlocks ++ thenBlocks ++ elseBlocks ++ restBlocks) := fun x h => by
        simp only [blockDefs_append, List.mem_append]; exact .inl (.inl (.inl (hda x h)))
      refine ⟨hsub, fun lb hlb => ?_⟩
      simp only [List.mem_append] at hlb
      rcases hlb with ((hlb | hlb) | hlb) | hlb
      · exact (ha lb hlb).mono fun x h => h.imp_right fun h => by
          simp only [blockDefs_append, List.mem_append]; exact .inl (.inl (.inl h))
      · exact (ht lb hlb).mono fun x h => by
          rcases h with (h | h) | h
          · exact .inl h
          · exact .inr (hsub x h)
          · exact .inr (by
              simp only [blockDefs_append, List.mem_append]; exact .inl (.inl (.inr h)))
      · exact (hf lb hlb).mono fun x h => by
          rcases h with (h | h) | h
          · exact .inl h
          · exact .inr (hsub x h)
          · exact .inr (by simp only [blockDefs_append, List.mem_append]; exact .inl (.inr h))
      · exact (hr lb hlb).mono fun x h => by
          rcases h with (h | h) | h
          · exact .inl h
          · exact .inr (hsub x h)
          · exact .inr (by simp only [blockDefs_append, List.mem_append]; exact .inr h)
    | nondet =>
      intro ec accum gen gen' entry blocks h hnl sc T hT hacc hfv hty
      obtain ⟨next, current, thenEntry, elseEntry, restBlocks, thenBlocks, elseBlocks,
          accumBlocks, genRest, genCurrent, genThen, genElse,
          hrestEq, -, hthenEq, helseEq, hflushEq, hblocksEq⟩ :=
        iteNondetDecompose k gen gen' entry blocks accum t f md ec rest h
      subst hblocksEq
      rw [Block.noLoops_cons, Bool.and_eq_true, Stmt.noLoops_ite, Bool.and_eq_true] at hnl
      simp only [embedStmts, embedStmt, Block.freeVars, Stmt.freeVars, List.mem_append] at hfv
      simp only [Block.initTypes, Stmt.initTypes, List.mem_append] at hty
      let sc' : Core.Expression.Ident → Prop := fun y => sc y ∨ y ∈ Cmds.definedVars accum
      obtain ⟨-, hr⟩ := ihR ec [] gen genRest next restBlocks hrestEq hnl.2
        sc' T hT nofun (fun x hx => .inl (hfv x (.inr hx))) (fun ty h => hty ty (.inr h))
      obtain ⟨-, ht⟩ := ihT next ec [] genCurrent genThen thenEntry thenBlocks
        hthenEq hnl.1.1 sc' T hT nofun (fun x hx => .inl (hfv x (.inl (.inl (.inr hx)))))
        (fun ty h => hty ty (.inl (.inl h)))
      obtain ⟨-, hf⟩ := ihF next ec [] genThen genElse elseEntry elseBlocks
        helseEq hnl.1.2 sc' T hT nofun (fun x hx => .inl (hfv x (.inl (.inr hx))))
        (fun ty h => hty ty (.inl (.inr h)))
      let x := HasIdent.ident (P := Core.Expression) (StringGenState.gen nondetItePrefix genElse).1
      let initx : Cmd Core.Expression :=
        HasInit.init (P := Core.Expression) x HasBool.boolTy .nondet synthesizedMd
      have hxdef : x ∈ Cmds.definedVars (accum ++ [initx]) :=
        mem_cmds_definedVars' (List.mem_append_right _ List.mem_cons_self)
          (by simp [initx, Cmd.definedVars])
      have hdefs : ∀ y, y ∈ Cmds.definedVars accum → y ∈ Cmds.definedVars (accum ++ [initx]) :=
        fun y hy => (exists_of_mem_cmds_definedVars hy).elim fun c ⟨hc, h⟩ =>
          mem_cmds_definedVars' (List.mem_append_left _ hc) h
      obtain ⟨hda, ha⟩ := flush_rw (S := sc) (T := T) hflushEq
        (fun c hc => by
          rcases List.mem_append.1 hc with hc | hc
          · exact ⟨fun y hy => ((hacc c hc).1 y hy).imp_right (hdefs y), (hacc c hc).2⟩
          · rcases List.mem_singleton.1 hc with rfl
            refine ⟨fun y hy => ?_, fun ty h => ?_⟩
            · simp [Cmd.getVars, Cmd.modifiedVars, ExprOrNondet.getVars] at hy
            · simp only [HasInit.init, Cmd.initTypes, List.mem_singleton] at h
              exact h ▸ hT)
        (fun y hy => by
          have hy' := LawfulHasFvars.mkFvar_getFvars (P := Core.Expression) x
            (by simpa [DetTransferCmd.guardFvars] using hy)
          rw [List.mem_singleton] at hy'
          exact .inr (hy' ▸ hxdef))
      have hsub : ∀ y, y ∈ Cmds.definedVars accum →
          y ∈ blockDefs (accumBlocks ++ thenBlocks ++ elseBlocks ++ restBlocks) := fun y h => by
        simp only [blockDefs_append, List.mem_append]; exact .inl (.inl (.inl (hda y (hdefs y h))))
      refine ⟨hsub, fun lb hlb => ?_⟩
      simp only [List.mem_append] at hlb
      rcases hlb with ((hlb | hlb) | hlb) | hlb
      · exact (ha lb hlb).mono fun y h => h.imp_right fun h => by
          simp only [blockDefs_append, List.mem_append]; exact .inl (.inl (.inl h))
      · exact (ht lb hlb).mono fun y h => by
          rcases h with (h | h) | h
          · exact .inl h
          · exact .inr (hsub y h)
          · exact .inr (by
              simp only [blockDefs_append, List.mem_append]; exact .inl (.inl (.inr h)))
      · exact (hf lb hlb).mono fun y h => by
          rcases h with (h | h) | h
          · exact .inl h
          · exact .inr (hsub y h)
          · exact .inr (by simp only [blockDefs_append, List.mem_append]; exact .inl (.inr h))
      · exact (hr lb hlb).mono fun y h => by
          rcases h with (h | h) | h
          · exact .inl h
          · exact .inr (hsub y h)
          · exact .inr (by simp only [blockDefs_append, List.mem_append]; exact .inr h)

public section

/-- **Every name a block of a lowered loop-free list touches is free in the list or declared by
    a block**: every name a command of a block of `stmtsToCFG ss` reads or writes, and every
    name a branch guard reads, is free in `ss` or declared by a block; every type a command
    declares a name at is declared by `ss` or is `bool`; every block has empty metadata. -/
theorem stmtsToCFG_rw (ss : List (Stmt Core.Expression (Cmd Core.Expression)))
    (hnl : Block.noLoops ss = true) :
    ∀ lb ∈ (stmtsToCFG ss).blocks,
      BlockRW (fun x => x ∈ Block.freeVars (embedStmts ss) ∨
          x ∈ blockDefs (stmtsToCFG ss).blocks)
        (fun ty => ty ∈ Block.initTypes ss ∨ ty = HasBool.boolTy) lb.2 := by
  let lend := (StringGenState.gen endPrefix StringGenState.emp).1
  let gen0 := (StringGenState.gen endPrefix StringGenState.emp).2
  let r := stmtsToBlocks lend ss ([] : List (Option String × String))
    ([] : List (Cmd Core.Expression)) gen0
  have hcfg : stmtsToCFG ss = { entry := r.1.1, blocks := r.1.2 ++
      [(lend, { cmds := [], transfer := .finish .empty })] } := by
    simp [stmtsToCFG, stmtsToCFGM]; rfl
  have hr : stmtsToBlocks lend ss [] [] gen0 = ((r.1.1, r.1.2), r.2) := rfl
  obtain ⟨-, hb⟩ := stmtsToBlocks_rw ss lend [] [] gen0 r.2 r.1.1 r.1.2 hr hnl
    (· ∈ Block.freeVars (embedStmts ss)) (fun ty => ty ∈ Block.initTypes ss ∨ ty = HasBool.boolTy)
    (.inr rfl) nofun (fun x hx => .inl hx) (fun ty h => .inl h)
  rw [hcfg]
  intro lb hlb
  rcases List.mem_append.1 hlb with hlb | hlb
  · exact (hb lb hlb).mono fun x h => h.imp_right fun h => by
      simp only [blockDefs_append, List.mem_append]; exact .inl h
  · rcases List.mem_singleton.1 hlb with rfl
    exact ⟨nofun, nofun, rfl⟩

end
end StructuredToUnstructuredCorrect.S2UTrace

namespace Core.PassiveVC
open Imperative

/-! ## Relabeling and renaming keep the declared types -/

mutual
/-- Relabeling keeps the types a statement declares names at. -/
private theorem StmtRel.initTypes {E : List (String × String)} {s s' : Statement}
    (h : LabelRename.StmtRel E s s') : Stmt.initTypes s' = Stmt.initTypes s := by
  cases h with
  | cmd | typeDecl | exit => rfl
  | block _ hb => simp only [Stmt.initTypes, ListRel.initTypes hb]
  | ite ht hf => simp only [Stmt.initTypes, ListRel.initTypes ht, ListRel.initTypes hf]
  | loop hb => simp only [Stmt.initTypes, ListRel.initTypes hb]

/-- Relabeling keeps the types a list declares names at. -/
private theorem ListRel.initTypes {E : List (String × String)} {ss ss' : Statements}
    (h : LabelRename.ListRel E ss ss') : Block.initTypes ss' = Block.initTypes ss := by
  cases h with
  | nil => rfl
  | cons hs hr => simp only [Block.initTypes, StmtRel.initTypes hs, ListRel.initTypes hr]
end

mutual
/-- `uniquifyInits` keeps the block labels of a statement and the types it declares names
    at. -/
private theorem StmtRelI.labels_types {F : String → Prop} {R R' : Renames} {st st' : UState}
    {s s' : Statement} (h : StmtRelI F R st s s' R' st') :
    Block.getBlockLabels.stmtGetBlockLabels s' = Block.getBlockLabels.stmtGetBlockLabels s ∧
      Stmt.initTypes s' = Stmt.initTypes s := by
  cases h with
  | initRen | initKeep | set | havoc | assert | assume | cover | exit | typeDecl =>
    exact ⟨rfl, rfl⟩
  | block hb =>
    obtain ⟨h1, h2⟩ := ListRelI.labels_types hb
    simp only [Block.getBlockLabels.stmtGetBlockLabels, Stmt.initTypes, h1, h2, and_self]
  | ite ht hf =>
    obtain ⟨t1, t2⟩ := ListRelI.labels_types ht
    obtain ⟨f1, f2⟩ := ListRelI.labels_types hf
    simp only [Block.getBlockLabels.stmtGetBlockLabels, Stmt.initTypes, t1, t2, f1, f2, and_self]

/-- `uniquifyInits` keeps the block labels of a list and the types it declares names at. -/
private theorem ListRelI.labels_types {F : String → Prop} {R R' : Renames} {st st' : UState}
    {ss ss' : Statements} (h : ListRelI F R st ss ss' R' st') :
    Block.getBlockLabels ss' = Block.getBlockLabels ss ∧
      Block.initTypes ss' = Block.initTypes ss := by
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | cons hs hr =>
    obtain ⟨s1, s2⟩ := StmtRelI.labels_types hs
    obtain ⟨r1, r2⟩ := ListRelI.labels_types hr
    simp only [Block.getBlockLabels, Block.initTypes, s1, s2, r1, r2, and_self]
end

/-- The `exit`s of the right part of a concatenation are covered when those of the whole are. -/
private theorem exitsCovered_append_right {L : List String} :
    ∀ {a b : Statements}, Block.exitsCoveredByBlocks L (a ++ b) → Block.exitsCoveredByBlocks L b
  | [], _, h => h
  | _ :: _, _, h => exitsCovered_append_right h.2

/-- The `exit`s of the left part of a concatenation are covered when those of the whole are. -/
private theorem exitsCovered_append_left {L : List String} :
    ∀ {a b : Statements}, Block.exitsCoveredByBlocks L (a ++ b) → Block.exitsCoveredByBlocks L a
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨h.1, exitsCovered_append_left h.2⟩

/-- **The lowering of a checked structured body touches only declared names**: every name a
    command of a block of the lowering `g` reads or writes, and every name a branch guard
    reads, is a name of `bracketDeclNames` or declared by `g`; every type a command declares a
    name at is declared by `body` or is `bool`; every block has empty metadata; the entry of
    `g` is a label. -/
private theorem lowered_rw {p : Procedure} {body : Statements} {o : Bool}
    (hb : p.body = .structured body o) {method : PassiveVCGen.VcMethod}
    {prefixes avoid : List String} {vc : PassiveVCGen.DefVC Expression}
    (h : procObligations method prefixes p avoid = .ok vc)
    (hpre : StructuredPre (verifyStmts p body)) {g : DetCFG}
    (hlow : lowerStructured p.header.name.name (structuredParams p) body = .ok g) :
    g.entry ∈ g.blocks.map (·.1) ∧ ∀ lb ∈ g.blocks,
      (∀ c ∈ lb.2.cmds,
        (∀ x ∈ HasVarsImp.modifiedVars (P := Expression) c ++
            HasVarsImp.readVars (P := Expression) c,
          x ∈ bracketDeclNames p.header ∨ x ∈ HasVarsImp.definedVars (P := Expression) g false) ∧
        ∀ ty ∈ HasInitTypesImp.initTypes (P := Expression) c,
          ty ∈ Block.initTypes body ∨ ty = HasBool.boolTy) ∧
      (∀ x ∈ lb.2.transfer.guardFvars,
        x ∈ bracketDeclNames p.header ∨ x ∈ HasVarsImp.definedVars (P := Expression) g false) ∧
      lb.2.md = .empty := by
  obtain ⟨hfind, hbn, hcr, hnc, hnl, -⟩ := procObligations_structured hb h
  obtain ⟨hshape, rfl⟩ := lowerStructured_ok hlow
  obtain ⟨hfvB, hivB⟩ := body_facts hpre
  have hcov0 : Block.exitsCoveredByBlocks [] body := by
    have hc := hpre.2.2.1
    rw [verifyStmts_split] at hc
    exact exitsCovered_append_left (exitsCovered_append_right hc)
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
  obtain ⟨hncS, hnlS, -⟩ := ListRelI.shape hrel hwf0
  have huniqS := uniquifyInits_uniqueInits {} ss1 st0 hnl1 hnc1 hwf0
  obtain ⟨hlabI, htyI⟩ := ListRelI.labels_types hrel
  generalize hss' : ((uniquifyInits {} ss1).run st0).1 = ss'
    at hshape hncS hnlS huniqS hlabI htyI ⊢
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
  have hrel1 := uniquifyLabels_listRel [] body ({}, {}) hcov0
    (by rw [hss1, ← hlabI]; simpa using hlab.2)
  rw [hss1] at hrel1
  have hty : Block.initTypes ss' = Block.initTypes body := htyI.trans (ListRel.initTypes hrel1)
  obtain ⟨hent, -⟩ := lower_facts ss' hncS hnlS hcov huniqS hres
  refine ⟨hent, ?_⟩
  obtain ⟨bs, -, hemb⟩ := Core.noCalls_projectStmts hncS
  have hnlB : Block.noLoops bs = Bool.true := by rw [← embedStmts_noLoops, hemb]; exact hnlS
  have hg : Imperative.stmtsToCFG (P := Expression) (CmdT := Command) ss' =
      embedCFG (Imperative.stmtsToCFG bs) := by
    rw [← hemb]; exact Imperative.stmtsToCFG_embed bs hnlB
  have hrw := StructuredToUnstructuredCorrect.S2UTrace.stmtsToCFG_rw bs hnlB
  have htyB : Block.initTypes (C := Cmd Expression) bs = Block.initTypes body := by
    rw [← hty, ← hemb, Imperative.embedStmts_initTypes]
  rw [hg]
  generalize Imperative.stmtsToCFG bs = gb at hrw ⊢
  have hS : ∀ x, (x ∈ Block.freeVars (embedStmts bs) ∨
      x ∈ StructuredToUnstructuredCorrect.S2UTrace.blockDefs gb.blocks) →
      x ∈ bracketDeclNames p.header ∨
        x ∈ HasVarsImp.definedVars (P := Expression) (embedCFG gb) false := by
    rintro x (hx | hx)
    · exact .inl (hfvS x (hemb ▸ hx))
    · refine .inr ?_
      obtain ⟨lb0, h0, hx0⟩ := List.mem_flatMap.1 hx
      obtain ⟨c, hc, hxc⟩ :=
        StructuredToUnstructuredCorrect.S2UTrace.exists_of_mem_cmds_definedVars hx0
      exact mem_definedVars.2 ⟨(lb0.1, embedDetBlock lb0.2), List.mem_map_of_mem h0,
        embedCommand c, List.mem_map_of_mem hc, hxc⟩
  intro lb hlb
  simp only [embedCFG, List.mem_map] at hlb
  obtain ⟨lb0, h0, rfl⟩ := hlb
  obtain ⟨hcm, hgd, hmd⟩ := hrw lb0 h0
  refine ⟨fun c hc => ?_, fun x hx => hS x (hgd x hx), hmd⟩
  simp only [embedDetBlock, List.mem_map] at hc
  obtain ⟨c0, hc0, rfl⟩ := hc
  obtain ⟨hv, ht⟩ := hcm c0 hc0
  refine ⟨fun x hx => hS x (hv x ?_), fun ty hty' => ?_⟩
  · change x ∈ Cmd.modifiedVars c0 ++ Cmd.getVars c0 at hx
    rw [List.mem_append] at hx ⊢
    exact hx.symm
  · rcases ht ty hty' with h | h
    · exact .inl (htyB ▸ h)
    · exact .inr h

/-- **The bracketed lowering of a checked structured body reads and writes only names it
    declares**: for a procedure `p` with the structured body `body` on which `procObligations`
    succeeds, whose checking list `verifyStmts p body` meets `StructuredPre`, and the lowering
    `g` of `body`, every variable the bracketed lowering `verifyCFG p g` reads or writes is
    declared in it. -/
private theorem bracket_rw {p : Procedure} {body : Statements} {o : Bool}
    (hb : p.body = .structured body o) {method : PassiveVCGen.VcMethod}
    {prefixes avoid : List String} {vc : PassiveVCGen.DefVC Expression}
    (h : procObligations method prefixes p avoid = .ok vc)
    (hpre : StructuredPre (verifyStmts p body)) {g : DetCFG}
    (hlow : lowerStructured p.header.name.name (structuredParams p) body = .ok g) :
    ∀ x ∈ HasVarsImp.modifiedVars (P := Expression) (verifyCFG p g) ++
        HasVarsImp.readVars (P := Expression) (verifyCFG p g),
      x ∈ HasVarsImp.definedVars (P := Expression) (verifyCFG p g) false := by
  obtain ⟨-, -, hcr, -⟩ := procObligations_structured hb h
  obtain ⟨hent, hlb⟩ := lowered_rw hb h hpre hlow
  obtain ⟨blk, hblk⟩ : ∃ blk, g.blocks.lookup g.entry = some blk := by
    cases hl : g.blocks.lookup g.entry with
    | some blk => exact ⟨blk, rfl⟩
    | none =>
      obtain ⟨lb, hlb, he⟩ := List.mem_map.1 hent
      exact absurd (List.lookup_eq_none_iff.1 hl lb hlb) (by simp [he])
  have hD : ∀ x, x ∈ bracketDeclNames p.header ∨
      x ∈ HasVarsImp.definedVars (P := Expression) g false →
      x ∈ HasVarsImp.definedVars (P := Expression) (verifyCFG p g) false := by
    rintro x (hx | hx)
    · obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.1 hx
      obtain ⟨lb, hlb, hcl⟩ := reqs_bracket (ens := ensuresCmds p.spec) hblk c
        (List.mem_append_left _ hc)
      exact mem_definedVars.2 ⟨lb, hlb, c, hcl, hxc⟩
    · obtain ⟨lb, hlb, c, hc, hxc⟩ := mem_definedVars.1 hx
      obtain ⟨lb', hlb', hc'⟩ := cmds_bracket (reqs := headerTypeDecls p.header ++
        oldSnapshotDecls p.header ++ requiresAssumes p.spec) (ens := ensuresCmds p.spec) lb hlb c hc
      exact mem_definedVars.2 ⟨lb', hlb', c, hc', hxc⟩
  intro x hx
  apply hD
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨lb, hlb', c, hc, hxc⟩ := mem_modifiedVars.1 hx
    rcases bracket_cmds lb hlb' c hc with hc | hc | ⟨lb', hlb', hc'⟩
    · simp [(reqs_vars hcr c hc).1] at hxc
    · simp [(ens_vars hcr c hc).1] at hxc
    · exact ((hlb lb' hlb').1 c hc').1 x (List.mem_append_left _ hxc)
  · obtain ⟨lb, hlb', (⟨c, hc, hxc⟩ | hxg) | ⟨e, he, -⟩⟩ := mem_readVars.1 hx
    · rcases bracket_cmds lb hlb' c hc with hc | hc | ⟨lb', hlb', hc'⟩
      · exact .inl ((reqs_vars hcr c hc).2.1 x hxc)
      · exact .inl ((ens_vars hcr c hc).2.2.2 x hxc)
      · exact ((hlb lb' hlb').1 c hc').1 x (List.mem_append_right _ hxc)
    · rcases bracket_transfer lb hlb' with ⟨lb', hlb', ht⟩ | ⟨y, md, ht⟩ | ⟨md, ht⟩ <;>
        rw [ht] at hxg
      · exact (hlb lb' hlb').2.1 x hxg
      · cases hxg
      · cases hxg
    · rcases bracket_md lb hlb' with ⟨lb', hlb', hm⟩ | hm
      · rw [hm, (hlb lb' hlb').2.2] at he
        simp [MetaData.loopInvariantValues, MetaData.empty] at he
      · rw [hm] at he
        simp [MetaData.loopInvariantValues, MetaData.empty] at he

/-- A type a statement of a list declares a name at is declared by the list. -/
private theorem mem_initTypes_of_mem : ∀ {ss : Statements} {s : Statement}, s ∈ ss →
    ∀ ty ∈ Stmt.initTypes s, ty ∈ Block.initTypes ss
  | _ :: _, _, .head _, ty, h => by
    simp only [Block.initTypes, List.mem_append]; exact .inl h
  | _ :: _, _, .tail _ hs, ty, h => by
    simp only [Block.initTypes, List.mem_append]; exact .inr (mem_initTypes_of_mem hs ty h)

/-- A type a command of `Statements.commands ss` declares a name at is declared by `ss`. -/
private theorem initTypes_commands {ss : Statements} {c : Command}
    (hc : c ∈ Statements.commands ss) :
    ∀ ty ∈ HasInitTypesImp.initTypes (P := Expression) c, ty ∈ Block.initTypes ss := by
  obtain ⟨s, hs, hsc⟩ := List.mem_filterMap.1 hc
  cases s <;> simp only [Option.some.injEq, reduceCtorEq] at hsc
  subst hsc
  exact mem_initTypes_of_mem hs

public section

/-- **The bracketed lowering of a checked structured body meets `CFGPreN`**: for a procedure
    `p` with the structured body `body` on which `procObligations` succeeds, whose checking list
    `verifyStmts p body` meets `StructuredPre`, the bracketed lowering `verifyCFG p g` of `body`
    reads and writes only names it declares, is well typed under one typing with bare Boolean
    guards allowed, has every target a label, and its declarations dominate its reads. -/
theorem structured_cfgPreN {p : Procedure} {body : Statements} {o : Bool}
    (hb : p.body = .structured body o) {method : PassiveVCGen.VcMethod}
    {prefixes avoid : List String} {vc : PassiveVCGen.DefVC Expression}
    (h : procObligations method prefixes p avoid = .ok vc)
    (hpre : StructuredPre (verifyStmts p body)) {g : DetCFG}
    (hlow : lowerStructured p.header.name.name (structuredParams p) body = .ok g) :
    CFGPreN (verifyCFG p g) := by
  obtain ⟨g', pcfg, hlow', -, hddr, -, htg, -⟩ := structured_convert_ddr hb h hpre
  rw [hlow] at hlow'
  cases hlow'
  exact ⟨bracket_rw hb h hpre hlow, structured_cfgWellTypedN hb h hpre hlow, htg, hddr⟩

/-- **The CFG core's gate at the emptied entry**: for a procedure `p` with the structured body
    `body` on which `procObligations` succeeds, whose checking list `verifyStmts p body` meets
    `StructuredPre`, the lowering `g` of `body`, and an entry `ρ₀` of the checking list
    (`BlockInitEnvWF params`), the bracketed lowering `verifyCFG p g` satisfies
    `CFGInitEnvWF structCoreParams` from `ρ₀` with its store emptied. -/
theorem structured_cfgInit {params : Core.Logic.InitEnvWFParams} {p : Procedure}
    {body : Statements} {o : Bool}
    (hb : p.body = .structured body o) {method : PassiveVCGen.VcMethod}
    {prefixes avoid : List String} {vc : PassiveVCGen.DefVC Expression}
    (h : procObligations method prefixes p avoid = .ok vc)
    (hpre : StructuredPre (verifyStmts p body)) {g : DetCFG}
    (hlow : lowerStructured p.header.name.name (structuredParams p) body = .ok g)
    {ρ₀ : Imperative.Env Expression}
    (hwf : Core.Logic.BlockInitEnvWF params (verifyStmts p body) ρ₀) :
    Core.Logic.CFGInitEnvWF structCoreParams (verifyCFG p g)
      { ρ₀ with store := fun _ => none } := by
  obtain ⟨-, -, hcr, -⟩ := procObligations_structured hb h
  obtain ⟨-, hlb⟩ := lowered_rw hb h hpre hlow
  have hrw := bracket_rw hb h hpre hlow
  refine { toWellFormedSemanticEval := hwf.toWellFormedSemanticEval,
           storeWellDefined := fun _ _ h => (nomatch h),
           readWritesDefined := fun x hx hnot => ?_,
           defsUndefined := fun _ _ => rfl,
           definedVarsNotReserved := fun _ _ _ _ _ h => (nomatch h),
           reservedFresh := fun _ h => (nomatch h),
           initTypesInhabited := fun ty hty => ?_,
           factoryDeclared := fun _ _ => rfl,
           runtimeFactoryDeclared := fun _ _ => rfl }
  · simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact absurd (hrw x (List.mem_append_left _ hx)) hnot
    · exact absurd hx hnot
    · exact absurd (hrw x (List.mem_append_right _ hx)) hnot
  · obtain ⟨lb, hlb', c, hc, htyc⟩ := mem_initTypes.1 hty
    have hsplit : Block.initTypes (verifyStmts p body) = Block.initTypes
        (ProcBodyVerify.paramInits p.header ++ ProcBodyVerify.oldInits p.header ++
          (Check.assumes p.spec.preconditions).map Stmt.cmd) ++
        (Block.initTypes body ++ Block.initTypes
          ((Check.asserts (C := Command) p.spec.postconditions).map Stmt.cmd)) := by
      rw [verifyStmts_split, Block.initTypes_append, Block.initTypes_append (as := body)]
    rcases bracket_cmds lb hlb' c hc with hc | hc | ⟨lb', hlb', hc'⟩
    · refine hwf.initTypesInhabited ty ?_
      rw [hsplit, Block.initTypes_append, Block.initTypes_append]
      simp only [List.mem_append] at hc ⊢
      rcases hc with (hc | hc) | hc
      · exact .inl (.inl (.inl (initTypes_commands hc ty htyc)))
      · exact .inl (.inl (.inr (initTypes_commands hc ty htyc)))
      · obtain ⟨q, -, rfl⟩ := List.mem_map.1 (requiresAssumes_eq p.spec ▸ hc)
        cases htyc
    · simp [(ens_vars hcr c hc).2.2.1] at htyc
    · rcases ((hlb lb' hlb').1 c hc').2 ty htyc with hty' | rfl
      · refine hwf.initTypesInhabited ty ?_
        rw [hsplit]
        exact List.mem_append_right _ (List.mem_append_left _ hty')
      · exact ⟨_, (HasBool.boolIsValOfTy _).1⟩

end
end Core.PassiveVC
