/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.StructuredToUnstructuredNondetCorrect
import all Strata.Transform.StructuredToUnstructuredCorrect
import all Strata.Transform.StructuredToUnstructuredNondetCorrect
import all Strata.Transform.StructuredToUnstructured
import all Strata.DL.Imperative.Cmd
import all Strata.DL.Imperative.StmtProps

/-! # Scopes of the blocks of a lowered structured list

`Imperative.stmtsToCFG` lowers a structured list to blocks. This file assigns to each block of
the lowering of a loop-free list the names in scope at its start, and shows that every read of
a block is in scope or declared before it in the block, and that along every edge the names in
scope at the target are in scope at the source or declared by it. The assignment is a
certificate that declarations dominate reads (`Core.PassiveVC.declsDominateReadsExt_of_scope`).

Key definitions: `StructuredToUnstructuredCorrect.S2UTrace.ScopedReads`.

Key theorems: `StructuredToUnstructuredCorrect.S2UTrace.stmtsToCFG_structure`. -/

public section

namespace StructuredToUnstructuredCorrect
namespace S2UTrace

open Imperative Imperative.StructuredToUnstructured

variable {P : PureExpr}

/-- **Every read is of a name in scope**, in a list whose entry has the names `sc` in scope: a
    command reads names in scope and puts its declarations in scope for the rest of its list;
    the body of a block and the branches of a conditional see the names in scope at the
    statement, and their declarations are out of scope after it. A loop is not allowed; the
    statements after an `exit` are not constrained. -/
@[expose] def ScopedReads [HasFvars P] (sc : P.Ident → Prop) : List (Stmt P (Cmd P)) → Prop
  | [] => True
  | .cmd c :: rest => (∀ x ∈ Cmd.getVars c, sc x) ∧
      ScopedReads (fun y => sc y ∨ y ∈ Cmd.definedVars c) rest
  | .block _ b _ :: rest => ScopedReads sc b ∧ ScopedReads sc rest
  | .ite g t f _ :: rest => (∀ x ∈ g.getVars, sc x) ∧ ScopedReads sc t ∧ ScopedReads sc f ∧
      ScopedReads sc rest
  | .loop .. :: _ => False
  | .exit _ _ :: _ => True
  | .typeDecl _ _ :: rest => ScopedReads sc rest
termination_by ss => sizeOf ss

/-- Every read of a command of `cs` is of a name in `sc` or declared by an earlier command. -/
@[expose] def CmdsReadsOK [HasFvars P] (sc : P.Ident → Prop) (cs : List (Cmd P)) : Prop :=
  ∀ (i : Nat) (c : Cmd P), cs[i]? = some c → ∀ x ∈ Cmd.getVars c, sc x ∨
    ∃ (j : Nat) (c' : Cmd P), j < i ∧ cs[j]? = some c' ∧ x ∈ Cmd.definedVars c'

/-- **A block reads and branches on names in scope, and keeps the scope of its targets**: its
    commands read names in `S` or declared by earlier commands, its branch guard names in `S`
    or declared by its commands, and the names in scope (`In`) at each target are in `S` or
    declared by its commands. -/
structure BlockOK [HasFvars P] [HasBool P] (S : P.Ident → Prop) (b : DetBlock String (Cmd P) P)
    (In : String → P.Ident → Prop) : Prop where
  reads : CmdsReadsOK S b.cmds
  guard : ∀ gd lt lf md, b.transfer = .condGoto gd lt lf md → ∀ x ∈ HasFvars.getFvars gd,
    S x ∨ ∃ c ∈ b.cmds, x ∈ Cmd.definedVars c
  edge : ∀ t ∈ b.transfer.targets, ∀ x, In t x → S x ∨ ∃ c ∈ b.cmds, x ∈ Cmd.definedVars c

/-- The targets of a conditional jump. -/
private theorem mem_targets_condGoto [HasBool P] {g : P.Expr} {lt lf t : String}
    {md : MetaData P} (h : t ∈ (DetTransferCmd.condGoto g lt lf md).targets) :
    t = lt ∨ t = lf := by
  simp only [DetTransferCmd.targets] at h
  split at h
  · rename_i he; simp only [beq_iff_eq] at he; subst he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h; exact .inl h
  · simpa using h

/-- A name declared by a command of `cs` is declared by `cs`. -/
private theorem mem_cmds_definedVars' [HasFvars P] {cs : List (Cmd P)} {c : Cmd P}
    {y : P.Ident} (hc : c ∈ cs) (hy : y ∈ Cmd.definedVars c) : y ∈ Cmds.definedVars cs := by
  induction cs with
  | nil => cases hc
  | cons c' cs ih =>
    rw [Cmds.definedVars, List.mem_append]
    rcases List.mem_cons.1 hc with rfl | hc
    · exact .inl hy
    · exact .inr (ih hc)

/-- A name declared by `cs` is declared by one of its commands. -/
private theorem exists_of_mem_cmds_definedVars [HasFvars P] {cs : List (Cmd P)} {y : P.Ident}
    (h : y ∈ Cmds.definedVars cs) : ∃ c ∈ cs, y ∈ Cmd.definedVars c := by
  induction cs with
  | nil => simp [Cmds.definedVars] at h
  | cons c' cs ih =>
    rw [Cmds.definedVars, List.mem_append] at h
    rcases h with h | h
    · exact ⟨c', List.mem_cons_self, h⟩
    · obtain ⟨c, hc, h⟩ := ih h; exact ⟨c, List.mem_cons_of_mem _ hc, h⟩

/-- `ScopedReads` is monotone in the scope. -/
private theorem ScopedReads.mono [HasFvars P] {sc sc' : P.Ident → Prop}
    (hs : ∀ y, sc y → sc' y) : ∀ {ss : List (Stmt P (Cmd P))}, ScopedReads sc ss →
      ScopedReads sc' ss
  | [], _ => by unfold ScopedReads; trivial
  | .cmd c :: rest, h => by
    unfold ScopedReads at h ⊢
    exact ⟨fun x hx => hs x (h.1 x hx), ScopedReads.mono (fun y h => h.imp_left (hs y)) h.2⟩
  | .block _ b _ :: rest, h => by
    unfold ScopedReads at h ⊢
    exact ⟨ScopedReads.mono hs h.1, ScopedReads.mono hs h.2⟩
  | .ite g t f _ :: rest, h => by
    unfold ScopedReads at h ⊢
    exact ⟨fun x hx => hs x (h.1 x hx), ScopedReads.mono hs h.2.1, ScopedReads.mono hs h.2.2.1,
      ScopedReads.mono hs h.2.2.2⟩
  | .loop .. :: _, h => by unfold ScopedReads at h; exact h.elim
  | .exit _ _ :: _, _ => by unfold ScopedReads; trivial
  | .typeDecl _ _ :: rest, h => by
    unfold ScopedReads at h ⊢
    exact ScopedReads.mono hs h
termination_by ss => sizeOf ss

/-- Appending a command reading names in scope or declared before keeps `CmdsReadsOK`. -/
private theorem CmdsReadsOK.snoc [HasFvars P] {sc : P.Ident → Prop} {cs : List (Cmd P)}
    {c : Cmd P} (h : CmdsReadsOK sc cs)
    (hc : ∀ x ∈ Cmd.getVars c, sc x ∨ x ∈ Cmds.definedVars cs) : CmdsReadsOK sc (cs ++ [c]) := by
  intro i c' hi x hx
  rcases Nat.lt_or_ge i cs.length with hlt | hge
  · rw [List.getElem?_append_left hlt] at hi
    exact (h i c' hi x hx).imp_right fun ⟨j, c'', hj, hj', hx'⟩ =>
      ⟨j, c'', hj, by rw [List.getElem?_append_left (by omega)]; exact hj', hx'⟩
  · rw [List.getElem?_append_right hge] at hi
    have hi0 : i - cs.length = 0 := by
      cases h' : i - cs.length with
      | zero => rfl
      | succ n => rw [h'] at hi; simp at hi
    rw [hi0] at hi
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    rcases hc x hx with h | h
    · exact .inl h
    · obtain ⟨c'', hc'', hx''⟩ := exists_of_mem_cmds_definedVars h
      obtain ⟨j, hj, hj'⟩ := List.getElem_of_mem hc''
      exact .inr ⟨j, c'', by omega,
        by rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj, hj'], hx''⟩

/-- Prepending a command reading nothing keeps `CmdsReadsOK`. -/
private theorem CmdsReadsOK.cons_noReads [HasFvars P] {sc : P.Ident → Prop} {cs : List (Cmd P)}
    {c : Cmd P} (h : CmdsReadsOK sc cs) (hc : Cmd.getVars c = []) : CmdsReadsOK sc (c :: cs) := by
  intro i c' hi x hx
  rcases i with _ | i
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi; rw [hc] at hx; cases hx
  · simp only [List.getElem?_cons_succ] at hi
    exact (h i c' hi x hx).imp_right fun ⟨j, c'', hj, hj', hx'⟩ =>
      ⟨j + 1, c'', by omega, by simpa using hj', hx'⟩

variable [HasFvar P] [HasFvars P] [HasBoolOps P] [LawfulHasBool P]

omit [HasFvar P] in
/-- **The flushed block of pending commands going to `k`**: scoped at `sc`, it is fine when its
    commands read in scope and the scope at `k` is in `sc` or declared by them. -/
private theorem flushGoto_scope (pfx k : String) (accum : List (Cmd P))
    (gen gen' : StringGenState) (entry : String) (blocks : DetBlocks String (Cmd P) P)
    (h : flushCmds pfx accum .none k gen = ((entry, blocks), gen'))
    (sc : P.Ident → Prop) (hr : CmdsReadsOK sc accum.reverse) :
    ∃ M : List (String × (P.Ident → Prop)), M.map Prod.fst = blocks.map Prod.fst ∧
      ∀ In : String → P.Ident → Prop, (∀ p ∈ M, In p.1 = p.2) →
        (∀ x, In k x → sc x ∨ x ∈ Cmds.definedVars accum) →
        (∀ x, In entry x → sc x) ∧
        ∀ lb ∈ blocks, BlockOK (In lb.1) lb.2 In := by
  unfold flushCmds at h
  simp only at h
  split at h
  · rename_i hempty
    have haccum : accum = [] := List.isEmpty_iff.mp hempty
    simp only [pure, StateT.pure] at h
    injection h with hpair _
    injection hpair with hentry hblocks
    subst hentry hblocks haccum
    exact ⟨[], rfl, fun In _ hk => ⟨fun x hx => (hk x hx).resolve_right (by
      simp [Cmds.definedVars]), nofun⟩⟩
  · simp only [bind, StateT.bind, pure, StateT.pure, Id] at h
    injection h with hpair _
    injection hpair with hentry hblocks
    subst hentry hblocks
    refine ⟨[((StringGenState.gen pfx gen).1, sc)], rfl, fun In hM hk => ?_⟩
    have hIn : In (StringGenState.gen pfx gen).1 = sc := hM _ List.mem_cons_self
    refine ⟨fun x hx => hIn ▸ hx, fun lb hlb => ?_⟩
    rcases List.mem_singleton.1 hlb with rfl
    refine ⟨hIn ▸ hr, fun gd lt lf md htr x hx => ?_, fun t ht x hx => ?_⟩
    · simp only [DetTransferCmd.goto_eq_condGoto, DetTransferCmd.condGoto.injEq] at htr
      rw [← htr.1, LawfulHasBool.tt_getFvars] at hx
      cases hx
    · simp only [DetTransferCmd.goto_eq_condGoto] at ht
      rcases mem_targets_condGoto ht with rfl | rfl <;>
      · rcases hk x hx with h | h
        · exact .inl (hIn ▸ h)
        · exact .inr ((exists_of_mem_cmds_definedVars h).imp fun c ⟨hc, h⟩ =>
            ⟨List.mem_reverse.2 hc, h⟩)

omit [HasFvar P] [LawfulHasBool P] in
/-- **The flushed block of pending commands branching on `cond`**, scoped at `sc`. -/
private theorem flushCond_scope (pfx fallback : String) (accum : List (Cmd P))
    (cond : P.Expr) (tl fl : String)
    (gen gen' : StringGenState) (entry : String) (blocks : DetBlocks String (Cmd P) P)
    (h : flushCmds pfx accum (.some (.condGoto cond tl fl .empty)) fallback gen =
      ((entry, blocks), gen'))
    (sc : P.Ident → Prop) (hr : CmdsReadsOK sc accum.reverse) :
    ∃ M : List (String × (P.Ident → Prop)), M.map Prod.fst = blocks.map Prod.fst ∧
      ∀ In : String → P.Ident → Prop, (∀ p ∈ M, In p.1 = p.2) →
        (∀ x ∈ HasFvars.getFvars cond, sc x ∨ x ∈ Cmds.definedVars accum) →
        (∀ x, In tl x → sc x ∨ x ∈ Cmds.definedVars accum) →
        (∀ x, In fl x → sc x ∨ x ∈ Cmds.definedVars accum) →
        (∀ x, In entry x → sc x) ∧ ∀ lb ∈ blocks, BlockOK (In lb.1) lb.2 In := by
  unfold flushCmds at h
  simp only [bind, StateT.bind, pure, StateT.pure, Id] at h
  injection h with hpair _
  injection hpair with hentry hblocks
  subst hentry hblocks
  refine ⟨[((StringGenState.gen pfx gen).1, sc)], rfl, fun In hM hg ht hf => ?_⟩
  have hIn : In (StringGenState.gen pfx gen).1 = sc := hM _ List.mem_cons_self
  have hdef : ∀ x, sc x ∨ x ∈ Cmds.definedVars accum →
      In (StringGenState.gen pfx gen).1 x ∨ ∃ c ∈ accum.reverse, x ∈ Cmd.definedVars c :=
    fun x h => h.elim (fun h => .inl (hIn ▸ h)) fun h =>
      .inr ((exists_of_mem_cmds_definedVars h).imp fun c ⟨hc, h⟩ => ⟨List.mem_reverse.2 hc, h⟩)
  refine ⟨fun x hx => hIn ▸ hx, fun lb hlb => ?_⟩
  rcases List.mem_singleton.1 hlb with rfl
  refine ⟨hIn ▸ hr, fun gd lt lf md htr x hx => ?_, fun t htt x hx => ?_⟩
  · simp only [DetTransferCmd.condGoto.injEq] at htr
    rw [← htr.1] at hx
    exact hdef x (hg x hx)
  · rcases mem_targets_condGoto htt with rfl | rfl
    · exact hdef x (ht x hx)
    · exact hdef x (hf x hx)

variable [HasIdent P] [HasInt P] [HasIntOps P]

/-- **The scopes of the blocks of a lowered list**: for a loop-free list whose exits are covered
    and whose reads are in scope from the names `sc` (with the pending commands `accum`), there
    are scopes `M` for its blocks such that, for every scope assignment `In` extending `M` whose
    scope at the continuation `k` is the scope after the list and whose scopes at the exits'
    targets are in `sc`: the scope at the entry is in `sc`, and every block is fine
    (`BlockOK`). -/
private abbrev ScopeSpec (k : String) (ss : List (Stmt P (Cmd P))) : Prop :=
  ∀ (exitConts : List (Option String × String)) (accum : List (Cmd P))
    (gen gen' : StringGenState) (entry : String) (blocks : DetBlocks String (Cmd P) P),
    stmtsToBlocks k ss exitConts accum gen = ((entry, blocks), gen') →
    Block.noLoops ss = true →
    Block.exitsCoveredByBlocks (coveringLabels exitConts) ss →
    ∀ sc : P.Ident → Prop, CmdsReadsOK sc accum.reverse →
    ScopedReads (fun y => sc y ∨ y ∈ Cmds.definedVars accum) ss →
    ∃ M : List (String × (P.Ident → Prop)), M.map Prod.fst = blocks.map Prod.fst ∧
      ∀ In : String → P.Ident → Prop, (∀ p ∈ M, In p.1 = p.2) →
        (∀ x, In k x → sc x ∨ x ∈ Cmds.definedVars accum ∨ x ∈ Block.definedVars ss true) →
        (∀ l t, (some l, t) ∈ exitConts → ∀ x, In t x → sc x) →
        (∀ x, In entry x → sc x) ∧ ∀ lb ∈ blocks, BlockOK (In lb.1) lb.2 In

/-- `ScopeSpec` holds of the empty list. -/
private theorem scopeNil (k : String) : ScopeSpec (P := P) k [] := by
  intro exitConts accum gen gen' entry blocks h _ _ sc hr _
  unfold stmtsToBlocks at h
  obtain ⟨M, hM, hok⟩ := flushGoto_scope _ k accum gen gen' entry blocks h sc hr
  exact ⟨M, hM, fun In hIn hk _ => hok In hIn fun x hx => by
    simpa [Block.definedVars] using hk x hx⟩

omit [LawfulHasBool P] in
/-- `ScopeSpec` holds of a list headed by a command when it holds of the rest. -/
private theorem scopeCmd (c : Cmd P) (rest : List (Stmt P (Cmd P))) (k : String)
    (sim : ScopeSpec (P := P) k rest) : ScopeSpec (P := P) k (.cmd c :: rest) := by
  intro exitConts accum gen gen' entry blocks h hnl hcov sc hr hsr
  unfold stmtsToBlocks at h
  unfold ScopedReads at hsr
  have hdefs : ∀ y, y ∈ Cmds.definedVars (c :: accum) ↔
      y ∈ Cmds.definedVars accum ∨ y ∈ Cmd.definedVars c := fun y => by
    simp only [Cmds.definedVars, List.mem_append]; exact Or.comm
  obtain ⟨M, hM, hok⟩ := sim exitConts (c :: accum) gen gen' entry blocks h
    (by rw [Block.noLoops_cons, Bool.and_eq_true] at hnl; exact hnl.2) hcov.2 sc
    (by
      rw [List.reverse_cons]
      exact hr.snoc fun x hx => (hsr.1 x hx).imp_right fun h =>
        (exists_of_mem_cmds_definedVars h).elim fun c' ⟨hc, h⟩ =>
          mem_cmds_definedVars' (List.mem_reverse.2 hc) h)
    (hsr.2.mono fun y h => by
      rw [hdefs]; rcases h with (h | h) | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h))
  refine ⟨M, hM, fun In hIn hk he => hok In hIn (fun x hx => ?_) he⟩
  rcases hk x hx with h | h | h
  · exact .inl h
  · exact .inr (.inl ((hdefs x).2 (.inl h)))
  · simp only [Block.definedVars, Stmt.definedVars, HasVarsImp.definedVars, List.mem_append] at h
    rcases h with h | h
    · exact .inr (.inl ((hdefs x).2 (.inr h)))
    · exact .inr (.inr h)

omit [LawfulHasBool P] in
/-- `ScopeSpec` holds of a list headed by a type declaration when it holds of the rest. -/
private theorem scopeTypeDecl (tc : TypeConstructor) (md : MetaData P)
    (rest : List (Stmt P (Cmd P))) (k : String) (sim : ScopeSpec (P := P) k rest) :
    ScopeSpec (P := P) k (.typeDecl tc md :: rest) := by
  intro exitConts accum gen gen' entry blocks h hnl hcov sc hr hsr
  unfold stmtsToBlocks at h
  unfold ScopedReads at hsr
  obtain ⟨M, hM, hok⟩ := sim exitConts accum gen gen' entry blocks h
    (by rw [Block.noLoops_cons, Bool.and_eq_true] at hnl; exact hnl.2) hcov.2 sc hr hsr
  exact ⟨M, hM, fun In hIn hk he => hok In hIn (fun x hx => by
    simpa [Block.definedVars, Stmt.definedVars] using hk x hx) he⟩

/-- `ScopeSpec` holds of every list headed by an `exit`. -/
private theorem scopeExit (l : String) (md : MetaData P) (rest : List (Stmt P (Cmd P)))
    (k : String) : ScopeSpec (P := P) k (.exit l md :: rest) := by
  intro exitConts accum gen gen' entry blocks h _ hcov sc hr _
  unfold stmtsToBlocks at h
  cases hlookup : exitConts.lookup (some l) with
  | none => exact absurd hcov.1 (not_mem_coveringLabels_of_lookup_none exitConts l hlookup)
  | some t =>
    rw [hlookup] at h
    obtain ⟨M, hM, hok⟩ := flushGoto_scope _ t accum gen gen' entry blocks h sc hr
    exact ⟨M, hM, fun In hIn _ he => hok In hIn fun x hx =>
      .inl (he l t (List.mem_of_lookup_eq_some hlookup) x hx)⟩

omit [HasFvar P] [HasFvars P] [HasBoolOps P] [LawfulHasBool P] [HasIdent P] [HasInt P]
  [HasIntOps P] in
/-- Scope assignments of the parts of a concatenation are restrictions of one of the whole. -/
private theorem scope_ext_append {In : String → P.Ident → Prop}
    {M₁ M₂ : List (String × (P.Ident → Prop))} (h : ∀ p ∈ M₁ ++ M₂, In p.1 = p.2) :
    (∀ p ∈ M₁, In p.1 = p.2) ∧ ∀ p ∈ M₂, In p.1 = p.2 :=
  ⟨fun p hp => h p (List.mem_append_left _ hp), fun p hp => h p (List.mem_append_right _ hp)⟩

omit [LawfulHasBool P] in
/-- `blockDecompose` with the label block spelled out. -/
private theorem blockDecompose'
    (continuation : String) (gen gen' : StringGenState)
    (entry : String) (blocks : DetBlocks String (Cmd P) P)
    (accum : List (Cmd P)) (blockLabel : String)
    (body : List (Stmt P (Cmd P))) (metadata : MetaData P)
    (exitConts : List (Option String × String))
    (rest : List (Stmt P (Cmd P)))
    (hgen : stmtsToBlocks continuation (.block blockLabel body metadata :: rest)
      exitConts accum gen = ((entry, blocks), gen')) :
    ∃ (next : String) (restBlocks : DetBlocks String (Cmd P) P)
      (genRest : StringGenState) (bodyEntry : String)
      (bodyBlocks : DetBlocks String (Cmd P) P) (genBody : StringGenState)
      (accumEntry : String) (accumBlocks : DetBlocks String (Cmd P) P)
      (genFlush : StringGenState),
      stmtsToBlocks continuation rest exitConts [] gen = ((next, restBlocks), genRest) ∧
      stmtsToBlocks next body ((some blockLabel, next) :: exitConts) [] genRest =
        ((bodyEntry, bodyBlocks), genBody) ∧
      flushCmds blockFlushPrefix accum .none bodyEntry genBody =
        ((accumEntry, accumBlocks), genFlush) ∧
      genFlush = gen' ∧ accumEntry = entry ∧
      ((blockLabel = bodyEntry ∧ accumBlocks ++ bodyBlocks ++ restBlocks = blocks) ∨
       (blockLabel ≠ bodyEntry ∧
        accumBlocks ++ [((blockLabel, { cmds := [], transfer := .goto bodyEntry }) :
          String × DetBlock String (Cmd P) P)] ++ bodyBlocks ++ restBlocks = blocks)) := by
  let restStep := stmtsToBlocks continuation rest exitConts [] gen
  let next := restStep.1.1
  let restBlocks := restStep.1.2
  let genRest := restStep.2
  let bodyStep := stmtsToBlocks next body ((some blockLabel, next) :: exitConts) [] genRest
  let bodyEntry := bodyStep.1.1
  let bodyBlocks := bodyStep.1.2
  let genBody := bodyStep.2
  let flushStep := @flushCmds P (Cmd P) _ blockFlushPrefix accum .none bodyEntry genBody
  let accumEntry := flushStep.1.1
  let accumBlocks := flushStep.1.2
  let genFlush := flushStep.2
  let labelBlock : DetBlock String (Cmd P) P :=
    { cmds := [], transfer := .goto bodyEntry }
  let outputBlocks : DetBlocks String (Cmd P) P :=
    if blockLabel == bodyEntry then accumBlocks ++ bodyBlocks ++ restBlocks
    else accumBlocks ++ [(blockLabel, labelBlock)] ++ bodyBlocks ++ restBlocks
  have hrest : stmtsToBlocks continuation rest exitConts [] gen =
      ((next, restBlocks), genRest) := rfl
  have hbody : stmtsToBlocks next body ((some blockLabel, next) :: exitConts) [] genRest =
      ((bodyEntry, bodyBlocks), genBody) := rfl
  have hflush : flushCmds blockFlushPrefix accum .none bodyEntry genBody =
      ((accumEntry, accumBlocks), genFlush) := rfl
  have hred : stmtsToBlocks continuation (.block blockLabel body metadata :: rest)
      exitConts accum gen = ((accumEntry, outputBlocks), genFlush) := by
    unfold stmtsToBlocks
    simp only [bind, StateT.bind, hrest, hbody, hflush, pure]
    by_cases heq : blockLabel = bodyEntry <;>
      simp [outputBlocks, labelBlock, heq, pure, StateT.pure]
  have hall := hred.symm.trans hgen
  have hentry : accumEntry = entry := (Prod.mk.inj (Prod.mk.inj hall).1).1
  have hblocks : outputBlocks = blocks := (Prod.mk.inj (Prod.mk.inj hall).1).2
  have hgen' : genFlush = gen' := (Prod.mk.inj hall).2
  refine ⟨next, restBlocks, genRest, bodyEntry, bodyBlocks, genBody,
    accumEntry, accumBlocks, genFlush, hrest, hbody, hflush, hgen', hentry, ?_⟩
  by_cases heq : blockLabel = bodyEntry
  · exact .inl ⟨heq, by simpa [outputBlocks, heq] using hblocks⟩
  · exact .inr ⟨heq, by simpa [outputBlocks, labelBlock, heq] using hblocks⟩


/-- `ScopeSpec` holds of a list headed by a labeled block when it holds of every smaller
    list. -/
private theorem scopeBlock (blockLabel : String) (body : List (Stmt P (Cmd P)))
    (metadata : MetaData P) (rest : List (Stmt P (Cmd P))) (k : String)
    (sim : ∀ next statements,
      sizeOf statements < sizeOf (.block blockLabel body metadata :: rest : List (Stmt P (Cmd P))) →
      ScopeSpec (P := P) next statements) :
    ScopeSpec (P := P) k (.block blockLabel body metadata :: rest) := by
  intro exitConts accum gen gen' entry blocks h hnl hcov sc hr hsr
  obtain ⟨next, restBlocks, genRest, bodyEntry, bodyBlocks, genBody,
      accumEntry, accumBlocks, genFlush, hrestEq, hbodyEq, hflushEq,
      hgenEq, hentryEq, hshape⟩ :=
    blockDecompose' k gen gen' entry blocks accum blockLabel body metadata exitConts rest h
  subst hentryEq
  unfold ScopedReads at hsr
  rw [Block.noLoops_cons, Bool.and_eq_true, Stmt.noLoops_block] at hnl
  let sc' : P.Ident → Prop := fun y => sc y ∨ y ∈ Cmds.definedVars accum
  have hemp : ∀ (sc₀ : P.Ident → Prop) ss, ScopedReads sc₀ ss →
      ScopedReads (fun y => sc₀ y ∨ y ∈ Cmds.definedVars ([] : List (Cmd P))) ss :=
    fun _ _ h => h.mono fun _ h => .inl h
  have hnil : CmdsReadsOK sc' ([] : List (Cmd P)).reverse := fun i c h => by simp at h
  obtain ⟨Mr, hMr, hokr⟩ := sim k rest (by simp_wf; omega) exitConts [] gen genRest next
    restBlocks hrestEq hnl.2 hcov.2 sc' hnil (hemp _ _ hsr.2)
  obtain ⟨Mb, hMb, hokb⟩ := sim next body (by simp_wf; omega) ((some blockLabel, next) :: exitConts)
    [] genRest genBody bodyEntry bodyBlocks hbodyEq hnl.1
    (by simpa [Stmt.exitsCoveredByBlocks, coveringLabels] using hcov.1) sc' hnil (hemp _ _ hsr.1)
  obtain ⟨Ma, hMa, hoka⟩ := flushGoto_scope _ bodyEntry accum genBody genFlush accumEntry
    accumBlocks hflushEq sc hr
  rcases hshape with ⟨heq, hblocks⟩ | ⟨hne, hblocks⟩
  · subst hblocks
    refine ⟨Ma ++ Mb ++ Mr, by simp [hMa, hMb, hMr], fun In hIn hk he => ?_⟩
    obtain ⟨hIn1, hIn3⟩ := scope_ext_append hIn
    obtain ⟨hIn1, hIn2⟩ := scope_ext_append hIn1
    obtain ⟨hentr, hokr'⟩ := hokr In hIn3 (fun x hx => by
      rcases hk x hx with h | h | h
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr (.inr (by simpa [Block.definedVars, Stmt.definedVars] using h)))
      fun l t ht x hx => .inl (he l t ht x hx)
    obtain ⟨hentb, hokb'⟩ := hokb In hIn2 (fun x hx => .inl (hentr x hx)) fun l t ht x hx => by
      rcases List.mem_cons.1 ht with ht | ht
      · cases ht; exact hentr x hx
      · exact .inl (he l t ht x hx)
    obtain ⟨hentA, hoka'⟩ := hoka In hIn1 hentb
    refine ⟨hentA, fun lb hlb => ?_⟩
    simp only [List.mem_append] at hlb
    rcases hlb with (hlb | hlb) | hlb
    · exact hoka' lb hlb
    · exact hokb' lb hlb
    · exact hokr' lb hlb
  · subst hblocks
    refine ⟨Ma ++ [(blockLabel, sc')] ++ Mb ++ Mr, by simp [hMa, hMb, hMr],
      fun In hIn hk he => ?_⟩
    obtain ⟨hIn1, hIn3⟩ := scope_ext_append hIn
    obtain ⟨hIn1, hIn2⟩ := scope_ext_append hIn1
    obtain ⟨hIn1, hInL⟩ := scope_ext_append hIn1
    have hL : In blockLabel = sc' := hInL _ List.mem_cons_self
    obtain ⟨hentr, hokr'⟩ := hokr In hIn3 (fun x hx => by
      rcases hk x hx with h | h | h
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr (.inr (by simpa [Block.definedVars, Stmt.definedVars] using h)))
      fun l t ht x hx => .inl (he l t ht x hx)
    obtain ⟨hentb, hokb'⟩ := hokb In hIn2 (fun x hx => .inl (hentr x hx)) fun l t ht x hx => by
      rcases List.mem_cons.1 ht with ht | ht
      · cases ht; exact hentr x hx
      · exact .inl (he l t ht x hx)
    obtain ⟨hentA, hoka'⟩ := hoka In hIn1 hentb
    refine ⟨hentA, fun lb hlb => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at hlb
    rcases hlb with ((hlb | hlb) | hlb) | hlb
    · exact hoka' lb hlb
    · subst hlb
      refine ⟨fun i c hc => by simp at hc, fun gd lt lf md htr x hx => ?_,
        fun t ht x hx => .inl (hL ▸ ?_)⟩
      · simp only [DetTransferCmd.goto_eq_condGoto, DetTransferCmd.condGoto.injEq] at htr
        rw [← htr.1, LawfulHasBool.tt_getFvars] at hx
        cases hx
      · simp only [DetTransferCmd.goto_eq_condGoto] at ht
        rcases mem_targets_condGoto ht with rfl | rfl <;> exact hentb x hx
    · exact hokb' lb hlb
    · exact hokr' lb hlb

omit [HasFvar P] [LawfulHasBool P] [HasIdent P] [HasInt P] [HasIntOps P] in
/-- The scopes of the branches and the rest of a conditional, and of its flushed block, from
    those of its parts: shared by the two kinds of conditional. -/
private theorem scopeIteParts {sc : P.Ident → Prop} {accum : List (Cmd P)} {k next : String}
    {thenEntry elseEntry : String} {exitConts : List (Option String × String)}
    {rest thenBranch elseBranch : List (Stmt P (Cmd P))}
    {restBlocks thenBlocks elseBlocks : DetBlocks String (Cmd P) P}
    {Mr Mt Mf : List (String × (P.Ident → Prop))}
    (hokr : ∀ In : String → P.Ident → Prop, (∀ p ∈ Mr, In p.1 = p.2) →
      (∀ x, In k x → (sc x ∨ x ∈ Cmds.definedVars accum) ∨
        x ∈ Cmds.definedVars ([] : List (Cmd P)) ∨ x ∈ Block.definedVars rest true) →
      (∀ l t, (some l, t) ∈ exitConts → ∀ x, In t x → sc x ∨ x ∈ Cmds.definedVars accum) →
      (∀ x, In next x → sc x ∨ x ∈ Cmds.definedVars accum) ∧
        ∀ lb ∈ restBlocks, BlockOK (In lb.1) lb.2 In)
    (hokt : ∀ In : String → P.Ident → Prop, (∀ p ∈ Mt, In p.1 = p.2) →
      (∀ x, In next x → (sc x ∨ x ∈ Cmds.definedVars accum) ∨
        x ∈ Cmds.definedVars ([] : List (Cmd P)) ∨ x ∈ Block.definedVars thenBranch true) →
      (∀ l t, (some l, t) ∈ exitConts → ∀ x, In t x → sc x ∨ x ∈ Cmds.definedVars accum) →
      (∀ x, In thenEntry x → sc x ∨ x ∈ Cmds.definedVars accum) ∧
        ∀ lb ∈ thenBlocks, BlockOK (In lb.1) lb.2 In)
    (hokf : ∀ In : String → P.Ident → Prop, (∀ p ∈ Mf, In p.1 = p.2) →
      (∀ x, In next x → (sc x ∨ x ∈ Cmds.definedVars accum) ∨
        x ∈ Cmds.definedVars ([] : List (Cmd P)) ∨ x ∈ Block.definedVars elseBranch true) →
      (∀ l t, (some l, t) ∈ exitConts → ∀ x, In t x → sc x ∨ x ∈ Cmds.definedVars accum) →
      (∀ x, In elseEntry x → sc x ∨ x ∈ Cmds.definedVars accum) ∧
        ∀ lb ∈ elseBlocks, BlockOK (In lb.1) lb.2 In)
    (In : String → P.Ident → Prop) (hIn : ∀ p ∈ Mt ++ Mf ++ Mr, In p.1 = p.2)
    (hk : ∀ x, In k x → sc x ∨ x ∈ Cmds.definedVars accum ∨ x ∈ Block.definedVars rest true)
    (he : ∀ l t, (some l, t) ∈ exitConts → ∀ x, In t x → sc x) :
    (∀ x, In thenEntry x → sc x ∨ x ∈ Cmds.definedVars accum) ∧
    (∀ x, In elseEntry x → sc x ∨ x ∈ Cmds.definedVars accum) ∧
    ∀ lb ∈ thenBlocks ++ elseBlocks ++ restBlocks, BlockOK (In lb.1) lb.2 In := by
  obtain ⟨hIn1, hIn3⟩ := scope_ext_append hIn
  obtain ⟨hIn1, hIn2⟩ := scope_ext_append hIn1
  have he' : ∀ l t, (some l, t) ∈ exitConts → ∀ x, In t x → sc x ∨ x ∈ Cmds.definedVars accum :=
    fun l t ht x hx => .inl (he l t ht x hx)
  obtain ⟨hentr, hokr'⟩ := hokr In hIn3 (fun x hx => by
    rcases hk x hx with h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inr h)) he'
  obtain ⟨hentt, hokt'⟩ := hokt In hIn1 (fun x hx => .inl (hentr x hx)) he'
  obtain ⟨hentf, hokf'⟩ := hokf In hIn2 (fun x hx => .inl (hentr x hx)) he'
  refine ⟨hentt, hentf, fun lb hlb => ?_⟩
  simp only [List.mem_append] at hlb
  rcases hlb with (hlb | hlb) | hlb
  · exact hokt' lb hlb
  · exact hokf' lb hlb
  · exact hokr' lb hlb

omit [LawfulHasBool P] in
/-- `ScopeSpec` holds of a list headed by a conditional with a deterministic guard when it
    holds of every smaller list. -/
private theorem scopeIteDet (condition : P.Expr) (thenBranch elseBranch : List (Stmt P (Cmd P)))
    (metadata : MetaData P) (rest : List (Stmt P (Cmd P))) (k : String)
    (sim : ∀ next statements,
      sizeOf statements < sizeOf
        (.ite (.det condition) thenBranch elseBranch metadata :: rest : List (Stmt P (Cmd P))) →
      ScopeSpec (P := P) next statements) :
    ScopeSpec (P := P) k (.ite (.det condition) thenBranch elseBranch metadata :: rest) := by
  intro exitConts accum gen gen' entry blocks h hnl hcov sc hr hsr
  obtain ⟨next, current, thenEntry, elseEntry, restBlocks, thenBlocks, elseBlocks,
      accumBlocks, genRest, genCurrent, genThen, genElse, genFlush, accumEntry,
      hrestEq, hcurrent, hthenEq, helseEq, hflushEq, hgenEq, hentryEq, hblocksEq⟩ :=
    iteDecompose k gen gen' entry blocks accum condition thenBranch elseBranch
      metadata exitConts rest h
  subst hentryEq hblocksEq
  unfold ScopedReads at hsr
  rw [Block.noLoops_cons, Bool.and_eq_true, Stmt.noLoops_ite, Bool.and_eq_true] at hnl
  let sc' : P.Ident → Prop := fun y => sc y ∨ y ∈ Cmds.definedVars accum
  have hemp : ∀ ss, ScopedReads sc' ss →
      ScopedReads (fun y => sc' y ∨ y ∈ Cmds.definedVars ([] : List (Cmd P))) ss :=
    fun _ h => h.mono fun _ h => .inl h
  have hnil : CmdsReadsOK sc' ([] : List (Cmd P)).reverse := fun i c h => by simp at h
  obtain ⟨Mr, hMr, hokr⟩ := sim k rest (by simp_wf; omega) exitConts [] gen genRest next
    restBlocks hrestEq hnl.2 hcov.2 sc' hnil (hemp _ hsr.2.2.2)
  obtain ⟨Mt, hMt, hokt⟩ := sim next thenBranch (by simp_wf; omega) exitConts [] genCurrent
    genThen thenEntry thenBlocks hthenEq hnl.1.1 hcov.1.1 sc' hnil (hemp _ hsr.2.1)
  obtain ⟨Mf, hMf, hokf⟩ := sim next elseBranch (by simp_wf; omega) exitConts [] genThen
    genElse elseEntry elseBlocks helseEq hnl.1.2 hcov.1.2 sc' hnil (hemp _ hsr.2.2.1)
  obtain ⟨Ma, hMa, hoka⟩ := flushCond_scope _ current accum condition thenEntry elseEntry
    genElse genFlush accumEntry accumBlocks (by simpa using hflushEq) sc hr
  refine ⟨Ma ++ Mt ++ Mf ++ Mr, by simp [hMa, hMt, hMf, hMr], fun In hIn hk he => ?_⟩
  have hIn' : ∀ p ∈ Mt ++ Mf ++ Mr, In p.1 = p.2 := fun p hp => hIn p (by
    simp only [List.mem_append] at hp ⊢; rcases hp with (h | h) | h <;> simp [h])
  obtain ⟨hentt, hentf, hokp⟩ := scopeIteParts hokr hokt hokf In hIn'
    (fun x hx => by simpa [Block.definedVars, Stmt.definedVars] using hk x hx) he
  obtain ⟨hentA, hoka'⟩ := hoka In (fun p hp => hIn p (by simp [hp]))
    (fun x hx => hsr.1 x (by simpa [ExprOrNondet.getVars] using hx)) hentt hentf
  refine ⟨hentA, fun lb hlb => ?_⟩
  simp only [List.mem_append] at hlb
  rcases hlb with ((hlb | hlb) | hlb) | hlb
  · exact hoka' lb hlb
  · exact hokp lb (by simp [hlb])
  · exact hokp lb (by simp [hlb])
  · exact hokp lb (by simp [hlb])

omit [LawfulHasBool P] in
/-- `ScopeSpec` holds of a list headed by a conditional with a nondeterministic guard when it
    holds of every smaller list. -/
private theorem scopeIteNondet [LawfulHasFvars P] (thenBranch elseBranch : List (Stmt P (Cmd P)))
    (metadata : MetaData P) (rest : List (Stmt P (Cmd P))) (k : String)
    (sim : ∀ next statements,
      sizeOf statements < sizeOf
        (.ite .nondet thenBranch elseBranch metadata :: rest : List (Stmt P (Cmd P))) →
      ScopeSpec (P := P) next statements) :
    ScopeSpec (P := P) k (.ite .nondet thenBranch elseBranch metadata :: rest) := by
  intro exitConts accum gen gen' entry blocks h hnl hcov sc hr hsr
  obtain ⟨next, current, thenEntry, elseEntry, restBlocks, thenBlocks, elseBlocks,
      accumBlocks, genRest, genCurrent, genThen, genElse,
      hrestEq, hcurrent, hthenEq, helseEq, hflushEq, hblocksEq⟩ :=
    iteNondetDecompose k gen gen' entry blocks accum thenBranch elseBranch
      metadata exitConts rest h
  subst hblocksEq
  unfold ScopedReads at hsr
  rw [Block.noLoops_cons, Bool.and_eq_true, Stmt.noLoops_ite, Bool.and_eq_true] at hnl
  let sc' : P.Ident → Prop := fun y => sc y ∨ y ∈ Cmds.definedVars accum
  have hemp : ∀ ss, ScopedReads sc' ss →
      ScopedReads (fun y => sc' y ∨ y ∈ Cmds.definedVars ([] : List (Cmd P))) ss :=
    fun _ h => h.mono fun _ h => .inl h
  have hnil : CmdsReadsOK sc' ([] : List (Cmd P)).reverse := fun i c h => by simp at h
  obtain ⟨Mr, hMr, hokr⟩ := sim k rest (by simp_wf; omega) exitConts [] gen genRest next
    restBlocks hrestEq hnl.2 hcov.2 sc' hnil (hemp _ hsr.2.2.2)
  obtain ⟨Mt, hMt, hokt⟩ := sim next thenBranch (by simp_wf; omega) exitConts [] genCurrent
    genThen thenEntry thenBlocks hthenEq hnl.1.1 hcov.1.1 sc' hnil (hemp _ hsr.2.1)
  obtain ⟨Mf, hMf, hokf⟩ := sim next elseBranch (by simp_wf; omega) exitConts [] genThen
    genElse elseEntry elseBlocks helseEq hnl.1.2 hcov.1.2 sc' hnil (hemp _ hsr.2.2.1)
  let x := HasIdent.ident (P := P) (StringGenState.gen nondetItePrefix genElse).1
  let initx : Cmd P := HasInit.init (P := P) x HasBool.boolTy .nondet synthesizedMd
  have hxdef : x ∈ Cmds.definedVars (accum ++ [initx]) :=
    mem_cmds_definedVars' (List.mem_append_right _ List.mem_cons_self)
      (by simp [initx, Cmd.definedVars])
  have hdefs : ∀ y, y ∈ Cmds.definedVars accum → y ∈ Cmds.definedVars (accum ++ [initx]) :=
    fun y hy => (exists_of_mem_cmds_definedVars hy).elim fun c ⟨hc, h⟩ =>
      mem_cmds_definedVars' (List.mem_append_left _ hc) h
  obtain ⟨Ma, hMa, hoka⟩ := flushCond_scope _ current (accum ++ [initx]) (HasFvar.mkFvar x)
    thenEntry elseEntry _ gen' entry accumBlocks hflushEq sc (by
      rw [List.reverse_append]
      exact hr.cons_noReads (by simp [initx, Cmd.getVars, ExprOrNondet.getVars]))
  refine ⟨Ma ++ Mt ++ Mf ++ Mr, by simp [hMa, hMt, hMf, hMr], fun In hIn hk he => ?_⟩
  have hIn' : ∀ p ∈ Mt ++ Mf ++ Mr, In p.1 = p.2 := fun p hp => hIn p (by
    simp only [List.mem_append] at hp ⊢; rcases hp with (h | h) | h <;> simp [h])
  obtain ⟨hentt, hentf, hokp⟩ := scopeIteParts hokr hokt hokf In hIn'
    (fun x hx => by simpa [Block.definedVars, Stmt.definedVars] using hk x hx) he
  obtain ⟨hentA, hoka'⟩ := hoka In (fun p hp => hIn p (by simp [hp]))
    (fun y hy => by
      have := LawfulHasFvars.mkFvar_getFvars (P := P) x hy
      rw [List.mem_singleton] at this; subst this; exact .inr hxdef)
    (fun y hy => (hentt y hy).imp_right (hdefs y)) (fun y hy => (hentf y hy).imp_right (hdefs y))
  refine ⟨hentA, fun lb hlb => ?_⟩
  simp only [List.mem_append] at hlb
  rcases hlb with ((hlb | hlb) | hlb) | hlb
  · exact hoka' lb hlb
  · exact hokp lb (by simp [hlb])
  · exact hokp lb (by simp [hlb])
  · exact hokp lb (by simp [hlb])

/-- **`ScopeSpec` holds of every statement list.** -/
private theorem stmtsToBlocks_scopes [LawfulHasFvars P] (k : String)
    (statements : List (Stmt P (Cmd P))) : ScopeSpec (P := P) k statements := by
  match statements with
  | [] => exact scopeNil k
  | .cmd c :: rest => exact scopeCmd c rest k (stmtsToBlocks_scopes k rest)
  | .typeDecl tc md :: rest => exact scopeTypeDecl tc md rest k (stmtsToBlocks_scopes k rest)
  | .exit l md :: rest => exact scopeExit l md rest k
  | .block l body md :: rest =>
    exact scopeBlock l body md rest k (fun next sub _ => stmtsToBlocks_scopes next sub)
  | .ite (.det c) t f md :: rest =>
    exact scopeIteDet c t f md rest k (fun next sub _ => stmtsToBlocks_scopes next sub)
  | .ite .nondet t f md :: rest =>
    exact scopeIteNondet t f md rest k (fun next sub _ => stmtsToBlocks_scopes next sub)
  | .loop .. :: rest =>
    intro _ _ _ _ _ _ _ hnl
    rw [Block.noLoops_cons, Stmt.noLoops_loop] at hnl
    cases hnl
termination_by sizeOf statements
decreasing_by all_goals first | assumption | (simp_wf; omega)

/-! ## Edges go forward -/

/-- Every edge of the blocks `B` goes to a later block of `B` or to a label of `outs`. -/
@[expose] def Fwd [HasBool P] (B : DetBlocks String (Cmd P) P) (outs : List String) : Prop :=
  ∀ (i : Nat) (lb : String × DetBlock String (Cmd P) P), B[i]? = some lb →
    ∀ t ∈ lb.2.transfer.targets,
      (∃ (j : Nat) (lb' : String × DetBlock String (Cmd P) P), i < j ∧ B[j]? = some lb' ∧
        lb'.1 = t) ∨ t ∈ outs

omit [HasFvar P] [HasFvars P] [LawfulHasBool P] [HasIdent P] [HasInt P] [HasIntOps P] in
/-- Blocks whose edges go forward, followed by blocks receiving their outgoing edges. -/
private theorem Fwd.append {X Y : DetBlocks String (Cmd P) P} {oX oY outs : List String}
    (hX : Fwd X oX) (hY : Fwd Y oY) (hXY : ∀ t ∈ oX, t ∈ Y.map Prod.fst ∨ t ∈ outs)
    (hYo : ∀ t ∈ oY, t ∈ outs) : Fwd (X ++ Y) outs := by
  intro i lb hi t ht
  rcases Nat.lt_or_ge i X.length with hlt | hge
  · rw [List.getElem?_append_left hlt] at hi
    rcases hX i lb hi t ht with ⟨j, lb', hij, hj, he⟩ | h
    · exact .inl ⟨j, lb', hij, by
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1]; exact hj, he⟩
    · rcases hXY t h with h | h
      · obtain ⟨lb', hlb', he⟩ := List.mem_map.1 h
        obtain ⟨j, hj, hj'⟩ := List.getElem_of_mem hlb'
        exact .inl ⟨X.length + j, lb', by omega, by
          rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
            List.getElem?_eq_getElem hj, hj'], he⟩
      · exact .inr h
  · rw [List.getElem?_append_right hge] at hi
    rcases hY _ lb hi t ht with ⟨j, lb', hij, hj, he⟩ | h
    · exact .inl ⟨X.length + j, lb', by omega, by
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hj, he⟩
    · exact .inr (hYo t h)

omit [HasFvar P] [HasFvars P] [LawfulHasBool P] [HasIdent P] [HasInt P] [HasIntOps P] in
/-- The blocks flushed with a jump to `k` have forward edges to their later blocks or `k`
    (`Fwd`), and the entry is one of them or `k`. -/
private theorem flushGoto_fwd (pfx k : String) (accum : List (Cmd P))
    (gen gen' : StringGenState) (entry : String) (blocks : DetBlocks String (Cmd P) P)
    (h : flushCmds pfx accum .none k gen = ((entry, blocks), gen')) :
    Fwd blocks [k] ∧ (entry ∈ blocks.map Prod.fst ∨ entry = k) := by
  unfold flushCmds at h
  simp only at h
  split at h
  · simp only [pure, StateT.pure] at h
    injection h with hpair _
    injection hpair with hentry hblocks
    subst hentry hblocks
    exact ⟨fun i lb hi => by simp at hi, .inr rfl⟩
  · simp only [bind, StateT.bind, pure, StateT.pure, Id] at h
    injection h with hpair _
    injection hpair with hentry hblocks
    subst hentry hblocks
    refine ⟨fun i lb hi t ht => .inr ?_, .inl (List.mem_singleton_self _)⟩
    rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      simp only [DetTransferCmd.goto_eq_condGoto] at ht
      rcases mem_targets_condGoto ht with rfl | rfl <;> exact List.mem_singleton_self _
    · simp at hi

omit [HasFvar P] [HasFvars P] [LawfulHasBool P] [HasIdent P] [HasInt P] [HasIntOps P] in
/-- The blocks flushed with a conditional jump to `tl` or `fl` have forward edges to their
    later blocks or those labels (`Fwd`), and the entry is one of them. -/
private theorem flushCond_fwd (pfx fallback : String) (accum : List (Cmd P))
    (cond : P.Expr) (tl fl : String)
    (gen gen' : StringGenState) (entry : String) (blocks : DetBlocks String (Cmd P) P)
    (h : flushCmds pfx accum (.some (.condGoto cond tl fl .empty)) fallback gen =
      ((entry, blocks), gen')) :
    Fwd blocks [tl, fl] ∧ entry ∈ blocks.map Prod.fst := by
  unfold flushCmds at h
  simp only [bind, StateT.bind, pure, StateT.pure, Id] at h
  injection h with hpair _
  injection hpair with hentry hblocks
  subst hentry hblocks
  refine ⟨fun i lb hi t ht => .inr ?_, List.mem_singleton_self _⟩
  rcases i with _ | i
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    rcases mem_targets_condGoto ht with rfl | rfl <;> simp
  · simp at hi

/-- **The edges of a lowered list go forward**: to a later block, to the continuation `k`, or
    to the target of an exit; the entry is a block or one of those labels. -/
private abbrev FwdSpec (k : String) (ss : List (Stmt P (Cmd P))) : Prop :=
  ∀ (exitConts : List (Option String × String)) (accum : List (Cmd P))
    (gen gen' : StringGenState) (entry : String) (blocks : DetBlocks String (Cmd P) P),
    stmtsToBlocks k ss exitConts accum gen = ((entry, blocks), gen') →
    Block.noLoops ss = true →
    Block.exitsCoveredByBlocks (coveringLabels exitConts) ss →
    Fwd blocks (k :: exitConts.map Prod.snd) ∧
      (entry ∈ blocks.map Prod.fst ∨ entry ∈ k :: exitConts.map Prod.snd)

omit [HasFvar P] [HasFvars P] [LawfulHasBool P] [HasIdent P] [HasInt P] [HasIntOps P] in
/-- `Fwd` is monotone in the outgoing labels. -/
private theorem Fwd.mono {B : DetBlocks String (Cmd P) P} {o o' : List String} (h : Fwd B o)
    (ho : ∀ t ∈ o, t ∈ o') : Fwd B o' := fun i lb hi t ht =>
  (h i lb hi t ht).imp_right (ho t)

omit [LawfulHasBool P] in
/-- **The edges of a lowered list go forward** (`FwdSpec`). -/
private theorem stmtsToBlocks_fwd (k : String)
    (statements : List (Stmt P (Cmd P))) : FwdSpec (P := P) k statements := by
  intro exitConts accum gen gen' entry blocks h hnl hcov
  match statements, h, hnl, hcov with
  | [], h, _, _ =>
    unfold stmtsToBlocks at h
    obtain ⟨hf, he⟩ := flushGoto_fwd _ k accum gen gen' entry blocks h
    exact ⟨hf.mono fun t ht => by rw [List.mem_singleton] at ht; exact ht ▸ List.mem_cons_self,
      he.imp_right fun h : entry = k => h ▸ List.mem_cons_self⟩
  | .cmd c :: rest, h, hnl, hcov =>
    unfold stmtsToBlocks at h
    exact stmtsToBlocks_fwd k rest exitConts (c :: accum) gen gen' entry blocks h
      (by rw [Block.noLoops_cons, Bool.and_eq_true] at hnl; exact hnl.2) hcov.2
  | .typeDecl tc md :: rest, h, hnl, hcov =>
    unfold stmtsToBlocks at h
    exact stmtsToBlocks_fwd k rest exitConts accum gen gen' entry blocks h
      (by rw [Block.noLoops_cons, Bool.and_eq_true] at hnl; exact hnl.2) hcov.2
  | .exit l md :: rest, h, _, hcov =>
    unfold stmtsToBlocks at h
    cases hlookup : exitConts.lookup (some l) with
    | none => exact absurd hcov.1 (not_mem_coveringLabels_of_lookup_none exitConts l hlookup)
    | some t =>
      rw [hlookup] at h
      have ht : t ∈ k :: exitConts.map Prod.snd :=
        List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, List.mem_of_lookup_eq_some hlookup, rfl⟩)
      obtain ⟨hf, he⟩ := flushGoto_fwd _ t accum gen gen' entry blocks h
      exact ⟨hf.mono fun t' ht' => by rw [List.mem_singleton] at ht'; exact ht' ▸ ht,
        he.imp_right fun h : entry = t => h ▸ ht⟩
  | .block l body md :: rest, h, hnl, hcov =>
    obtain ⟨next, restBlocks, genRest, bodyEntry, bodyBlocks, genBody,
        accumEntry, accumBlocks, genFlush, hrestEq, hbodyEq, hflushEq,
        hgenEq, hentryEq, hshape⟩ :=
      blockDecompose' k gen gen' entry blocks accum l body md exitConts rest h
    subst hentryEq
    rw [Block.noLoops_cons, Bool.and_eq_true, Stmt.noLoops_block] at hnl
    obtain ⟨hR, hRe⟩ := stmtsToBlocks_fwd k rest exitConts [] gen genRest next restBlocks
      hrestEq hnl.2 hcov.2
    obtain ⟨hB, hBe⟩ := stmtsToBlocks_fwd next body ((some l, next) :: exitConts) [] genRest
      genBody bodyEntry bodyBlocks hbodyEq hnl.1
      (by simpa [Stmt.exitsCoveredByBlocks, coveringLabels] using hcov.1)
    obtain ⟨hA, hAe⟩ := flushGoto_fwd _ bodyEntry accum genBody genFlush accumEntry accumBlocks
      hflushEq
    have hBR : Fwd (bodyBlocks ++ restBlocks) (k :: exitConts.map Prod.snd) :=
      hB.append hR (fun t ht => by
        simp only [List.map_cons, List.mem_cons] at ht
        rcases ht with rfl | rfl | ht
        · exact hRe
        · exact hRe
        · exact .inr (List.mem_cons_of_mem _ ht)) fun _ h => h
    have hbl : bodyEntry ∈ (bodyBlocks ++ restBlocks).map Prod.fst ∨
        bodyEntry ∈ k :: exitConts.map Prod.snd := by
      simp only [List.map_cons, List.mem_cons] at hBe
      rcases hBe with h | rfl | rfl | h
      · exact .inl (by simp [h])
      · exact hRe.imp_left fun h => by simp [h]
      · exact hRe.imp_left fun h => by simp [h]
      · exact .inr (List.mem_cons_of_mem _ h)
    rcases hshape with ⟨_, hblocks⟩ | ⟨_, hblocks⟩
    · subst hblocks
      rw [List.append_assoc]
      refine ⟨hA.append hBR (fun t ht => by
        rw [List.mem_singleton] at ht; exact ht ▸ hbl) fun _ h => h, ?_⟩
      rcases hAe with h | rfl
      · exact .inl (by simp [h])
      · exact hbl.imp_left fun h => by
          rw [List.map_append, List.mem_append]; exact .inr h
    · subst hblocks
      have hL : Fwd [((l, { cmds := [], transfer := .goto bodyEntry }) :
          String × DetBlock String (Cmd P) P)] [bodyEntry] := fun i lb hi t ht => by
        rcases i with _ | i
        · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          simp only [DetTransferCmd.goto_eq_condGoto] at ht
          rcases mem_targets_condGoto ht with rfl | rfl <;> exact .inr (List.mem_singleton_self _)
        · simp at hi
      have hLBR := hL.append hBR (fun t ht => by
        rw [List.mem_singleton] at ht; exact ht ▸ hbl) fun _ h => h
      rw [List.append_assoc, List.append_assoc]
      refine ⟨hA.append (by simpa using hLBR) (fun t ht => by
        rw [List.mem_singleton] at ht; subst ht
        exact hbl.imp_left fun h => by
          rw [List.map_append, List.mem_append]; exact .inr h) fun _ h => h, ?_⟩
      rcases hAe with h | rfl
      · exact .inl (by simp [h])
      · exact hbl.imp_left fun h => by
          rw [List.map_append, List.mem_append, List.map_append, List.mem_append]
          exact .inr (.inr h)
  | .ite (.det c) t f md :: rest, h, hnl, hcov =>
    obtain ⟨next, current, thenEntry, elseEntry, restBlocks, thenBlocks, elseBlocks,
        accumBlocks, genRest, genCurrent, genThen, genElse, genFlush, accumEntry,
        hrestEq, hcurrent, hthenEq, helseEq, hflushEq, hgenEq, hentryEq, hblocksEq⟩ :=
      iteDecompose k gen gen' entry blocks accum c t f md exitConts rest h
    subst hentryEq hblocksEq
    obtain ⟨hA, hAe⟩ := flushCond_fwd _ current accum c thenEntry elseEntry genElse genFlush
      accumEntry accumBlocks (by simpa using hflushEq)
    rw [Block.noLoops_cons, Bool.and_eq_true, Stmt.noLoops_ite, Bool.and_eq_true] at hnl
    obtain ⟨hR, hRe⟩ := stmtsToBlocks_fwd k rest exitConts [] gen genRest next restBlocks
      hrestEq hnl.2 hcov.2
    obtain ⟨hT, hTe⟩ := stmtsToBlocks_fwd next t exitConts [] genCurrent genThen thenEntry
      thenBlocks hthenEq hnl.1.1 hcov.1.1
    obtain ⟨hF, hFe⟩ := stmtsToBlocks_fwd next f exitConts [] genThen genElse elseEntry
      elseBlocks helseEq hnl.1.2 hcov.1.2
    have hnext : ∀ u ∈ next :: exitConts.map Prod.snd,
        u ∈ restBlocks.map Prod.fst ∨ u ∈ k :: exitConts.map Prod.snd := fun u hu => by
      rcases List.mem_cons.1 hu with rfl | hu
      · exact hRe
      · exact .inr (List.mem_cons_of_mem _ hu)
    have hFR := hF.append hR hnext fun _ h => h
    have hTFR := hT.append hFR (fun u hu => (hnext u hu).imp_left fun h => by simp [h])
      fun _ h => h
    have hentries : ∀ u, (u ∈ thenBlocks.map Prod.fst ∨ u ∈ next :: exitConts.map Prod.snd) ∨
        (u ∈ elseBlocks.map Prod.fst ∨ u ∈ next :: exitConts.map Prod.snd) →
        u ∈ (thenBlocks ++ (elseBlocks ++ restBlocks)).map Prod.fst ∨
          u ∈ k :: exitConts.map Prod.snd := fun u hu => by
      rcases hu with (h | h) | (h | h)
      · exact .inl (by simp [h])
      · exact (hnext u h).imp_left fun h => by simp [h]
      · exact .inl (by simp [h])
      · exact (hnext u h).imp_left fun h => by simp [h]
    simp only [List.append_assoc]
    refine ⟨hA.append hTFR (fun u hu => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact hentries _ (.inl hTe)
      · exact hentries _ (.inr hFe)) fun _ h => h, .inl (by simp [hAe])⟩
  | .ite .nondet t f md :: rest, h, hnl, hcov =>
    obtain ⟨next, current, thenEntry, elseEntry, restBlocks, thenBlocks, elseBlocks,
        accumBlocks, genRest, genCurrent, genThen, genElse,
        hrestEq, hcurrent, hthenEq, helseEq, hflushEq, hblocksEq⟩ :=
      iteNondetDecompose k gen gen' entry blocks accum t f md exitConts rest h
    subst hblocksEq
    obtain ⟨hA, hAe⟩ := flushCond_fwd _ current _ _ thenEntry elseEntry _ gen' entry
      accumBlocks hflushEq
    rw [Block.noLoops_cons, Bool.and_eq_true, Stmt.noLoops_ite, Bool.and_eq_true] at hnl
    obtain ⟨hR, hRe⟩ := stmtsToBlocks_fwd k rest exitConts [] gen genRest next restBlocks
      hrestEq hnl.2 hcov.2
    obtain ⟨hT, hTe⟩ := stmtsToBlocks_fwd next t exitConts [] genCurrent genThen thenEntry
      thenBlocks hthenEq hnl.1.1 hcov.1.1
    obtain ⟨hF, hFe⟩ := stmtsToBlocks_fwd next f exitConts [] genThen genElse elseEntry
      elseBlocks helseEq hnl.1.2 hcov.1.2
    have hnext : ∀ u ∈ next :: exitConts.map Prod.snd,
        u ∈ restBlocks.map Prod.fst ∨ u ∈ k :: exitConts.map Prod.snd := fun u hu => by
      rcases List.mem_cons.1 hu with rfl | hu
      · exact hRe
      · exact .inr (List.mem_cons_of_mem _ hu)
    have hFR := hF.append hR hnext fun _ h => h
    have hTFR := hT.append hFR (fun u hu => (hnext u hu).imp_left fun h => by simp [h])
      fun _ h => h
    have hentries : ∀ u, (u ∈ thenBlocks.map Prod.fst ∨ u ∈ next :: exitConts.map Prod.snd) ∨
        (u ∈ elseBlocks.map Prod.fst ∨ u ∈ next :: exitConts.map Prod.snd) →
        u ∈ (thenBlocks ++ (elseBlocks ++ restBlocks)).map Prod.fst ∨
          u ∈ k :: exitConts.map Prod.snd := fun u hu => by
      rcases hu with (h | h) | (h | h)
      · exact .inl (by simp [h])
      · exact (hnext u h).imp_left fun h => by simp [h]
      · exact .inl (by simp [h])
      · exact (hnext u h).imp_left fun h => by simp [h]
    simp only [List.append_assoc]
    refine ⟨hA.append hTFR (fun u hu => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact hentries _ (.inl hTe)
      · exact hentries _ (.inr hFe)) fun _ h => h, .inl (by simp [hAe])⟩
  | .loop .. :: rest, _, hnl, _ =>
    rw [Block.noLoops_cons, Stmt.noLoops_loop] at hnl
    cases hnl
termination_by sizeOf statements

/-! ## Every name is declared once -/

/-- The names the blocks `B` declare, block by block. -/
@[expose] def blockDefs [HasFvars P] (B : DetBlocks String (Cmd P) P) : List P.Ident :=
  B.flatMap fun lb => Cmds.definedVars lb.2.cmds

omit [HasFvar P] [HasBoolOps P] [LawfulHasBool P] [HasIdent P] [HasInt P] [HasIntOps P] in
/-- The names a concatenation of block lists declares are those of the first list, then those of
    the second. -/
@[simp] private theorem blockDefs_append (B₁ B₂ : DetBlocks String (Cmd P) P) :
    blockDefs (B₁ ++ B₂) = blockDefs B₁ ++ blockDefs B₂ := by
  simp [blockDefs]

omit [HasFvar P] [HasFvars P] [HasBoolOps P] [LawfulHasBool P] [HasIdent P] [HasInt P]
  [HasIntOps P] in
/-- Two lists of names, each without duplicates, whose names come from disjoint sources (source
    names in `U₁`, `U₂` or generated names of `G₁`, `G₂`), have no duplicates together. -/
private theorem nodup_append_sources [DecidableEq P.Ident] {L₁ L₂ U₁ U₂ G₁ G₂ : List P.Ident}
    (h₁ : L₁.Nodup) (h₂ : L₂.Nodup)
    (hs₁ : ∀ y ∈ L₁, y ∈ U₁ ∨ y ∈ G₁) (hs₂ : ∀ y ∈ L₂, y ∈ U₂ ∨ y ∈ G₂)
    (hU : ∀ y ∈ U₁, ∀ z ∈ U₂, y ≠ z) (hG : ∀ y ∈ G₁, ∀ z ∈ G₂, y ≠ z)
    (hUG : ∀ y ∈ U₁, ∀ z ∈ G₂, y ≠ z) (hGU : ∀ y ∈ G₁, ∀ z ∈ U₂, y ≠ z) :
    (L₁ ++ L₂).Nodup :=
  List.nodup_append.2 ⟨h₁, h₂, fun y hy z hz => by
    rcases hs₁ y hy with h | h <;> rcases hs₂ z hz with h' | h'
    · exact hU y h z h'
    · exact hUG y h z h'
    · exact hGU y h z h'
    · exact hG y h z h'⟩

omit [HasFvar P] [LawfulHasBool P] [HasIdent P] [HasInt P] [HasIntOps P] in
/-- The flushed block declares the pending commands' names. -/
private theorem flush_defs (pfx k : String) (accum : List (Cmd P))
    (tr? : Option (DetTransferCmd String P))
    (gen gen' : StringGenState) (entry : String) (blocks : DetBlocks String (Cmd P) P)
    (h : flushCmds pfx accum tr? k gen = ((entry, blocks), gen')) :
    blockDefs blocks = Cmds.definedVars accum.reverse := by
  unfold flushCmds at h
  cases tr? with
  | none =>
    simp only at h
    split at h
    · rename_i hempty
      have haccum : accum = [] := List.isEmpty_iff.mp hempty
      simp only [pure, StateT.pure] at h
      injection h with hpair _
      injection hpair with _ hblocks
      subst hblocks haccum
      simp [blockDefs, Cmds.definedVars]
    · simp only [bind, StateT.bind, pure, StateT.pure, Id] at h
      injection h with hpair _
      injection hpair with _ hblocks
      subst hblocks
      simp [blockDefs]
  | some tr =>
    simp only [bind, StateT.bind, pure, StateT.pure, Id] at h
    injection h with hpair _
    injection hpair with _ hblocks
    subst hblocks
    simp [blockDefs]

/-- **Every name a lowered list declares is declared once**, and is a pending command's, one
    the list declares, or a generated one. -/
private abbrev DefsSpec [DecidableEq P.Ident] (k : String) (ss : List (Stmt P (Cmd P))) : Prop :=
  ∀ (exitConts : List (Option String × String)) (accum : List (Cmd P))
    (gen gen' : StringGenState) (entry : String) (blocks : DetBlocks String (Cmd P) P),
    stmtsToBlocks k ss exitConts accum gen = ((entry, blocks), gen') →
    StringGenState.WF gen → Block.noLoops ss = true →
    (Cmds.definedVars accum.reverse ++ Block.initVars ss).Nodup →
    (∀ y ∈ Cmds.definedVars accum.reverse ++ Block.initVars ss, NoS2U y) →
    (blockDefs blocks).Nodup ∧ ∀ y ∈ blockDefs blocks, y ∈ Cmds.definedVars accum.reverse ∨
      y ∈ Block.initVars ss ∨ y ∈ (genRange gen gen' : List P.Ident)

omit [HasFvar P] [HasFvars P] [HasBoolOps P] [LawfulHasBool P] [HasInt P] [HasIntOps P] in
/-- Four lists of declared names, each without duplicates and drawn from its own source names
    and generated range, have no duplicates together, when the source names have none and are
    not generated, and the ranges are disjoint. -/
private theorem four_nodup [DecidableEq P.Ident]
    {dA iT iF iR rA rT rF rR LA LT LF LR : List P.Ident}
    (hnd : (dA ++ ((iT ++ iF) ++ iR)).Nodup)
    (hns : ∀ y ∈ dA ++ ((iT ++ iF) ++ iR), NoS2U y)
    (hr : ∀ y, y ∈ rA ∨ y ∈ rT ∨ y ∈ rF ∨ y ∈ rR → ¬ NoS2U y)
    (dAT : ∀ y ∈ rA, y ∉ rT) (dAF : ∀ y ∈ rA, y ∉ rF) (dAR : ∀ y ∈ rA, y ∉ rR)
    (dTF : ∀ y ∈ rT, y ∉ rF) (dTR : ∀ y ∈ rT, y ∉ rR) (dFR : ∀ y ∈ rF, y ∉ rR)
    (hA : LA.Nodup) (hAs : ∀ y ∈ LA, y ∈ dA ∨ y ∈ rA)
    (hT : LT.Nodup) (hTs : ∀ y ∈ LT, y ∈ iT ∨ y ∈ rT)
    (hF : LF.Nodup) (hFs : ∀ y ∈ LF, y ∈ iF ∨ y ∈ rF)
    (hR : LR.Nodup) (hRs : ∀ y ∈ LR, y ∈ iR ∨ y ∈ rR) :
    (LA ++ LT ++ LF ++ LR).Nodup := by
  have hsrc : ∀ y ∈ LA ++ LT ++ LF ++ LR, (y ∈ dA ∨ y ∈ iT ∨ y ∈ iF ∨ y ∈ iR) ∨
      (y ∈ rA ∨ y ∈ rT ∨ y ∈ rF ∨ y ∈ rR) := fun y hy => by
    simp only [List.mem_append] at hy
    rcases hy with ((h | h) | h) | h
    · exact (hAs y h).imp .inl .inl
    · exact (hTs y h).imp (.inr ∘ .inl) (.inr ∘ .inl)
    · exact (hFs y h).imp (.inr ∘ .inr ∘ .inl) (.inr ∘ .inr ∘ .inl)
    · exact (hRs y h).imp (.inr ∘ .inr ∘ .inr) (.inr ∘ .inr ∘ .inr)
  simp only [List.nodup_append, List.mem_append] at hnd hns ⊢
  obtain ⟨hdA, ⟨⟨hiT, hiF, hTF⟩, hiR, hTFR⟩, hAx⟩ := hnd
  refine ⟨⟨⟨hA, hT, fun a ha b hb he => ?_⟩, hF, fun a ha b hb he => ?_⟩, hR,
    fun a ha b hb he => ?_⟩
  · subst he
    rcases hAs a ha with h | h <;> rcases hTs a hb with h' | h'
    · exact hAx a h a (.inl (.inl h')) rfl
    · exact hr a (.inr (.inl h')) (hns a (.inl h))
    · exact hr a (.inl h) (hns a (.inr (.inl (.inl h'))))
    · exact dAT a h h'
  · subst he
    rcases hFs a hb with h' | h'
    · rcases ha with ha | ha
      · rcases hAs a ha with h | h
        · exact hAx a h a (.inl (.inr h')) rfl
        · exact hr a (.inl h) (hns a (.inr (.inl (.inr h'))))
      · rcases hTs a ha with h | h
        · exact hTF a h a h' rfl
        · exact hr a (.inr (.inl h)) (hns a (.inr (.inl (.inr h'))))
    · rcases ha with ha | ha
      · rcases hAs a ha with h | h
        · exact hr a (.inr (.inr (.inl h'))) (hns a (.inl h))
        · exact dAF a h h'
      · rcases hTs a ha with h | h
        · exact hr a (.inr (.inr (.inl h'))) (hns a (.inr (.inl (.inl h))))
        · exact dTF a h h'
  · subst he
    rcases hRs a hb with h' | h'
    · rcases ha with (ha | ha) | ha
      · rcases hAs a ha with h | h
        · exact hAx a h a (.inr h') rfl
        · exact hr a (.inl h) (hns a (.inr (.inr h')))
      · rcases hTs a ha with h | h
        · exact hTFR a (.inl h) a h' rfl
        · exact hr a (.inr (.inl h)) (hns a (.inr (.inr h')))
      · rcases hFs a ha with h | h
        · exact hTFR a (.inr h) a h' rfl
        · exact hr a (.inr (.inr (.inl h))) (hns a (.inr (.inr h')))
    · rcases ha with (ha | ha) | ha
      · rcases hAs a ha with h | h
        · exact hr a (.inr (.inr (.inr h'))) (hns a (.inl h))
        · exact dAR a h h'
      · rcases hTs a ha with h | h
        · exact hr a (.inr (.inr (.inr h'))) (hns a (.inr (.inl (.inl h))))
        · exact dTR a h h'
      · rcases hFs a ha with h | h
        · exact hr a (.inr (.inr (.inr h'))) (hns a (.inr (.inl (.inr h))))
        · exact dFR a h h'

omit [LawfulHasBool P] in
/-- **Every name a lowered list declares is declared once** (`DefsSpec`). -/
private theorem stmtsToBlocks_defs [DecidableEq P.Ident] [LawfulHasIdent P] (k : String)
    (statements : List (Stmt P (Cmd P))) : DefsSpec (P := P) k statements := by
  intro exitConts accum gen gen' entry blocks h hwf hnl hnd hns
  match statements, h, hnl, hnd, hns with
  | [], h, _, hnd, _ =>
    unfold stmtsToBlocks at h
    rw [flush_defs _ _ _ _ _ _ _ _ h]
    exact ⟨by simpa [Block.initVars] using hnd, fun y hy => .inl hy⟩
  | .cmd c :: rest, h, hnl, hnd, hns =>
    unfold stmtsToBlocks at h
    have hpend : Cmds.definedVars (c :: accum).reverse ++ Block.initVars rest =
        Cmds.definedVars accum.reverse ++ Block.initVars (.cmd c :: rest) := by
      simp [List.reverse_cons, Cmds.definedVars_append, Cmds.definedVars,
        HasVarsImp.definedVars, Block.initVars, List.append_assoc]
    obtain ⟨h1, h2⟩ := stmtsToBlocks_defs k rest exitConts (c :: accum) gen gen' entry blocks h
      hwf (by rw [Block.noLoops_cons, Bool.and_eq_true] at hnl; exact hnl.2) (hpend ▸ hnd)
      (hpend ▸ hns)
    have hsplit : ∀ y, y ∈ Cmds.definedVars (c :: accum).reverse ∨ y ∈ Block.initVars rest →
        y ∈ Cmds.definedVars accum.reverse ∨ y ∈ Block.initVars (.cmd c :: rest) := fun y hy => by
      rw [← List.mem_append, hpend, List.mem_append] at hy; exact hy
    refine ⟨h1, fun y hy => ?_⟩
    rcases h2 y hy with h | h | h
    · exact (hsplit y (.inl h)).imp_right .inl
    · exact (hsplit y (.inr h)).imp_right .inl
    · exact .inr (.inr h)
  | .typeDecl tc md :: rest, h, hnl, hnd, hns =>
    unfold stmtsToBlocks at h
    obtain ⟨h1, h2⟩ := stmtsToBlocks_defs k rest exitConts accum gen gen' entry blocks h hwf
      (by rw [Block.noLoops_cons, Bool.and_eq_true] at hnl; exact hnl.2)
      (by simpa [Block.initVars] using hnd) (by simpa [Block.initVars] using hns)
    exact ⟨h1, fun y hy => by simpa [Block.initVars] using h2 y hy⟩
  | .exit l md :: rest, h, _, hnd, _ =>
    unfold stmtsToBlocks at h
    rw [flush_defs _ _ _ _ _ _ _ _ h]
    exact ⟨(List.nodup_append.1 hnd).1, fun y hy => .inl hy⟩
  | .block l body md :: rest, h, hnl, hnd, hns =>
    obtain ⟨next, restBlocks, genRest, bodyEntry, bodyBlocks, genBody,
        accumEntry, accumBlocks, genFlush, hrestEq, hbodyEq, hflushEq,
        hgenEq, hentryEq, hshape⟩ :=
      blockDecompose' k gen gen' entry blocks accum l body md exitConts rest h
    subst hgenEq
    rw [Block.noLoops_cons, Bool.and_eq_true, Stmt.noLoops_block] at hnl
    have hinitEq : Block.initVars (.block l body md :: rest) =
        Block.initVars body ++ Block.initVars rest := by
      simp [Block.initVars, Block.definedVars, Stmt.definedVars]
    rw [hinitEq] at hnd hns
    have hsR := stmtsToBlocks_genStep k rest exitConts [] gen genRest _ _ hrestEq
    have hsB := stmtsToBlocks_genStep next body _ [] genRest genBody _ _ hbodyEq
    have hsF := flushCmds_genStep blockFlushPrefix accum none bodyEntry genBody genFlush _ _
      hflushEq
    obtain ⟨hndA, hndBR, hdAB⟩ := List.nodup_append.1 hnd
    obtain ⟨hndB, hndR, hdBR⟩ := List.nodup_append.1 hndBR
    obtain ⟨hR1, hR2⟩ := stmtsToBlocks_defs k rest exitConts [] gen genRest next restBlocks
      hrestEq hwf hnl.2 (by simpa [Cmds.definedVars] using hndR)
      (fun y hy => hns y (by simp only [List.mem_append] at hy ⊢; simp_all [Cmds.definedVars]))
    obtain ⟨hB1, hB2⟩ := stmtsToBlocks_defs next body _ [] genRest genBody bodyEntry bodyBlocks
      hbodyEq (hsR.wf_mono hwf) hnl.1 (by simpa [Cmds.definedVars] using hndB)
      (fun y hy => hns y (by simp only [List.mem_append] at hy ⊢; simp_all [Cmds.definedVars]))
    have hA := flush_defs _ _ _ _ _ _ _ _ hflushEq
    have hR2' : ∀ y ∈ blockDefs restBlocks, y ∈ Block.initVars rest ∨
        y ∈ (genRange gen genRest : List P.Ident) := fun y hy => by
      simpa [Cmds.definedVars] using hR2 y hy
    have hB2' : ∀ y ∈ blockDefs bodyBlocks, y ∈ Block.initVars body ∨
        y ∈ (genRange genRest genBody : List P.Ident) := fun y hy => by
      simpa [Cmds.definedVars] using hB2 y hy
    have hnsA : ∀ y ∈ Cmds.definedVars accum.reverse, NoS2U y := fun y hy =>
      hns y (List.mem_append_left _ hy)
    have hnsB : ∀ y ∈ Block.initVars body, NoS2U y := fun y hy =>
      hns y (List.mem_append_right _ (List.mem_append_left _ hy))
    have hnsR : ∀ y ∈ Block.initVars rest, NoS2U y := fun y hy =>
      hns y (List.mem_append_right _ (List.mem_append_right _ hy))
    have hAB : (blockDefs accumBlocks ++ blockDefs bodyBlocks).Nodup :=
      nodup_append_sources (G₁ := []) (hA ▸ hndA) hB1 (fun y hy => .inl (hA ▸ hy)) hB2'
        (fun y hy z hz => hdAB y hy z (List.mem_append_left _ hz)) nofun
        (fun y hy z hz he => not_noS2U_of_mem_genRange hz (he ▸ hnsA y hy)) nofun
    have hABR : (blockDefs accumBlocks ++ blockDefs bodyBlocks ++ blockDefs restBlocks).Nodup :=
      nodup_append_sources hAB hR1
        (U₁ := Cmds.definedVars accum.reverse ++ Block.initVars body)
        (G₁ := genRange genRest genBody)
        (fun y hy => by
          rcases List.mem_append.1 hy with h | h
          · exact .inl (List.mem_append_left _ (hA ▸ h))
          · exact (hB2' y h).imp_left (List.mem_append_right _)) hR2'
        (fun y hy z hz => by
          rcases List.mem_append.1 hy with h | h
          · exact hdAB y h z (List.mem_append_right _ hz)
          · exact hdBR y h z hz)
        (fun y hy z hz he => genRange_disjoint (fun _ h => h) (he ▸ hz) hy)
        (fun y hy z hz he => by
          rcases List.mem_append.1 hy with h | h
          · exact not_noS2U_of_mem_genRange hz (he ▸ hnsA y h)
          · exact not_noS2U_of_mem_genRange hz (he ▸ hnsB y h))
        (fun y hy z hz he => not_noS2U_of_mem_genRange hy (he ▸ hnsR z hz))
    have hmem : ∀ y ∈ blockDefs accumBlocks ++ blockDefs bodyBlocks ++ blockDefs restBlocks,
        y ∈ Cmds.definedVars accum.reverse ∨ y ∈ Block.initVars body ++ Block.initVars rest ∨
          y ∈ (genRange gen genFlush : List P.Ident) := fun y hy => by
      simp only [List.mem_append] at hy
      rcases hy with (h | h) | h
      · exact .inl (hA ▸ h)
      · rcases hB2' y h with h | h
        · exact .inr (.inl (List.mem_append_left _ h))
        · exact .inr (.inr (genRange_mono hsR.subset (fun _ h => hsF.subset h) h))
      · rcases hR2' y h with h | h
        · exact .inr (.inl (List.mem_append_right _ h))
        · exact .inr (.inr (genRange_mono (fun _ h => h)
            (fun _ h => hsF.subset (hsB.subset h)) h))
    rcases hshape with ⟨_, hblocks⟩ | ⟨_, hblocks⟩
    · subst hblocks
      simp only [blockDefs_append]
      exact ⟨hABR, hmem⟩
    · subst hblocks
      have hL : blockDefs [((l, { cmds := [], transfer := .goto bodyEntry }) :
          String × DetBlock String (Cmd P) P)] = [] := by simp [blockDefs, Cmds.definedVars]
      simp only [blockDefs_append, hL, List.append_nil]
      exact ⟨hABR, hmem⟩
  | .ite (.det g) t f md :: rest, h, hnl, hnd, hns =>
    obtain ⟨next, current, thenEntry, elseEntry, restBlocks, thenBlocks, elseBlocks,
        accumBlocks, genRest, genCurrent, genThen, genElse, genFlush, accumEntry,
        hrestEq, hcurrent, hthenEq, helseEq, hflushEq, hgenEq, hentryEq, hblocksEq⟩ :=
      iteDecompose k gen gen' entry blocks accum g t f md exitConts rest h
    subst hgenEq hblocksEq
    rw [Block.noLoops_cons, Bool.and_eq_true, Stmt.noLoops_ite, Bool.and_eq_true] at hnl
    have hinitEq : Block.initVars (.ite (.det g) t f md :: rest) =
        (Block.initVars t ++ Block.initVars f) ++ Block.initVars rest := by
      simp [Block.initVars, Block.definedVars, Stmt.definedVars]
    rw [hinitEq] at hnd hns
    have hsR := stmtsToBlocks_genStep k rest exitConts [] gen genRest _ _ hrestEq
    have hsC : StringGenState.GenStep genRest genCurrent := by
      rw [show genCurrent = (StringGenState.gen iteLabelPrefix genRest).2 by rw [hcurrent]]
      exact StringGenState.GenStep.of_gen _ _
    have hsT := stmtsToBlocks_genStep next t exitConts [] genCurrent genThen _ _ hthenEq
    have hsE := stmtsToBlocks_genStep next f exitConts [] genThen genElse _ _ helseEq
    have hwfC := hsC.wf_mono (hsR.wf_mono hwf)
    have hwfT := hsT.wf_mono hwfC
    obtain ⟨-, hndTFR, -⟩ := List.nodup_append.1 hnd
    obtain ⟨hndTF, hndR, -⟩ := List.nodup_append.1 hndTFR
    obtain ⟨hndT, hndF, -⟩ := List.nodup_append.1 hndTF
    have hsub : ∀ {l : List P.Ident}, (∀ y ∈ l, y ∈ Cmds.definedVars accum.reverse ++
        ((Block.initVars t ++ Block.initVars f) ++ Block.initVars rest)) →
        ∀ y ∈ Cmds.definedVars ([] : List (Cmd P)).reverse ++ l, NoS2U y :=
      fun hl y hy => hns y (hl y (by simpa [Cmds.definedVars] using hy))
    obtain ⟨hR1, hR2⟩ := stmtsToBlocks_defs k rest exitConts [] gen genRest next restBlocks
      hrestEq hwf hnl.2 (by simpa [Cmds.definedVars] using hndR) (hsub fun y hy => by simp [hy])
    obtain ⟨hT1, hT2⟩ := stmtsToBlocks_defs next t exitConts [] genCurrent genThen thenEntry
      thenBlocks hthenEq hwfC hnl.1.1 (by simpa [Cmds.definedVars] using hndT)
      (hsub fun y hy => by simp [hy])
    obtain ⟨hF1, hF2⟩ := stmtsToBlocks_defs next f exitConts [] genThen genElse elseEntry
      elseBlocks helseEq hwfT hnl.1.2 (by simpa [Cmds.definedVars] using hndF)
      (hsub fun y hy => by simp [hy])
    have hnil : ∀ {l r : List P.Ident} {y : P.Ident},
        y ∈ Cmds.definedVars ([] : List (Cmd P)).reverse ∨ y ∈ l ∨ y ∈ r → y ∈ l ∨ y ∈ r :=
      fun h => by simpa [Cmds.definedVars] using h
    have hsCR : ∀ y ∈ (genRange gen genRest : List P.Ident),
        y ∉ (genRange genCurrent genThen : List P.Ident) :=
      fun y h h' => genRange_disjoint hsC.subset h h'
    have hsFR : ∀ y ∈ (genRange gen genRest : List P.Ident),
        y ∉ (genRange genThen genElse : List P.Ident) :=
      fun y h h' => genRange_disjoint (fun _ h => hsT.subset (hsC.subset h)) h h'
    have hsTF : ∀ y ∈ (genRange genCurrent genThen : List P.Ident),
        y ∉ (genRange genThen genElse : List P.Ident) :=
      fun y h h' => genRange_disjoint (fun _ h => h) h h'
    have hsF := flushCmds_genStep iteFlushPrefix accum _ current genElse genFlush _ _ hflushEq
    have hA := flush_defs _ _ _ _ _ _ _ _ hflushEq
    simp only [blockDefs_append]
    refine ⟨four_nodup (rA := []) hnd hns (fun y hy => by
        rcases hy with h | h | h | h
        · cases h
        · exact not_noS2U_of_mem_genRange h
        · exact not_noS2U_of_mem_genRange h
        · exact not_noS2U_of_mem_genRange h) nofun nofun nofun hsTF (fun y h h' => hsCR y h' h)
        (fun y h h' => hsFR y h' h) (hA ▸ (List.nodup_append.1 hnd).1)
        (fun y hy => .inl (hA ▸ hy)) hT1 (fun y hy => hnil (hT2 y hy)) hF1
        (fun y hy => hnil (hF2 y hy)) hR1 (fun y hy => hnil (hR2 y hy)), fun y hy => ?_⟩
    rw [hinitEq]
    simp only [List.mem_append] at hy ⊢
    rcases hy with ((h | h) | h) | h
    · exact .inl (hA ▸ h)
    · rcases hnil (hT2 y h) with h | h
      · exact .inr (.inl (.inl (.inl h)))
      · exact .inr (.inr (genRange_mono (fun _ h => hsC.subset (hsR.subset h))
          (fun _ h => hsF.subset (hsE.subset h)) h))
    · rcases hnil (hF2 y h) with h | h
      · exact .inr (.inl (.inl (.inr h)))
      · exact .inr (.inr (genRange_mono (fun _ h => hsT.subset (hsC.subset (hsR.subset h)))
          (fun _ h => hsF.subset h) h))
    · rcases hnil (hR2 y h) with h | h
      · exact .inr (.inl (.inr h))
      · exact .inr (.inr (genRange_mono (fun _ h => h)
          (fun _ h => hsF.subset (hsE.subset (hsT.subset (hsC.subset h)))) h))
  | .ite .nondet t f md :: rest, h, hnl, hnd, hns =>
    obtain ⟨next, current, thenEntry, elseEntry, restBlocks, thenBlocks, elseBlocks,
        accumBlocks, genRest, genCurrent, genThen, genElse,
        hrestEq, hcurrent, hthenEq, helseEq, hflushEq, hblocksEq⟩ :=
      iteNondetDecompose k gen gen' entry blocks accum t f md exitConts rest h
    subst hblocksEq
    rw [Block.noLoops_cons, Bool.and_eq_true, Stmt.noLoops_ite, Bool.and_eq_true] at hnl
    have hinitEq : Block.initVars (.ite .nondet t f md :: rest) =
        (Block.initVars t ++ Block.initVars f) ++ Block.initVars rest := by
      simp [Block.initVars, Block.definedVars, Stmt.definedVars]
    rw [hinitEq] at hnd hns
    have hsR := stmtsToBlocks_genStep k rest exitConts [] gen genRest _ _ hrestEq
    have hsC : StringGenState.GenStep genRest genCurrent := by
      rw [show genCurrent = (StringGenState.gen iteLabelPrefix genRest).2 by rw [hcurrent]]
      exact StringGenState.GenStep.of_gen _ _
    have hsT := stmtsToBlocks_genStep next t exitConts [] genCurrent genThen _ _ hthenEq
    have hsE := stmtsToBlocks_genStep next f exitConts [] genThen genElse _ _ helseEq
    have hwfC := hsC.wf_mono (hsR.wf_mono hwf)
    have hwfT := hsT.wf_mono hwfC
    obtain ⟨-, hndTFR, -⟩ := List.nodup_append.1 hnd
    obtain ⟨hndTF, hndR, -⟩ := List.nodup_append.1 hndTFR
    obtain ⟨hndT, hndF, -⟩ := List.nodup_append.1 hndTF
    have hsub : ∀ {l : List P.Ident}, (∀ y ∈ l, y ∈ Cmds.definedVars accum.reverse ++
        ((Block.initVars t ++ Block.initVars f) ++ Block.initVars rest)) →
        ∀ y ∈ Cmds.definedVars ([] : List (Cmd P)).reverse ++ l, NoS2U y :=
      fun hl y hy => hns y (hl y (by simpa [Cmds.definedVars] using hy))
    obtain ⟨hR1, hR2⟩ := stmtsToBlocks_defs k rest exitConts [] gen genRest next restBlocks
      hrestEq hwf hnl.2 (by simpa [Cmds.definedVars] using hndR) (hsub fun y hy => by simp [hy])
    obtain ⟨hT1, hT2⟩ := stmtsToBlocks_defs next t exitConts [] genCurrent genThen thenEntry
      thenBlocks hthenEq hwfC hnl.1.1 (by simpa [Cmds.definedVars] using hndT)
      (hsub fun y hy => by simp [hy])
    obtain ⟨hF1, hF2⟩ := stmtsToBlocks_defs next f exitConts [] genThen genElse elseEntry
      elseBlocks helseEq hwfT hnl.1.2 (by simpa [Cmds.definedVars] using hndF)
      (hsub fun y hy => by simp [hy])
    have hnil : ∀ {l r : List P.Ident} {y : P.Ident},
        y ∈ Cmds.definedVars ([] : List (Cmd P)).reverse ∨ y ∈ l ∨ y ∈ r → y ∈ l ∨ y ∈ r :=
      fun h => by simpa [Cmds.definedVars] using h
    have hsCR : ∀ y ∈ (genRange gen genRest : List P.Ident),
        y ∉ (genRange genCurrent genThen : List P.Ident) :=
      fun y h h' => genRange_disjoint hsC.subset h h'
    have hsFR : ∀ y ∈ (genRange gen genRest : List P.Ident),
        y ∉ (genRange genThen genElse : List P.Ident) :=
      fun y h h' => genRange_disjoint (fun _ h => hsT.subset (hsC.subset h)) h h'
    have hsTF : ∀ y ∈ (genRange genCurrent genThen : List P.Ident),
        y ∉ (genRange genThen genElse : List P.Ident) :=
      fun y h h' => genRange_disjoint (fun _ h => h) h h'
    have hwfE := hsE.wf_mono hwfT
    have hsN := StringGenState.GenStep.of_gen nondetItePrefix genElse
    have hsF := flushCmds_genStep iteFlushPrefix _ _ current _ gen' _ _ hflushEq
    have hA := flush_defs _ _ _ _ _ _ _ _ hflushEq
    let x := HasIdent.ident (P := P) (StringGenState.gen nondetItePrefix genElse).1
    have hxR : x ∈ (genRange genElse (StringGenState.gen nondetItePrefix genElse).2 :
        List P.Ident) :=
      mem_genRange.2 ⟨_, by rw [StringGenState.stringGens_gen]; exact List.mem_cons_self,
        StringGenState.stringGens_gen_not_in _ _ hwfE, s2u_isPrefixOf_nondetIte genElse, rfl⟩
    have hAeq : blockDefs accumBlocks = x :: Cmds.definedVars accum.reverse := by
      rw [hA]; simp [Cmds.definedVars, HasInit.init, Cmd.definedVars, x]
    simp only [blockDefs_append]
    have hdA : (Cmds.definedVars accum.reverse).Nodup := (List.nodup_append.1 hnd).1
    refine ⟨four_nodup (rA := genRange genElse (StringGenState.gen nondetItePrefix genElse).2)
        hnd hns (fun y hy => by
          rcases hy with h | h | h | h <;> exact not_noS2U_of_mem_genRange h)
        (fun y h h' => genRange_disjoint (fun _ h => hsE.subset h) h' h)
        (fun y h h' => genRange_disjoint (fun _ h => h) h' h)
        (fun y h h' => genRange_disjoint (fun _ h => hsE.subset (hsT.subset (hsC.subset h)))
          h' h)
        hsTF (fun y h h' => hsCR y h' h) (fun y h h' => hsFR y h' h)
        (hAeq ▸ List.nodup_cons.2 ⟨fun h => not_noS2U_of_mem_genRange hxR
          (hns x (List.mem_append_left _ h)), hdA⟩)
        (fun y hy => by
          rw [hAeq, List.mem_cons] at hy
          rcases hy with rfl | h
          · exact .inr hxR
          · exact .inl h)
        hT1 (fun y hy => hnil (hT2 y hy)) hF1
        (fun y hy => hnil (hF2 y hy)) hR1 (fun y hy => hnil (hR2 y hy)), fun y hy => ?_⟩
    rw [hinitEq]
    simp only [List.mem_append] at hy ⊢
    rcases hy with ((h | h) | h) | h
    · rw [hAeq, List.mem_cons] at h
      rcases h with rfl | h
      · exact .inr (.inr (genRange_mono (fun _ h => hsE.subset (hsT.subset (hsC.subset
          (hsR.subset h)))) (fun _ h => hsF.subset h) hxR))
      · exact .inl h
    · rcases hnil (hT2 y h) with h | h
      · exact .inr (.inl (.inl (.inl h)))
      · exact .inr (.inr (genRange_mono (fun _ h => hsC.subset (hsR.subset h))
          (fun _ h => hsF.subset (hsN.subset (hsE.subset h))) h))
    · rcases hnil (hF2 y h) with h | h
      · exact .inr (.inl (.inl (.inr h)))
      · exact .inr (.inr (genRange_mono (fun _ h => hsT.subset (hsC.subset (hsR.subset h)))
          (fun _ h => hsF.subset (hsN.subset h)) h))
    · rcases hnil (hR2 y h) with h | h
      · exact .inr (.inl (.inr h))
      · exact .inr (.inr (genRange_mono (fun _ h => h)
          (fun _ h => hsF.subset (hsN.subset (hsE.subset (hsT.subset (hsC.subset h))))) h))
  | .loop .. :: rest, _, hnl, _, _ =>
    rw [Block.noLoops_cons, Stmt.noLoops_loop] at hnl
    cases hnl
termination_by sizeOf statements

/-- **The structure of the lowering of a loop-free list.**  For a loop-free list with covered
    exits, distinct user labels of no generated shape, unique declarations of names not under
    the reserved prefix, and reads in scope from the names `D`: the CFG `stmtsToCFG ss` has
    distinct labels; a scope assignment `In` with the entry's scope in `D` makes every block
    fine (`BlockOK`); every edge goes to a later block (`Fwd … []`); and no name is declared
    twice across its blocks. -/
theorem stmtsToCFG_structure [DecidableEq P.Ident] [LawfulHasIdent P] [LawfulHasFvars P]
    (ss : List (Stmt P (Cmd P))) (hnl : Block.noLoops ss = true)
    (hcov : Block.exitsCoveredByBlocks [] ss) (hlab : Block.userLabelsShapeNodup ss)
    (huniq : Block.uniqueInits ss) (hns : ∀ y ∈ Block.initVars ss, NoS2U y)
    (D : P.Ident → Prop) (hsr : ScopedReads D ss) :
    ((stmtsToCFG ss).blocks.map Prod.fst).Nodup ∧
    (∃ In : String → P.Ident → Prop, (∀ x, In (stmtsToCFG ss).entry x → D x) ∧
      ∀ lb ∈ (stmtsToCFG ss).blocks, BlockOK (In lb.1) lb.2 In) ∧
    Fwd (stmtsToCFG ss).blocks [] ∧ (blockDefs (stmtsToCFG ss).blocks).Nodup := by
  have hnd := stmtsToCFG_nodup_keys ss (Block.userLabelsDisjoint_of_shapeNodup ss hlab)
  let lend := (StringGenState.gen endPrefix StringGenState.emp).1
  let gen0 := (StringGenState.gen endPrefix StringGenState.emp).2
  let r := stmtsToBlocks lend ss ([] : List (Option String × String)) ([] : List (Cmd P)) gen0
  let bend : String × DetBlock String (Cmd P) P :=
    (lend, { cmds := [], transfer := .finish .empty })
  have hcfg : stmtsToCFG ss = { entry := r.1.1, blocks := r.1.2 ++ [bend] } := by
    simp [stmtsToCFG, stmtsToCFGM]; rfl
  have hr : stmtsToBlocks lend ss [] [] gen0 = ((r.1.1, r.1.2), r.2) := rfl
  have hwf0 : StringGenState.WF gen0 := StringGenState.WFMono StringGenState.wf_emp rfl
  rw [hcfg] at hnd ⊢
  refine ⟨hnd, ?_, ?_, ?_⟩
  · obtain ⟨M, hM, hok⟩ := stmtsToBlocks_scopes lend ss [] [] gen0 r.2 r.1.1 r.1.2 hr hnl
      (by simpa [coveringLabels] using hcov) D (fun i c h => by simp at h)
      (hsr.mono fun _ h => .inl h)
    let M' := M ++ [(lend, fun _ => False)]
    have hM' : M'.map Prod.fst = (r.1.2 ++ [bend]).map Prod.fst := by simp [M', hM, bend]
    let In : String → P.Ident → Prop := fun l => (M'.lookup l).getD fun _ => False
    have hIn : ∀ p ∈ M', In p.1 = p.2 := fun p hp => by
      simp only [In, List.lookup_of_mem_nodup M' (hM' ▸ hnd) p.1 p.2 hp, Option.getD_some]
    obtain ⟨hent, hblk⟩ := hok In (fun p hp => hIn p (List.mem_append_left _ hp))
      (fun x hx => by
        have hl : In lend = fun _ => False :=
          hIn (lend, fun _ => False) (List.mem_append_right _ List.mem_cons_self)
        rw [hl] at hx; exact hx.elim) (fun _ _ h => by simp at h)
    refine ⟨In, hent, fun lb hlb => ?_⟩
    rcases List.mem_append.1 hlb with h | h
    · exact hblk lb h
    · rw [List.mem_singleton] at h; subst h
      refine ⟨fun i c h => ?_, fun _ _ _ _ h => ?_, fun t ht => ?_⟩
      · simp [bend] at h
      · simp [bend] at h
      · simp [bend, DetTransferCmd.targets] at ht
  · obtain ⟨hf, -⟩ := stmtsToBlocks_fwd lend ss [] [] gen0 r.2 r.1.1 r.1.2 hr hnl
      (by simpa [coveringLabels] using hcov)
    refine hf.append (oY := []) (fun i lb hi t ht => ?_) (fun t ht => .inl ?_) nofun
    · rcases i with _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi; simp [bend, DetTransferCmd.targets] at ht
      · simp at hi
    · simp only [List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
      simp [ht, bend]
  · obtain ⟨hd, -⟩ := stmtsToBlocks_defs lend ss [] [] gen0 r.2 r.1.1 r.1.2 hr hwf0 hnl
      (by simpa [Cmds.definedVars, Block.uniqueInits] using huniq)
      (fun y hy => hns y (by simpa [Cmds.definedVars] using hy))
    simpa [blockDefs, Cmds.definedVars, bend] using hd

end S2UTrace
end StructuredToUnstructuredCorrect
