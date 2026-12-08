/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.StructuredToUnstructuredCorrect
import all Strata.Transform.StructuredToUnstructuredCorrect
import all Strata.Transform.StructuredToUnstructured
import all Strata.DL.Imperative.Cmd
import all Strata.DL.Imperative.StmtProps
import Strata.DL.Util.Nodup

/-! # Structured-to-CFG lowering with nondeterministic conditionals

`Imperative.stmtsToCFG` lowers a nondeterministic `ite` to a block that declares a fresh
Boolean variable, unconstrained, and branches on it. This file extends the trace simulation of
`Imperative.StructuredToUnstructured.overapproximatesTraces` (which assumes
`Block.noNondetGuards`) to loop-free statement lists with nondeterministic conditionals: every
run of the source is matched by a run of the CFG, the declared guard variable taking the value
of the branch the source takes.

Loops are excluded. The guard variable of a nondeterministic `ite` in a loop body would be
declared again on the second iteration, where the CFG (which does not leave scopes) still
holds it, so the CFG run would stop there while the source continues.

The simulation reuses the generic one (`S2UTrace`), carrying, besides the names the source
declares later, the generated names a nondeterministic `ite` may still declare (`genRange`).

Key theorem: `Imperative.StructuredToUnstructured.overapproximatesTraces_nondet`. -/

public section

namespace StructuredToUnstructuredCorrect
namespace S2UTrace

open Imperative Imperative.Specification Imperative.StructuredToUnstructured

variable {P : PureExpr}

/-- A name that is not under the prefix `s2uPrefix` reserved for the lowering's generated
    names. -/
@[expose] def NoS2U [HasIdent P] (y : P.Ident) : Prop :=
  ∀ s, y = HasIdent.ident s → s2uPrefix.toList.isPrefixOf s.toList = false

/-- The names under `s2uPrefix` generated between the generator states `gen` and `gen'`. -/
@[expose] def genRange [HasIdent P] (gen gen' : StringGenState) : List P.Ident :=
  ((StringGenState.stringGens gen').filter fun s =>
    !(StringGenState.stringGens gen).contains s && s2uPrefix.toList.isPrefixOf s.toList).map
    HasIdent.ident

/-- A generated name between `gen` and `gen'`, as a string. -/
private theorem mem_genRange [HasIdent P] {gen gen' : StringGenState} {y : P.Ident} :
    y ∈ (genRange gen gen' : List P.Ident) ↔ ∃ s, s ∈ StringGenState.stringGens gen' ∧
      s ∉ StringGenState.stringGens gen ∧ s2uPrefix.toList.isPrefixOf s.toList = true ∧
      y = HasIdent.ident s := by
  simp only [genRange, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not]
  constructor
  · rintro ⟨s, ⟨hs, hn, hp⟩, rfl⟩; exact ⟨s, hs, hn, hp, rfl⟩
  · rintro ⟨s, hs, hn, hp, rfl⟩; exact ⟨s, ⟨hs, hn, hp⟩, rfl⟩

/-- A generated name is under the reserved prefix. -/
private theorem not_noS2U_of_mem_genRange [HasIdent P] {gen gen' : StringGenState}
    {y : P.Ident} (h : y ∈ (genRange gen gen' : List P.Ident)) : ¬ NoS2U y := fun hn => by
  obtain ⟨s, -, -, hp, rfl⟩ := mem_genRange.1 h
  simp [hn s rfl] at hp

/-- The generated names of a range are among those of a range around it. -/
private theorem genRange_mono [HasIdent P] {a b c d : StringGenState}
    (hab : StringGenState.stringGens a ⊆ StringGenState.stringGens b)
    (hcd : StringGenState.stringGens c ⊆ StringGenState.stringGens d) {y : P.Ident}
    (h : y ∈ (genRange b c : List P.Ident)) : y ∈ (genRange a d : List P.Ident) := by
  obtain ⟨s, hs, hn, hp, rfl⟩ := mem_genRange.1 h
  exact mem_genRange.2 ⟨s, hcd hs, fun h' => hn (hab h'), hp, rfl⟩

/-- Ranges generated one after the other share no name. -/
private theorem genRange_disjoint [HasIdent P] [LawfulHasIdent P] {a b b' c : StringGenState}
    (hb : StringGenState.stringGens b ⊆ StringGenState.stringGens b') {y : P.Ident}
    (h₁ : y ∈ (genRange a b : List P.Ident)) (h₂ : y ∈ (genRange b' c : List P.Ident)) :
    False := by
  obtain ⟨s, hs, -, -, rfl⟩ := mem_genRange.1 h₁
  obtain ⟨s', -, hn, -, he⟩ := mem_genRange.1 h₂
  exact hn (LawfulHasIdent.ident_inj he ▸ hb hs)

/-- Source names (not under the reserved prefix) without duplicates, followed by generated
    names with their duplicates erased, have no duplicates. -/
private theorem nodup_append_eraseDups [HasIdent P] [DecidableEq P.Ident] {U G : List P.Ident}
    (hU : U.Nodup) (hUs : ∀ y ∈ U, NoS2U y) (hG : ∀ y ∈ G, ¬ NoS2U y) :
    (U ++ G.eraseDups).Nodup :=
  List.nodup_append.2 ⟨hU, eraseDups_Nodup _, fun a ha b hb hab =>
    hG b (List.mem_eraseDups.1 hb) (hab ▸ hUs a ha)⟩

/-- `TraceSim` is monotone in its relation of final environments. -/
private theorem TraceSim.mono [HasFvar P] [HasFvars P] [HasBoolOps P]
    {R R' : Env P → Env P → Prop}
    {terminalTarget : Env P → CFGConfig String (Cmd P) P}
    {exitingTarget : String → Env P → CFGConfig String (Cmd P) P}
    {source : Config P (Cmd P)} {target : CFGConfig String (Cmd P) P}
    (hR : ∀ s t, R s t → R' s t) (h : TraceSim R terminalTarget exitingTarget source target) :
    TraceSim R' terminalTarget exitingTarget source target :=
  ⟨h.simulate, fun hr => (h.terminal hr).imp fun _ => .imp fun _ ⟨a, b, c⟩ => ⟨a, hR _ _ b, c⟩,
    fun hr => (h.exiting hr).imp fun _ => .imp fun _ ⟨a, b, c⟩ => ⟨a, hR _ _ b, c⟩⟩

/-- The generated names still to be kept undefined, without duplicates: those of the range
    `gen`–`gen'` and the outer ones `gkeep`. -/
private abbrev genKeep [HasIdent P] [DecidableEq P.Ident] (gen gen' : StringGenState)
    (gkeep : List P.Ident) : List P.Ident :=
  (genRange gen gen' ++ gkeep).eraseDups

/-- **The simulation of `stmtsToBlocks` on a loop-free list with nondeterministic `ite`s.**
    As `StmtsTraceSpec`, for a list without loops, whose names declared or written (with those
    of the pending commands `accum`) are not under the reserved prefix; the target store also
    leaves undefined the generated names of the range `gen`–`gen'` and the outer generated
    names `gkeep`, which lie outside that range. -/
private abbrev NStmtsTraceSpec
    [HasFvar P] [HasFvars P] [HasBoolOps P] [HasIdent P] [HasInt P] [HasIntOps P]
    [DecidableEq P.Ident] [HasOps P] [LawfulHasFvar P] [LawfulHasIdent P] [LawfulHasVal P]
    (continuation : String) (statements : List (Stmt P (Cmd P))) : Prop :=
  ∀ (exitConts : List (Option String × String))
    (accum : List (Cmd P)) (gen gen' : StringGenState)
    (entry : String) (blocks : DetBlocks String (Cmd P) P),
    stmtsToBlocks continuation statements exitConts accum gen = ((entry, blocks), gen') →
    StringGenState.WF gen →
    Block.noLoops statements = true →
    Block.uniqueInits statements →
    Block.exitsCoveredByBlocks (coveringLabels exitConts) statements →
    ∀ (keep gkeep : List P.Ident),
      (pendingInits accum statements ++ keep).Nodup →
      (∀ y ∈ pendingInits accum statements ++ keep, NoS2U y) →
      (∀ c ∈ accum, ∀ y ∈ Cmd.modifiedVars c, NoS2U y) →
      (∀ y ∈ Block.modifiedVars statements, NoS2U y) →
      (∀ y ∈ gkeep, ¬ NoS2U y) →
      (∀ y ∈ gkeep, y ∉ (genRange gen gen' : List P.Ident)) →
      ∀ (source target : Env P),
        EnvRel (pendingInits accum statements ++ keep ++ (genRange gen gen' ++ gkeep))
          source target →
        ∀ (cfg : CFG String (DetBlock String (Cmd P) P)),
          (∀ block ∈ blocks, block ∈ cfg.blocks) →
          (cfg.blocks.map Prod.fst).Nodup →
          TraceSim (EnvRel (keep ++ gkeep))
            (fun env => .atBlock cfg continuation env)
            (fun label env => .atBlock cfg (exitDest continuation exitConts label) env)
            (.stmts (sourceCode accum statements) source)
            (.atBlock cfg entry target)

/-- A name kept undefined after a list is kept undefined during it. -/
private theorem mem_keep_genKeep [HasIdent P] [DecidableEq P.Ident] {keep gkeep : List P.Ident}
    {gen gen' : StringGenState} {y : P.Ident} (hy : y ∈ keep ++ gkeep) :
    y ∈ keep ++ genKeep gen gen' gkeep := by
  simp only [genKeep, List.mem_append, List.mem_eraseDups] at hy ⊢
  rcases hy with h | h
  · exact .inl h
  · exact .inr (.inr h)

/-- The rest of a loop-free list is loop-free. -/
private theorem noLoops_tail {s : Stmt P (Cmd P)} {ss : List (Stmt P (Cmd P))}
    (h : Block.noLoops (s :: ss) = true) : Block.noLoops ss = true := by
  rw [Block.noLoops_cons, Bool.and_eq_true] at h; exact h.2

/-- The head of a loop-free list is loop-free. -/
private theorem noLoops_head {s : Stmt P (Cmd P)} {ss : List (Stmt P (Cmd P))}
    (h : Block.noLoops (s :: ss) = true) : Stmt.noLoops s = true := by
  rw [Block.noLoops_cons, Bool.and_eq_true] at h; exact h.1

/-- `deterministicIteSim` with a target condition `condition'` that takes, in the target
    environment, every value `condition` takes in the source one. -/
private theorem iteSimWith [HasFvar P] [HasFvars P] [HasBoolOps P]
    (cfg : CFG String (DetBlock String (Cmd P) P))
    (current thenLabel elseLabel : String) (condition condition' : P.Expr)
    (thenBranch elseBranch : List (Stmt P (Cmd P))) (metadata : MetaData P)
    (source target : Env P)
    (htransfer : ∀ v, P.eval source.factory source.store condition = some v →
      P.eval target.factory target.store condition' = some v)
    (hfactory : target.factory = source.factory)
    {OutRel ThenRel ElseRel : Env P → Env P → Prop}
    {terminalTarget : Env P → CFGConfig String (Cmd P) P}
    {exitingTarget : String → Env P → CFGConfig String (Cmd P) P}
    (thenSim : TraceSim ThenRel terminalTarget exitingTarget
      (.stmts thenBranch source) (.atBlock cfg thenLabel target))
    (elseSim : TraceSim ElseRel terminalTarget exitingTarget
      (.stmts elseBranch source) (.atBlock cfg elseLabel target))
    (thenProject : ∀ sourceInner targetInner, ThenRel sourceInner targetInner →
      OutRel { sourceInner with store := projectStore source.store sourceInner.store } targetInner)
    (elseProject : ∀ sourceInner targetInner, ElseRel sourceInner targetInner →
      OutRel { sourceInner with store := projectStore source.store sourceInner.store }
        targetInner) :
    TraceSim OutRel terminalTarget exitingTarget
      (.stmt (.ite (.det condition) thenBranch elseBranch metadata) source)
      (.inBlock cfg current [] (.condGoto condition' thenLabel elseLabel .empty) target) := by
  have thenBlock (hguard : P.eval source.factory source.store condition = some
      (HasBool.ttVal source.factory)) :=
    anonymousBlockSim
      (targetStart :=
        .inBlock cfg current [] (.condGoto condition' thenLabel elseLabel .empty) target)
      (.step _ [] _ [] _ (StepCFGStateE.goto_true
      (by have h := htransfer _ hguard; rw [← hfactory] at h; exact h)) (.refl _))
      thenSim thenProject
  have elseBlock (hguard : P.eval source.factory source.store condition = some
      (HasBool.ffVal source.factory)) :=
    anonymousBlockSim
      (targetStart :=
        .inBlock cfg current [] (.condGoto condition' thenLabel elseLabel .empty) target)
      (.step _ [] _ [] _ (StepCFGStateE.goto_false
      (by have h := htransfer _ hguard; rw [← hfactory] at h; exact h)) (.refl _))
      elseSim elseProject
  refine ⟨?_, ?_, ?_⟩
  · intro sourceFinal sourceTrace hrun
    cases hrun with
    | refl => exact ⟨_, [], .refl _, .nil⟩
    | step _ _ _ restTrace _ hfirst hrest =>
        cases hfirst with
        | step_ite_true hguard => exact (thenBlock hguard).simulate hrest
        | step_ite_false hguard => exact (elseBlock hguard).simulate hrest
  · intro sourceEnv sourceTrace hrun
    cases hrun with
    | step _ _ _ restTrace _ hfirst hrest =>
        cases hfirst with
        | step_ite_true hguard => exact (thenBlock hguard).terminal hrest
        | step_ite_false hguard => exact (elseBlock hguard).terminal hrest
  · intro label sourceEnv sourceTrace hrun
    cases hrun with
    | step _ _ _ restTrace _ hfirst hrest =>
        cases hfirst with
        | step_ite_true hguard => exact (thenBlock hguard).exiting hrest
        | step_ite_false hguard => exact (elseBlock hguard).exiting hrest

/-- The branches and the rest of a list starting with a conditional are loop-free, have unique
    declarations, and have their exits covered, when the list does. -/
private theorem iteParts [HasFvars P] {guard : ExprOrNondet P}
    {thenBranch elseBranch rest : List (Stmt P (Cmd P))}
    {metadata : MetaData P} {labels : List String}
    (hnl : Block.noLoops (.ite guard thenBranch elseBranch metadata :: rest) = true)
    (hunique : Block.uniqueInits (.ite guard thenBranch elseBranch metadata :: rest))
    (hcov : Block.exitsCoveredByBlocks labels (.ite guard thenBranch elseBranch metadata :: rest)) :
    (Block.noLoops thenBranch = true ∧ Block.noLoops elseBranch = true ∧
      Block.noLoops rest = true) ∧
    (Block.uniqueInits thenBranch ∧ Block.uniqueInits elseBranch ∧ Block.uniqueInits rest) ∧
    (Block.exitsCoveredByBlocks labels thenBranch ∧ Block.exitsCoveredByBlocks labels elseBranch ∧
      Block.exitsCoveredByBlocks labels rest) := by
  have h := noLoops_head hnl
  rw [Stmt.noLoops_ite, Bool.and_eq_true] at h
  exact ⟨⟨h.1, h.2, noLoops_tail hnl⟩,
    ⟨Block.uniqueInits.ite_then hunique, Block.uniqueInits.ite_else hunique,
      Block.uniqueInits.tail hunique⟩,
    ⟨by simpa [Stmt.exitsCoveredByBlocks] using hcov.1.1,
      by simpa [Stmt.exitsCoveredByBlocks] using hcov.1.2, hcov.2⟩⟩

/-- A command leaves a name it neither declares nor writes unchanged. -/
private theorem evalCmdE_frame [HasFvar P] [HasBool P] {f : P.Factory} {σ σ' : SemanticStore P}
    {c : Cmd P}
    {emitted : Trace P} {y : P.Ident} (h : EvalCmdE P f σ c σ' emitted)
    (hd : y ∉ Cmd.definedVars c) (hm : y ∉ Cmd.modifiedVars c) : σ' y = σ y := by
  cases h with
  | eval_init _ hinit _ _ =>
    cases hinit with
    | init _ _ h_other => exact h_other y fun heq => hd (by simp [Cmd.definedVars, heq])
  | eval_init_unconstrained hinit _ _ =>
    cases hinit with
    | init _ _ h_other => exact h_other y fun heq => hd (by simp [Cmd.definedVars, heq])
  | eval_set _ hupd _ _ =>
    cases hupd with
    | update _ _ h_other => exact h_other y fun heq => hm (by simp [Cmd.modifiedVars, heq])
  | eval_set_nondet hupd _ _ =>
    cases hupd with
    | update _ _ h_other => exact h_other y fun heq => hm (by simp [Cmd.modifiedVars, heq])
  | eval_assert => rfl
  | eval_assume => rfl
  | eval_cover => rfl

/-- Commands leave a name none of them declares or writes unchanged. -/
private theorem EvalCmdsE.frame [HasFvar P] [HasBool P] {f : P.Factory}
    {σ σ' : SemanticStore P} {cs : List (Cmd P)}
    {tr : Trace P} {y : P.Ident} (h : EvalCmdsE f σ cs σ' tr)
    (hy : ∀ c ∈ cs, y ∉ Cmd.definedVars c ∧ y ∉ Cmd.modifiedVars c) : σ' y = σ y := by
  induction h with
  | nil => rfl
  | cons hc _ ih =>
    rw [ih fun c hc' => hy c (List.mem_cons_of_mem _ hc'),
      evalCmdE_frame hc (hy _ List.mem_cons_self).1 (hy _ List.mem_cons_self).2]


/-- A variable bound to a value evaluates to it, under an evaluator that resolves variables on
    well-formed stores and is monotone under store extension. -/
private theorem eval_mkFvar_of [HasFvar P] [HasBool P] [HasOps P] [LawfulHasFvar P]
    [DecidableEq P.Ident] {f : P.Factory}
    (hvar : WellFormedSemanticEvalVar f) (hmono : WellFormedSemanticEvalMono f)
    {σ : SemanticStore P} {x : P.Ident} {w : P.Val} (hw : HasVal.value f w)
    (hσ : σ x = some w) : P.eval f σ (HasFvar.mkFvar x) = some w := by
  let σ0 : SemanticStore P := fun y => if y = x then some w else none
  have h0 : P.eval f σ0 (HasFvar.mkFvar x) = some w := by
    rw [hvar _ x σ0 (fun y v hy => by
      simp only [σ0] at hy; split at hy <;> cases hy; exact hw) (LawfulHasFvar.getFvar_mkFvar x)]
    simp [σ0]
  exact hmono _ _ σ0 σ (fun y v hy => by
    simp only [σ0] at hy; split at hy <;> cases hy; subst_vars; exact hσ) h0

/-- Agreement survives binding, in the target, a name the source leaves undefined. -/
private theorem storeAgreement_bind [DecidableEq P.Ident] {σs σt : SemanticStore P}
    {x : P.Ident} {v : P.Val} (h : StoreAgreement σs σt) (hx : σs x = none) :
    StoreAgreement σs (fun y => if y = x then some v else σt y) := by
  intro y hy
  by_cases hyx : y = x
  · subst hyx; simp [SemanticStore.varsDefined, hx] at hy
  · simp only [hyx, ite_false]; exact h y hy

/-- A name a command of a list declares is among the names the list declares. -/
private theorem mem_cmds_definedVars [HasFvars P] {cs : List (Cmd P)} {c : Cmd P} {y : P.Ident}
    (hc : c ∈ cs) (hy : y ∈ Cmd.definedVars c) : y ∈ Cmds.definedVars cs := by
  induction cs with
  | nil => cases hc
  | cons c' cs ih =>
    rw [Cmds.definedVars, List.mem_append]
    rcases List.mem_cons.1 hc with rfl | hc
    · exact .inl hy
    · exact .inr (ih hc)

variable [HasFvar P] [HasFvars P] [HasBoolOps P] [HasIdent P] [HasInt P] [HasIntOps P]
  [DecidableEq P.Ident] [HasOps P] [LawfulHasFvar P] [LawfulHasIdent P] [LawfulHasVal P]

/-- `NStmtsTraceSpec` holds of the empty list. -/
private theorem nstmtsTraceNil (continuation : String) :
    NStmtsTraceSpec (P := P) continuation [] := by
  intro exitConts accum gen gen' entry blocks hgen _ _ _ hcov keep gkeep hnodup hns _ _ hg _
    source target hrel cfg hblocks hnd
  refine TraceSim.mono (fun s t h => h.weaken fun y hy => mem_keep_genKeep hy) <|
    stmtsTraceNil continuation exitConts accum gen gen' entry blocks hgen
      (by simp [Block.noNondetGuards]) (by simp [Block.uniqueInits, Block.initVars])
      (by simp [Block.loopBodyNoInits]) (by simp [Block.loopHasNoInvariants])
      (by simp [Block.noMeasureLoops]) hcov
      (keep ++ genKeep gen gen' gkeep) ?_ source target
      (hrel.weaken fun y hy => ?_) cfg hblocks hnd
  · rw [← List.append_assoc]
    exact nodup_append_eraseDups hnodup hns fun y hy =>
      (List.mem_append.1 hy).elim not_noS2U_of_mem_genRange (hg y)
  · simpa only [List.mem_append, List.mem_eraseDups, or_assoc] using hy

/-- `NStmtsTraceSpec` holds of a list headed by a command when it holds of the rest. -/
private theorem nstmtsTraceCmd (command : Cmd P) (rest : List (Stmt P (Cmd P)))
    (continuation : String) (sim : NStmtsTraceSpec (P := P) continuation rest) :
    NStmtsTraceSpec (P := P) continuation (.cmd command :: rest) := by
  intro exitConts accum gen gen' entry blocks hgen hwf hnl hunique hcov keep gkeep hnodup hns
    hmodA hmod hg hgr source target hrel cfg hblocks hnd
  unfold stmtsToBlocks at hgen
  have hpend :
      pendingInits (command :: accum) rest = pendingInits accum (.cmd command :: rest) := by
    simp [pendingInits, List.reverse_cons, Cmds.definedVars_append, Cmds.definedVars,
      Cmd.definedVars, HasVarsImp.definedVars, Block.initVars, List.append_assoc]
  have hsim := sim exitConts (command :: accum) gen gen' entry blocks hgen hwf
    (noLoops_tail hnl) (Block.uniqueInits.tail hunique) hcov.2 keep gkeep
    (hpend ▸ hnodup) (hpend ▸ hns)
    (by
      intro c hc y hy
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hmod y (by simp [Block.modifiedVars, Stmt.modifiedVars, HasVarsImp.modifiedVars, hy])
      · exact hmodA c hc y hy)
    (fun y hy => hmod y (by simp [hy])) hg hgr source target (hpend ▸ hrel) cfg hblocks hnd
  simpa [sourceCode, List.reverse_cons, List.append_assoc] using hsim

/-- `NStmtsTraceSpec` holds of a list headed by a type declaration when it holds of the
    rest. -/
private theorem nstmtsTraceTypeDecl (constructor : TypeConstructor) (metadata : MetaData P)
    (rest : List (Stmt P (Cmd P))) (continuation : String)
    (sim : NStmtsTraceSpec (P := P) continuation rest) :
    NStmtsTraceSpec (P := P) continuation (.typeDecl constructor metadata :: rest) := by
  intro exitConts accum gen gen' entry blocks hgen hwf hnl hunique hcov keep gkeep hnodup hns
    hmodA hmod hg hgr source target hrel cfg hblocks hnd
  unfold stmtsToBlocks at hgen
  have hpend :
      pendingInits accum rest = pendingInits accum (.typeDecl constructor metadata :: rest) := by
    simp [pendingInits, Block.initVars]
  have hsim := sim exitConts accum gen gen' entry blocks hgen hwf (noLoops_tail hnl)
    (Block.uniqueInits.tail hunique) hcov.2 keep gkeep (hpend ▸ hnodup) (hpend ▸ hns) hmodA
    (fun y hy => hmod y (by simp [hy])) hg hgr source target (hpend ▸ hrel) cfg hblocks hnd
  simpa [sourceCode] using
    (TraceSim.eraseTypeDecl accum.reverse constructor metadata rest source hsim)

/-- `NStmtsTraceSpec` holds of every list headed by an `exit`. -/
private theorem nstmtsTraceExit (label : String) (metadata : MetaData P)
    (rest : List (Stmt P (Cmd P))) (continuation : String) :
    NStmtsTraceSpec (P := P) continuation (.exit label metadata :: rest) := by
  intro exitConts accum gen gen' entry blocks hgen _ _ _ hcovered keep gkeep hnodup hns _ _ hg _
    source target hrel cfg hblocks hcfgNodup
  unfold stmtsToBlocks at hgen
  cases hlookup : exitConts.lookup (some label) with
  | none =>
      exfalso
      exact not_mem_coveringLabels_of_lookup_none exitConts label hlookup hcovered.1
  | some destination =>
      rw [hlookup] at hgen
      let keep' := keep ++ genKeep gen gen' gkeep
      let tailKeep := Block.initVars (.exit label metadata :: rest) ++ keep'
      have hnodup' : (pendingInits accum (.exit label metadata :: rest) ++ keep').Nodup := by
        rw [← List.append_assoc]
        exact nodup_append_eraseDups hnodup hns fun y hy =>
          (List.mem_append.1 hy).elim not_noS2U_of_mem_genRange (hg y)
      have hrel' : EnvRel (pendingInits accum (.exit label metadata :: rest) ++ keep')
          source target :=
        hrel.weaken fun y hy => by
          simpa only [keep', genKeep, List.mem_append, List.mem_eraseDups, or_assoc] using hy
      have hleft : TraceSim (EnvRel tailKeep)
          (fun env => .atBlock cfg destination env)
          (fun exitLabel env => .atBlock cfg (exitDest continuation exitConts exitLabel) env)
          (.stmts (accum.reverse.map (@Stmt.cmd P (Cmd P))) source)
          (.atBlock cfg entry target) :=
        flushGotoSim cfg (blockExitPrefix label) destination accum gen gen' entry blocks
          hgen hblocks hcfgNodup tailKeep source target
          (by simpa [tailKeep, pendingInits, List.append_assoc] using hrel')
          (by simpa [tailKeep, pendingInits, List.append_assoc] using hnodup')
          hrel.mono hrel.val
          (fun exitLabel env => .atBlock cfg (exitDest continuation exitConts exitLabel) env)
      have hfull := TraceSim.append hleft
        (fun _ _ h => h.weaken (fun x hx => List.mem_append_right _ (mem_keep_genKeep hx)))
        (fun sourceMiddle targetMiddle hmiddle =>
          exitListSim cfg destination label metadata rest (keep ++ gkeep) sourceMiddle
            targetMiddle
            (hmiddle.weaken (fun x hx => List.mem_append_right _ (mem_keep_genKeep hx)))
            (fun env => .atBlock cfg continuation env)
            (fun exitLabel env => .atBlock cfg (exitDest continuation exitConts exitLabel) env)
            (fun env => by simp [exitDest, hlookup]))
      simpa [sourceCode] using hfull

/-- `NStmtsTraceSpec` holds of a list headed by a labeled block when it holds of every
    smaller list. -/
private theorem nstmtsTraceBlock (blockLabel : String) (body : List (Stmt P (Cmd P)))
    (metadata : MetaData P) (rest : List (Stmt P (Cmd P))) (continuation : String)
    (sim : ∀ next statements,
      sizeOf statements < sizeOf (.block blockLabel body metadata :: rest : List (Stmt P (Cmd P))) →
      NStmtsTraceSpec (P := P) next statements) :
    NStmtsTraceSpec (P := P) continuation (.block blockLabel body metadata :: rest) := by
  intro exitConts accum gen gen' entry blocks hgen hwf hnl hunique hcovered keep gkeep hnodup
    hns hmodA hmod hg hgr source target hrel cfg hblocks hcfgNodup
  obtain ⟨next, restBlocks, genRest, bodyEntry, bodyBlocks, genBody,
      accumEntry, accumBlocks, genFlush, hrestEq, hbodyEq, hflushEq,
      hgenEq, hentryEq, hshape⟩ :=
    blockDecompose continuation gen gen' entry blocks accum blockLabel body metadata
      exitConts rest hgen
  have hcfgAccum : ∀ block ∈ accumBlocks, block ∈ cfg.blocks := by
    intro block hblock
    apply hblocks
    rcases hshape with ⟨_, hblocksEq⟩ | ⟨_, _, hblocksEq⟩ <;>
      rw [← hblocksEq] <;> simp [hblock]
  have hcfgBody : ∀ block ∈ bodyBlocks, block ∈ cfg.blocks := by
    intro block hblock
    apply hblocks
    rcases hshape with ⟨_, hblocksEq⟩ | ⟨_, _, hblocksEq⟩ <;>
      rw [← hblocksEq] <;> simp [hblock]
  have hcfgRest : ∀ block ∈ restBlocks, block ∈ cfg.blocks := by
    intro block hblock
    apply hblocks
    rcases hshape with ⟨_, hblocksEq⟩ | ⟨_, _, hblocksEq⟩ <;>
      rw [← hblocksEq] <;> simp [hblock]
  subst entry
  subst gen'
  have hsR := stmtsToBlocks_genStep continuation rest exitConts [] gen genRest _ _ hrestEq
  have hsB := stmtsToBlocks_genStep next body _ [] genRest genBody _ _ hbodyEq
  have hsF := flushCmds_genStep blockFlushPrefix accum none bodyEntry genBody genFlush _ _ hflushEq
  have hwfR := hsR.wf_mono hwf
  have hRrest : ∀ y ∈ (genRange gen genRest : List P.Ident), y ∈ genRange gen genFlush :=
    fun y => genRange_mono (fun _ h => h) (fun _ h => hsF.subset (hsB.subset h))
  have hRbody : ∀ y ∈ (genRange genRest genBody : List P.Ident), y ∈ genRange gen genFlush :=
    fun y => genRange_mono hsR.subset (fun _ h => hsF.subset h)
  have hlbni : Block.noLoops body = true := by
    have h := noLoops_head hnl; rwa [Stmt.noLoops_block] at h
  have hinitEq : Block.initVars (.block blockLabel body metadata :: rest) =
      Block.initVars body ++ Block.initVars rest := by
    rw [Block.initVars]
    simp
  have hcoveredBody : Block.exitsCoveredByBlocks
      (coveringLabels ((some blockLabel, next) :: exitConts)) body := by
    simpa [Stmt.exitsCoveredByBlocks, coveringLabels] using hcovered.1
  let keep' := keep ++ genKeep gen genFlush gkeep
  let tailKeep := Block.initVars (.block blockLabel body metadata :: rest) ++ keep'
  have hnodup' : (pendingInits accum (.block blockLabel body metadata :: rest) ++ keep').Nodup := by
    rw [← List.append_assoc]
    exact nodup_append_eraseDups hnodup hns fun y hy =>
      (List.mem_append.1 hy).elim not_noS2U_of_mem_genRange (hg y)
  have hcombinedNodup : (Cmds.definedVars accum.reverse ++ tailKeep).Nodup := by
    simpa [pendingInits, tailKeep, List.append_assoc] using hnodup'
  have hpend : ∀ y ∈ pendingInits accum (.block blockLabel body metadata :: rest) ++ keep,
      y ∈ Cmds.definedVars accum.reverse ++
        (Block.initVars body ++ (Block.initVars rest ++ keep)) := by
    intro y hy; simpa [pendingInits, hinitEq, List.append_assoc] using hy
  have hflush : TraceSim (EnvRel tailKeep)
      (fun env => .atBlock cfg bodyEntry env)
      (fun label env => .atBlock cfg (exitDest continuation exitConts label) env)
      (.stmts (accum.reverse.map (@Stmt.cmd P (Cmd P))) source)
      (.atBlock cfg accumEntry target) :=
    flushGotoSim cfg blockFlushPrefix bodyEntry accum genBody genFlush accumEntry accumBlocks
      hflushEq hcfgAccum hcfgNodup tailKeep source target
      (hrel.weaken fun y hy => by
        simp only [tailKeep, keep', genKeep, pendingInits, List.mem_append,
          List.mem_eraseDups] at hy ⊢
        grind)
      hcombinedNodup hrel.mono hrel.val
      (fun label env => .atBlock cfg (exitDest continuation exitConts label) env)
  have buildTail : ∀ sourceMiddle targetMiddle,
      EnvRel tailKeep sourceMiddle targetMiddle →
      TraceSim (EnvRel (keep ++ gkeep))
        (fun env => .atBlock cfg continuation env)
        (fun label env => .atBlock cfg (exitDest continuation exitConts label) env)
        (.stmts (.block blockLabel body metadata :: rest) sourceMiddle)
        (.atBlock cfg bodyEntry targetMiddle) := by
    intro sourceMiddle targetMiddle hmiddle
    let bodyKeep := Block.initVars rest ++ keep
    let bodyG := genRange gen genRest ++ gkeep
    have bodyTraceRaw := sim next body (by simp_wf; omega)
      ((some blockLabel, next) :: exitConts) [] genRest genBody bodyEntry bodyBlocks
      hbodyEq hwfR hlbni (Block.uniqueInits.block_body hunique) hcoveredBody bodyKeep bodyG
      (by
        have h : (Cmds.definedVars accum.reverse ++
            (Block.initVars body ++ (Block.initVars rest ++ keep))).Nodup := by
          simpa [pendingInits, hinitEq, List.append_assoc] using hnodup
        simpa [pendingInits, Cmds.definedVars, bodyKeep] using (List.nodup_append.1 h).2.1)
      (fun y hy => hns y (by simp only [pendingInits, bodyKeep, hinitEq, List.mem_append,
        Cmds.definedVars, List.reverse_nil, List.nil_append] at hy ⊢; grind))
      (by simp) (fun y hy => hmod y (by simp [Block.modifiedVars, Stmt.modifiedVars, hy]))
      (fun y hy => (List.mem_append.1 hy).elim not_noS2U_of_mem_genRange (hg y))
      (fun y hy hy' => (List.mem_append.1 hy).elim
        (fun h => genRange_disjoint (fun _ h => h) h hy') (fun h => hgr y h (hRbody y hy')))
      sourceMiddle targetMiddle
      (hmiddle.weaken fun y hy => by
        simp only [tailKeep, keep', genKeep, bodyKeep, bodyG, pendingInits, hinitEq,
          Cmds.definedVars, List.reverse_nil, List.nil_append, List.mem_append,
          List.mem_eraseDups] at hy ⊢
        have h1 := hRbody y
        grind)
      cfg hcfgBody hcfgNodup
    have bodyTrace := TraceSim.retargetCoveredExits cfg next continuation
      ((some blockLabel, next) :: exitConts) body sourceMiddle hcoveredBody bodyTraceRaw
    have headTrace : TraceSim (EnvRel (bodyKeep ++ bodyG))
        (fun env => .atBlock cfg next env)
        (fun label env => .atBlock cfg (exitDest continuation exitConts label) env)
        (.stmt (.block blockLabel body metadata) sourceMiddle)
        (.atBlock cfg bodyEntry targetMiddle) :=
      labeledBlockSim cfg continuation next blockLabel exitConts body metadata
        _ _ (fun _ h => h) sourceMiddle targetMiddle bodyEntry bodyTrace
    have headTraceList := TraceSim.sourceSingleton headTrace
    exact TraceSim.append headTraceList
      (fun _ _ h => h.weaken fun x hx => by
        simp only [bodyKeep, bodyG, List.mem_append] at hx ⊢; grind)
      (fun sourceAfter targetAfter hafter =>
        sim continuation rest (by simp_wf; omega) exitConts [] gen genRest next restBlocks
          hrestEq hwf (noLoops_tail hnl) (Block.uniqueInits.tail hunique) hcovered.2 keep gkeep
          (by
            have h : (Cmds.definedVars accum.reverse ++
                (Block.initVars body ++ (Block.initVars rest ++ keep))).Nodup := by
              simpa [pendingInits, hinitEq, List.append_assoc] using hnodup
            simpa [pendingInits, Cmds.definedVars] using
              (List.nodup_append.1 (List.nodup_append.1 h).2.1).2.1)
          (fun y hy => hns y (by simp only [pendingInits, hinitEq, List.mem_append,
            Cmds.definedVars, List.reverse_nil, List.nil_append] at hy ⊢; grind))
          (by simp) (fun y hy => hmod y (by simp [hy])) hg
          (fun y hy hy' => hgr y hy (hRrest y hy'))
          sourceAfter targetAfter (hafter.weaken fun y hy => by
            simp only [bodyKeep, bodyG, pendingInits, Cmds.definedVars, List.reverse_nil,
              List.nil_append, List.mem_append] at hy ⊢
            grind)
          cfg hcfgRest hcfgNodup)
  have hfull := TraceSim.append hflush
    (fun _ _ h => h.weaken (fun x hx => List.mem_append_right _ (mem_keep_genKeep hx)))
    buildTail
  simpa [sourceCode] using hfull

/-- **The conditional and the rest of a list, from the conditional branch of the CFG.**  The
    source runs `ite condition` and then `rest`; the target branches on `condition'`, which takes
    in the target every value `condition` takes in the source, to the lowered branches. The
    target leaves undefined the generated names `G`, which include those the branches and the
    rest may declare and the outer ones `gkeep`. -/
private theorem iteTail (condition condition' : P.Expr)
    (thenBranch elseBranch rest : List (Stmt P (Cmd P))) (metadata : MetaData P)
    (continuation next thenEntry elseEntry current : String)
    (exitConts : List (Option String × String))
    (gen genRest genCurrent genThen genElse genFlush : StringGenState)
    (restBlocks thenBlocks elseBlocks : DetBlocks String (Cmd P) P)
    (simThen : NStmtsTraceSpec (P := P) next thenBranch)
    (simElse : NStmtsTraceSpec (P := P) next elseBranch)
    (simRest : NStmtsTraceSpec (P := P) continuation rest)
    (hrestEq : stmtsToBlocks continuation rest exitConts [] gen = ((next, restBlocks), genRest))
    (hthenEq : stmtsToBlocks next thenBranch exitConts [] genCurrent =
      ((thenEntry, thenBlocks), genThen))
    (helseEq : stmtsToBlocks next elseBranch exitConts [] genThen =
      ((elseEntry, elseBlocks), genElse))
    (hwf : StringGenState.WF gen)
    (hsR : StringGenState.GenStep gen genRest) (hsC : StringGenState.GenStep genRest genCurrent)
    (hsT : StringGenState.GenStep genCurrent genThen)
    (hsE : StringGenState.GenStep genThen genElse)
    (hsF : StringGenState.GenStep genElse genFlush)
    (hnlT : Block.noLoops thenBranch = true) (hnlE : Block.noLoops elseBranch = true)
    (hnlR : Block.noLoops rest = true)
    (huT : Block.uniqueInits thenBranch) (huE : Block.uniqueInits elseBranch)
    (huR : Block.uniqueInits rest)
    (hcovT : Block.exitsCoveredByBlocks (coveringLabels exitConts) thenBranch)
    (hcovE : Block.exitsCoveredByBlocks (coveringLabels exitConts) elseBranch)
    (hcovR : Block.exitsCoveredByBlocks (coveringLabels exitConts) rest)
    (keep gkeep G : List P.Ident)
    (hnodup : (Block.initVars thenBranch ++ Block.initVars elseBranch ++ Block.initVars rest ++
      keep).Nodup)
    (hns : ∀ y ∈ Block.initVars thenBranch ++ Block.initVars elseBranch ++
      Block.initVars rest ++ keep, NoS2U y)
    (hmodT : ∀ y ∈ Block.modifiedVars thenBranch, NoS2U y)
    (hmodE : ∀ y ∈ Block.modifiedVars elseBranch, NoS2U y)
    (hmodR : ∀ y ∈ Block.modifiedVars rest, NoS2U y)
    (hg : ∀ y ∈ gkeep, ¬ NoS2U y) (hgr : ∀ y ∈ gkeep, y ∉ (genRange gen genFlush : List P.Ident))
    (hG : ∀ y, y ∈ (genRange gen genRest : List P.Ident) ∨
      y ∈ (genRange genCurrent genThen : List P.Ident) ∨
      y ∈ (genRange genThen genElse : List P.Ident) ∨ y ∈ gkeep → y ∈ G)
    (cfg : CFG String (DetBlock String (Cmd P) P))
    (hcfgThen : ∀ block ∈ thenBlocks, block ∈ cfg.blocks)
    (hcfgElse : ∀ block ∈ elseBlocks, block ∈ cfg.blocks)
    (hcfgRest : ∀ block ∈ restBlocks, block ∈ cfg.blocks)
    (hcfgNodup : (cfg.blocks.map Prod.fst).Nodup)
    (sourceMiddle targetMiddle : Env P)
    (hmiddle : EnvRel (Block.initVars thenBranch ++ Block.initVars elseBranch ++
      Block.initVars rest ++ keep ++ G) sourceMiddle targetMiddle)
    (htransfer : ∀ v, P.eval sourceMiddle.factory sourceMiddle.store condition = some v →
      P.eval targetMiddle.factory targetMiddle.store condition' = some v) :
    TraceSim (EnvRel (keep ++ gkeep))
      (fun env => .atBlock cfg continuation env)
      (fun label env => .atBlock cfg (exitDest continuation exitConts label) env)
      (.stmts (.ite (.det condition) thenBranch elseBranch metadata :: rest) sourceMiddle)
      (.inBlock cfg current [] (.condGoto condition' thenEntry elseEntry .empty) targetMiddle) := by
  have hwfR := hsR.wf_mono hwf
  have hwfC := hsC.wf_mono hwfR
  have hwfT := hsT.wf_mono hwfC
  let restKeep := Block.initVars rest ++ keep
  let restG := genRange gen genRest ++ gkeep
  have hrestG : ∀ y ∈ restG, ¬ NoS2U y := fun y hy =>
    (List.mem_append.1 hy).elim not_noS2U_of_mem_genRange (hg y)
  have hnd' : (Block.initVars thenBranch ++ (Block.initVars elseBranch ++
      (Block.initVars rest ++ keep))).Nodup := by simpa [List.append_assoc] using hnodup
  have hns' : ∀ y ∈ Block.initVars thenBranch ++ (Block.initVars elseBranch ++
      (Block.initVars rest ++ keep)), NoS2U y := fun y hy => hns y (by simpa using hy)
  have hsubT : (Block.initVars thenBranch ++ restKeep).Sublist
      (Block.initVars thenBranch ++ (Block.initVars elseBranch ++ (Block.initVars rest ++ keep))) :=
    (List.sublist_append_right _ _).append_left _
  have hsubE : (Block.initVars elseBranch ++ restKeep).Sublist
      (Block.initVars thenBranch ++ (Block.initVars elseBranch ++ (Block.initVars rest ++ keep))) :=
    List.sublist_append_right _ _
  have hsubR : restKeep.Sublist
      (Block.initVars thenBranch ++ (Block.initVars elseBranch ++ (Block.initVars rest ++ keep))) :=
    (List.sublist_append_right _ _).trans (List.sublist_append_right _ _)
  have hmid : ∀ y, y ∈ Block.initVars thenBranch ++ Block.initVars elseBranch ++
      Block.initVars rest ++ keep ++ G ↔ y ∈ Block.initVars thenBranch ++
      (Block.initVars elseBranch ++ (Block.initVars rest ++ keep)) ∨ y ∈ G := by
    intro y; simp only [List.mem_append, or_assoc]
  have hT := simThen exitConts [] genCurrent genThen thenEntry thenBlocks hthenEq hwfC hnlT huT
    hcovT restKeep restG
    (by simpa [pendingInits, Cmds.definedVars] using hsubT.nodup hnd')
    (fun y hy => hns' y (hsubT.subset (by simpa [pendingInits, Cmds.definedVars] using hy)))
    (by simp) hmodT hrestG
    (fun y hy hy' => (List.mem_append.1 hy).elim
      (fun h => genRange_disjoint hsC.subset h hy')
      (fun h => hgr y h (genRange_mono (fun _ h => hsC.subset (hsR.subset h))
        (fun _ h => hsF.subset (hsE.subset h)) hy')))
    sourceMiddle targetMiddle
    (hmiddle.weaken fun y hy => by
      rw [hmid]
      simp only [pendingInits, Cmds.definedVars, List.reverse_nil, List.nil_append,
        List.mem_append, restKeep, restG] at hy
      simp only [List.mem_append]
      rcases hy with (h | h | h) | h | h | h
      · exact .inl (.inl h)
      · exact .inl (.inr (.inr (.inl h)))
      · exact .inl (.inr (.inr (.inr h)))
      · exact .inr (hG y (.inr (.inl h)))
      · exact .inr (hG y (.inl h))
      · exact .inr (hG y (.inr (.inr (.inr h)))))
    cfg hcfgThen hcfgNodup
  have hE := simElse exitConts [] genThen genElse elseEntry elseBlocks helseEq hwfT hnlE huE
    hcovE restKeep restG
    (by simpa [pendingInits, Cmds.definedVars] using hsubE.nodup hnd')
    (fun y hy => hns' y (hsubE.subset (by simpa [pendingInits, Cmds.definedVars] using hy)))
    (by simp) hmodE hrestG
    (fun y hy hy' => (List.mem_append.1 hy).elim
      (fun h => genRange_disjoint (fun _ h => hsT.subset (hsC.subset h)) h hy')
      (fun h => hgr y h (genRange_mono (fun _ h => hsT.subset (hsC.subset (hsR.subset h)))
        (fun _ h => hsF.subset h) hy')))
    sourceMiddle targetMiddle
    (hmiddle.weaken fun y hy => by
      rw [hmid]
      simp only [pendingInits, Cmds.definedVars, List.reverse_nil, List.nil_append,
        List.mem_append, restKeep, restG] at hy
      simp only [List.mem_append]
      rcases hy with (h | h | h) | h | h | h
      · exact .inl (.inr (.inl h))
      · exact .inl (.inr (.inr (.inl h)))
      · exact .inl (.inr (.inr (.inr h)))
      · exact .inr (hG y (.inr (.inr (.inl h))))
      · exact .inr (hG y (.inl h))
      · exact .inr (hG y (.inr (.inr (.inr h)))))
    cfg hcfgElse hcfgNodup
  have thenTrace := TraceSim.retargetCoveredExits cfg next continuation exitConts
    thenBranch sourceMiddle hcovT hT
  have elseTrace := TraceSim.retargetCoveredExits cfg next continuation exitConts
    elseBranch sourceMiddle hcovE hE
  have headTrace := iteSimWith cfg current thenEntry elseEntry condition condition'
    thenBranch elseBranch metadata sourceMiddle targetMiddle htransfer hmiddle.factory
    thenTrace elseTrace (fun _ _ h => EnvRel.projectLeft h) (fun _ _ h => EnvRel.projectLeft h)
  exact TraceSim.append (TraceSim.sourceSingleton headTrace)
    (fun _ _ h => h.weaken fun x hx => by
      simp only [restKeep, restG, List.mem_append] at hx ⊢
      rcases hx with h | h
      · exact .inl (.inr h)
      · exact .inr (.inr h))
    (fun sourceAfter targetAfter hafter =>
      simRest exitConts [] gen genRest next restBlocks hrestEq hwf hnlR huR hcovR keep gkeep
        (by simpa [pendingInits, Cmds.definedVars, restKeep] using hsubR.nodup hnd')
        (fun y hy => hns' y (hsubR.subset (by
          simpa [pendingInits, Cmds.definedVars, restKeep] using hy)))
        (by simp) hmodR hg
        (fun y hy hy' => hgr y hy (genRange_mono (fun _ h => h)
          (fun _ h => hsF.subset (hsE.subset (hsT.subset (hsC.subset h)))) hy'))
        sourceAfter targetAfter
        (hafter.weaken fun y hy => by
          simpa [pendingInits, Cmds.definedVars, restKeep, restG, List.append_assoc] using hy)
        cfg hcfgRest hcfgNodup)
/-- `NStmtsTraceSpec` holds of a list headed by a conditional with a deterministic guard when
    it holds of every smaller list. -/
private theorem nstmtsTraceIteDet (condition : P.Expr)
    (thenBranch elseBranch : List (Stmt P (Cmd P)))
    (metadata : MetaData P) (rest : List (Stmt P (Cmd P))) (continuation : String)
    (sim : ∀ next statements,
      sizeOf statements < sizeOf
        (.ite (.det condition) thenBranch elseBranch metadata :: rest :
          List (Stmt P (Cmd P))) →
      NStmtsTraceSpec (P := P) next statements) :
    NStmtsTraceSpec (P := P) continuation
      (.ite (.det condition) thenBranch elseBranch metadata :: rest) := by
  intro exitConts accum gen gen' entry blocks hgen hwf hnl hunique hcovered keep gkeep hnodup
    hns hmodA hmod hg hgr source target hrel cfg hblocks hcfgNodup
  obtain ⟨next, current, thenEntry, elseEntry, restBlocks, thenBlocks, elseBlocks,
      accumBlocks, genRest, genCurrent, genThen, genElse, genFlush, accumEntry,
      hrestEq, hcurrent, hthenEq, helseEq, hflushEq, hgenEq, hentryEq, hblocksEq⟩ :=
    iteDecompose continuation gen gen' entry blocks accum condition thenBranch elseBranch
      metadata exitConts rest hgen
  have hmem : ∀ b, b ∈ accumBlocks ∨ b ∈ thenBlocks ∨ b ∈ elseBlocks ∨ b ∈ restBlocks →
      b ∈ cfg.blocks := fun b hb =>
        hblocks b (by rw [← hblocksEq]; simp only [List.mem_append]; grind)
  subst entry
  subst gen'
  obtain ⟨⟨hnlT, hnlE, hnlR⟩, ⟨huT, huE, huR⟩, ⟨hcovT, hcovE, hcovR⟩⟩ :=
    iteParts hnl hunique hcovered
  have hsR := stmtsToBlocks_genStep continuation rest exitConts [] gen genRest _ _ hrestEq
  have hsC : StringGenState.GenStep genRest genCurrent := by
    rw [show genCurrent = (StringGenState.gen iteLabelPrefix genRest).2 by rw [hcurrent]]
    exact StringGenState.GenStep.of_gen _ _
  have hsT := stmtsToBlocks_genStep next thenBranch exitConts [] genCurrent genThen _ _ hthenEq
  have hsE := stmtsToBlocks_genStep next elseBranch exitConts [] genThen genElse _ _ helseEq
  have hsF := flushCmds_genStep iteFlushPrefix accum _ current genElse genFlush _ _ hflushEq
  have hinitEq : Block.initVars
      (.ite (.det condition) thenBranch elseBranch metadata :: rest) =
      (Block.initVars thenBranch ++ Block.initVars elseBranch) ++ Block.initVars rest := by
    rw [Block.initVars]
    simp
  let G := genKeep gen genFlush gkeep
  let tailKeep := Block.initVars thenBranch ++ Block.initVars elseBranch ++
    Block.initVars rest ++ keep ++ G
  have hnodup' : (Cmds.definedVars accum.reverse ++ tailKeep).Nodup := by
    have h := nodup_append_eraseDups (G := genRange gen genFlush ++ gkeep) hnodup hns fun y hy =>
      (List.mem_append.1 hy).elim not_noS2U_of_mem_genRange (hg y)
    simpa [pendingInits, hinitEq, tailKeep, G, List.append_assoc] using h
  have hflush : TraceSim (EnvRel tailKeep)
      (fun env => .inBlock cfg accumEntry []
        (.condGoto condition thenEntry elseEntry .empty) env)
      (fun label env => .atBlock cfg (exitDest continuation exitConts label) env)
      (.stmts (accum.reverse.map (@Stmt.cmd P (Cmd P))) source)
      (.atBlock cfg accumEntry target) :=
    flushCondSim cfg iteFlushPrefix current accum condition thenEntry elseEntry
      genElse genFlush accumEntry accumBlocks hflushEq (fun b hb => hmem b (.inl hb)) hcfgNodup
      tailKeep source target
      (hrel.weaken fun y hy => by
        simpa [tailKeep, G, genKeep, pendingInits, hinitEq, List.append_assoc] using hy)
      hnodup' hrel.mono
      (fun label env => .atBlock cfg (exitDest continuation exitConts label) env)
  have hfull := TraceSim.append hflush
    (fun _ _ h => h.weaken fun x hx => by
      simp only [tailKeep, G, genKeep, List.mem_append, List.mem_eraseDups] at hx ⊢
      rcases hx with h | h <;> simp [h])
    (fun sourceMiddle targetMiddle hmiddle =>
      iteTail condition condition thenBranch elseBranch rest metadata continuation next
        thenEntry elseEntry accumEntry exitConts gen genRest genCurrent genThen genElse genFlush
        restBlocks thenBlocks elseBlocks
        (sim next thenBranch (by simp_wf; omega)) (sim next elseBranch (by simp_wf; omega))
        (sim continuation rest (by simp_wf; omega))
        hrestEq hthenEq helseEq hwf hsR hsC hsT hsE hsF hnlT hnlE hnlR huT huE huR
        hcovT hcovE hcovR keep gkeep G
        (by simpa [pendingInits, hinitEq, List.append_assoc] using
          (List.nodup_append.1 (by simpa [pendingInits, List.append_assoc] using hnodup)).2.1)
        (fun y hy => hns y (by simp only [pendingInits, hinitEq, List.mem_append] at hy ⊢; grind))
        (fun y hy => hmod y (by simp [Block.modifiedVars, Stmt.modifiedVars, hy]))
        (fun y hy => hmod y (by simp [Block.modifiedVars, Stmt.modifiedVars, hy]))
        (fun y hy => hmod y (by simp [hy])) hg hgr
        (fun y hy => by
          simp only [G, genKeep, List.mem_append, List.mem_eraseDups]
          rcases hy with h | h | h | h
          · exact .inl (genRange_mono (fun _ h => h)
              (fun _ h => hsF.subset (hsE.subset (hsT.subset (hsC.subset h)))) h)
          · exact .inl (genRange_mono (fun _ h => hsC.subset (hsR.subset h))
              (fun _ h => hsF.subset (hsE.subset h)) h)
          · exact .inl (genRange_mono (fun _ h => hsT.subset (hsC.subset (hsR.subset h)))
              (fun _ h => hsF.subset h) h)
          · exact .inr h)
        cfg (fun b hb => hmem b (.inr (.inl hb))) (fun b hb => hmem b (.inr (.inr (.inl hb))))
        (fun b hb => hmem b (.inr (.inr (.inr hb)))) hcfgNodup sourceMiddle targetMiddle hmiddle
        (fun _ hv => hmiddle.eval hmiddle.mono hv))
  simpa [sourceCode] using hfull

omit [HasInt P] [HasIntOps P] [HasOps P] [LawfulHasFvar P] [LawfulHasIdent P] [LawfulHasVal P] in
/-- `commandBlockSim` from the commands of a fetched block (no fetch step), keeping the value
    of a name `x` no command declares or writes. -/
private theorem commandsInBlockSim
    (cfg : CFG String (DetBlock String (Cmd P) P))
    (label : String) (commands : List (Cmd P))
    (transfer : DetTransferCmd String P)
    (keep : List P.Ident) (x : P.Ident)
    (hx : ∀ c ∈ commands, x ∉ Cmd.definedVars c ∧ x ∉ Cmd.modifiedVars c)
    (source target : Env P)
    (hrel : EnvRel (Cmds.definedVars commands ++ keep) source target)
    (hnodup : (Cmds.definedVars commands ++ keep).Nodup)
    (exitTarget : String → Env P → CFGConfig String (Cmd P) P) :
    TraceSim (fun sourceEnv targetEnv => EnvRel keep sourceEnv targetEnv ∧
        targetEnv.factory = target.factory ∧ targetEnv.store x = target.store x)
      (fun env => .inBlock cfg label [] transfer env)
      exitTarget
      (.stmts (commands.map (@Stmt.cmd P (Cmd P))) source)
      (.inBlock cfg label commands transfer target) := by
  have replayPrefix : ∀ {done remaining sourceFinal sourceTrace},
      done ++ remaining = commands →
      EvalCmdsE source.factory source.store done sourceFinal sourceTrace →
      ∃ targetFinal targetTrace,
        EvalCmdsE target.factory target.store done targetFinal targetTrace ∧
        StoreAgreement sourceFinal targetFinal ∧
        (∀ x ∈ keep, targetFinal x = none) ∧
        TraceExtendsEnv (fun _ : P.Ident => True) sourceTrace targetTrace := by
    intro done remaining sourceFinal sourceTrace hcommands heval
    have hsub : (Cmds.definedVars done ++ keep).Sublist
        (Cmds.definedVars commands ++ keep) := by
      rw [← hcommands, Cmds.definedVars_append, List.append_assoc]
      exact List.Sublist.append (List.Sublist.refl (Cmds.definedVars done))
        (List.sublist_append_right (Cmds.definedVars remaining) keep)
    obtain ⟨targetFinal, targetTrace, htarget, hagree, hfresh, htrace⟩ :=
      EvalCmdsE.replay heval hrel.mono hrel.store
        (fun x hx => hrel.fresh x (hsub.mem hx))
        (hsub.nodup hnodup)
    exact ⟨targetFinal, targetTrace, by simpa [hrel.factory] using htarget, hagree, hfresh,
      htrace⟩
  refine ⟨?_, ?_, ?_⟩
  · intro sourceFinal sourceTrace hrun
    obtain ⟨done, remaining, sourceStore, hcommands, heval, _⟩ :=
      CommandSourceInv.ofRun hrun
    obtain ⟨targetStore, targetTrace, htarget, _, _, htrace⟩ :=
      replayPrefix hcommands heval
    rw [← hcommands]
    exact ⟨_, targetTrace, EvalCmdsE.toCFGPrefix (suffix := remaining) htarget, htrace⟩
  · intro sourceEnv sourceTrace hrun
    obtain ⟨sourceStore, heval, hsourceEnv⟩ := CommandSourceInv.terminal hrun
    obtain ⟨targetStore, targetTrace, htarget, hagree, hfresh, htrace⟩ :=
      replayPrefix (remaining := []) (by simp) heval
    subst sourceEnv
    have hrun' : StepCFGStarE P (Imperative.EvalCmdE P)
        (.inBlock cfg label commands transfer target) targetTrace
        (.inBlock cfg label [] transfer { target with store := targetStore }) := by
      simpa using EvalCmdsE.toCFGPrefix (cfg := cfg) (label := label) (transfer := transfer)
        (suffix := []) htarget
    exact ⟨{ target with store := targetStore }, targetTrace, hrun',
      ⟨⟨hrel.factory, hagree, hfresh, hrel.mono, hrel.val⟩, rfl, EvalCmdsE.frame htarget hx⟩,
      htrace⟩
  · intro label' sourceEnv sourceTrace hrun
    exact (CommandSourceInv.notExiting hrun).elim

omit [HasFvars P] [HasIdent P] [HasInt P] [HasIntOps P] [DecidableEq P.Ident] [HasOps P]
  [LawfulHasFvar P] [LawfulHasIdent P] [LawfulHasVal P] in
/-- **A run through a nondeterministic conditional is a run through a deterministic one**: a
    run of `ite * thenBranch elseBranch` followed by `rest` is, for some branch `b`, a run with
    the same trace of the conditional on the constant `tt` (when `b`) or `ff`, ending in the
    same terminal or exiting configuration. -/
private theorem nondetHeadRun {thenBranch elseBranch rest : List (Stmt P (Cmd P))}
    {metadata : MetaData P} {ρ : Env P} {trace : Trace P} {final : Config P (Cmd P)}
    (hval : WellFormedSemanticEvalVal ρ.factory)
    (hrun : StepStmtStarE P (EvalCmdE P)
      (.stmts (.ite .nondet thenBranch elseBranch metadata :: rest) ρ) trace final) :
    ∃ (b : Bool) (final' : Config P (Cmd P)),
      StepStmtStarE P (EvalCmdE P)
        (.stmts (.ite (.det (if b then HasBool.tt else HasBool.ff)) thenBranch elseBranch
          metadata :: rest) ρ) trace final' ∧
      (∀ ρ', final = .terminal ρ' → final' = final) ∧
      (∀ l ρ', final = .exiting l ρ' → final' = final) := by
  cases hrun with
  | refl => exact ⟨true, _, .refl _, nofun, nofun⟩
  | step _ _ _ _ _ h1 hrest =>
    cases h1
    cases hrest with
    | refl => exact ⟨true, _, .step _ _ _ _ _ .step_stmts_cons (.refl _), nofun, nofun⟩
    | step _ _ _ _ _ h2 hrest2 =>
      cases h2 with
      | step_seq_inner hin =>
        cases hin with
        | step_ite_nondet_true =>
          exact ⟨true, _, .step _ _ _ _ _ .step_stmts_cons
            (.step _ _ _ _ _ (.step_seq_inner (.step_ite_true (hval.eval_tt _))) hrest2),
            fun _ _ => rfl, fun _ _ _ => rfl⟩
        | step_ite_nondet_false =>
          exact ⟨false, _, .step _ _ _ _ _ .step_stmts_cons
            (.step _ _ _ _ _ (.step_seq_inner (.step_ite_false (hval.eval_ff _))) hrest2),
            fun _ _ => rfl, fun _ _ _ => rfl⟩

omit [DecidableEq P.Ident] [HasOps P] [LawfulHasFvar P] [LawfulHasIdent P]
  [LawfulHasVal P] in
/-- The lowering of a nondeterministic conditional: the rest, a fresh label, the branches, a
    fresh guard name, and a block running the guard's declaration and the pending commands and
    branching on the guard. -/
private theorem iteNondetDecompose (continuation : String) (gen gen' : StringGenState)
    (entry : String) (blocks : DetBlocks String (Cmd P) P)
    (accum : List (Cmd P)) (thenBranch elseBranch : List (Stmt P (Cmd P)))
    (metadata : MetaData P) (exitConts : List (Option String × String))
    (rest : List (Stmt P (Cmd P)))
    (hgen : stmtsToBlocks continuation (.ite .nondet thenBranch elseBranch metadata :: rest)
      exitConts accum gen = ((entry, blocks), gen')) :
    ∃ (next current thenEntry elseEntry : String)
      (restBlocks thenBlocks elseBlocks accumBlocks : DetBlocks String (Cmd P) P)
      (genRest genCurrent genThen genElse : StringGenState),
      stmtsToBlocks continuation rest exitConts [] gen = ((next, restBlocks), genRest) ∧
      StringGenState.gen iteLabelPrefix genRest = (current, genCurrent) ∧
      stmtsToBlocks next thenBranch exitConts [] genCurrent =
        ((thenEntry, thenBlocks), genThen) ∧
      stmtsToBlocks next elseBranch exitConts [] genThen =
        ((elseEntry, elseBlocks), genElse) ∧
      flushCmds (P := P) iteFlushPrefix
        (accum ++ [HasInit.init (P := P) (HasIdent.ident (P := P)
          (StringGenState.gen nondetItePrefix genElse).1) HasBool.boolTy .nondet synthesizedMd])
        (.some (.condGoto (HasFvar.mkFvar (HasIdent.ident (P := P)
          (StringGenState.gen nondetItePrefix genElse).1)) thenEntry elseEntry .empty)) current
        (StringGenState.gen nondetItePrefix genElse).2 =
        ((entry, accumBlocks), gen') ∧
      accumBlocks ++ thenBlocks ++ elseBlocks ++ restBlocks = blocks := by
  let restStep := stmtsToBlocks continuation rest exitConts [] gen
  let currentStep := StringGenState.gen iteLabelPrefix restStep.2
  let thenStep := stmtsToBlocks restStep.1.1 thenBranch exitConts [] currentStep.2
  let elseStep := stmtsToBlocks restStep.1.1 elseBranch exitConts [] thenStep.2
  let xn := StringGenState.gen nondetItePrefix elseStep.2
  let flushStep := @flushCmds P (Cmd P) _ iteFlushPrefix
    (accum ++ [HasInit.init (P := P) (HasIdent.ident (P := P) xn.1) HasBool.boolTy .nondet
      synthesizedMd])
    (.some (.condGoto (HasFvar.mkFvar (HasIdent.ident (P := P) xn.1)) thenStep.1.1 elseStep.1.1
      .empty))
    currentStep.1 xn.2
  have hred : stmtsToBlocks continuation
      (.ite .nondet thenBranch elseBranch metadata :: rest) exitConts accum gen =
      ((flushStep.1.1, flushStep.1.2 ++ thenStep.1.2 ++ elseStep.1.2 ++ restStep.1.2),
        flushStep.2) := by
    unfold stmtsToBlocks
    rfl
  have hall := hred.symm.trans hgen
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl,
    by rw [← (Prod.mk.inj hall).2, ← (Prod.mk.inj (Prod.mk.inj hall).1).1]; rfl,
    (Prod.mk.inj (Prod.mk.inj hall).1).2⟩

/-- The names under the reserved prefix: a guard name of a nondeterministic `ite`. -/
private theorem s2u_isPrefixOf_nondetIte (σ : StringGenState) :
    s2uPrefix.toList.isPrefixOf (StringGenState.gen nondetItePrefix σ).1.toList = true := by
  have h := String.HasGenPrefix.bare_isPrefixOf (StringGenState.gen_hasGenPrefix nondetItePrefix σ)
  rw [List.isPrefixOf_iff_prefix] at h ⊢
  exact List.IsPrefix.trans (by simp [nondetItePrefix, String.toList_append]) h

/-- `NStmtsTraceSpec` holds of a list headed by a conditional with a nondeterministic guard
    when it holds of every smaller list, given that variables evaluate to their store values. -/
private theorem nstmtsTraceIteNondet (hvar : ∀ f : P.Factory, WellFormedSemanticEvalVar f)
    (thenBranch elseBranch : List (Stmt P (Cmd P)))
    (metadata : MetaData P) (rest : List (Stmt P (Cmd P))) (continuation : String)
    (sim : ∀ next statements,
      sizeOf statements < sizeOf
        (.ite .nondet thenBranch elseBranch metadata :: rest : List (Stmt P (Cmd P))) →
      NStmtsTraceSpec (P := P) next statements) :
    NStmtsTraceSpec (P := P) continuation
      (.ite .nondet thenBranch elseBranch metadata :: rest) := by
  intro exitConts accum gen gen' entry blocks hgen hwf hnl hunique hcovered keep gkeep hnodup
    hns hmodA hmod hg hgr source target hrel cfg hblocks hcfgNodup
  obtain ⟨next, current, thenEntry, elseEntry, restBlocks, thenBlocks, elseBlocks,
      accumBlocks, genRest, genCurrent, genThen, genElse,
      hrestEq, hcurrent, hthenEq, helseEq, hflushEq, hblocksEq⟩ :=
    iteNondetDecompose continuation gen gen' entry blocks accum thenBranch elseBranch
      metadata exitConts rest hgen
  have hmem : ∀ b, b ∈ accumBlocks ∨ b ∈ thenBlocks ∨ b ∈ elseBlocks ∨ b ∈ restBlocks →
      b ∈ cfg.blocks := fun b hb =>
        hblocks b (by rw [← hblocksEq]; simp only [List.mem_append]; grind)
  obtain ⟨⟨hnlT, hnlE, hnlR⟩, ⟨huT, huE, huR⟩, ⟨hcovT, hcovE, hcovR⟩⟩ :=
    iteParts hnl hunique hcovered
  have hsR := stmtsToBlocks_genStep continuation rest exitConts [] gen genRest _ _ hrestEq
  have hsC : StringGenState.GenStep genRest genCurrent := by
    rw [show genCurrent = (StringGenState.gen iteLabelPrefix genRest).2 by rw [hcurrent]]
    exact StringGenState.GenStep.of_gen _ _
  have hsT := stmtsToBlocks_genStep next thenBranch exitConts [] genCurrent genThen _ _ hthenEq
  have hsE := stmtsToBlocks_genStep next elseBranch exitConts [] genThen genElse _ _ helseEq
  have hwfE := hsE.wf_mono (hsT.wf_mono (hsC.wf_mono (hsR.wf_mono hwf)))
  have hsN := StringGenState.GenStep.of_gen nondetItePrefix genElse
  have hxmem := StringGenState.stringGens_gen nondetItePrefix genElse
  have hxnot := StringGenState.stringGens_gen_not_in nondetItePrefix genElse hwfE
  have hxpre := s2u_isPrefixOf_nondetIte genElse
  generalize StringGenState.gen nondetItePrefix genElse = pr at hflushEq hsN hxmem hxnot hxpre
  obtain ⟨xn, genN⟩ := pr
  simp only at hflushEq hsN hxmem hxnot hxpre
  have hsF := flushCmds_genStep iteFlushPrefix _ _ current genN gen' _ _ hflushEq
  let x : P.Ident := HasIdent.ident xn
  have hxR : x ∈ (genRange gen gen' : List P.Ident) := mem_genRange.2
    ⟨xn, hsF.subset (hxmem ▸ List.mem_cons_self), fun h => hxnot
      (hsE.subset (hsT.subset (hsC.subset (hsR.subset h)))), hxpre, rfl⟩
  have hxns : ¬ NoS2U x := not_noS2U_of_mem_genRange hxR
  have hxtarget : target.store x = none := hrel.fresh x (by simp [hxR])
  have hxsource : source.store x = none := by
    cases h : source.store x with
    | none => rfl
    | some v =>
      have := hrel.store x (by simp [SemanticStore.varsDefined, h])
      rw [h, hxtarget] at this; cases this
  let initx : Cmd P := HasInit.init (P := P) x HasBool.boolTy .nondet synthesizedMd
  let tr : DetTransferCmd String P :=
    .condGoto (HasFvar.mkFvar x) thenEntry elseEntry .empty
  have hlookup : cfg.blocks.lookup entry =
      some { cmds := initx :: accum.reverse, transfer := tr } := by
    have hfl := hflushEq
    unfold flushCmds at hfl
    simp only [bind, StateT.bind, pure, StateT.pure, Id] at hfl
    injection hfl with hpair _
    injection hpair with hentry hab
    subst hentry
    have hm := hmem _ (.inl (hab ▸ List.mem_cons_self))
    simpa [initx, tr, List.reverse_append] using
      List.lookup_of_mem_nodup cfg.blocks hcfgNodup _ _ hm
  have hinitEq : Block.initVars (.ite .nondet thenBranch elseBranch metadata :: rest) =
      (Block.initVars thenBranch ++ Block.initVars elseBranch) ++ Block.initVars rest := by
    rw [Block.initVars]
    simp
  let U := Block.initVars thenBranch ++ Block.initVars elseBranch ++ Block.initVars rest ++ keep
  let G := (genRange gen genRest ++ genRange genCurrent genThen ++ genRange genThen genElse ++
    gkeep).eraseDups
  let tailKeep := U ++ G
  have hpendEq : pendingInits accum (.ite .nondet thenBranch elseBranch metadata :: rest) ++ keep =
      Cmds.definedVars accum.reverse ++ U := by
    simp [pendingInits, hinitEq, U, List.append_assoc]
  have hUnodup : U.Nodup := (List.nodup_append.1 (hpendEq ▸ hnodup)).2.1
  have hUns : ∀ y ∈ U, NoS2U y := fun y hy => hns y (hpendEq ▸ List.mem_append_right _ hy)
  have hGns : ∀ y ∈ G, ¬ NoS2U y := fun y hy => by
    simp only [G, List.mem_eraseDups, List.mem_append] at hy
    rcases hy with ((h | h) | h) | h
    · exact not_noS2U_of_mem_genRange h
    · exact not_noS2U_of_mem_genRange h
    · exact not_noS2U_of_mem_genRange h
    · exact hg y h
  have hxE : x ∈ (genRange genElse genN : List P.Ident) :=
    mem_genRange.2 ⟨xn, hxmem ▸ List.mem_cons_self, hxnot, hxpre, rfl⟩
  have hxG : x ∉ G := fun h => by
    simp only [G, List.mem_eraseDups, List.mem_append] at h
    rcases h with ((h | h) | h) | h
    · exact genRange_disjoint (fun _ h => hsE.subset (hsT.subset (hsC.subset h))) h hxE
    · exact genRange_disjoint (fun _ h => hsE.subset h) h hxE
    · exact genRange_disjoint (fun _ h => h) h hxE
    · exact hgr x h hxR
  have hnodupA : (Cmds.definedVars accum.reverse ++ tailKeep).Nodup := by
    rw [← List.append_assoc]
    exact nodup_append_eraseDups (hpendEq ▸ hnodup)
      (fun y hy => hns y (hpendEq ▸ hy)) (fun y hy => hGns y (List.mem_eraseDups.2 hy))
  have hxA : ∀ c ∈ accum.reverse, x ∉ Cmd.definedVars c ∧ x ∉ Cmd.modifiedVars c :=
    fun c hc => ⟨fun h => hxns (hns x (hpendEq ▸ List.mem_append_left _
      (mem_cmds_definedVars hc h))), fun h => hxns (hmodA c (List.mem_reverse.1 hc) x h)⟩
  let vb : Bool → P.Val := fun b =>
    if b then HasBool.ttVal target.factory else HasBool.ffVal target.factory
  let t1 : Bool → Env P := fun b =>
    { target with store := fun y => if y = x then some (vb b) else target.store y }
  have hm1 : ∀ y ∈ (genRange gen genRest : List P.Ident), y ∈ genRange gen gen' :=
    fun y => genRange_mono (fun _ h => h)
      (fun _ h => hsF.subset (hsN.subset (hsE.subset (hsT.subset (hsC.subset h)))))
  have hm2 : ∀ y ∈ (genRange genCurrent genThen : List P.Ident), y ∈ genRange gen gen' :=
    fun y => genRange_mono (fun _ h => hsC.subset (hsR.subset h))
      (fun _ h => hsF.subset (hsN.subset (hsE.subset h)))
  have hm3 : ∀ y ∈ (genRange genThen genElse : List P.Ident), y ∈ genRange gen gen' :=
    fun y => genRange_mono (fun _ h => hsT.subset (hsC.subset (hsR.subset h)))
      (fun _ h => hsF.subset (hsN.subset h))
  have hsubL : ∀ y ∈ Cmds.definedVars accum.reverse ++ tailKeep, y ∈
      pendingInits accum (.ite .nondet thenBranch elseBranch metadata :: rest) ++ keep ++
        (genRange gen gen' ++ gkeep) := by
    intro y hy
    rw [hpendEq]
    have h1 := hm1 y
    have h2 := hm2 y
    have h3 := hm3 y
    simp only [tailKeep, G, U, List.mem_append, List.mem_eraseDups] at hy h1 h2 h3 ⊢
    grind
  have hrel1 : ∀ b, EnvRel (Cmds.definedVars accum.reverse ++ tailKeep) source (t1 b) :=
    fun b => ⟨hrel.factory, storeAgreement_bind hrel.store hxsource, fun y hy => by
      by_cases hyx : y = x
      · subst hyx
        rcases List.mem_append.1 hy with h | h
        · exact absurd (hns _ (hpendEq ▸ List.mem_append_left _ h)) hxns
        · rcases List.mem_append.1 h with h | h
          · exact absurd (hUns _ h) hxns
          · exact absurd h hxG
      · simp only [t1, hyx, ite_false]
        exact hrel.fresh y (hsubL y hy), hrel.mono, hrel.val⟩
  have hvb : ∀ b, HasVal.valueOfTy target.factory (vb b) HasBool.boolTy := fun b => by
    cases b
    · exact (HasBool.boolIsValOfTy _).2
    · exact (HasBool.boolIsValOfTy _).1
  have hpre : ∀ b, StepCFGStarE P (EvalCmdE P) (.atBlock cfg entry target) []
      (.inBlock cfg entry accum.reverse tr (t1 b)) := fun b =>
    .step _ [] _ [] _ (StepCFGStateE.fetch (b := ⟨_, tr, _⟩) hlookup)
      (.step _ [] _ [] _ (StepCFGStateE.step_cmd (EvalCmdE.eval_init_unconstrained
        (InitState.init hxtarget (by simp) fun y hne => by simp [Ne.symm hne]) (hvb b)
        (hvar _))) (.refl _))
  let exitT := fun label env => CFGConfig.atBlock cfg (exitDest continuation exitConts label) env
  have hleft := fun b => commandsInBlockSim cfg entry accum.reverse tr tailKeep x hxA source (t1 b)
    (hrel1 b) hnodupA exitT
  have htail : ∀ (b : Bool) (sourceMiddle targetMiddle : Env P),
      EnvRel tailKeep sourceMiddle targetMiddle ∧ targetMiddle.factory = (t1 b).factory ∧
        targetMiddle.store x = (t1 b).store x →
      TraceSim (EnvRel (keep ++ gkeep)) (fun env => .atBlock cfg continuation env) exitT
        (.stmts (.ite (.det (if b then HasBool.tt else HasBool.ff)) thenBranch elseBranch
          metadata :: rest) sourceMiddle)
        (.inBlock cfg entry [] tr targetMiddle) := by
    intro b sourceMiddle targetMiddle ⟨hmid, hfac, hxval⟩
    refine iteTail _ (HasFvar.mkFvar x) thenBranch elseBranch rest metadata continuation next
      thenEntry elseEntry entry exitConts gen genRest genCurrent genThen genElse gen'
      restBlocks thenBlocks elseBlocks
      (sim next thenBranch (by simp_wf; omega)) (sim next elseBranch (by simp_wf; omega))
      (sim continuation rest (by simp_wf; omega))
      hrestEq hthenEq helseEq hwf hsR hsC hsT hsE (hsN.trans hsF) hnlT hnlE hnlR huT huE huR
      hcovT hcovE hcovR keep gkeep G hUnodup hUns
      (fun y hy => hmod y (by simp [Block.modifiedVars, Stmt.modifiedVars, hy]))
      (fun y hy => hmod y (by simp [Block.modifiedVars, Stmt.modifiedVars, hy]))
      (fun y hy => hmod y (by simp [hy])) hg hgr
      (fun y hy => by
        simp only [G, List.mem_eraseDups, List.mem_append]
        rcases hy with h | h | h | h
        · exact .inl (.inl (.inl h))
        · exact .inl (.inl (.inr h))
        · exact .inl (.inr h)
        · exact .inr h)
      cfg (fun b hb => hmem b (.inr (.inl hb))) (fun b hb => hmem b (.inr (.inr (.inl hb))))
      (fun b hb => hmem b (.inr (.inr (.inr hb)))) hcfgNodup sourceMiddle targetMiddle hmid ?_
    intro v hv
    have hval := hmid.val
    have hfac' : sourceMiddle.factory = target.factory := hmid.factory.symm.trans hfac
    have hv' : v = vb b := by
      cases b
      · simp only [Bool.false_eq_true, ite_false, hval.eval_ff, Option.some.injEq] at hv
        simp [vb, ← hv, hfac']
      · simp only [ite_true, hval.eval_tt, Option.some.injEq] at hv
        simp [vb, ← hv, hfac']
    subst hv'
    rw [hfac]
    exact eval_mkFvar_of (hvar _) (hfac' ▸ hmid.mono)
      (LawfulHasVal.valueOfTy_isVal _ _ _ (hvb b)) (by simpa [t1] using hxval)
  have hvalSrc : ∀ {sourceMiddle : Env P} {leftTrace : Trace P},
      StepStmtStarE P (EvalCmdE P) (.stmts (accum.reverse.map (@Stmt.cmd P (Cmd P))) source)
        leftTrace (.terminal sourceMiddle) → WellFormedSemanticEvalVal sourceMiddle.factory :=
    fun hl => ((hleft true).terminal hl).elim fun _ ⟨_, _, ⟨hm, _⟩, _⟩ => hm.val
  have hpre' : ∀ b {c : CFGConfig String (Cmd P) P} {t : Trace P},
      StepCFGStarE P (EvalCmdE P) (.inBlock cfg entry accum.reverse tr (t1 b)) t c →
      StepCFGStarE P (EvalCmdE P) (.atBlock cfg entry target) t c :=
    fun b _ _ h => cfgTraceTrans (hpre b) h
  simp only [sourceCode]
  refine ⟨?_, ?_, ?_⟩
  · intro sourceFinal sourceTrace hrun
    rcases stmtsAppendPrefixCases _ _ source hrun with
      ⟨_, hl⟩ | ⟨sourceMiddle, leftTrace, rightTrace, rfl, hl, hr⟩
    · obtain ⟨tf, ttr, ht, htr⟩ := (hleft true).simulate hl
      exact ⟨tf, ttr, hpre' true ht, htr⟩
    · obtain ⟨b, _, hr', -, -⟩ := nondetHeadRun (hvalSrc hl) hr
      obtain ⟨tm, ttr, ht, hmid, htr⟩ := (hleft b).terminal hl
      obtain ⟨tf, ttr2, ht2, htr2⟩ := (htail b sourceMiddle tm hmid).simulate hr'
      exact ⟨tf, ttr ++ ttr2, hpre' b (cfgTraceTrans ht ht2),
        TraceExtendsEnv.append htr htr2⟩
  · intro sourceEnv sourceTrace hrun
    obtain ⟨sourceMiddle, leftTrace, rightTrace, rfl, hl, hr⟩ :=
      stmtsAppendTerminalCases _ _ source sourceEnv hrun
    obtain ⟨b, final', hr', hfin, -⟩ := nondetHeadRun (hvalSrc hl) hr
    rw [hfin _ rfl] at hr'
    obtain ⟨tm, ttr, ht, hmid, htr⟩ := (hleft b).terminal hl
    obtain ⟨tf, ttr2, ht2, hrel2, htr2⟩ := (htail b sourceMiddle tm hmid).terminal hr'
    exact ⟨tf, ttr ++ ttr2, hpre' b (cfgTraceTrans ht ht2), hrel2,
      TraceExtendsEnv.append htr htr2⟩
  · intro label sourceEnv sourceTrace hrun
    rcases stmtsAppendExitingCases _ _ source sourceEnv label hrun with
      hl | ⟨sourceMiddle, leftTrace, rightTrace, rfl, hl, hr⟩
    · exact (CommandSourceInv.notExiting hl).elim
    · obtain ⟨b, final', hr', -, hfin⟩ := nondetHeadRun (hvalSrc hl) hr
      rw [hfin _ _ rfl] at hr'
      obtain ⟨tm, ttr, ht, hmid, htr⟩ := (hleft b).terminal hl
      obtain ⟨tf, ttr2, ht2, hrel2, htr2⟩ := (htail b sourceMiddle tm hmid).exiting hr'
      exact ⟨tf, ttr ++ ttr2, hpre' b (cfgTraceTrans ht ht2), hrel2,
        TraceExtendsEnv.append htr htr2⟩

/-- **`NStmtsTraceSpec` holds of every statement list**, given that variables evaluate to their
    store values. -/
private theorem nstmtsToBlocksTraceSim (hvar : ∀ f : P.Factory, WellFormedSemanticEvalVar f)
    (continuation : String) (statements : List (Stmt P (Cmd P))) :
    NStmtsTraceSpec (P := P) continuation statements := by
  match statements with
  | [] => exact nstmtsTraceNil continuation
  | .cmd command :: rest =>
      exact nstmtsTraceCmd command rest continuation
        (nstmtsToBlocksTraceSim hvar continuation rest)
  | .typeDecl constructor metadata :: rest =>
      exact nstmtsTraceTypeDecl constructor metadata rest continuation
        (nstmtsToBlocksTraceSim hvar continuation rest)
  | .exit label metadata :: rest =>
      exact nstmtsTraceExit label metadata rest continuation
  | .block blockLabel body metadata :: rest =>
      exact nstmtsTraceBlock blockLabel body metadata rest continuation
        (fun next sub _ => nstmtsToBlocksTraceSim hvar next sub)
  | .ite (.det condition) thenBranch elseBranch metadata :: rest =>
      exact nstmtsTraceIteDet condition thenBranch elseBranch metadata rest continuation
        (fun next sub _ => nstmtsToBlocksTraceSim hvar next sub)
  | .ite .nondet thenBranch elseBranch metadata :: rest =>
      exact nstmtsTraceIteNondet hvar thenBranch elseBranch metadata rest continuation
        (fun next sub _ => nstmtsToBlocksTraceSim hvar next sub)
  | .loop guard measure invariants body metadata :: rest =>
      intro _ _ _ _ _ _ _ _ hnl
      have h := noLoops_head hnl
      rw [Stmt.noLoops_loop] at h
      cases h
termination_by sizeOf statements
decreasing_by
  all_goals first | assumption | (simp_wf; omega)

/-- **The trace simulation of `stmtsToCFG` for a loop-free list with nondeterministic `ite`s**,
    from an environment leaving undefined the names the list declares and every name under the
    reserved prefix, when the names the list declares or writes are not under that prefix. -/
private theorem stmtsToCFGTraceSimNondet (hvar : ∀ f : P.Factory, WellFormedSemanticEvalVar f)
    (statements : List (Stmt P (Cmd P))) (initial : Env P)
    (hnl : Block.noLoops statements = true)
    (hunique : Block.uniqueInits statements)
    (hcovered : Block.exitsCoveredByBlocks [] statements)
    (hlabels : Block.userLabelsShapeNodup statements)
    (hns : ∀ y ∈ Block.initVars statements, NoS2U y)
    (hmod : ∀ y ∈ Block.modifiedVars statements, NoS2U y)
    (hfresh : ∀ x ∈ Block.initVars statements, initial.store x = none)
    (hres : ∀ y : P.Ident, ¬ NoS2U y → initial.store y = none)
    (hmono : WellFormedSemanticEvalMono initial.factory)
    (hval : WellFormedSemanticEvalVal initial.factory)
    (hcfgNodup : ((stmtsToCFG statements).blocks.map Prod.fst).Nodup) :
    TraceSim (EnvRel ([] : List P.Ident))
      (fun env => .terminal env) (fun _ env => .terminal env)
      (.stmts statements initial)
      (.atBlock (stmtsToCFG statements) (stmtsToCFG statements).entry initial) := by
  have hdisj : ∀ gen', StringGenState.WF gen' →
      Block.userLabelsDisjoint statements gen' :=
    Block.userLabelsDisjoint_of_shapeNodup statements hlabels
  obtain ⟨finishLabel, gen, gen', entry, blocks, hgen, hentry, hblocks, hfinish,
      hwfGen, -⟩ := stmtsToCFG_stmtsToBlocks_spec statements hdisj
  let cfg := stmtsToCFG statements
  have hready : EnvRel (pendingInits ([] : List (Cmd P)) statements ++ [] ++
      (genRange gen gen' ++ [])) initial initial := by
    refine ⟨rfl, StoreAgreement.refl _, fun x hx => ?_, hmono, hval⟩
    simp only [pendingInits, Cmds.definedVars, List.reverse_nil, List.nil_append,
      List.append_nil, List.mem_append] at hx
    rcases hx with h | h
    · exact hfresh x h
    · exact hres x (not_noS2U_of_mem_genRange h)
  have hfragment := nstmtsToBlocksTraceSim hvar finishLabel statements [] [] gen gen'
    entry blocks hgen hwfGen hnl hunique (by simpa [coveringLabels] using hcovered) [] []
    (by simpa [pendingInits, Cmds.definedVars, Block.uniqueInits] using hunique)
    (fun y hy => hns y (by simpa [pendingInits, Cmds.definedVars] using hy))
    (by simp) hmod (by simp) (by simp) initial initial hready cfg hblocks hcfgNodup
  have hfragment' : TraceSim (EnvRel ([] : List P.Ident))
      (fun env => .atBlock cfg finishLabel env)
      (fun _ env => .atBlock cfg finishLabel env)
      (.stmts statements initial) (.atBlock cfg entry initial) := by
    simpa [exitDest, sourceCode] using hfragment
  have hwhole := TraceSim.finish cfg finishLabel hfinish hfragment'
  simpa [cfg, hentry] using hwhole

end S2UTrace
end StructuredToUnstructuredCorrect

public section

namespace Imperative.StructuredToUnstructured

open Imperative Imperative.Logic Imperative.Specification StructuredToUnstructuredCorrect.S2UTrace

/-- **`stmtsToCFG` over-approximates a loop-free statement list with nondeterministic
    conditionals.**  For a list without loops, with unique declarations, every `exit` covered
    by an enclosing block, and user labels distinct and not of the generated shape, from an
    entry `ρ₀` admitted by the gate reserving the lowering's prefixes, every finite, terminating
    or exiting run of the list is matched by a run of its CFG from `ρ₀` (to the terminal
    configuration for a terminating or exiting run) with a trace matching it under
    `Trace.WithWF (EventArg.ExtendsEnv (fun _ => True))` and a final store agreeing with the
    source's (`StoreAgreement`). The evaluator must resolve variables under every factory
    (`WellFormedSemanticEvalVar`), as a nondeterministic conditional's guard is declared and
    read in the CFG.

    Loops are excluded: the guard variable of a nondeterministic conditional in a loop body is
    declared on every iteration, and the CFG, which never leaves a scope, still holds it on the
    second, so the CFG run stops there while the source continues. -/
theorem overapproximatesTraces_nondet {P : PureExpr}
    [HasFvar P] [HasFvars P] [HasBoolOps P] [HasIdent P] [LawfulHasVal P]
    [HasInt P] [HasIntOps P] [DecidableEq P.Ident] [HasOps P]
    [LawfulHasFvar P] [LawfulHasIdent P] [HasSubstFvar P]
    (base : InitEnvWFParams P) (hvar : ∀ f : P.Factory, WellFormedSemanticEvalVar f)
    (statements : List (Stmt P (Cmd P)))
    (hnl : Block.noLoops statements = true)
    (hunique : Block.uniqueInits statements)
    (hcovered : Block.exitsCoveredByBlocks [] statements)
    (hlabels : Block.userLabelsShapeNodup statements)
    (ρ₀ : Env P) (hwf : BlockInitEnvWF (base.extend prefixesReserved) statements ρ₀) :
    (∀ final trace, StepStmtStarE P (EvalCmdE P) (.stmts statements ρ₀) trace final →
      ∃ final' trace',
        StepCFGStarE P (EvalCmdE P)
          (.atBlock (stmtsToCFG statements) (stmtsToCFG statements).entry ρ₀) trace' final' ∧
        Trace.WithWF (P := P) (EventArg.ExtendsEnv (fun _ => True)) trace trace') ∧
    (∀ ρ' trace, StepStmtStarE P (EvalCmdE P) (.stmts statements ρ₀) trace (.terminal ρ') →
      ∃ ρ'' trace',
        StepCFGStarE P (EvalCmdE P)
          (.atBlock (stmtsToCFG statements) (stmtsToCFG statements).entry ρ₀) trace'
            (.terminal ρ'') ∧
        StoreAgreement ρ'.store ρ''.store ∧
        Trace.WithWF (P := P) (EventArg.ExtendsEnv (fun _ => True)) trace trace') ∧
    (∀ lbl ρ' trace, StepStmtStarE P (EvalCmdE P) (.stmts statements ρ₀) trace
        (.exiting lbl ρ') →
      ∃ ρ'' trace',
        StepCFGStarE P (EvalCmdE P)
          (.atBlock (stmtsToCFG statements) (stmtsToCFG statements).entry ρ₀) trace'
            (.terminal ρ'') ∧
        StoreAgreement ρ'.store ρ''.store ∧
        Trace.WithWF (P := P) (EventArg.ExtendsEnv (fun _ => True)) trace trace') := by
  have hpfx : s2uPrefix ∈ (base.extend prefixesReserved).prefixIdents := by
    simp [InitEnvWFParams.extend, prefixesReserved]
  have hdef : ∀ y ∈ Block.initVars statements, NoS2U y := fun y hy s hs => by
    exact Bool.eq_false_iff.2 (hwf.definedVarsNotReserved y hy s hs s2uPrefix hpfx)
  have hsim := stmtsToCFGTraceSimNondet hvar statements ρ₀ hnl hunique hcovered hlabels hdef
    (fun y hy => by
      by_cases hd : y ∈ Block.definedVars statements false
      · exact hdef y hd
      · intro s hs
        exact Bool.eq_false_iff.2 (hwf.reservedFresh y (hwf.readWritesDefined y (by
          simp [Block.touchedVars, Block.modifiedOrDefinedVars, hy]) hd) s hs s2uPrefix hpfx))
    (fun y hy => Option.isNone_iff_eq_none.mp (hwf.defsUndefined y hy))
    (fun y hy => by
      cases h : ρ₀.store y with
      | none => rfl
      | some v =>
        exfalso
        apply hy
        intro s hs
        exact Bool.eq_false_iff.2 (hwf.reservedFresh y (by simp [h]) s hs s2uPrefix hpfx))
    hwf.mono hwf.val (StructuredToUnstructuredCorrect.stmtsToCFG_nodup_keys statements
      (Block.userLabelsDisjoint_of_shapeNodup statements hlabels))
  have hstrong : ∀ {sourceFinal : Config P (Cmd P)} {sourceTrace : Trace P}
      {targetFinal : CFGConfig String (Cmd P) P} {targetTrace : Trace P},
      StepStmtStarE P (EvalCmdE P) (.stmts statements ρ₀) sourceTrace sourceFinal →
      StepCFGStarE P (EvalCmdE P)
        (.atBlock (stmtsToCFG statements) (stmtsToCFG statements).entry ρ₀)
        targetTrace targetFinal →
      TraceExtendsEnv (fun _ : P.Ident => True) sourceTrace targetTrace →
      Trace.WithWF (P := P) (EventArg.ExtendsEnv (fun _ => True)) sourceTrace targetTrace := by
    intro _ _ _ _ hrun htarget htrace
    exact Trace.WithWF.of_extends htrace
      (Block.run_readsDefined hwf.defUseOk hrun)
      (Trace.semanticWF_of_starE hrun hwf.val hwf.exprCongr hwf.storeWellDefined)
      (StepCFGStarE.semanticWF_evalCmdE htarget hwf.val hwf.exprCongr
        hwf.storeWellDefined)
  refine ⟨?_, ?_, ?_⟩
  · intro sourceFinal sourceTrace hrun
    obtain ⟨targetFinal, targetTrace, htarget, htrace⟩ := hsim.simulate hrun
    exact ⟨targetFinal, targetTrace, htarget, hstrong hrun htarget htrace⟩
  · intro sourceEnv sourceTrace hrun
    obtain ⟨targetEnv, targetTrace, htarget, hrel, htrace⟩ := hsim.terminal hrun
    exact ⟨targetEnv, targetTrace, htarget, hrel.store, hstrong hrun htarget htrace⟩
  · intro label sourceEnv sourceTrace hrun
    obtain ⟨targetEnv, targetTrace, htarget, hrel, htrace⟩ := hsim.exiting hrun
    exact ⟨targetEnv, targetTrace, htarget, hrel.store, hstrong hrun htarget htrace⟩

end Imperative.StructuredToUnstructured

end -- public section
