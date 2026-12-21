/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.PassiveVCGenCoreProgram
public import Strata.Languages.Core.Logic.ContractToHoareTripleProps
import Strata.Util.NameProofs
import all Strata.Transform.PassiveVCGenCoreProgram
import all Strata.Languages.Core.Statement
import Strata.Languages.Core.FactoryOpsEvalProps.IntEvalProps
import Strata.DL.Imperative.CFGOrderProps
import Strata.Transform.PassiveVC.SplitEdgesProps
import all Strata.DL.Imperative.CFG
import all Strata.DL.Imperative.MetaData

/-! # The bracketed CFG of a procedure captures its contract triple

`PassiveVC.bracketCfgSpec` turns the CFG body `cfg` of a procedure `p` into the CFG the passive
VC phase checks: the declarations of the parameters and of the `old` snapshots and the
`assume`s of the preconditions before the entry block's commands, and an `assert` of each
checked postcondition at every return not preceded in its block by `assume false`. This file
proves that valid assertions of that CFG give the CFG reading of `p`'s contract
(`Core.Logic.Hoare.Procedure.contractTriple`): a Hoare triple over `cfg` itself, from an entry
store that already holds the parameters.

Key definitions: `bracketDeclNames`, `BracketDeclsNodup`, `ContractReadsDeclared`,
`EntryNotReentered`.

Key theorems: `bracketCfgSpec_tripleUnstructured`, `entryNotReentered_of_cycleLabelsWith`. -/

namespace Core
namespace PassiveVC

open Imperative Imperative.Specification Core.Logic Strata.Logic

public section

/-! ## The conditions on the procedure -/

/-- The names the declarations that `bracketCfgSpec` adds for a procedure with header `h`
    declare: its input and output-only parameters (`headerTypeDecls`), then the `old`
    snapshots of its in-out parameters (`oldSnapshotDecls`). -/
@[expose] def bracketDeclNames (h : Procedure.Header) : List Expression.Ident :=
  (headerTypeDecls h ++ oldSnapshotDecls h).flatMap
    (HasVarsImp.definedVars (P := Expression) · false)

/-- The names `bracketDeclNames h` declares are pairwise distinct: no two parameters share a
    name, and no parameter is named like an `old` snapshot. -/
@[expose] def BracketDeclsNodup (h : Procedure.Header) : Prop :=
  (bracketDeclNames h).Nodup

/-- Every variable that a precondition or a checked postcondition of `p` reads is a parameter
    of `p` or the `old` snapshot of an in-out parameter (`bracketDeclNames`). -/
@[expose] def ContractReadsDeclared (p : Procedure) : Prop :=
  ∀ x ∈ (requiresAssumes p.spec ++ ensuresCmds p.spec).flatMap
      (HasVarsImp.readVars (P := Expression)),
    x ∈ bracketDeclNames p.header

/-- No run of `cfg` comes back to its entry block: no block reachable from the entry, along the
    blocks a run fetches (`List.lookup`), branches to the entry. -/
@[expose] def EntryNotReentered (cfg : DetCFG) : Prop :=
  ∀ l blk, ReflTrans (fun u v => ∃ b, cfg.blocks.lookup u = some b ∧ v ∈ b.transfer.targets)
      cfg.entry l →
    cfg.blocks.lookup l = some blk → cfg.entry ∉ blk.transfer.targets

/-- **A CFG with unique labels and no cycle reachable from its entry does not come back to its
    entry** (`EntryNotReentered`). The acyclicity is the check `Program.noCFGCycles` makes of each
    CFG body (`CFG.cycleLabelsWith` marks no label). -/
theorem entryNotReentered_of_cycleLabelsWith {cfg : DetCFG} (hnd : cfg.labels.Nodup)
    (hcyc : (Imperative.CFG.cycleLabelsWith cfg.succMap [cfg.entry]).isEmpty = true) :
    EntryNotReentered cfg := by
  have hac := Imperative.CFG.Kosaraju.acyclic_of_cycleLabelsWith (r := cfg.entry)
    (Std.HashSet.isEmpty_iff_forall_contains.1 hcyc)
  have hedge : ∀ u v, (∃ b, cfg.blocks.lookup u = some b ∧ v ∈ b.transfer.targets) →
      Imperative.CFG.Edge cfg.succMap u v := by
    rintro u v ⟨b, hb, hv⟩
    have key := succMapWith_getD (B := Imperative.BasicBlock String Command Expression)
      (·.transfer.targets) cfg.blocks ∅ u hnd
    rw [hb] at key
    exact (congrArg (v ∈ ·) key).mpr hv
  have hreach : ∀ a l, ReflTrans (fun u v => ∃ b, cfg.blocks.lookup u = some b ∧
      v ∈ b.transfer.targets) a l → Imperative.CFG.Reaches cfg.succMap cfg.entry a →
      Imperative.CFG.Reaches cfg.succMap cfg.entry l := by
    intro a l h
    induction h with
    | refl => exact id
    | step x y _ hxy _ ih => exact fun hx => ih (.tail hx (hedge x y hxy))
  intro l blk hl hb hmem
  have hr := hreach _ l hl (.refl _)
  exact hac l cfg.entry hr (hedge _ _ ⟨blk, hb, hmem⟩) hr

/-! ## The blocks of the bracketed CFG -/

/-- Whether `bracketCfgSpec` treats `blk` as a returning block. -/
private def retB (blk : Imperative.BasicBlock String Command Expression) : Bool :=
  match blk.transfer with
  | .finish _ => !endsPath blk
  | _ => false

/-- The label of the exit block `bracketCfgSpec` adds, if it adds one. -/
private def exitB (cfg : DetCFG) (ens : List Command) : Option String :=
  if (cfg.blocks.filter fun (_, blk) => retB blk).length ≤ 1 || ens.isEmpty then none
  else some (Strata.Name.freshName (Std.HashSet.ofList (cfg.blocks.map (·.1))) "$return")

/-- The commands `bracketCfgSpec` appends to the commands of `blk`, and its new transfer. -/
private def tailB (cfg : DetCFG) (ens : List Command)
    (blk : Imperative.BasicBlock String Command Expression) :
    List Command × Imperative.TransferCmd String Expression :=
  if retB blk then
    match exitB cfg ens with
    | some x => ([], .jump x blk.transfer.md)
    | none => (ens, blk.transfer)
  else ([], blk.transfer)

/-- The block `bracketCfgSpec` makes of the block `blk` labelled `l`. -/
private def bblk (cfg : DetCFG) (reqs ens : List Command) (l : String)
    (blk : Imperative.BasicBlock String Command Expression) :
    Imperative.BasicBlock String Command Expression :=
  { blk with cmds := (if l == cfg.entry then reqs else []) ++ blk.cmds ++ (tailB cfg ens blk).1,
             transfer := (tailB cfg ens blk).2 }

/-- `bracketCfgSpec` maps each block of `cfg` to its bracketed block (`bblk`) under the same
    label, and appends the exit block when it adds one. -/
private theorem bracket_eq (cfg : DetCFG) (reqs ens : List Command) :
    bracketCfgSpec cfg reqs ens =
      { cfg with blocks := match exitB cfg ens with
          | some x => cfg.blocks.map (fun lb => (lb.1, bblk cfg reqs ens lb.1 lb.2)) ++
              [(x, { cmds := ens, transfer := .finish .empty })]
          | none => cfg.blocks.map (fun lb => (lb.1, bblk cfg reqs ens lb.1 lb.2)) } := by
  have hm : (cfg.blocks.map
      fun ((lbl, blk) : String × Imperative.BasicBlock String Command Expression) =>
      let pre := if lbl == cfg.entry then reqs else []
      if retB blk then
        match exitB cfg ens with
        | some x => (lbl, { blk with cmds := pre ++ blk.cmds, transfer := .jump x blk.transfer.md })
        | none => (lbl, { blk with cmds := pre ++ blk.cmds ++ ens })
      else (lbl, { blk with cmds := pre ++ blk.cmds })) =
      cfg.blocks.map (fun lb => (lb.1, bblk cfg reqs ens lb.1 lb.2)) := by
    refine List.map_congr_left fun ⟨l, b⟩ _ => ?_
    simp only [bblk, tailB]
    split
    · cases exitB cfg ens <;> simp
    · simp
  rw [← hm]
  rfl

/-! ## The commands the bracket adds -/

/-- `headerTypeDecls` declares each input and output-only parameter, unconstrained. -/
private theorem headerTypeDecls_eq (h : Procedure.Header) :
    headerTypeDecls h = (h.inputs.toList ++ h.getOutputOnlyParams.toList).map
      (fun p => .cmd (.init p.1 (.forAll [] p.2) .nondet #[])) := by
  simp only [headerTypeDecls, Statements.commands, ProcBodyVerify.paramInits, List.filterMap_map,
    List.map_append, List.filterMap_append]
  rw [← List.filterMap_eq_map]
  rfl

/-- `oldSnapshotDecls` declares `old g := g` for each in-out parameter `g`. -/
private theorem oldSnapshotDecls_eq (h : Procedure.Header) :
    oldSnapshotDecls h = h.getInoutParams.toList.map
      (fun p => .cmd (.init (CoreIdent.mkOld p.1.name) (.forAll [] p.2)
        (.det (.read (ExprSourceLoc.synthesized "transform") p.1 none)) #[])) := by
  simp only [oldSnapshotDecls, Statements.commands, ProcBodyVerify.oldInits, List.filterMap_map]
  rw [← List.filterMap_eq_map]
  rfl

/-- `requiresAssumes` assumes each precondition under its label. -/
private theorem requiresAssumes_eq (s : Procedure.Spec) :
    requiresAssumes s = s.preconditions.toList.map
      (fun p => .cmd (.assume p.1 p.2.expr p.2.md)) := rfl

/-- `ensuresCmds` asserts each checked postcondition under its label. -/
private theorem ensuresCmds_eq (s : Procedure.Spec) :
    ensuresCmds s = (s.postconditions.toList.filter (·.2.attr = .Default)).map
      (fun p => .cmd (.assert p.1 p.2.expr p.2.md)) := by
  unfold ensuresCmds Check.asserts
  refine List.map_congr_left fun p hp => ?_
  have hd := (List.mem_filter.1 hp).2
  simp only [decide_eq_true_eq] at hd
  simp only [hd]
  rfl

/-- `bracketDeclNames` lists the input and output-only parameters, then the snapshot names of
    the in-out parameters. -/
private theorem bracketDeclNames_eq (h : Procedure.Header) :
    bracketDeclNames h = (h.inputs.toList ++ h.getOutputOnlyParams.toList).map (·.1) ++
      h.getInoutParams.toList.map (CoreIdent.mkOld ·.1.name) := by
  simp [bracketDeclNames, headerTypeDecls_eq, oldSnapshotDecls_eq, List.flatMap_map,
    HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars, ← List.map_eq_flatMap]

/-- Mapping each entry under its key commutes with lookup. -/
private theorem lookup_map_key {B C : Type} (f : String → B → C) (l : String) :
    ∀ L : List (String × B),
      (L.map fun lb => (lb.1, f lb.1 lb.2)).lookup l = (L.lookup l).map (f l)
  | [] => rfl
  | (k, b) :: L => by
    by_cases h : l = k
    · subst h; simp [List.lookup]
    · simp [List.lookup, beq_false_of_ne h, lookup_map_key f l L]

/-- The bracketed CFG fetches, at a label of `cfg`, the bracketed block of the block `cfg`
    fetches there. -/
private theorem lookup_bracket {cfg : DetCFG} {reqs ens : List Command} {l : String}
    {blk : Imperative.BasicBlock String Command Expression} (h : cfg.blocks.lookup l = some blk) :
    (bracketCfgSpec cfg reqs ens).blocks.lookup l = some (bblk cfg reqs ens l blk) := by
  rw [bracket_eq]
  cases exitB cfg ens <;> simp [List.lookup_append, lookup_map_key, h]

/-- The bracketed CFG fetches its exit block at its label. -/
private theorem lookup_bracket_exit {cfg : DetCFG} {reqs ens : List Command} {x : String}
    (hx : exitB cfg ens = some x) :
    (bracketCfgSpec cfg reqs ens).blocks.lookup x =
      some { cmds := ens, transfer := .finish .empty } := by
  have hn : cfg.blocks.lookup x = none := by
    refine List.lookup_eq_none_iff.2 fun lb hlb => ?_
    have hf : x ∉ Std.HashSet.ofList (cfg.blocks.map (·.1)) := by
      unfold exitB at hx
      split at hx
      · cases hx
      · cases hx; exact Strata.Name.freshName_not_mem _ _
    refine bne_iff_ne.2 fun he => hf ?_
    exact Std.HashSet.mem_ofList.2 (List.elem_iff.2 (he ▸ List.mem_map_of_mem hlb))
  rw [bracket_eq, hx]
  simp [List.lookup_append, lookup_map_key, hn, List.lookup]

/-- The commands the bracket appends to a block are none or the `assert`s `ens`. -/
private theorem tailB_cmds (cfg : DetCFG) (ens : List Command)
    (blk : Imperative.BasicBlock String Command Expression) :
    (tailB cfg ens blk).1 = [] ∨ (tailB cfg ens blk).1 = ens := by
  unfold tailB
  split
  · cases exitB cfg ens <;> simp
  · simp

/-- Every command of the bracketed CFG is an added one or a command of `cfg`. -/
private theorem bracket_cmds {cfg : DetCFG} {reqs ens : List Command} :
    ∀ lb ∈ (bracketCfgSpec cfg reqs ens).blocks, ∀ c ∈ lb.2.cmds,
      c ∈ reqs ∨ c ∈ ens ∨ ∃ lb' ∈ cfg.blocks, c ∈ lb'.2.cmds := by
  have hb : ∀ lb ∈ cfg.blocks.map (fun lb => (lb.1, bblk cfg reqs ens lb.1 lb.2)),
      ∀ c ∈ lb.2.cmds, c ∈ reqs ∨ c ∈ ens ∨ ∃ lb' ∈ cfg.blocks, c ∈ lb'.2.cmds := by
    intro lb hlb c hc
    obtain ⟨lb', hlb', rfl⟩ := List.mem_map.1 hlb
    simp only [bblk, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · split at hc
      · exact .inl hc
      · cases hc
    · exact .inr (.inr ⟨lb', hlb', hc⟩)
    · rcases tailB_cmds cfg ens lb'.2 with h | h <;> rw [h] at hc
      · cases hc
      · exact .inr (.inl hc)
  rw [bracket_eq]
  cases exitB cfg ens
  · exact hb
  · intro lb hlb c hc
    rcases List.mem_append.1 hlb with hlb | hlb
    · exact hb lb hlb c hc
    · cases List.mem_singleton.1 hlb
      exact .inr (.inl hc)

/-- Every command of `cfg` is a command of the bracketed CFG. -/
private theorem cmds_bracket {cfg : DetCFG} {reqs ens : List Command} :
    ∀ lb ∈ cfg.blocks, ∀ c ∈ lb.2.cmds,
      ∃ lb' ∈ (bracketCfgSpec cfg reqs ens).blocks, c ∈ lb'.2.cmds := by
  intro lb hlb c hc
  refine ⟨(lb.1, bblk cfg reqs ens lb.1 lb.2), ?_, by simp [bblk, hc]⟩
  rw [bracket_eq]
  cases exitB cfg ens <;> simp [List.mem_map_of_mem hlb]

/-- When `cfg` has an entry block, every added entry command is a command of the bracketed
    CFG. -/
private theorem reqs_bracket {cfg : DetCFG} {reqs ens : List Command}
    {blk : Imperative.BasicBlock String Command Expression}
    (hl : cfg.blocks.lookup cfg.entry = some blk) :
    ∀ c ∈ reqs, ∃ lb' ∈ (bracketCfgSpec cfg reqs ens).blocks, c ∈ lb'.2.cmds := by
  intro c hc
  have hm := List.mem_of_lookup_eq_some hl
  refine ⟨(cfg.entry, bblk cfg reqs ens cfg.entry blk), ?_, by simp [bblk, hc]⟩
  rw [bracket_eq]
  cases exitB cfg ens <;> simp [List.mem_map_of_mem (f := fun lb => (lb.1, bblk cfg reqs ens lb.1
    lb.2)) hm]

/-- Every transfer of the bracketed CFG is a transfer of `cfg`, a `goto`, or a `finish`. -/
private theorem bracket_transfer {cfg : DetCFG} {reqs ens : List Command} :
    ∀ lb ∈ (bracketCfgSpec cfg reqs ens).blocks,
      (∃ lb' ∈ cfg.blocks, lb.2.transfer = lb'.2.transfer) ∨
        (∃ x md, lb.2.transfer = .jump x md) ∨ ∃ md, lb.2.transfer = .finish md := by
  intro lb hlb
  have hb : ∀ lb ∈ cfg.blocks.map (fun lb => (lb.1, bblk cfg reqs ens lb.1 lb.2)),
      (∃ lb' ∈ cfg.blocks, lb.2.transfer = lb'.2.transfer) ∨
        (∃ x md, lb.2.transfer = .jump x md) ∨ ∃ md, lb.2.transfer = .finish md := by
    intro lb hlb
    obtain ⟨lb', hlb', rfl⟩ := List.mem_map.1 hlb
    simp only [bblk, tailB]
    split
    · cases exitB cfg ens
      · exact .inl ⟨lb', hlb', rfl⟩
      · exact .inr (.inl ⟨_, _, rfl⟩)
    · exact .inl ⟨lb', hlb', rfl⟩
  revert lb
  rw [bracket_eq]
  cases exitB cfg ens
  · exact hb
  · intro lb hlb
    rcases List.mem_append.1 hlb with hlb | hlb
    · exact hb lb hlb
    · cases List.mem_singleton.1 hlb
      exact .inr (.inr ⟨_, rfl⟩)

/-- The variables a CFG declares are those its commands declare. -/
private theorem mem_definedVars {G : DetCFG} {x : Expression.Ident} :
    x ∈ HasVarsImp.definedVars (P := Expression) G false ↔
      ∃ lb ∈ G.blocks, ∃ c ∈ lb.2.cmds,
        x ∈ HasVarsImp.definedVars (P := Expression) c false := by
  simp [HasVarsImp.definedVars]

/-- The variables a CFG modifies are those its commands modify. -/
private theorem mem_modifiedVars {G : DetCFG} {x : Expression.Ident} :
    x ∈ HasVarsImp.modifiedVars (P := Expression) G ↔
      ∃ lb ∈ G.blocks, ∃ c ∈ lb.2.cmds, x ∈ HasVarsImp.modifiedVars (P := Expression) c := by
  simp [HasVarsImp.modifiedVars]

/-- The variables a CFG reads are those its commands, branch guards and loop invariants read. -/
private theorem mem_readVars {G : DetCFG} {x : Expression.Ident} :
    x ∈ HasVarsImp.readVars (P := Expression) G ↔
      ∃ lb ∈ G.blocks, ((∃ c ∈ lb.2.cmds, x ∈ HasVarsImp.readVars (P := Expression) c) ∨
        x ∈ lb.2.transfer.guardFvars) ∨
        ∃ e, .expr e ∈ lb.2.md.loopInvariantValues ∧ x ∈ HasFvars.getFvars (P := Expression) e := by
  simp only [HasVarsImp.readVars, List.mem_flatMap, List.mem_append]
  refine exists_congr fun lb => and_congr_right fun _ => or_congr ?_ ⟨?_, ?_⟩
  · obtain ⟨_, _, tr, _⟩ := lb
    cases tr <;> exact Iff.rfl
  · rintro ⟨a, ha, hx⟩
    cases a
    all_goals first | exact ⟨_, ha, hx⟩ | simp at hx
  · rintro ⟨e, he, hx⟩; exact ⟨_, he, hx⟩

/-- Every block of the bracketed CFG has the metadata of a block of `cfg`, or none. -/
private theorem bracket_md {cfg : DetCFG} {reqs ens : List Command} :
    ∀ lb ∈ (bracketCfgSpec cfg reqs ens).blocks,
      (∃ lb' ∈ cfg.blocks, lb.2.md = lb'.2.md) ∨ lb.2.md = .empty := by
  rw [bracket_eq]
  intro lb hlb
  have hb : lb ∈ cfg.blocks.map (fun lb => (lb.1, bblk cfg reqs ens lb.1 lb.2)) →
      ∃ lb' ∈ cfg.blocks, lb.2.md = lb'.2.md := fun h => by
    obtain ⟨lb', hlb', rfl⟩ := List.mem_map.1 h
    exact ⟨lb', hlb', rfl⟩
  cases hx : exitB cfg ens <;> simp only [hx] at hlb
  · exact .inl (hb hlb)
  · rcases List.mem_append.1 hlb with h | h
    · exact .inl (hb h)
    · cases List.mem_singleton.1 h; exact .inr rfl

/-- The types a CFG declares variables at are those its commands declare them at. -/
private theorem mem_initTypes {G : DetCFG} {ty : Expression.Ty} :
    ty ∈ DetCFG.initTypes G ↔
      ∃ lb ∈ G.blocks, ∃ c ∈ lb.2.cmds,
        ty ∈ HasInitTypesImp.initTypes (P := Expression) c := by
  simp [DetCFG.initTypes]

/-- The added entry commands modify nothing, and read and declare only names of
    `bracketDeclNames`; each declares a parameter or snapshot at the type of a parameter. -/
private theorem reqs_vars {p : Procedure} (hclosed : ContractReadsDeclared p) :
    ∀ c ∈ headerTypeDecls p.header ++ oldSnapshotDecls p.header ++ requiresAssumes p.spec,
      HasVarsImp.modifiedVars (P := Expression) c = [] ∧
      (∀ x ∈ HasVarsImp.readVars (P := Expression) c, x ∈ bracketDeclNames p.header) ∧
      (∀ x ∈ HasVarsImp.definedVars (P := Expression) c false, x ∈ bracketDeclNames p.header) ∧
      ∀ ty ∈ HasInitTypesImp.initTypes (P := Expression) c, ∃ q,
        (q ∈ p.header.inputs.toList ++ p.header.getOutputOnlyParams.toList ∨
          q ∈ p.header.getInoutParams.toList) ∧ ty = .forAll [] q.2 := by
  have hD := bracketDeclNames_eq p.header
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · have hdef : ∀ x ∈ HasVarsImp.definedVars (P := Expression) c false,
        x ∈ bracketDeclNames p.header := fun x hx =>
      List.mem_flatMap.2 ⟨c, hc, hx⟩
    rcases List.mem_append.1 hc with hc | hc
    · rw [headerTypeDecls_eq] at hc
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hc
      refine ⟨rfl, fun x hx => ?_, hdef, fun ty hty => ⟨q, .inl hq, ?_⟩⟩
      · simp [HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars, ExprOrNondet.getVars] at hx
      simpa [HasInitTypesImp.initTypes, CmdExt.initTypes, Cmd.initTypes] using hty
    · rw [oldSnapshotDecls_eq] at hc
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hc
      refine ⟨rfl, fun x hx => ?_, hdef, fun ty hty => ⟨q, .inr hq, ?_⟩⟩
      · have hx' : x = q.1 := by
          simpa [HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars, ExprOrNondet.getVars,
            HasFvars.getFvars, Lambda.LExpr.LExpr.getVars] using hx
        rw [hD, hx']
        exact List.mem_append_left _
          (List.mem_map_of_mem (List.mem_append_left _ (List.mem_filter.1 hq).1))
      · simpa [HasInitTypesImp.initTypes, CmdExt.initTypes, Cmd.initTypes] using hty
  · refine ⟨?_, fun x hx => hclosed x (List.mem_flatMap.2 ⟨c, List.mem_append_left _ hc, hx⟩),
      ?_, ?_⟩ <;> rw [requiresAssumes_eq] at hc <;> obtain ⟨q, -, rfl⟩ := List.mem_map.1 hc
    · rfl
    · intro x hx; cases hx
    · intro ty hty; cases hty

/-- The added `assert`s modify, declare and initialize nothing, and read only names of
    `bracketDeclNames`. -/
private theorem ens_vars {p : Procedure} (hclosed : ContractReadsDeclared p) :
    ∀ c ∈ ensuresCmds p.spec,
      HasVarsImp.modifiedVars (P := Expression) c = [] ∧
      HasVarsImp.definedVars (P := Expression) c false = [] ∧
      HasInitTypesImp.initTypes (P := Expression) c = [] ∧
      ∀ x ∈ HasVarsImp.readVars (P := Expression) c, x ∈ bracketDeclNames p.header := by
  intro c hc
  refine ⟨?_, ?_, ?_, fun x hx => hclosed x (List.mem_flatMap.2 ⟨c, List.mem_append_right _ hc,
    hx⟩)⟩ <;> rw [ensuresCmds_eq] at hc <;> obtain ⟨q, -, rfl⟩ := List.mem_map.1 hc <;> rfl

/-! ## Lock-step runs of the CFG and of the bracketed CFG -/

/-- `t` holds an `assume false` captured under a runtime factory over `F`. -/
private def FalseAssumed (F : Lambda.Factory CoreLParams) (t : Trace Expression) : Prop :=
  ∃ (fac : Expression.Factory) (σ : CoreStore) (lab : String) (m : ExpressionMetadata)
    (md : MetaData Expression), fac.factory = F ∧
    Event.assume
      { factory := fac, store := σ, label := lab, expr := .const m (.boolConst false),
        metadata := md } ∈ t

/-- `c` is an `assume false` (the command `endsPath` looks for). -/
private def IsAssumeFalse (c : Command) : Prop :=
  ∃ lab m md, c = .cmd (.assume lab (.const m (.boolConst false)) md)

/-- `l` is reachable from the entry of `cfg` along the blocks a run fetches. -/
private def LReach (cfg : DetCFG) (l : String) : Prop :=
  ReflTrans (fun u v => ∃ b, cfg.blocks.lookup u = some b ∧ v ∈ b.transfer.targets) cfg.entry l

/-- A configuration `c` of a run of `C` after its first fetch, the configuration `b` of the
    bracketed CFG it corresponds to, for a run of `C` with trace `t`: the same label and
    environment, the bracketed block's residual commands those of `C`'s block followed by its
    added tail. A finished configuration of `C` corresponds to the bracketed returning block
    before its tail. -/
private def Sim (F : Lambda.Factory CoreLParams) (C : DetCFG) (reqs ens : List Command)
    (t : Trace Expression) : CFGConfig String Command Expression →
      CFGConfig String Command Expression → Prop
  | .atBlock g l ρ, b => g = C ∧ ρ.factory.factory = F ∧ l ≠ C.entry ∧ LReach C l ∧
      b = .atBlock (bracketCfgSpec C reqs ens) l ρ
  | .inBlock g l cs tr ρ, b => g = C ∧ ρ.factory.factory = F ∧
      ∃ blk done, C.blocks.lookup l = some blk ∧ LReach C l ∧ done ++ cs = blk.cmds ∧
        tr = blk.transfer ∧ (∀ c ∈ done, IsAssumeFalse c → FalseAssumed F t) ∧
        b = .inBlock (bracketCfgSpec C reqs ens) l (cs ++ (tailB C ens blk).1)
          (tailB C ens blk).2 ρ
  | .terminal ρ, b => ρ.factory.factory = F ∧
      ∃ l blk md, C.blocks.lookup l = some blk ∧ blk.transfer = .finish md ∧
        (∀ c ∈ blk.cmds, IsAssumeFalse c → FalseAssumed F t) ∧
        b = .inBlock (bracketCfgSpec C reqs ens) l (tailB C ens blk).1 (tailB C ens blk).2 ρ

/-- A trace extending one that holds an `assume false` holds it too. -/
private theorem falseAssumed_append {F : Lambda.Factory CoreLParams} {t : Trace Expression}
    (t' : Trace Expression) (h : FalseAssumed F t) : FalseAssumed F (t ++ t') := by
  obtain ⟨fac, σ, lab, m, md, hf, hm⟩ := h
  exact ⟨fac, σ, lab, m, md, hf, List.mem_append_left _ hm⟩

/-- An `assume false` emits its condition. -/
private theorem falseAssumed_of_eval {π : String → Option Procedure}
    {F : Lambda.Factory CoreLParams} {fac : Expression.Factory} {σ σ' : CoreStore}
    {c : Command} {evs : Trace Expression} (hc : IsAssumeFalse c) (hf : fac.factory = F)
    (h : EvalCommandE π fac σ c σ' evs) (t : Trace Expression) : FalseAssumed F (t ++ evs) := by
  obtain ⟨lab, m, md, rfl⟩ := hc
  cases h with
  | cmd_sem h =>
    cases h
    exact ⟨fac, σ, lab, m, md, hf, by simp⟩

/-- One step of the Core CFG semantics (`EventLang.coreCFG`). -/
private abbrev CStep (π : String → Option Procedure) :=
  StepCFGE Expression (EvalCommandE π) (l := String)

/-- One step is a run. -/
private theorem run_one {π : String → Option Procedure}
    {b b' : CFGConfig String Command Expression} {e : Trace Expression}
    (h : CStep π b e b') : ReflTransTrace (CStep π) b e b' := by
  simpa using ReflTransTrace.step _ _ _ _ _ h (.refl _)

/-- One step of a run of `C` from a configuration corresponding to `b` is matched by a run of
    the bracketed CFG from `b` with the same events. -/
private theorem sim_step {π : String → Option Procedure} {F : Lambda.Factory CoreLParams}
    {C : DetCFG} {reqs ens : List Command} (hent : EntryNotReentered C)
    {c c₁ b : CFGConfig String Command Expression} {e t : Trace Expression}
    (hstep : CStep π c e c₁) (hs : Sim F C reqs ens t c b) :
    ∃ b₁, ReflTransTrace (CStep π) b e b₁ ∧ Sim F C reqs ens (t ++ e) c₁ b₁ := by
  cases hstep with
  | fetch hl =>
    obtain ⟨rfl, hF, hne, hr, rfl⟩ := hs
    refine ⟨_, run_one (.fetch (lookup_bracket hl)), rfl, hF, _, [], hl, hr, rfl, rfl,
      fun _ h => absurd h List.not_mem_nil, ?_⟩
    simp [bblk, beq_false_of_ne hne, BlockLike.commands, BlockLike.transfer]
  | @step_cmd _ _ c _ _ _ _ _ _ hc =>
    obtain ⟨rfl, hF, blk, done, hl, hr, hd, rfl, ha, rfl⟩ := hs
    refine ⟨_, run_one (.step_cmd hc), rfl, hF, blk, done ++ [c], hl, hr, by simp [← hd], rfl,
      fun c hc' hfa => ?_, rfl⟩
    rcases List.mem_append.1 hc' with hc' | hc'
    · exact falseAssumed_append _ (ha c hc' hfa)
    · cases List.mem_singleton.1 hc'
      exact falseAssumed_of_eval hfa hF hc t
  | @goto_true fr _ _ _ _ _ _ _ hc | @goto_false fr _ _ _ _ _ _ _ hc =>
    obtain ⟨hC, hF, blk, -, hl, hr, -, htr, -, rfl⟩ := hs
    subst fr
    have htl : tailB C ens blk = ([], blk.transfer) := by simp [tailB, retB, ← htr]
    have hnot := hent _ _ hr hl
    have hmem : ∀ v, v ∈ blk.transfer.targets → v ≠ C.entry ∧ LReach C v := fun v hv =>
      ⟨fun he => hnot (he ▸ hv), ReflTrans_Transitive _ _ _ _ hr
        (.step _ _ _ ⟨blk, hl, hv⟩ (.refl _))⟩
    refine ⟨_, run_one (by rw [htl, ← htr]; first | exact .goto_true hc | exact .goto_false hc),
      rfl, hF, hmem _ ?_ |>.1, hmem _ ?_ |>.2, rfl⟩
    all_goals simp only [TransferCmd.targets, ← htr]
    all_goals split <;> simp_all
  | @nondet_true fr | @nondet_false fr =>
    obtain ⟨hC, hF, blk, -, hl, hr, -, htr, -, rfl⟩ := hs
    subst fr
    have htl : tailB C ens blk = ([], blk.transfer) := by simp [tailB, retB, ← htr]
    have hnot := hent _ _ hr hl
    have hmem : ∀ v, v ∈ blk.transfer.targets → v ≠ C.entry ∧ LReach C v := fun v hv =>
      ⟨fun he => hnot (he ▸ hv), ReflTrans_Transitive _ _ _ _ hr
        (.step _ _ _ ⟨blk, hl, hv⟩ (.refl _))⟩
    refine ⟨_, run_one (by rw [htl, ← htr]; first | exact .nondet_true | exact .nondet_false),
      rfl, hF, hmem _ ?_ |>.1, hmem _ ?_ |>.2, rfl⟩
    all_goals simp only [TransferCmd.targets, ← htr]
    all_goals split <;> simp_all
  | finish =>
    obtain ⟨rfl, hF, blk, done, hl, hr, hd, htr, ha, rfl⟩ := hs
    exact ⟨_, .refl _, hF, _, blk, _, hl, htr.symm, fun c hc hfa => by
      simpa using ha c (by simpa [← hd] using hc) hfa, by simp⟩

/-- A run of `C` from a configuration corresponding to `b` is matched by a run of the
    bracketed CFG from `b` with the same events. -/
private theorem sim_run {π : String → Option Procedure} {F : Lambda.Factory CoreLParams}
    {C : DetCFG} {reqs ens : List Command} (hent : EntryNotReentered C)
    {c c' : CFGConfig String Command Expression} {e : Trace Expression}
    (hrun : ReflTransTrace (CStep π) c e c') :
    ∀ {t b}, Sim F C reqs ens t c b →
      ∃ b', ReflTransTrace (CStep π) b e b' ∧
        Sim F C reqs ens (t ++ e) c' b' := by
  induction hrun with
  | refl => exact fun hs => ⟨_, .refl _, by simpa using hs⟩
  | step _ e₁ _ _ _ hstep _ ih =>
    intro t b hs
    obtain ⟨b₁, hr₁, hs₁⟩ := sim_step hent hstep hs
    obtain ⟨b', hr', hs'⟩ := ih hs₁
    exact ⟨b', ReflTransTrace.trans _ hr₁ hr', by simpa using hs'⟩

/-! ## The run of the bracket's added entry commands -/

/-- The unconstrained declarations `L` (pairwise distinct, undefined in `σ`) run to the store
    that holds `τ`'s values on them, when `τ` holds a value of each declared type there. -/
private theorem run_inits {π : String → Option Procedure} (G : DetCFG) (l : String)
    (tr : Imperative.TransferCmd String Expression) (f : Expression.Factory) (τ : CoreStore)
    (hvar : WellFormedSemanticEvalVar f) :
    ∀ (L : List (Expression.Ident × Lambda.LMonoTy)) (σ : CoreStore) (rest : List Command),
      (L.map (·.1)).Nodup → (∀ p ∈ L, σ p.1 = none) →
      (∀ p ∈ L, ∃ v, τ p.1 = some v ∧ HasVal.valueOfTy f v (.forAll [] p.2)) →
      ReflTransTrace (CStep π)
        (.inBlock G l (L.map (fun p => .cmd (.init p.1 (.forAll [] p.2) .nondet #[])) ++ rest)
          tr ⟨σ, f⟩) []
        (.inBlock G l rest tr ⟨fun x => if x ∈ L.map (·.1) then τ x else σ x, f⟩)
  | [], σ, rest, _, _, _ => by simpa using ReflTransTrace.refl _
  | (x, ty) :: L, σ, rest, hnd, hun, hty => by
    obtain ⟨v, hv, hvt⟩ := hty _ List.mem_cons_self
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hrun := run_inits (π := π) G l tr f τ hvar L (fun y => if y = x then τ y else σ y) rest
      hnd.2
      (fun p hp => by
        have hne : p.1 ≠ x := fun he => hnd.1 (he ▸ List.mem_map_of_mem hp)
        simp [hne, hun p (List.mem_cons_of_mem _ hp)])
      (fun p hp => hty p (List.mem_cons_of_mem _ hp))
    have hstep : CStep π
        (.inBlock G l (.cmd (.init x (.forAll [] ty) .nondet #[]) ::
          (L.map (fun p => .cmd (.init p.1 (.forAll [] p.2) .nondet #[])) ++ rest)) tr ⟨σ, f⟩) []
        (.inBlock G l (L.map (fun p => .cmd (.init p.1 (.forAll [] p.2) .nondet #[])) ++ rest)
          tr ⟨fun y => if y = x then τ y else σ y, f⟩) :=
      .step_cmd (.cmd_sem (EvalCmdE.eval_init_unconstrained
        (.init (hun _ List.mem_cons_self) (by simpa using hv) fun y hy => by simp [Ne.symm hy])
        hvt hvar))
    have hst : (fun y => if y ∈ ((x, ty) :: L).map (·.1) then τ y else σ y) =
        fun y => if y ∈ L.map (·.1) then τ y else if y = x then τ y else σ y := by
      funext y; by_cases h : y = x <;> simp only [h, ite_true] <;> split <;> split <;> simp_all
    rw [hst]
    exact ReflTransTrace.step _ [] _ [] _ hstep hrun

/-- The `old` snapshots of `L` (pairwise distinct, undefined in the well-formed `σ`) run to the
    store that holds `τ`'s values on them, when each snapshot's source holds that value in `σ`
    and no snapshot is a source. -/
private theorem run_olds {π : String → Option Procedure} (G : DetCFG) (l : String)
    (tr : Imperative.TransferCmd String Expression) (f : Expression.Factory) (τ : CoreStore)
    (hvar : WellFormedSemanticEvalVar f) :
    ∀ (L : List (Expression.Ident × Lambda.LMonoTy)) (σ : CoreStore) (rest : List Command),
      (L.map (CoreIdent.mkOld ·.1.name)).Nodup → (∀ p ∈ L, σ (CoreIdent.mkOld p.1.name) = none) →
      (∀ p ∈ L, σ p.1 = τ (CoreIdent.mkOld p.1.name)) →
      (∀ p ∈ L, ∀ q ∈ L, p.1 ≠ CoreIdent.mkOld q.1.name) →
      (∀ p ∈ L, ∃ v, τ (CoreIdent.mkOld p.1.name) = some v ∧
        HasVal.valueOfTy f v (.forAll [] p.2)) →
      WellFormedStore σ f →
      ReflTransTrace (CStep π)
        (.inBlock G l (L.map (fun p => .cmd (.init (CoreIdent.mkOld p.1.name) (.forAll [] p.2)
          (.det (.read (ExprSourceLoc.synthesized "transform") p.1 none)) #[])) ++ rest)
          tr ⟨σ, f⟩) []
        (.inBlock G l rest tr
          ⟨fun x => if x ∈ L.map (CoreIdent.mkOld ·.1.name) then τ x else σ x, f⟩)
  | [], σ, rest, _, _, _, _, _, _ => by simpa using ReflTransTrace.refl _
  | (x, ty) :: L, σ, rest, hnd, hun, hsrc, hne, hty, hwf => by
    obtain ⟨v, hv, hvt⟩ := hty _ List.mem_cons_self
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hrun := run_olds (π := π) G l tr f τ hvar L
      (fun y => if y = CoreIdent.mkOld x.name then τ y else σ y) rest hnd.2
      (fun p hp => by
        have hne' : CoreIdent.mkOld p.1.name ≠ CoreIdent.mkOld x.name := fun he =>
          hnd.1 (he ▸ List.mem_map_of_mem (f := (CoreIdent.mkOld ·.1.name)) hp)
        simp [hne', hun p (List.mem_cons_of_mem _ hp)])
      (fun p hp => by
        simp [hne p (List.mem_cons_of_mem _ hp) _ List.mem_cons_self,
          hsrc p (List.mem_cons_of_mem _ hp)])
      (fun p hp q hq => hne p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq))
      (fun p hp => hty p (List.mem_cons_of_mem _ hp))
      (fun y w hy => by
        by_cases h : y = CoreIdent.mkOld x.name
        · simp only [h, ite_true, hv, Option.some.injEq] at hy; exact hy ▸ hvt.1
        · simp only [h, ite_false] at hy; exact hwf y w hy)
    have hstep : CStep π
        (.inBlock G l (.cmd (.init (CoreIdent.mkOld x.name) (.forAll [] ty)
          (.det (.read (ExprSourceLoc.synthesized "transform") x none)) #[]) ::
          (L.map (fun p => .cmd (.init (CoreIdent.mkOld p.1.name) (.forAll [] p.2)
          (.det (.read (ExprSourceLoc.synthesized "transform") p.1 none)) #[])) ++ rest))
          tr ⟨σ, f⟩) []
        (.inBlock G l (L.map (fun p => .cmd (.init (CoreIdent.mkOld p.1.name) (.forAll [] p.2)
          (.det (.read (ExprSourceLoc.synthesized "transform") p.1 none)) #[])) ++ rest)
          tr ⟨fun y => if y = CoreIdent.mkOld x.name then τ y else σ y, f⟩) :=
      .step_cmd (.cmd_sem (EvalCmdE.eval_init
        ((hvar _ _ σ hwf rfl).trans ((hsrc _ List.mem_cons_self).trans hv))
        (.init (hun _ List.mem_cons_self) (by simpa using hv) fun y hy => by simp [Ne.symm hy])
        hvt hvar))
    have hst : (fun y => if y ∈ ((x, ty) :: L).map (CoreIdent.mkOld ·.1.name) then τ y else σ y) =
        fun y => if y ∈ L.map (CoreIdent.mkOld ·.1.name) then τ y else
          if y = CoreIdent.mkOld x.name then τ y else σ y := by
      funext y
      by_cases h : y = CoreIdent.mkOld x.name <;> simp only [h, ite_true] <;> split <;> split <;>
        simp_all
    rw [hst]
    exact ReflTransTrace.step _ [] _ [] _ hstep hrun

/-- The `assume`s of `L` run, leaving the store unchanged, emitting their conditions. -/
private theorem run_assumes {π : String → Option Procedure} (G : DetCFG) (l : String)
    (tr : Imperative.TransferCmd String Expression) (ρ : Imperative.Env Expression) :
    ∀ (L : List (String × Procedure.Check)) (rest : List Command),
      ReflTransTrace (CStep π)
        (.inBlock G l (L.map (fun p => .cmd (.assume p.1 p.2.expr p.2.md)) ++ rest) tr ρ)
        (L.map fun p => .assume
          { factory := ρ.factory, store := ρ.store, label := p.1, expr := p.2.expr,
            metadata := p.2.md })
        (.inBlock G l rest tr ρ)
  | [], _ => .refl _
  | _ :: L, rest =>
    .step _ _ _ _ _ (.step_cmd (.cmd_sem EvalCmdE.eval_assume)) (run_assumes G l tr ρ L rest)

/-- The parameters of a contract entry hold values of their declared types. -/
private theorem header_typed {p : Procedure} {ρE : Imperative.Env Expression}
    (hwf : WellFormedStore ρE.store ρE.factory)
    (hin : Hoare.Procedure.inputAsPredicate p ρE) (hout : Hoare.Procedure.outputAsPredicate p ρE) :
    ∀ q ∈ p.header.inputs.toList ++ p.header.getOutputOnlyParams.toList ++
        p.header.getInoutParams.toList,
      ∃ v, ρE.store q.1 = some v ∧ HasVal.valueOfTy ρE.factory v (.forAll [] q.2) := by
  intro q hq
  have hq' : q ∈ p.header.inputs.toList ∨ q ∈ p.header.outputs.toList := by
    simp only [List.mem_append] at hq
    rcases hq with (hq | hq) | hq
    · exact .inl hq
    · exact .inr (List.mem_filter.1 hq).1
    · exact .inl (List.mem_filter.1 hq).1
  rcases hq' with hq | hq
  · obtain ⟨v, hv, ht⟩ := hin q.1 q.2 hq
    exact ⟨v, hv, Hoare.Procedure.valueOfTy_of_valueHasType (hwf _ _ hv) ht⟩
  · obtain ⟨v, hv, ht⟩ := hout q.1 q.2 hq
    exact ⟨v, hv, Hoare.Procedure.valueOfTy_of_valueHasType (hwf _ _ hv) ht⟩

/-- The parameters and snapshots of a contract entry are defined. -/
private theorem decls_defined {p : Procedure} {ρE : Imperative.Env Expression}
    (hwf : WellFormedStore ρE.store ρE.factory)
    (hin : Hoare.Procedure.inputAsPredicate p ρE) (hout : Hoare.Procedure.outputAsPredicate p ρE)
    (hold : Hoare.Procedure.oldInoutAsPredicate p ρE) :
    ∀ x ∈ bracketDeclNames p.header, (ρE.store x).isSome := by
  have hD := bracketDeclNames_eq p.header
  have hty' := header_typed hwf hin hout
  intro x hx
  rw [hD] at hx
  rcases List.mem_append.1 hx with hx | hx <;> obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  · obtain ⟨v, hv, -⟩ := hty' q (List.mem_append_left _ hq)
    simp [hv]
  · obtain ⟨v, hv, -⟩ := hty' q (List.mem_append_right _ hq)
    rw [hold _ (by rw [ListMap.keys_eq_map_fst]; exact List.mem_map_of_mem hq)]
    simp [hv]

/-- From the entry `ρE` of a contract run with its parameters and snapshots removed, the
    bracketed CFG fetches its entry block, declares the parameters with `ρE`'s values, takes the
    snapshots, and assumes the preconditions, reaching `cfg`'s entry commands in `ρE`. -/
private theorem prefix_run {π : String → Option Procedure} {p : Procedure} {C : DetCFG}
    {blk : Imperative.BasicBlock String Command Expression} {ρE : Imperative.Env Expression}
    (hl : C.blocks.lookup C.entry = some blk) (hnd : BracketDeclsNodup p.header)
    (hvar : WellFormedSemanticEvalVar ρE.factory) (hwf : WellFormedStore ρE.store ρE.factory)
    (hin : Hoare.Procedure.inputAsPredicate p ρE) (hout : Hoare.Procedure.outputAsPredicate p ρE)
    (hold : Hoare.Procedure.oldInoutAsPredicate p ρE) :
    ReflTransTrace (CStep π)
      (.atBlock (bracketCfgSpec C (headerTypeDecls p.header ++
          oldSnapshotDecls p.header ++ requiresAssumes p.spec) (ensuresCmds p.spec)) C.entry
        { ρE with store := dropVars (bracketDeclNames p.header) ρE.store })
      (p.spec.preconditions.toList.map fun q => .assume
        { factory := ρE.factory, store := ρE.store, label := q.1, expr := q.2.expr,
          metadata := q.2.md })
      (.inBlock (bracketCfgSpec C (headerTypeDecls p.header ++
          oldSnapshotDecls p.header ++ requiresAssumes p.spec) (ensuresCmds p.spec)) C.entry
        (blk.cmds ++ (tailB C (ensuresCmds p.spec) blk).1) (tailB C (ensuresCmds p.spec) blk).2
        ρE) := by
  have hD := bracketDeclNames_eq p.header
  have hnd' : (bracketDeclNames p.header).Nodup := hnd
  rw [hD] at hnd'
  obtain ⟨hndH, hndO, hdisj⟩ := List.nodup_append.1 hnd'
  have hfetch : ReflTransTrace (CStep π)
      (.atBlock (bracketCfgSpec C (headerTypeDecls p.header ++
          oldSnapshotDecls p.header ++ requiresAssumes p.spec) (ensuresCmds p.spec)) C.entry
        { ρE with store := dropVars (bracketDeclNames p.header) ρE.store }) []
      (.inBlock (bracketCfgSpec C (headerTypeDecls p.header ++
          oldSnapshotDecls p.header ++ requiresAssumes p.spec) (ensuresCmds p.spec)) C.entry
        (bblk C (headerTypeDecls p.header ++ oldSnapshotDecls p.header ++
          requiresAssumes p.spec) (ensuresCmds p.spec) C.entry blk).cmds
        (tailB C (ensuresCmds p.spec) blk).2
        { ρE with store := dropVars (bracketDeclNames p.header) ρE.store }) :=
    run_one (.fetch (lookup_bracket hl))
  have hcmds : (bblk C (headerTypeDecls p.header ++ oldSnapshotDecls p.header ++
      requiresAssumes p.spec) (ensuresCmds p.spec) C.entry blk).cmds =
      (p.header.inputs.toList ++ p.header.getOutputOnlyParams.toList).map
        (fun q => .cmd (.init q.1 (.forAll [] q.2) .nondet #[])) ++
      (p.header.getInoutParams.toList.map (fun q => .cmd (.init (CoreIdent.mkOld q.1.name)
        (.forAll [] q.2) (.det (.read (ExprSourceLoc.synthesized "transform") q.1 none)) #[])) ++
      (p.spec.preconditions.toList.map (fun q => .cmd (.assume q.1 q.2.expr q.2.md)) ++
      (blk.cmds ++ (tailB C (ensuresCmds p.spec) blk).1))) := by
    simp [bblk, headerTypeDecls_eq, oldSnapshotDecls_eq, requiresAssumes_eq]
  rw [hcmds] at hfetch
  have hH := header_typed hwf hin hout
  have hinH : ∀ q ∈ p.header.getInoutParams.toList,
      q.1 ∈ (p.header.inputs.toList ++ p.header.getOutputOnlyParams.toList).map (·.1) :=
    fun q hq => List.mem_map_of_mem (List.mem_append_left _ (List.mem_filter.1 hq).1)
  have hkeyO : ∀ q ∈ p.header.getInoutParams.toList, q.1 ∈ ListMap.keys p.header.getInoutParams :=
    fun q hq => by rw [ListMap.keys_eq_map_fst]; exact List.mem_map_of_mem hq
  have hinits := run_inits (π := π) (bracketCfgSpec C (headerTypeDecls p.header ++
      oldSnapshotDecls p.header ++ requiresAssumes p.spec) (ensuresCmds p.spec)) C.entry
    (tailB C (ensuresCmds p.spec) blk).2 ρE.factory ρE.store hvar _
    (dropVars (bracketDeclNames p.header) ρE.store)
    (p.header.getInoutParams.toList.map (fun q => .cmd (.init (CoreIdent.mkOld q.1.name)
        (.forAll [] q.2) (.det (.read (ExprSourceLoc.synthesized "transform") q.1 none)) #[])) ++
      (p.spec.preconditions.toList.map (fun q => .cmd (.assume q.1 q.2.expr q.2.md)) ++
      (blk.cmds ++ (tailB C (ensuresCmds p.spec) blk).1))) hndH
    (fun q hq => by
      have hm : q.1 ∈ bracketDeclNames p.header :=
        hD ▸ List.mem_append_left _ (List.mem_map_of_mem hq)
      simp [dropVars, hm]) fun q hq => hH q (List.mem_append_left _ hq)
  have holds := run_olds (π := π) (bracketCfgSpec C (headerTypeDecls p.header ++
      oldSnapshotDecls p.header ++ requiresAssumes p.spec) (ensuresCmds p.spec)) C.entry
    (tailB C (ensuresCmds p.spec) blk).2 ρE.factory ρE.store hvar _
    (fun x => if x ∈ (p.header.inputs.toList ++ p.header.getOutputOnlyParams.toList).map (·.1)
      then ρE.store x else dropVars (bracketDeclNames p.header) ρE.store x)
    (p.spec.preconditions.toList.map (fun q => .cmd (.assume q.1 q.2.expr q.2.md)) ++
      (blk.cmds ++ (tailB C (ensuresCmds p.spec) blk).1)) hndO
    (fun q hq => by
      have hm := List.mem_map_of_mem (f := (CoreIdent.mkOld ·.1.name)) hq
      have hn : CoreIdent.mkOld q.1.name ∉ (p.header.inputs.toList ++
          p.header.getOutputOnlyParams.toList).map (·.1) := fun h => hdisj _ h _ hm rfl
      have hm' : CoreIdent.mkOld q.1.name ∈ bracketDeclNames p.header :=
        hD ▸ List.mem_append_right _ hm
      simp only [hn, ite_false, dropVars, hm', ite_true])
    (fun q hq => by simp only [ite_eq_left (hinH q hq)]; exact (hold _ (hkeyO q hq)).symm)
    (fun q hq r hr he => hdisj _ (hinH q hq) _ (List.mem_map_of_mem hr) he)
    (fun q hq => by
      rw [hold _ (hkeyO q hq)]
      exact hH q (List.mem_append_right _ hq))
    (fun x w hx => by
      dsimp only at hx
      split at hx
      · exact hwf x w hx
      · simp only [dropVars] at hx; split at hx
        · cases hx
        · exact hwf x w hx)
  have hst : (fun x => if x ∈ p.header.getInoutParams.toList.map (CoreIdent.mkOld ·.1.name) then
      ρE.store x else if x ∈ (p.header.inputs.toList ++ p.header.getOutputOnlyParams.toList).map
        (·.1) then ρE.store x else dropVars (bracketDeclNames p.header) ρE.store x) = ρE.store := by
    funext x
    simp only [dropVars, hD, List.mem_append]
    by_cases h1 : x ∈ p.header.getInoutParams.toList.map (CoreIdent.mkOld ·.1.name)
    · rw [ite_eq_left h1]
    · by_cases h2 : x ∈ (p.header.inputs.toList ++ p.header.getOutputOnlyParams.toList).map (·.1)
      · rw [ite_eq_right h1, ite_eq_left h2]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right fun h => h.elim h2 h1]
  rw [hst] at holds
  have hass := run_assumes (π := π) (bracketCfgSpec C (headerTypeDecls p.header ++
    oldSnapshotDecls p.header ++ requiresAssumes p.spec) (ensuresCmds p.spec)) C.entry
    (tailB C (ensuresCmds p.spec) blk).2 ρE p.spec.preconditions.toList
    (blk.cmds ++ (tailB C (ensuresCmds p.spec) blk).1)
  simpa using (hfetch.trans _ hinits).trans _ (holds.trans _ hass)

/-- The bracketed CFG's gate holds at a contract entry of `cfg` with its parameters and
    snapshots removed. -/
private theorem gate_bracket {params : InitEnvWFParams} {p : Procedure} {C : DetCFG}
    {blk : Imperative.BasicBlock String Command Expression} {ρE : Imperative.Env Expression}
    (hl : C.blocks.lookup C.entry = some blk) (hclosed : ContractReadsDeclared p)
    (hg : CFGInitEnvWF params C ρE)
    (hin : Hoare.Procedure.inputAsPredicate p ρE) (hout : Hoare.Procedure.outputAsPredicate p ρE)
    (hold : Hoare.Procedure.oldInoutAsPredicate p ρE) :
    CFGInitEnvWF params (bracketCfgSpec C (headerTypeDecls p.header ++
      oldSnapshotDecls p.header ++ requiresAssumes p.spec) (ensuresCmds p.spec))
      { ρE with store := dropVars (bracketDeclNames p.header) ρE.store } := by
  have hD := bracketDeclNames_eq p.header
  have hty' := header_typed hg.storeWellDefined hin hout
  have hDdef := decls_defined hg.storeWellDefined hin hout hold
  have hDB : ∀ x ∈ bracketDeclNames p.header,
      x ∈ HasVarsImp.definedVars (P := Expression) (bracketCfgSpec C (headerTypeDecls p.header ++
      oldSnapshotDecls p.header ++ requiresAssumes p.spec) (ensuresCmds p.spec)) false := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.1 hx
    obtain ⟨lb, hlb, hcl⟩ := reqs_bracket (ens := ensuresCmds p.spec) hl c
      (List.mem_append_left _ hc)
    exact mem_definedVars.2 ⟨lb, hlb, c, hcl, hxc⟩
  have hCB : ∀ x ∈ HasVarsImp.definedVars (P := Expression) C false,
      x ∈ HasVarsImp.definedVars (P := Expression) (bracketCfgSpec C (headerTypeDecls p.header ++
      oldSnapshotDecls p.header ++ requiresAssumes p.spec) (ensuresCmds p.spec)) false := by
    intro x hx
    obtain ⟨lb, hlb, c, hc, hxc⟩ := mem_definedVars.1 hx
    obtain ⟨lb', hlb', hc'⟩ := cmds_bracket (reqs := headerTypeDecls p.header ++
      oldSnapshotDecls p.header ++ requiresAssumes p.spec) (ens := ensuresCmds p.spec) lb hlb c hc
    exact mem_definedVars.2 ⟨lb', hlb', c, hc', hxc⟩
  have hdrop : ∀ x, x ∉ bracketDeclNames p.header →
      dropVars (bracketDeclNames p.header) ρE.store x = ρE.store x := fun x hx => by
    simp [dropVars, hx]
  have hsub : ∀ x, (dropVars (bracketDeclNames p.header) ρE.store x).isSome →
      (ρE.store x).isSome := fun x h => by
    simp only [dropVars] at h; split at h
    · cases h
    · exact h
  refine { toWellFormedSemanticEval := hg.toWellFormedSemanticEval,
           storeWellDefined := ?_, readWritesDefined := ?_, defsUndefined := ?_,
           definedVarsNotReserved := ?_, reservedFresh := ?_, initTypesInhabited := ?_,
           factoryDeclared := hg.factoryDeclared,
           runtimeFactoryDeclared := hg.runtimeFactoryDeclared }
  · intro x v h
    simp only [dropVars] at h; split at h
    · cases h
    · exact hg.storeWellDefined x v h
  · intro x hx hnot
    have hnD : x ∉ bracketDeclNames p.header := fun h => hnot (hDB x h)
    show (dropVars _ ρE.store x).isSome
    rw [hdrop x hnD]
    refine hg.readWritesDefined x ?_ fun h => hnot (hCB x h)
    simp only [List.mem_append] at hx ⊢
    rcases hx with (hx | hx) | hx
    · obtain ⟨lb, hlb, c, hc, hxc⟩ := mem_modifiedVars.1 hx
      rcases bracket_cmds lb hlb c hc with hc | hc | ⟨lb', hlb', hc'⟩
      · simp [(reqs_vars hclosed c hc).1] at hxc
      · simp [(ens_vars hclosed c hc).1] at hxc
      · exact .inl (.inl (mem_modifiedVars.2 ⟨lb', hlb', c, hc', hxc⟩))
    · exact absurd hx hnot
    · obtain ⟨lb, hlb, (⟨c, hc, hxc⟩ | hxg) | hxi⟩ := mem_readVars.1 hx
      · rcases bracket_cmds lb hlb c hc with hc | hc | ⟨lb', hlb', hc'⟩
        · exact absurd ((reqs_vars hclosed c hc).2.1 x hxc) hnD
        · exact absurd ((ens_vars hclosed c hc).2.2.2 x hxc) hnD
        · exact .inr (mem_readVars.2 ⟨lb', hlb', .inl (.inl ⟨c, hc', hxc⟩)⟩)
      · rcases bracket_transfer lb hlb with ⟨lb', hlb', ht⟩ | ⟨y, md, ht⟩ | ⟨md, ht⟩ <;>
          rw [ht] at hxg
        · exact .inr (mem_readVars.2 ⟨lb', hlb', .inl (.inr hxg)⟩)
        · simp [TransferCmd.guardFvars, ExprOrNondet.getVars, LawfulHasBool.tt_getFvars] at hxg
        · simp [TransferCmd.guardFvars] at hxg
      · rcases bracket_md lb hlb with ⟨lb', hlb', hm⟩ | hm <;> rw [hm] at hxi
        · exact .inr (mem_readVars.2 ⟨lb', hlb', .inr hxi⟩)
        · simp [Imperative.MetaData.loopInvariantValues, Imperative.MetaData.empty] at hxi
  · intro x hx
    obtain ⟨lb, hlb, c, hc, hxc⟩ := mem_definedVars.1 hx
    rcases bracket_cmds lb hlb c hc with hc | hc | ⟨lb', hlb', hc'⟩
    · simp [dropVars, (reqs_vars hclosed c hc).2.2.1 x hxc]
    · simp [(ens_vars hclosed c hc).2.1] at hxc
    · have hu := hg.defsUndefined x (mem_definedVars.2 ⟨lb', hlb', c, hc', hxc⟩)
      simp only [dropVars]; split
      · rfl
      · exact hu
  · intro x hx
    obtain ⟨lb, hlb, c, hc, hxc⟩ := mem_definedVars.1 hx
    rcases bracket_cmds lb hlb c hc with hc | hc | ⟨lb', hlb', hc'⟩
    · exact hg.reservedFresh x (hDdef x ((reqs_vars hclosed c hc).2.2.1 x hxc))
    · simp [(ens_vars hclosed c hc).2.1] at hxc
    · exact hg.definedVarsNotReserved x (mem_definedVars.2 ⟨lb', hlb', c, hc', hxc⟩)
  · exact fun x h => hg.reservedFresh x (hsub x h)
  · intro ty hty
    obtain ⟨lb, hlb, c, hc, htyc⟩ := mem_initTypes.1 hty
    rcases bracket_cmds lb hlb c hc with hc | hc | ⟨lb', hlb', hc'⟩
    · obtain ⟨q, hq, rfl⟩ := (reqs_vars hclosed c hc).2.2.2 ty htyc
      obtain ⟨v, -, hv⟩ := hty' q (hq.elim (List.mem_append_left _) (List.mem_append_right _))
      exact ⟨v, hv⟩
    · simp [(ens_vars hclosed c hc).2.2.1] at htyc
    · exact hg.initTypesInhabited ty (mem_initTypes.2 ⟨lb', hlb', c, hc', htyc⟩)

/-! ## Traces -/

/-- The assertions of `r` hold in `w` when those of `l ++ r` do and the assumptions of `l`
    hold in `w`. -/
private theorem holdIn_right {I : ConditionInterp Expression} {w : I.World} :
    ∀ {l r : Trace Expression}, Trace.AssertionsHoldIn Expression I w (l ++ r) →
      Trace.AssumptionsHold Expression I w l → Trace.AssertionsHoldIn Expression I w r
  | [], _, h, _ => h
  | .assume _ :: _, _, h, ha =>
    holdIn_right (h (ha _ List.mem_cons_self)) fun c hc => ha c (List.mem_cons_of_mem _ hc)
  | .assert _ :: _, _, h, ha =>
    holdIn_right h.2 fun c hc => ha c (List.mem_cons_of_mem _ hc)
  | .cover _ :: tl, _, h, ha =>
    holdIn_right (l := tl) h fun c hc => ha c (List.mem_cons_of_mem _ hc)

/-- In a trace of assertions only, every assertion holds in `w` when they hold there. -/
private theorem holdIn_asserts {α : Type} {I : ConditionInterp Expression} {w : I.World}
    (f : α → EventArg Expression) :
    ∀ {L : List α}, Trace.AssertionsHoldIn Expression I w (L.map fun a => .assert (f a)) →
      ∀ a ∈ L, I.holds w (f a)
  | [], _, _, h => absurd h List.not_mem_nil
  | _ :: _, h, a, ha => (List.mem_cons.1 ha).elim (fun he => he ▸ h.1)
      (holdIn_asserts f h.2 a)

/-- An `assume false` does not hold. -/
private theorem eval_false_ne (f : Expression.Factory) (σ : CoreStore) (m : ExpressionMetadata) :
    Expression.eval f σ (.const m (.boolConst false)) ≠ some (HasBool.ttVal f) := by
  rw [show (Lambda.LExpr.const m (.boolConst false) : Expression.Expr) = .boolConst m false
    from rfl, eval_boolConst]
  exact fun h => HasBool.ttVal_ne_ffVal f (Option.some.inj h).symm

/-- A run of `cfg` from a well-formed store keeps the store well formed and the factory. -/
private theorem run_wf {π : String → Option Procedure}
    {c c' : CFGConfig String Command Expression} {t : Trace Expression}
    (hrun : ReflTransTrace (CStep π) c t c') :
    WellFormedStore c.getEnv.store c.getEnv.factory →
      WellFormedStore c'.getEnv.store c'.getEnv.factory ∧ c'.getEnv.factory = c.getEnv.factory := by
  induction hrun with
  | refl => exact fun h => ⟨h, rfl⟩
  | step x _ y _ _ hstep _ ih =>
    intro h
    have hs : WellFormedStore y.getEnv.store y.getEnv.factory ∧
        y.getEnv.factory = x.getEnv.factory := by
      cases hstep with
      | step_cmd hc => exact ⟨evalCommandE_storeWellDefined π hc h, rfl⟩
      | _ => exact ⟨h, rfl⟩
    obtain ⟨h', hf⟩ := ih hs.1
    exact ⟨h', hf.trans hs.2⟩

/-- The `assert`s of `L` run, leaving the store unchanged, emitting their conditions. -/
private theorem run_asserts {π : String → Option Procedure} (G : DetCFG) (l : String)
    (tr : Imperative.TransferCmd String Expression) (ρ : Imperative.Env Expression) :
    ∀ (L : List (String × Procedure.Check)),
      ReflTransTrace (CStep π)
        (.inBlock G l (L.map (fun p => .cmd (.assert p.1 p.2.expr p.2.md))) tr ρ)
        (L.map fun p => .assert
          { factory := ρ.factory, store := ρ.store, label := p.1, expr := p.2.expr,
            metadata := p.2.md })
        (.inBlock G l [] tr ρ)
  | [] => .refl _
  | _ :: L => .step _ _ _ _ _ (.step_cmd (.cmd_sem EvalCmdE.eval_assert)) (run_asserts G l tr ρ L)

/-- From a finished configuration of `C`, the bracketed CFG runs the `assert`s of the checked
    postconditions `L` in the final environment, unless the block `C` finished in has an
    `assume false`, which `t` then holds. -/
private theorem tail_run {π : String → Option Procedure} {F : Lambda.Factory CoreLParams}
    {C : DetCFG} {reqs ens : List Command} {L : List (String × Procedure.Check)}
    (hens : ens = L.map fun q => .cmd (.assert q.1 q.2.expr q.2.md))
    {t : Trace Expression} {ρ' : Imperative.Env Expression}
    {b : CFGConfig String Command Expression}
    (hs : Sim F C reqs ens t (.terminal ρ') b)
    (hval : WellFormedSemanticEvalVal ρ'.factory) :
    FalseAssumed F t ∨ ∃ b', ReflTransTrace (CStep π) b
      (L.map fun q => .assert
        { factory := ρ'.factory, store := ρ'.store, label := q.1, expr := q.2.expr,
          metadata := q.2.md }) b' := by
  subst hens
  obtain ⟨-, l, blk, md, hl, htr, ha, rfl⟩ := hs
  by_cases hr : retB blk
  · simp only [tailB, hr, ite_true]
    cases hx : exitB C (L.map fun q => .cmd (.assert q.1 q.2.expr q.2.md)) with
    | none => exact .inr ⟨_, by simpa [htr] using run_asserts (π := π) _ l _ ρ' L⟩
    | some x =>
      refine .inr ⟨_, .step _ [] _ _ _ (.goto_true (hval.eval_tt ρ'.store))
        (.step _ [] _ _ _ (.fetch (lookup_bracket_exit (reqs := reqs) hx))
          (run_asserts (π := π) _ x _ ρ' L))⟩
  · refine .inl ?_
    simp only [retB, htr, Bool.not_eq_true', Bool.not_eq_false] at hr
    obtain ⟨c, hc, hm⟩ := List.any_eq_true.1 hr
    refine ha c hc ?_
    split at hm
    · exact ⟨_, _, _, rfl⟩
    · cases hm

/-- **Valid assertions of the bracketed CFG give the contract triple of the CFG body.**  Let
    `B` be the CFG the passive VC phase checks for the CFG body `cfg` of `p`, `bracketCfgSpec cfg
    (headerTypeDecls p.header ++ oldSnapshotDecls p.header ++ requiresAssumes p.spec)
    (ensuresCmds p.spec)`. Suppose every assertion of every finite run of `B` is valid
    (`AllAssertsValidOnTracesWhen`, conditions read by `DenoteBasedInterp F`) from every
    environment over `F` satisfying `A` and `B`'s gate (`CFGInitEnvWF`). Then, for every entry
    `ρEntry`, `cfg` satisfies the triple that `Procedure.contractTriple` states for a CFG body:
    from `ρEntry`, when it satisfies the contract precondition (`Procedure.contractPre`) and `A`,
    every assertion of every finite run of `cfg` is valid, and every finished run whose
    assumptions are satisfiable ends in an environment whose store, projected through
    `ρEntry`'s, satisfies the checked postconditions (`Procedure.contractPost`). This holds when
    the parameter and snapshot names are pairwise distinct (`BracketDeclsNodup`), no run of `cfg`
    comes back to its entry block (`EntryNotReentered`), the contract reads only parameters and
    snapshots (`ContractReadsDeclared`), and `A` holds after removing the parameters and
    snapshots from the store.

    Each condition is needed. `bracketCfgSpec` puts the declarations and the `assume`s before the
    commands of the entry block itself, so a run that comes back to the entry block declares a
    parameter again and is stuck there: with an in-out `k`, `requires k == 0`, and the entry block
    `a: assert k == 0; k := 1; goto a`, the contract fails at the second visit while every run
    of `B` stops before the second `assert`. A postcondition reading a variable the body declares
    holds in `B` and fails on the projected store; two parameters of one name make `B`'s second
    declaration stuck. -/
theorem bracketCfgSpec_tripleUnstructured (π : String → Option Procedure)
    (params : InitEnvWFParams) (F : Lambda.Factory CoreLParams)
    (A : Imperative.Env Expression → Prop) {p : Procedure} {cfg : DetCFG}
    (hnodup : BracketDeclsNodup p.header) (hentry : EntryNotReentered cfg)
    (hclosed : ContractReadsDeclared p)
    (hA : ∀ ρ : Imperative.Env Expression, A ρ →
      A { ρ with store := dropVars (bracketDeclNames p.header) ρ.store })
    (hvalid : AllAssertsValidOnTracesWhen (EventLang.coreCFG π) (DenoteBasedInterp F)
      (fun ρ => ρ.factory.factory = F ∧ A ρ ∧ CFGInitEnvWF params
        (bracketCfgSpec cfg (headerTypeDecls p.header ++ oldSnapshotDecls p.header ++
          requiresAssumes p.spec) (ensuresCmds p.spec)) ρ)
      (bracketCfgSpec cfg (headerTypeDecls p.header ++ oldSnapshotDecls p.header ++
        requiresAssumes p.spec) (ensuresCmds p.spec)))
    (ρEntry : Imperative.Env Expression) :
    Hoare.TripleUnstructured π params
      (fun ρ => (Hoare.Procedure.contractPre F p ρ ∧ A ρ) ∧ ρ = ρEntry) cfg
      (fun ρ' => Hoare.Procedure.contractPost F p
        { ρ' with store := Imperative.projectStore ρEntry.store ρ'.store })
      (factory := F) := by
  rintro ρ ⟨⟨⟨hpre, hfac, hold, hin, hout, -⟩, hAρ⟩, rfl⟩ hg
  have hwf := hg.storeWellDefined
  have hpreT : ∀ w, Trace.AssumptionsHold Expression (DenoteBasedInterp F) w
      (p.spec.preconditions.toList.map fun q => .assume
        { factory := ρ.factory, store := ρ.store, label := q.1, expr := q.2.expr,
          metadata := q.2.md }) := by
    intro w c hc
    obtain ⟨q, hq, he⟩ := List.mem_map.1 hc
    cases he
    exact hpre q.1 q.2 hq w
  have hmain : ∀ c t, ReflTransTrace (CStep π) (.atBlock cfg cfg.entry ρ) t c →
      (t = [] ∧ c = .atBlock cfg cfg.entry ρ) ∨ ∃ b', ReflTransTrace (CStep π)
        (.atBlock (bracketCfgSpec cfg (headerTypeDecls p.header ++
          oldSnapshotDecls p.header ++ requiresAssumes p.spec) (ensuresCmds p.spec)) cfg.entry
          { ρ with store := dropVars (bracketDeclNames p.header) ρ.store })
        ((p.spec.preconditions.toList.map fun q => .assume
          { factory := ρ.factory, store := ρ.store, label := q.1, expr := q.2.expr,
            metadata := q.2.md }) ++ t) b' ∧
        Sim F cfg (headerTypeDecls p.header ++ oldSnapshotDecls p.header ++
          requiresAssumes p.spec) (ensuresCmds p.spec) t c b' ∧
        CFGInitEnvWF params (bracketCfgSpec cfg (headerTypeDecls p.header ++
          oldSnapshotDecls p.header ++ requiresAssumes p.spec) (ensuresCmds p.spec))
          { ρ with store := dropVars (bracketDeclNames p.header) ρ.store } := by
    intro c t hrun
    cases hrun with
    | refl => exact .inl ⟨rfl, rfl⟩
    | step _ _ _ rest _ hstep hrest =>
      cases hstep with
      | fetch hl =>
        obtain ⟨b', hb, hs⟩ := sim_run hentry hrest (t := [])
          ⟨rfl, hfac, _, [], hl, .refl _, rfl, rfl, fun _ h => absurd h List.not_mem_nil, rfl⟩
        exact .inr ⟨b', (prefix_run hl hnodup hg.var hwf hin hout hold).trans _ hb,
          by simpa using hs, gate_bracket hl hclosed hg hin hout hold⟩
  refine ⟨fun c t hrun => ?_, fun ρ' t hterm ⟨w, hw⟩ => ?_⟩
  · rcases hmain c t hrun with ⟨rfl, -⟩ | ⟨b', hb, -, hgate⟩
    · trivial
    · have hv := hvalid { ρ with store := dropVars (bracketDeclNames p.header) ρ.store } b' _
        ⟨hfac, hA _ hAρ, hgate⟩ hb
      exact (Trace.AssertionsValid_iff_assertionsHoldIn _ _).2 fun w =>
        holdIn_right ((Trace.AssertionsValid_iff_assertionsHoldIn _ _).1 hv w) (hpreT w)
  · have hrun : ReflTransTrace (CStep π) (.atBlock cfg cfg.entry ρ) t (.terminal ρ') :=
      hterm.elim id fun ⟨_, h⟩ => h
    rcases hmain _ t hrun with ⟨-, he⟩ | ⟨b', hb, hs, hgate⟩
    · cases he
    obtain ⟨hwf', hf'⟩ := run_wf hrun hwf
    have hF' : ρ'.factory.factory = F := (congrArg _ hf').trans hfac
    rcases tail_run (π := π) (ensuresCmds_eq p.spec) hs (hf' ▸ hg.val) with
      ⟨fac, σ, lab, m, md, hfF, hm⟩ | ⟨b'', hb''⟩
    · rcases hw _ hm with ⟨-, he⟩ | ⟨hne, -⟩
      · exact absurd he (eval_false_ne _ _ _)
      · exact absurd hfF hne
    have hv := hvalid { ρ with store := dropVars (bracketDeclNames p.header) ρ.store } b'' _
      ⟨hfac, hA _ hAρ, hgate⟩ (hb.trans _ hb'')
    have hall := holdIn_asserts _ (holdIn_right
      ((Trace.AssertionsValid_iff_assertionsHoldIn _ _).1 hv w) ((hpreT w).append hw))
    intro label check hmem hattr world
    refine .inl ⟨hF', ?_⟩
    rcases hall (label, check) (List.mem_filter.2 ⟨hmem, by simpa using hattr⟩) with
      ⟨-, he⟩ | ⟨hne, -⟩
    · refine Eq.trans ?_ he
      have hmc : CmdExt.cmd (Cmd.assert label check.expr check.md) ∈ ensuresCmds p.spec := by
        rw [ensuresCmds_eq]
        exact List.mem_map.2 ⟨(label, check), List.mem_filter.2 ⟨hmem, by simpa using hattr⟩, rfl⟩
      have hagree : ∀ x ∈ HasFvars.getFvars check.expr,
          Imperative.projectStore ρ.store ρ'.store x = ρ'.store x := by
        intro x hx
        have hxD := hclosed x (List.mem_flatMap.2 ⟨_, List.mem_append_right _ hmc, hx⟩)
        simp [Imperative.projectStore, decls_defined hwf hin hout hold x hxD]
      show Expression.eval ρ'.factory (Imperative.projectStore ρ.store ρ'.store) check.expr =
        Expression.eval ρ'.factory ρ'.store check.expr
      simp only [CFGConfig.getEnv] at hwf' hf'
      rw [hf'] at hwf' ⊢
      refine hg.exprCongr _ _ _ (fun x v h => hwf' x v ?_) hwf' hagree
      simp only [Imperative.projectStore] at h
      split at h
      · exact h
      · cases h
    · exact absurd hF' hne

end -- public section

end PassiveVC
end Core
