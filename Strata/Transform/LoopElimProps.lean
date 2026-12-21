/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.LoopElim
public import Strata.DL.Imperative.StmtProps
public import Strata.Languages.Core.Logic.LangDef
public import Strata.Transform.CoreTransformProps
import Strata.Languages.Core.ExpressionsProps
import all Strata.Languages.Core.Factory
import all Strata.Transform.LoopElim
import all Strata.Languages.Core.AbstractionMarkers
import all Strata.Transform.CoreTransform
import all Strata.DL.Imperative.Cmd
import all Strata.DL.Imperative.Stmt
import Strata.Languages.Core.ProgramProps
import Strata.Languages.Core.StatementProps
import Strata.Util.StringProps
import all Strata.Languages.Core.MarkerLabels
import Strata.Languages.Core.NameSetsProps
public import Strata.Languages.Core.Typing.Props.ProgramTypeProps
import all Strata.Languages.Core.CoreGen
import all Strata.Languages.Core.Statement
import all Strata.Languages.Core.Procedure
import all Strata.Languages.Core.Expressions
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.FactoryWF
import all Strata.DL.Lambda.LExprWF

/-! # Properties of loop elimination

`LoopElim.StmtRel lp s s'` (`LoopElim.BlockRel lp` for lists) says that `s'` is `s` with every loop
replaced by its passive encoding (`Stmt.loopPassive`) over its loop-carried variables
(`Block.carriedVars`), when its body exits to no label starting with the prefix reserved for
the labels the encoding mints, `lp`, with the loops of its body eliminated the same way. The
pure pass `Block.loopElim`, which mints its labels under `Core.loopElimPrefix`, returns such a list
for an input exiting to no such label (`Block.loopElim_rel`), in particular for an input
satisfying the gate `BlockInitEnvWF` with that prefix reserved for block labels
(`Core.LoopElim.blockRel_of_loopElim`).

`StmtRelSome D E` (`BlockRelSome` for lists) eliminates some loops that way and keeps the other
statements unchanged, each loop numbered by a name satisfying `D` and none of the numbers `E` of
the loops around it; it is `BlockRel` when the output has no loop (`BlockRelSome.blockRel`). One
pass of the Core pass, `runProgram removeLoop`, eliminates the outermost loops of every procedure
body it has not eliminated yet, with their bodies unchanged, numbered by names its generator has
not drawn before (`StmtRelStep`), so it keeps every procedure body related to that of `p` this way
(`BlockRelSome.trans_step`), with fewer loops when it reports a change and none when it reports
none. After at most `Core.numLoops p + 1` passes, as `Core.loopElim` runs them, no loop is left
(`Core.LoopElim.loopElim_declBodyRel_blockRelSome`, through `Transform.runProgramUntil_bodyRel`).
A successful run of the phase is one of the
pass (`Core.LoopElim.loopElim_of_loopElimPipelinePhase`).

Related lists define the same variables (`BlockRel.mem_definedVars`), declare no new
`init` types (`BlockRel.initTypes`) and have the same `exit` targets (`BlockRel.labels`); the
output is def-use well formed wherever the input is
(`BlockRel.defUseWellFormed`) and has its free-variable annotations checked wherever the input
does (`BlockRel.fvarTypesWellAnnotated`), provided negation (`HasBoolOps.not`) reads no new
variable, refers to no new undeclared operator and adds no new annotated occurrence.  For Core,
the output satisfies the gate `BlockInitEnvWF` wherever the input does, at the input's
parameters without any block-label reservation (`Core.LoopElim.blockInitEnvWF_of_blockRel`).
`Core.LoopElim.single_blockRel` turns one related pair into a transformation for the trace
theorems of `LoopElimCoreCorrect`.

The properties of the pure pass and of the Core pass of `LoopElim.lean` are kept together here:
`BlockRel` relates both to their inputs.  For the Core pass, `Core.LoopElim.loopElim_blockRel`
states it for a whole program and `Core.LoopElim.loopElim_body_blockRel` for one procedure
body.

The type checker rejects a block labeled like a block around it, and the encoding labels its
blocks by the loop's number (`LoopElim.arbitraryIterLabel`, `LoopElim.havocLabel`), so typing
needs the numbers that `BlockRelSome` records. The output is typed
(`Core.TypeSpec.StatementsWellTyped`) wherever the input is, when no block label of the input
starts with `lp` and the context's `Bool.Not` is Core's and it registers the
types of `Core.KnownTypes` (`Core.LoopElim.BlockRelSome.wellTyped`), so its procedure is typed
(`Core.LoopElim.procWellTyped_of_blockRelSome`). -/

-- `CmdExt.hasHavoc_eq`, imported through `CoreTransformProps`, unfolds the havocs of the
-- encoding before the `havocs_*` lemmas below can rewrite them.
attribute [-simp] Imperative.CmdExt.hasHavoc_eq

namespace Imperative
namespace LoopElim

public section

variable {P : PureExpr} [HasFvar P] [HasFvars P] [HasBoolOps P]
variable {lp : String}

mutual
/-- `s'` is `s` with its loops eliminated: each loop without invariants and measure becomes its
    passive encoding, numbered `n`, when its body exits to no label starting with the label prefix
    `lp` the encoding labels its blocks under. -/
inductive StmtRel (lp : String) : Stmt P (CmdExt P) → Stmt P (CmdExt P) → Prop where
  | cmd (c : CmdExt P) : StmtRel lp (.cmd c) (.cmd c)
  | exit (l : String) (md : MetaData P) : StmtRel lp (.exit l md) (.exit l md)
  | block {l : String} {bss bss' : List (Stmt P (CmdExt P))} {md : MetaData P} :
      BlockRel lp bss bss' → StmtRel lp (.block l bss md) (.block l bss' md)
  | ite {c : ExprOrNondet P} {tss tss' ess ess' : List (Stmt P (CmdExt P))}
      {md : MetaData P} :
      BlockRel lp tss tss' → BlockRel lp ess ess' →
        StmtRel lp (.ite c tss ess md) (.ite c tss' ess' md)
  | loop {g : ExprOrNondet P} {body body' : List (Stmt P (CmdExt P))} {md : MetaData P}
      (n : String) :
      BlockRel lp body body' → (∀ l ∈ Block.labels body, l.startsWith lp = false) →
      StmtRel lp (.loop g none [] body md)
        (Stmt.loopPassive lp n g (Block.carriedVars body) body' md)

/-- `ss'` is `ss` with its loops eliminated, statement by statement (`StmtRel`). -/
inductive BlockRel (lp : String) :
    List (Stmt P (CmdExt P)) → List (Stmt P (CmdExt P)) → Prop where
  | nil : BlockRel lp [] []
  | cons {s s' : Stmt P (CmdExt P)} {ss ss' : List (Stmt P (CmdExt P))} :
      StmtRel lp s s' → BlockRel lp ss ss' → BlockRel lp (s :: ss) (s' :: ss')
end

/-! ## The pure pass -/

/-- A loop is related by `StmtRel` only to its passive encoding, numbered by some `n`, over its
    loop-carried variables, with in place of its body a list `body'` that is its body with its
    loops eliminated (`BlockRel`); and its body exits to no label starting with `lp`. -/
theorem StmtRel.loop_inv {g : ExprOrNondet P} {m : Option P.Expr} {inv : List (String × P.Expr)}
    {body : List (Stmt P (CmdExt P))} {md : MetaData P} {s' : Stmt P (CmdExt P)}
    (h : StmtRel lp (.loop g m inv body md) s') :
    ∃ n body', BlockRel lp body body' ∧
      (∀ l ∈ Block.labels body, l.startsWith lp = false) ∧
      s' = Stmt.loopPassive lp n g (Block.carriedVars body) body' md := by
  cases h with
  | loop n hb hl => exact ⟨n, _, hb, hl, rfl⟩

mutual
/-- A successful `Stmt.loopElimM` eliminates the loops of a statement that exits to no label
    starting with `Core.loopElimPrefix`. -/
private theorem _root_.Imperative.Stmt.loopElimM_rel :
    ∀ (s : Stmt P (CmdExt P)) (γ : StringGenState) {s' : Stmt P (CmdExt P)} {γ' : StringGenState},
    Stmt.loopElimM s γ = some (s', γ') →
    (∀ l ∈ Stmt.labels s, l.startsWith Core.loopElimPrefix = false) →
      StmtRel Core.loopElimPrefix s s'
  | .loop g m inv body md, γ, s', γ', h, hl => by
    cases m with
    | some _ => simp [Stmt.loopElimM] at h
    | none =>
      cases inv with
      | cons _ _ => simp [Stmt.loopElimM] at h
      | nil =>
        simp only [Stmt.loopElimM] at h
        split at h
        · rename_i body' γ1 hb
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          have hl : ∀ l ∈ Block.labels body, l.startsWith Core.loopElimPrefix = false := by
            simpa [Stmt.labels] using hl
          exact .loop _ (Block.loopElimM_rel body _ hb hl) hl
        · cases h
  | .block l bss md, γ, s', γ', h, hl => by
    simp only [Stmt.loopElimM] at h
    split at h
    · rename_i bss' γ1 hb
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact .block (Block.loopElimM_rel bss _ hb (by simpa [Stmt.labels] using hl))
    · cases h
  | .ite c tss ess md, γ, s', γ', h, hl => by
    simp only [Stmt.loopElimM] at h
    split at h
    · rename_i tss' γ1 ht
      split at h
      · rename_i ess' γ2 he
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simp only [Stmt.labels, List.mem_append] at hl
        exact .ite (Block.loopElimM_rel tss _ ht fun l h => hl l (.inl h))
          (Block.loopElimM_rel ess _ he fun l h => hl l (.inr h))
      · cases h
    · cases h
  | .cmd c, γ, s', γ', h, _ => by
    simp only [Stmt.loopElimM, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact .cmd c
  | .exit l md, γ, s', γ', h, _ => by
    simp only [Stmt.loopElimM, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact .exit l md

/-- A successful `Block.loopElimM` eliminates the loops of a list that exits to no label
    starting with `Core.loopElimPrefix`. -/
private theorem _root_.Imperative.Block.loopElimM_rel :
    ∀ (ss : List (Stmt P (CmdExt P))) (γ : StringGenState)
    {ss' : List (Stmt P (CmdExt P))} {γ' : StringGenState},
    Block.loopElimM ss γ = some (ss', γ') →
    (∀ l ∈ Block.labels ss, l.startsWith Core.loopElimPrefix = false) →
      BlockRel Core.loopElimPrefix ss ss'
  | [], γ, ss', γ', h, _ => by
    simp only [Block.loopElimM, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact .nil
  | s :: rest, γ, ss', γ', h, hl => by
    simp only [Block.loopElimM] at h
    split at h
    · rename_i s' γ1 hs
      split at h
      · rename_i rest' γ2 hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simp only [Block.labels, List.mem_append] at hl
        exact .cons (Stmt.loopElimM_rel s _ hs fun l h => hl l (.inl h))
          (Block.loopElimM_rel rest _ hr fun l h => hl l (.inr h))
      · cases h
    · cases h
end

/-- The output of the pure pass `Block.loopElim` is its input with its loops eliminated, when
    the input exits to no label starting with `Core.loopElimPrefix`. -/
theorem _root_.Imperative.Block.loopElim_rel {ss ss' : List (Stmt P (CmdExt P))}
    (h : Block.loopElim ss = some ss')
    (hl : ∀ l ∈ Block.labels ss, l.startsWith Core.loopElimPrefix = false) :
    BlockRel Core.loopElimPrefix ss ss' := by
  simp only [Block.loopElim, Option.map_eq_some_iff] at h
  obtain ⟨⟨_, γ⟩, h, rfl⟩ := h
  exact Block.loopElimM_rel ss _ h hl

/-! ## Variables, `init` types and well-formedness of the output -/

omit [HasBoolOps P] in
/-- A list of havocs defines no variable. -/
private theorem havocs_definedVars (M : List P.Ident) (md : MetaData P) (b : Bool) :
    Block.definedVars
      (M.map fun n => Stmt.cmd (P := P) (HasHavoc.havoc (P := P) (CmdT := CmdExt P) n md)) b =
      [] := by
  induction M with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.map_cons, Block.definedVars, ih, List.append_nil]
    rfl

/-- The variables the passive encoding of a loop defines are those its body defines, at any
    nesting depth; it defines none at top level. -/
private theorem loopPassive_definedVars (n : String) (g : ExprOrNondet P) (M : List P.Ident)
    (body' : List (Stmt P (CmdExt P))) (md : MetaData P) (b : Bool) :
    Stmt.definedVars (Stmt.loopPassive lp n g M body' md) b =
      if b then [] else Block.definedVars body' false := by
  cases b <;> cases g <;>
    simp [Stmt.loopPassive, LoopElim.havocBlock, LoopElim.enterAssume, LoopElim.exitAssume,
      havocs_definedVars, HasPassiveCmds.assume,
      HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars]

mutual
/-- A statement and its output define the same variables. -/
theorem StmtRel.mem_definedVars {s s' : Stmt P (CmdExt P)} (h : StmtRel lp s s') (b : Bool)
    (x : P.Ident) : x ∈ Stmt.definedVars s' b ↔ x ∈ Stmt.definedVars s b := by
  match h with
  | .cmd _ | .exit _ _ => exact .rfl
  | .block hb =>
    cases b <;> simp [Stmt.definedVars, hb.mem_definedVars false x]
  | .ite ht he =>
    cases b <;> simp [Stmt.definedVars, ht.mem_definedVars false x, he.mem_definedVars false x]
  | .loop _ hb _ =>
    rw [loopPassive_definedVars]
    cases b <;> simp [Stmt.definedVars, hb.mem_definedVars false x]

/-- A list and its output define the same variables. -/
theorem BlockRel.mem_definedVars {ss ss' : List (Stmt P (CmdExt P))} (h : BlockRel lp ss ss')
    (b : Bool) (x : P.Ident) : x ∈ Block.definedVars ss' b ↔ x ∈ Block.definedVars ss b := by
  match h with
  | .nil => exact .rfl
  | .cons hs hr =>
    simp [Block.definedVars, hs.mem_definedVars b x, hr.mem_definedVars b x]
end

omit [HasFvar P] [HasFvars P] [HasBoolOps P] in
/-- A list of havocs declares no `init` type. -/
private theorem havocs_initTypes (M : List P.Ident) (md : MetaData P) :
    Block.initTypes
      (M.map fun n => Stmt.cmd (P := P) (HasHavoc.havoc (P := P) (CmdT := CmdExt P) n md)) =
      [] := by
  induction M with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.map_cons, Block.initTypes, ih, List.append_nil]
    rfl

mutual
/-- The output of a statement declares only `init` types the statement declares. -/
theorem StmtRel.initTypes {s s' : Stmt P (CmdExt P)} (h : StmtRel lp s s') :
    ∀ ty ∈ Stmt.initTypes s', ty ∈ Stmt.initTypes s := by
  match h with
  | .cmd _ | .exit _ _ => exact fun _ h => h
  | .block hb => simpa [Stmt.initTypes] using hb.initTypes
  | .ite ht he =>
    intro ty hty
    simp only [Stmt.initTypes, List.mem_append] at hty ⊢
    exact hty.imp (ht.initTypes ty) (he.initTypes ty)
  | @StmtRel.loop _ _ _ _ _ g body body' md n hb _ =>
    intro ty hty
    have hb := hb.initTypes
    cases g <;>
      simp_all [Stmt.loopPassive, LoopElim.havocBlock, LoopElim.enterAssume,
        LoopElim.exitAssume, Stmt.initTypes, havocs_initTypes,
        HasPassiveCmds.assume, HasInitTypesImp.initTypes, CmdExt.initTypes, Cmd.initTypes,
        Block.initTypes]

/-- The output of a list declares only `init` types the list declares. -/
theorem BlockRel.initTypes {ss ss' : List (Stmt P (CmdExt P))} (h : BlockRel lp ss ss') :
    ∀ ty ∈ Block.initTypes ss', ty ∈ Block.initTypes ss := by
  match h with
  | .nil => exact fun _ h => h
  | .cons hs hr =>
    intro ty hty
    simp only [Block.initTypes, List.mem_append] at hty ⊢
    exact hty.imp (hs.initTypes ty) (hr.initTypes ty)
end

mutual
/-- A statement and its output have the same `exit` targets. -/
theorem StmtRel.labels {s s' : Stmt P (CmdExt P)} (h : StmtRel lp s s') :
    Stmt.labels s' = Stmt.labels s := by
  match h with
  | .cmd _ | .exit _ _ => rfl
  | .block hb => simp [Stmt.labels, hb.labels]
  | .ite ht he => simp [Stmt.labels, ht.labels, he.labels]
  | @StmtRel.loop _ _ _ _ _ g body body' md n hb _ =>
    cases g <;>
      simp [Stmt.loopPassive, LoopElim.havocBlock, LoopElim.enterAssume, LoopElim.exitAssume,
        Stmt.labels, Block.labels, Block.labels_map_cmd, hb.labels]

/-- A list and its output have the same `exit` targets. -/
theorem BlockRel.labels {ss ss' : List (Stmt P (CmdExt P))} (h : BlockRel lp ss ss') :
    Block.labels ss' = Block.labels ss := by
  match h with
  | .nil => rfl
  | .cons hs hr => simp [Block.labels, hs.labels, hr.labels]
end

mutual
/-- A statement and its output have the same loop measures. -/
theorem StmtRel.measures {s s' : Stmt P (CmdExt P)} (h : StmtRel lp s s') :
    Stmt.measures s' = Stmt.measures s := by
  match h with
  | .cmd _ | .exit _ _ => rfl
  | .block hb => simp [Stmt.measures, hb.measures]
  | .ite ht he => simp [Stmt.measures, ht.measures, he.measures]
  | @StmtRel.loop _ _ _ _ _ g body body' md n hb _ =>
    cases g <;>
      simp [Stmt.loopPassive, LoopElim.havocBlock, LoopElim.enterAssume, LoopElim.exitAssume,
        Stmt.measures, Block.measures, Block.measures_map_cmd, hb.measures]

/-- A list and its output have the same loop measures. -/
theorem BlockRel.measures {ss ss' : List (Stmt P (CmdExt P))} (h : BlockRel lp ss ss') :
    Block.measures ss' = Block.measures ss := by
  match h with
  | .nil => rfl
  | .cons hs hr => simp [Block.measures, hs.measures, hr.measures]
end

/-- A statement and its output define the same variables, with the same declared types, in the
    enclosing scope. -/
private theorem StmtRel.typedDefinedVars {s s' : Stmt P (CmdExt P)} (h : StmtRel lp s s') :
    Stmt.typedDefinedVars s' = Stmt.typedDefinedVars s := by
  cases h <;> rfl

section DefUse
variable [HasOps P]

omit [HasBoolOps P] in
/-- A list of havocs of defined variables is def-use well formed. -/
private theorem havocs_defUseWellFormed {D df : P.Ident → Bool} (M : List P.Ident) (md : MetaData P)
    (hM : ∀ x ∈ M, D x = true) :
    Block.defUseWellFormed D df
      (M.map fun n => Stmt.cmd (P := P) (HasHavoc.havoc (P := P) (CmdT := CmdExt P) n md)) =
      true := by
  induction M with
  | nil => rfl
  | cons x M ih =>
    simp only [List.map_cons, Block.defUseWellFormed, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · simp [Stmt.defUseWellFormed, HasHavoc.havoc, HasVarsImp.readVars, CmdExt.readVars,
        Cmd.getVars, ExprOrNondet.getVars, HasVarsImp.modifiedVars, CmdExt.modifiedVars,
        Cmd.modifiedVars, HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars,
        HasOpsImp.getOps, CmdExt.getOps, Cmd.getOps, hM x (by simp)]
    · have : (fun n => D n || decide (n ∈ Stmt.definedVars (P := P)
          (Stmt.cmd (HasHavoc.havoc (P := P) (CmdT := CmdExt P) x md)) true)) = D := by
        funext n
        simp [Stmt.definedVars, HasHavoc.havoc, HasVarsImp.definedVars, CmdExt.definedVars,
          Cmd.definedVars]
      rw [this]
      exact ih fun y hy => hM y (by simp [hy])

omit [HasBoolOps P] in
/-- The loop-carried variables of a def-use well-formed body are defined at its entry. -/
theorem defined_of_mem_carriedVars {D df : P.Ident → Bool} {body : List (Stmt P (CmdExt P))}
    (hdu : Block.defUseWellFormed D df body = true) {x : P.Ident}
    (hx : x ∈ Block.carriedVars body) : D x = true := by
  simp only [Block.carriedVars, List.mem_filter, decide_eq_true_eq] at hx
  exact Block.defined_of_mem_touchedVars (fun _ _ h => h) hdu
    (by simp [Block.touchedVars, Block.modifiedOrDefinedVars, hx.1]) hx.2

mutual
/-- The output of a def-use well-formed statement is def-use well formed, provided negation
    reads no new variable and refers to no new undeclared operator, and the `true` literal of
    the encoding's marker of a nondeterministic guard reads no variable and refers to no
    operator. -/
theorem StmtRel.defUseWellFormed {s s' : Stmt P (CmdExt P)} (h : StmtRel lp s s')
    {D df : P.Ident → Bool}
    (hnotFv : ∀ g : P.Expr, ∀ x ∈ HasFvars.getFvars (HasBoolOps.not g), x ∈ HasFvars.getFvars g)
    (hnotOps : ∀ g : P.Expr, ∀ o ∈ HasOps.getOps (HasBoolOps.not g),
      o ∈ HasOps.getOps g ∨ df o = true)
    (httFv : HasFvars.getFvars (HasBool.tt (P := P)) = [])
    (httOps : HasOps.getOps (HasBool.tt (P := P)) = [])
    (hdu : Stmt.defUseWellFormed D df s = true) : Stmt.defUseWellFormed D df s' = true := by
  match h with
  | .cmd _ | .exit _ _ => exact hdu
  | .block hb =>
    simp only [Stmt.defUseWellFormed] at hdu ⊢
    exact hb.defUseWellFormed hnotFv hnotOps httFv httOps hdu
  | .ite ht he =>
    simp only [Stmt.defUseWellFormed, Bool.and_eq_true] at hdu ⊢
    exact ⟨⟨hdu.1.1, ht.defUseWellFormed hnotFv hnotOps httFv httOps hdu.1.2⟩,
      he.defUseWellFormed hnotFv hnotOps httFv httOps hdu.2⟩
  | @StmtRel.loop _ _ _ _ _ g body body' md n hb _ =>
    simp only [Stmt.defUseWellFormed, Bool.and_eq_true, Option.map_none, Option.getD_none,
      List.all_nil, List.flatMap_nil, and_true] at hdu
    obtain ⟨⟨hg, hgo⟩, hbody⟩ := hdu
    have hbody' := hb.defUseWellFormed hnotFv hnotOps httFv httOps hbody
    have hM := havocs_defUseWellFormed (df := df) (Block.carriedVars body) md
      fun _ hx => defined_of_mem_carriedVars hbody hx
    cases g with
    | det g =>
      simp only [ExprOrNondet.getVars, List.all_eq_true] at hg hgo
      simp only [Stmt.loopPassive, havocBlock, enterAssume, HasPassiveCmds.assume,
        List.cons_append, List.nil_append, exitAssume, Stmt.defUseWellFormed, ExprOrNondet.getVars,
        Block.defUseWellFormed, hM, HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars,
        Stmt.definedVars, ↓reduceIte, List.not_mem_nil, decide_false, Bool.or_false,
        HasVarsImp.modifiedVars, CmdExt.modifiedVars, Cmd.modifiedVars, List.all_nil,
        Bool.and_true, HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars,
        Bool.not_eq_true, Bool.decide_eq_false, HasOpsImp.getOps, CmdExt.getOps, Cmd.getOps,
        hbody', Bool.true_and, Bool.and_eq_true, List.all_eq_true]
      have hgo' : ∀ x ∈ HasOps.getOps g, df x = true := by
        simpa [ExprOrNondet.getOps] using hgo
      exact ⟨⟨hg, hgo⟩, ⟨hg, hgo'⟩, fun x hx => hg x (hnotFv g x hx),
        fun o ho => (hnotOps g o ho).elim (hgo' o) id⟩
    | nondet =>
      simp [Stmt.loopPassive, LoopElim.havocBlock, LoopElim.enterAssume, LoopElim.exitAssume,
        Stmt.defUseWellFormed, Block.defUseWellFormed, hM, hbody', ExprOrNondet.getVars,
        Stmt.definedVars, ExprOrNondet.getOps, HasPassiveCmds.assume, HasVarsImp.readVars,
        CmdExt.readVars, Cmd.getVars, HasOpsImp.getOps, CmdExt.getOps, Cmd.getOps, httFv, httOps,
        HasVarsImp.modifiedVars, CmdExt.modifiedVars, Cmd.modifiedVars, HasVarsImp.definedVars,
        CmdExt.definedVars, Cmd.definedVars]

/-- The output of a def-use well-formed list is def-use well formed, provided negation reads no
    new variable and refers to no new undeclared operator, and the `true` literal of the
    encoding's marker of a nondeterministic guard reads no variable and refers to no
    operator. -/
theorem BlockRel.defUseWellFormed {ss ss' : List (Stmt P (CmdExt P))} (h : BlockRel lp ss ss')
    {D df : P.Ident → Bool}
    (hnotFv : ∀ g : P.Expr, ∀ x ∈ HasFvars.getFvars (HasBoolOps.not g), x ∈ HasFvars.getFvars g)
    (hnotOps : ∀ g : P.Expr, ∀ o ∈ HasOps.getOps (HasBoolOps.not g),
      o ∈ HasOps.getOps g ∨ df o = true)
    (httFv : HasFvars.getFvars (HasBool.tt (P := P)) = [])
    (httOps : HasOps.getOps (HasBool.tt (P := P)) = [])
    (hdu : Block.defUseWellFormed D df ss = true) : Block.defUseWellFormed D df ss' = true := by
  match h with
  | .nil => exact hdu
  | .cons (s := s) (s' := s') hs hr =>
    simp only [Block.defUseWellFormed, Bool.and_eq_true] at hdu ⊢
    have hD : (fun n => D n || decide (n ∈ Stmt.definedVars s' true)) =
        (fun n => D n || decide (n ∈ Stmt.definedVars s true)) := by
      funext n
      simp [hs.mem_definedVars true n]
    rw [hD]
    exact ⟨hs.defUseWellFormed hnotFv hnotOps httFv httOps hdu.1,
      hr.defUseWellFormed hnotFv hnotOps httFv httOps hdu.2⟩
end

end DefUse

omit [HasBoolOps P] in
/-- A list of havocs has its free-variable annotations checked under any typing. -/
private theorem havocs_fvarTypesWellAnnotated (Γ : VarTyping P) (M : List P.Ident)
    (md : MetaData P) :
    Block.fvarTypesWellAnnotated Γ
      (M.map fun n => Stmt.cmd (P := P) (HasHavoc.havoc (P := P) (CmdT := CmdExt P) n md)) := by
  induction M with
  | nil => trivial
  | cons x M ih =>
    refine ⟨fun _ _ h => ?_, ?_⟩
    · simp [HasHavoc.havoc, HasTypedVarsImp.typedReadVars, CmdExt.typedReadVars,
        Cmd.getTypedVars, ExprOrNondet.getTypedVars] at h
    · exact ih

mutual
/-- The output of a statement has its free-variable annotations checked wherever the statement
    does, provided negation adds no annotated occurrence and the `true` literal of the
    encoding's marker of a nondeterministic guard has no annotated occurrence. -/
theorem StmtRel.fvarTypesWellAnnotated {s s' : Stmt P (CmdExt P)} (h : StmtRel lp s s')
    (hnotTy : ∀ g : P.Expr, ∀ p ∈ HasFvars.getTypedFvars (HasBoolOps.not g),
      p ∈ HasFvars.getTypedFvars g)
    (httTy : HasFvars.getTypedFvars (HasBool.tt (P := P)) = [])
    {Γ : VarTyping P} (hw : Stmt.fvarTypesWellAnnotated Γ s) :
    Stmt.fvarTypesWellAnnotated Γ s' := by
  match h with
  | .cmd _ | .exit _ _ => exact hw
  | .block hb => exact hb.fvarTypesWellAnnotated hnotTy httTy hw
  | .ite ht he =>
    exact ⟨hw.1, ht.fvarTypesWellAnnotated hnotTy httTy hw.2.1,
      he.fvarTypesWellAnnotated hnotTy httTy hw.2.2⟩
  | @StmtRel.loop _ _ _ _ _ g body body' md n hb _ =>
    obtain ⟨hg, -, -, hbody⟩ := hw
    have hbody' := hb.fvarTypesWellAnnotated hnotTy httTy hbody
    have hnil : ∀ Γ : VarTyping P, Γ.extend [] = Γ := fun _ => rfl
    have hM := havocs_fvarTypesWellAnnotated Γ (Block.carriedVars body) md
    cases g with
    | det g =>
      refine ⟨hg, ⟨⟨hM, ?_⟩, ?_⟩, trivial⟩
      · refine ⟨fun x ty hx => hg x ty (by simpa [HasPassiveCmds.assume,
          HasTypedVarsImp.typedReadVars, CmdExt.typedReadVars, Cmd.getTypedVars,
          ExprOrNondet.getTypedVars] using hx), ?_⟩
        simpa [hnil, Stmt.typedDefinedVars, LoopElim.havocBlock,
          HasPassiveCmds.assume, HasTypedVarsImp.typedDefinedVars, CmdExt.typedDefinedVars,
          Cmd.typedDefinedVars] using hbody'
      · simp only [Stmt.typedDefinedVars, hnil]
        refine ⟨hM, ?_, trivial⟩
        intro x ty hx
        simp only [HasPassiveCmds.assume, HasTypedVarsImp.typedReadVars,
          CmdExt.typedReadVars, Cmd.getTypedVars] at hx
        exact hg x ty (by simpa [ExprOrNondet.getTypedVars] using hnotTy g _ hx)
    | nondet =>
      have htt : ∀ l x ty, (x, ty) ∈ HasTypedVarsImp.typedReadVars (P := P)
          (HasPassiveCmds.assume (CmdT := CmdExt P) l HasBool.tt md) → False := by
        simp [HasPassiveCmds.assume, HasTypedVarsImp.typedReadVars, CmdExt.typedReadVars,
          Cmd.getTypedVars, httTy]
      refine ⟨hg, ⟨⟨hM, ⟨fun x ty hx => (htt _ x ty hx).elim, ?_⟩⟩, ?_⟩, trivial⟩
      · simpa [hnil, Stmt.typedDefinedVars, LoopElim.havocBlock,
          HasPassiveCmds.assume, HasTypedVarsImp.typedDefinedVars, CmdExt.typedDefinedVars,
          Cmd.typedDefinedVars] using hbody'
      · simp only [Stmt.typedDefinedVars, hnil]
        exact ⟨hM, fun x ty hx => (htt _ x ty hx).elim, trivial⟩

/-- The output of a list has its free-variable annotations checked wherever the list does,
    provided negation adds no annotated occurrence and the `true` literal of the encoding's
    marker of a nondeterministic guard has no annotated occurrence. -/
theorem BlockRel.fvarTypesWellAnnotated {ss ss' : List (Stmt P (CmdExt P))} (h : BlockRel lp ss ss')
    (hnotTy : ∀ g : P.Expr, ∀ p ∈ HasFvars.getTypedFvars (HasBoolOps.not g),
      p ∈ HasFvars.getTypedFvars g)
    (httTy : HasFvars.getTypedFvars (HasBool.tt (P := P)) = [])
    {Γ : VarTyping P} (hw : Block.fvarTypesWellAnnotated Γ ss) :
    Block.fvarTypesWellAnnotated Γ ss' := by
  match h with
  | .nil => exact hw
  | .cons hs hr =>
    refine ⟨hs.fvarTypesWellAnnotated hnotTy httTy hw.1, ?_⟩
    rw [hs.typedDefinedVars]
    exact hr.fvarTypesWellAnnotated hnotTy httTy hw.2
end

omit [HasFvar P] [HasFvars P] [HasBoolOps P] in
/-- A list of havocs has no loop. -/
private theorem havocs_numLoops (M : List P.Ident) (md : MetaData P) :
    Block.numLoops
      (M.map fun n => Stmt.cmd (P := P) (HasHavoc.havoc (P := P) (CmdT := CmdExt P) n md)) =
      0 := by
  induction M with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, Block.numLoops, Stmt.numLoops, ih]

omit [HasFvar P] [HasFvars P] in
/-- The loops of the passive encoding of a loop are those of the list in place of its body. -/
private theorem _root_.Imperative.Stmt.numLoops_loopPassive (n : String) (g : ExprOrNondet P)
    (M : List P.Ident) (body' : List (Stmt P (CmdExt P))) (md : MetaData P) :
    Stmt.numLoops (Stmt.loopPassive lp n g M body' md) = Block.numLoops body' := by
  cases g <;>
    simp [Stmt.loopPassive, LoopElim.havocBlock, LoopElim.enterAssume, LoopElim.exitAssume,
      Stmt.numLoops, Block.numLoops, havocs_numLoops]

/-! ## The labels of the encoding -/

/-- The label of the block of the encoding of loop `n` that holds the arbitrary iteration
    (`Stmt.loopPassive`). -/
abbrev arbitraryIterLabel (lp : String) (n : String) : String :=
  s!"{Core.loopElimBlockPrefix lp}arbitrary_iter_facts_{n}"

/-- The label of the block of the encoding of loop `n` that havocs the loop-carried variables
    (`LoopElim.havocBlock`). -/
abbrev havocLabel (lp : String) (n : String) : String :=
  s!"{Core.loopElimBlockPrefix lp}havoc_{n}"

/-- The label of the arbitrary iteration of the encoding starts with its label prefix `lp`. -/
theorem arbitraryIterLabel_startsWith (n : String) :
    (arbitraryIterLabel lp n).startsWith lp = Bool.true := by
  show ((lp ++ "_") ++ "arbitrary_iter_facts_" ++ n).startsWith lp = Bool.true
  rw [String.append_assoc, String.append_assoc]
  exact String.startsWith_append_self _ _

/-- The label of the havoc block of the encoding of loop `n` starts with its label prefix `lp`. -/
private theorem havocLabel_startsWith (n : String) :
    (havocLabel lp n).startsWith lp = Bool.true := by
  show ((lp ++ "_") ++ "havoc_" ++ n).startsWith lp = Bool.true
  rw [String.append_assoc, String.append_assoc]
  exact String.startsWith_append_self _ _

/-- Loops with different numbers have different labels. -/
private theorem arbitraryIterLabel_inj {n k : String}
    (h : arbitraryIterLabel lp n = arbitraryIterLabel lp k) : n = k := by
  have hl := congrArg String.toList h
  simp only [toString, String.toList_append] at hl
  exact String.toList_inj.mp (List.append_cancel_left hl)

/-- The havoc label of a loop is not the label of an arbitrary iteration. -/
private theorem havocLabel_ne_arbitraryIterLabel (n k : String) :
    havocLabel lp n ≠ (arbitraryIterLabel lp) k := by
  intro h
  have hl := congrArg String.toList h
  simp only [toString, String.toList_append, List.append_assoc] at hl
  have h3 := congrArg List.head? (List.append_cancel_left hl)
  simp at h3

/-! ## Numbering loops apart from the enclosing ones

The type checker rejects a block whose label is that of a block around it, so the Core pass must
number each loop apart from the loops around it: the passive encoding of a loop is a block
labeled by the loop's number around the encodings of the loops of its body. Each pass of the Core
pass eliminates the outermost loops it has not eliminated yet, leaving their bodies unchanged, and
numbers them by names it draws from a generator. `StmtRelStep N D s s'` says that `s'` is `s` with
some loops eliminated, their bodies unchanged, each numbered by a name that does not satisfy `N`
(the names drawn before) and satisfies `D` (those drawn so far). `StmtRelSome D E s s'` says that
`s'` is `s` with some loops eliminated, the other statements kept unchanged, every loop numbered by
a name satisfying `D` and none of the numbers `E` of the loops around it. A list related to `ss` by
`BlockRelSome D []` and then to `ss'` by `BlockRelStep N D'`, with `D` contained in `N` and in
`D'`, is related to `ss'` by `BlockRelSome D' []` (`BlockRelSome.trans_step`). -/

mutual
/-- `s'` is `s` with some loops eliminated, their bodies unchanged, each numbered by a name that
    does not satisfy `N` and satisfies `D`, and the loops inside the other statements treated the
    same way. -/
inductive StmtRelStep (lp : String) (N D : String → Prop) :
    Stmt P (CmdExt P) → Stmt P (CmdExt P) → Prop where
  | cmd (c : CmdExt P) : StmtRelStep lp N D (.cmd c) (.cmd c)
  | exit (l : String) (md : MetaData P) : StmtRelStep lp N D (.exit l md) (.exit l md)
  | block {l : String} {bss bss' : List (Stmt P (CmdExt P))} {md : MetaData P} :
      BlockRelStep lp N D bss bss' → StmtRelStep lp N D (.block l bss md) (.block l bss' md)
  | ite {c : ExprOrNondet P} {tss tss' ess ess' : List (Stmt P (CmdExt P))} {md : MetaData P} :
      BlockRelStep lp N D tss tss' → BlockRelStep lp N D ess ess' →
      StmtRelStep lp N D (.ite c tss ess md) (.ite c tss' ess' md)
  | loop {g : ExprOrNondet P} {body : List (Stmt P (CmdExt P))} {md : MetaData P} (n : String) :
      (∀ l ∈ Block.labels body, l.startsWith lp = false) → ¬ N n → D n →
      StmtRelStep lp N D (.loop g none [] body md)
        (Stmt.loopPassive lp n g (Block.carriedVars body) body md)

/-- `ss'` is `ss` with some loops eliminated, statement by statement (`StmtRelStep`). -/
inductive BlockRelStep (lp : String) (N D : String → Prop) :
    List (Stmt P (CmdExt P)) → List (Stmt P (CmdExt P)) → Prop where
  | nil : BlockRelStep lp N D [] []
  | cons {s s' : Stmt P (CmdExt P)} {ss ss' : List (Stmt P (CmdExt P))} :
      StmtRelStep lp N D s s' → BlockRelStep lp N D ss ss' →
        BlockRelStep lp N D (s :: ss) (s' :: ss')
end

mutual
/-- `s'` is `s` with some loops eliminated as by `StmtRel`, each numbered by a name satisfying
    `D` and none of the numbers `E` of the loops around it, and the other statements kept
    unchanged. -/
inductive StmtRelSome (lp : String) (D : String → Prop) :
    List String → Stmt P (CmdExt P) → Stmt P (CmdExt P) → Prop where
  | keep {E : List String} {s : Stmt P (CmdExt P)} : StmtRelSome lp D E s s
  | block {E : List String} {l : String} {bss bss' : List (Stmt P (CmdExt P))}
      {md : MetaData P} :
      BlockRelSome lp D E bss bss' → StmtRelSome lp D E (.block l bss md) (.block l bss' md)
  | ite {E : List String} {c : ExprOrNondet P} {tss tss' ess ess' : List (Stmt P (CmdExt P))}
      {md : MetaData P} :
      BlockRelSome lp D E tss tss' → BlockRelSome lp D E ess ess' →
      StmtRelSome lp D E (.ite c tss ess md) (.ite c tss' ess' md)
  | loop {E : List String} {g : ExprOrNondet P} {body body' : List (Stmt P (CmdExt P))}
      {md : MetaData P} (n : String) :
      (∀ l ∈ Block.labels body, l.startsWith lp = false) → D n → n ∉ E →
      BlockRelSome lp D (n :: E) body body' →
      StmtRelSome lp D E (.loop g none [] body md)
        (Stmt.loopPassive lp n g (Block.carriedVars body) body' md)

/-- `ss'` is `ss` with some loops eliminated, statement by statement (`StmtRelSome`). -/
inductive BlockRelSome (lp : String) (D : String → Prop) :
    List String → List (Stmt P (CmdExt P)) → List (Stmt P (CmdExt P)) → Prop where
  | nil {E : List String} : BlockRelSome lp D E [] []
  | cons {E : List String} {s s' : Stmt P (CmdExt P)} {ss ss' : List (Stmt P (CmdExt P))} :
      StmtRelSome lp D E s s' → BlockRelSome lp D E ss ss' →
        BlockRelSome lp D E (s :: ss) (s' :: ss')
end

/-- Every list is itself with none of its loops eliminated. -/
private theorem BlockRelSome.refl {D : String → Prop} {E : List String} :
    ∀ ss : List (Stmt P (CmdExt P)), BlockRelSome lp D E ss ss
  | [] => .nil
  | _ :: rest => .cons .keep (BlockRelSome.refl rest)

mutual
/-- The relation keeps holding for more allowed numbers. -/
private theorem StmtRelSome.mono {D D' : String → Prop} (hD : ∀ x, D x → D' x)
    {E : List String} {s s' : Stmt P (CmdExt P)} (h : StmtRelSome lp D E s s') :
    StmtRelSome lp D' E s s' := by
  match h with
  | .keep => exact .keep
  | .block hb => exact .block (hb.mono hD)
  | .ite ht he => exact .ite (ht.mono hD) (he.mono hD)
  | .loop n hl hn hE hb => exact .loop n hl (hD n hn) hE (hb.mono hD)

/-- The relation keeps holding for more allowed numbers. -/
private theorem BlockRelSome.mono {D D' : String → Prop} (hD : ∀ x, D x → D' x) {E : List String}
    {ss ss' : List (Stmt P (CmdExt P))} (h : BlockRelSome lp D E ss ss') :
    BlockRelSome lp D' E ss ss' := by
  match h with
  | .nil => exact .nil
  | .cons hs hr => exact .cons (hs.mono hD) (hr.mono hD)
end

mutual
/-- The relation keeps holding for fewer forbidden and more allowed numbers. -/
private theorem StmtRelStep.mono {N N' D D' : String → Prop} (hN : ∀ x, N' x → N x)
    (hD : ∀ x, D x → D' x) {s s' : Stmt P (CmdExt P)} (h : StmtRelStep lp N D s s') :
    StmtRelStep lp N' D' s s' := by
  match h with
  | .cmd c => exact .cmd c
  | .exit l md => exact .exit l md
  | .block hb => exact .block (hb.mono hN hD)
  | .ite ht he => exact .ite (ht.mono hN hD) (he.mono hN hD)
  | .loop n hl hn hd => exact .loop n hl (fun h => hn (hN n h)) (hD n hd)

/-- The relation keeps holding for fewer forbidden and more allowed numbers. -/
private theorem BlockRelStep.mono {N N' D D' : String → Prop} (hN : ∀ x, N' x → N x)
    (hD : ∀ x, D x → D' x) {ss ss' : List (Stmt P (CmdExt P))} (h : BlockRelStep lp N D ss ss') :
    BlockRelStep lp N' D' ss ss' := by
  match h with
  | .nil => exact .nil
  | .cons hs hr => exact .cons (hs.mono hN hD) (hr.mono hN hD)
end

mutual
/-- One pass eliminating loops eliminates some, when the numbers of the loops around are among
    the forbidden ones. -/
private theorem StmtRelStep.some {N D : String → Prop} {E : List String} (hE : ∀ x ∈ E, N x)
    {s s' : Stmt P (CmdExt P)} (h : StmtRelStep lp N D s s') : StmtRelSome lp D E s s' := by
  match h with
  | .cmd _ | .exit _ _ => exact .keep
  | .block hb => exact .block (hb.some hE)
  | .ite ht he => exact .ite (ht.some hE) (he.some hE)
  | .loop n hl hn hd => exact .loop n hl hd (fun h => hn (hE n h)) (BlockRelSome.refl _)

/-- One pass eliminating loops eliminates some, when the numbers of the loops around are among
    the forbidden ones. -/
private theorem BlockRelStep.some {N D : String → Prop} {E : List String} (hE : ∀ x ∈ E, N x)
    {ss ss' : List (Stmt P (CmdExt P))} (h : BlockRelStep lp N D ss ss') :
    BlockRelSome lp D E ss ss' := by
  match h with
  | .nil => exact .nil
  | .cons hs hr => exact .cons (hs.some hE) (hr.some hE)
end

/-- A list related to a concatenation is the concatenation of lists related to its parts. -/
private theorem BlockRelStep.append_inv {N D : String → Prop} :
    ∀ {a b c : List (Stmt P (CmdExt P))}, BlockRelStep lp N D (a ++ b) c →
      ∃ a' b', c = a' ++ b' ∧ BlockRelStep lp N D a a' ∧ BlockRelStep lp N D b b'
  | [], _, _, h => ⟨[], _, rfl, .nil, h⟩
  | _ :: _, _, _, .cons hs hr =>
    have ⟨a', b', h, ha, hb⟩ := BlockRelStep.append_inv hr
    ⟨_ :: a', b', h ▸ rfl, .cons hs ha, hb⟩

mutual
/-- A statement without loops is related only to itself. -/
private theorem StmtRelStep.eq_of_numLoops {N D : String → Prop} {s s' : Stmt P (CmdExt P)}
    (h : StmtRelStep lp N D s s') (hn : Stmt.numLoops s = 0) : s' = s := by
  match h with
  | .cmd _ | .exit _ _ => rfl
  | .block hb =>
    simp only [Stmt.numLoops] at hn
    rw [hb.eq_of_numLoops hn]
  | .ite ht he =>
    simp only [Stmt.numLoops] at hn
    rw [ht.eq_of_numLoops (by omega), he.eq_of_numLoops (by omega)]
  | .loop .. => simp [Stmt.numLoops] at hn

/-- A list without loops is related only to itself. -/
private theorem BlockRelStep.eq_of_numLoops {N D : String → Prop}
    {ss ss' : List (Stmt P (CmdExt P))} (h : BlockRelStep lp N D ss ss')
    (hn : Block.numLoops ss = 0) : ss' = ss := by
  match h with
  | .nil => rfl
  | .cons hs hr =>
    simp only [Block.numLoops] at hn
    rw [hs.eq_of_numLoops (by omega), hr.eq_of_numLoops (by omega)]
end

/-- A statement related to the passive encoding of a loop is the passive encoding of a list
    related to the list in place of the loop's body. -/
private theorem StmtRelStep.loopPassive_inv {N D : String → Prop} {n : String}
    {g : ExprOrNondet P} {M : List P.Ident} {body : List (Stmt P (CmdExt P))} {md : MetaData P}
    {s' : Stmt P (CmdExt P)} (h : StmtRelStep lp N D (Stmt.loopPassive lp n g M body md) s') :
    ∃ body', BlockRelStep lp N D body body' ∧ s' = Stmt.loopPassive lp n g M body' md := by
  simp only [Stmt.loopPassive] at h ⊢
  cases h with
  | ite ht he =>
    cases he
    cases ht with
    | cons ha hr =>
      cases ha with
      | block hb =>
        obtain ⟨a', b', rfl, ha', hb'⟩ := hb.append_inv
        have hz : ∀ l : List (Stmt P (CmdExt P)), (l = LoopElim.enterAssume n g md ∨
            l = LoopElim.exitAssume n g md) → Block.numLoops l = 0 := by
          rintro l (rfl | rfl) <;> cases g <;>
            simp [LoopElim.enterAssume, LoopElim.exitAssume, Block.numLoops, Stmt.numLoops]
        have hhv : Stmt.numLoops (P := P) (C := CmdExt P) (LoopElim.havocBlock lp n M md) = 0 := by
          simp [LoopElim.havocBlock, Stmt.numLoops, havocs_numLoops]
        rw [ha'.eq_of_numLoops (by
            simp [Block.numLoops, hhv, hz _ (.inl rfl)]),
          hr.eq_of_numLoops (by
            simp [Block.numLoops, hhv, hz _ (.inr rfl)])]
        exact ⟨b', hb', rfl⟩

mutual
/-- **Eliminating some loops and then some more eliminates some loops**, when the numbers allowed
    before are forbidden in the later pass and allowed after it, and those of the loops around
    `E` are allowed before. -/
private theorem StmtRelSome.trans_step {D N D' : String → Prop} (hN : ∀ x, D x → N x)
    (hD : ∀ x, D x → D' x) {E : List String} (hE : ∀ x ∈ E, D x) {s c c' : Stmt P (CmdExt P)}
    (h₁ : StmtRelSome lp D E s c) (h₂ : StmtRelStep lp N D' c c') : StmtRelSome lp D' E s c' := by
  match h₁ with
  | .keep => exact h₂.some fun x hx => hN x (hE x hx)
  | .block hb =>
    cases h₂ with
    | block hb' => exact .block (hb.trans_step hN hD hE hb')
  | .ite ht he =>
    cases h₂ with
    | ite ht' he' => exact .ite (ht.trans_step hN hD hE ht') (he.trans_step hN hD hE he')
  | .loop n hl hn hnE hb =>
    obtain ⟨_, hb', rfl⟩ := h₂.loopPassive_inv
    exact .loop n hl (hD n hn) hnE (hb.trans_step hN hD (fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hn
      · exact hE x hx) hb')

/-- **Eliminating some loops and then some more eliminates some loops**, when the numbers allowed
    before are forbidden in the later pass and allowed after it, and those of the loops around
    `E` are allowed before. -/
theorem BlockRelSome.trans_step {D N D' : String → Prop} (hN : ∀ x, D x → N x)
    (hD : ∀ x, D x → D' x) {E : List String} (hE : ∀ x ∈ E, D x)
    {ss c c' : List (Stmt P (CmdExt P))} (h₁ : BlockRelSome lp D E ss c)
    (h₂ : BlockRelStep lp N D' c c') : BlockRelSome lp D' E ss c' := by
  match h₁ with
  | .nil => cases h₂; exact .nil
  | .cons hs hr =>
    cases h₂ with
    | cons hs' hr' => exact .cons (hs.trans_step hN hD hE hs') (hr.trans_step hN hD hE hr')
end

mutual
/-- A statement without loops is related to itself by `StmtRel`. -/
private theorem StmtRel.refl_of_numLoops : ∀ {s : Stmt P (CmdExt P)}, Stmt.numLoops s = 0 →
    StmtRel lp s s
  | .cmd c, _ => .cmd c
  | .exit l md, _ => .exit l md
  | .block _ bss _, h => .block (BlockRel.refl_of_numLoops (by simpa [Stmt.numLoops] using h))
  | .ite _ tss ess _, h => by
    simp only [Stmt.numLoops] at h
    exact .ite (BlockRel.refl_of_numLoops (by omega)) (BlockRel.refl_of_numLoops (by omega))
  | .loop .., h => by simp [Stmt.numLoops] at h

/-- A list without loops is related to itself by `BlockRel`. -/
private theorem BlockRel.refl_of_numLoops : ∀ {ss : List (Stmt P (CmdExt P))},
    Block.numLoops ss = 0 → BlockRel lp ss ss
  | [], _ => .nil
  | _ :: _, h => by
    simp only [Block.numLoops] at h
    exact .cons (StmtRel.refl_of_numLoops (by omega)) (BlockRel.refl_of_numLoops (by omega))
end

mutual
/-- A statement with some loops eliminated into a statement without loops has all its loops
    eliminated. -/
private theorem StmtRelSome.stmtRel {D : String → Prop} {E : List String} {s s' : Stmt P (CmdExt P)}
    (h : StmtRelSome lp D E s s') (hn : Stmt.numLoops s' = 0) : StmtRel lp s s' := by
  match h with
  | .keep => exact StmtRel.refl_of_numLoops hn
  | .block hb => exact .block (hb.blockRel (by simpa [Stmt.numLoops] using hn))
  | .ite ht he =>
    simp only [Stmt.numLoops] at hn
    exact .ite (ht.blockRel (by omega)) (he.blockRel (by omega))
  | .loop n hl _ _ hb =>
    rw [Stmt.numLoops_loopPassive] at hn
    exact .loop n (hb.blockRel hn) hl

/-- A list with some loops eliminated into a list without loops has all its loops
    eliminated. -/
theorem BlockRelSome.blockRel {D : String → Prop} {E : List String}
    {ss ss' : List (Stmt P (CmdExt P))} (h : BlockRelSome lp D E ss ss')
    (hn : Block.numLoops ss' = 0) : BlockRel lp ss ss' := by
  match h with
  | .nil => exact .nil
  | .cons hs hr =>
    simp only [Block.numLoops] at hn
    exact .cons (hs.stmtRel (by omega)) (hr.blockRel (by omega))
end

mutual
/-- A statement and its output with some loops eliminated define the same variables. -/
private theorem StmtRelSome.mem_definedVars {D : String → Prop} {E : List String}
    {s s' : Stmt P (CmdExt P)} (h : StmtRelSome lp D E s s') (x : P.Ident) :
    x ∈ Stmt.definedVars s' false ↔ x ∈ Stmt.definedVars s false := by
  match h with
  | .keep => exact .rfl
  | .block hb => simp [Stmt.definedVars, hb.mem_definedVars x]
  | .ite ht he => simp [Stmt.definedVars, ht.mem_definedVars x, he.mem_definedVars x]
  | .loop _ _ _ _ hb =>
    rw [loopPassive_definedVars]
    simp [Stmt.definedVars, hb.mem_definedVars x]

/-- A list and its output with some loops eliminated define the same variables. -/
private theorem BlockRelSome.mem_definedVars {D : String → Prop} {E : List String}
    {ss ss' : List (Stmt P (CmdExt P))} (h : BlockRelSome lp D E ss ss') (x : P.Ident) :
    x ∈ Block.definedVars ss' false ↔ x ∈ Block.definedVars ss false := by
  match h with
  | .nil => exact .rfl
  | .cons hs hr => simp [Block.definedVars, hs.mem_definedVars x, hr.mem_definedVars x]
end

omit [HasBoolOps P] in
/-- A list of havocs modifies the variables it havocs. -/
private theorem havocs_modifiedVars (M : List P.Ident) (md : MetaData P) :
    Block.modifiedVars
      (M.map fun n => Stmt.cmd (P := P) (HasHavoc.havoc (P := P) (CmdT := CmdExt P) n md)) =
      M := by
  induction M with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.map_cons, Block.modifiedVars, ih]
    simp [Stmt.modifiedVars, HasHavoc.havoc, HasVarsImp.modifiedVars, CmdExt.modifiedVars,
      Cmd.modifiedVars]

mutual
/-- A statement with some loops eliminated modifies only variables the statement modifies. -/
private theorem StmtRelSome.mem_modifiedVars {D : String → Prop} {E : List String}
    {s s' : Stmt P (CmdExt P)} (h : StmtRelSome lp D E s s') {x : P.Ident}
    (hx : x ∈ Stmt.modifiedVars s') : x ∈ Stmt.modifiedVars s := by
  match h with
  | .keep => exact hx
  | .block hb =>
    simp only [Stmt.modifiedVars] at hx ⊢
    exact hb.mem_modifiedVars hx
  | .ite ht he =>
    simp only [Stmt.modifiedVars, List.mem_append] at hx ⊢
    exact hx.imp ht.mem_modifiedVars he.mem_modifiedVars
  | .loop (g := g) (body := body) _ _ _ _ hb =>
    have hM : ∀ y ∈ Block.carriedVars body, y ∈ Block.modifiedVars body := fun y hy =>
      (List.mem_filter.1 hy).1
    cases g <;>
      simp only [Stmt.loopPassive, havocBlock, enterAssume, HasPassiveCmds.assume,
        List.cons_append, List.nil_append, exitAssume, Stmt.modifiedVars, Block.modifiedVars,
        havocs_modifiedVars, HasVarsImp.modifiedVars, CmdExt.modifiedVars, Cmd.modifiedVars,
        List.append_nil, List.append_assoc, List.mem_append] at hx ⊢ <;>
      rcases hx with hx | hx | hx <;>
      first | exact hM _ hx | exact hb.mem_modifiedVars hx

/-- A list with some loops eliminated modifies only variables the list modifies. -/
private theorem BlockRelSome.mem_modifiedVars {D : String → Prop} {E : List String}
    {ss ss' : List (Stmt P (CmdExt P))} (h : BlockRelSome lp D E ss ss') {x : P.Ident}
    (hx : x ∈ Block.modifiedVars ss') : x ∈ Block.modifiedVars ss := by
  match h with
  | .nil => exact hx
  | .cons hs hr =>
    simp only [Block.modifiedVars, List.mem_append] at hx ⊢
    exact hx.imp hs.mem_modifiedVars hr.mem_modifiedVars
end

end -- public section

end LoopElim
end Imperative

namespace Core.LoopElim

open Core Core.Logic Imperative Imperative.LoopElim
open Core.Transform (GenLe GenLe.refl GenLe.trans)

public section

/-! ## The Core pass

`removeLoop` replaces a loop without invariants and measure by its passive encoding
(`Stmt.loopPassive`) over its unchanged body, numbered by a name it draws from the generator, and
nothing else; the generator never draws a name twice. So a pass of `runStmtsRec removeLoop`
eliminates some loops of a list, numbered by names not drawn before (`BlockRelStep`), and the
iteration `loopElim` eliminates the loops of every procedure body, each numbered apart from the
loops around it (`loopElim_declBodyRel_blockRelSome`), and all of them (`loopElim_blockRel`). Each
holds whichever loop numbers `taken` the pass avoids. -/

variable {taken : Std.HashSet String}
variable {lp : String}

/-- The number of loops of a program is the sum of those of its declarations. -/
private theorem numLoops_eq_sum (p : Program) :
    numLoops p = (p.decls.map (Transform.declBodyMeasure Block.numLoops)).sum := by
  unfold numLoops
  rw [← Nat.zero_add (List.sum _)]
  generalize 0 = k
  generalize p.decls = ds
  induction ds generalizing k with
  | nil => simp
  | cons d ds ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, ← Nat.add_assoc]
    congr 1
    cases d <;> simp only [Transform.declBodyMeasure, Nat.add_zero]
    split <;> rename_i h <;> simp [h]

/-- The loop number `n` is a name the generator state `γ` has drawn. -/
private def Drawn (γ : CoreGenState) (n : String) : Prop :=
  (⟨n, ()⟩ : CoreIdent) ∈ γ.generated

/-- What `removeLoop` returns on a statement `s`: for a loop without invariants and measure
    whose body exits to no label starting with the label prefix `lp`, its passive encoding over
    its unchanged body, numbered by the name it draws; nothing, the generator state unchanged,
    for any other statement. -/
private theorem removeLoop_postGen (s : Statement) (γ : CoreGenState) :
    Transform.PostGen (· = γ) (removeLoop lp taken s) fun o γ' => match o with
      | some ss => ∃ g bss md n, s = .loop g none [] bss md ∧
          (∀ l ∈ Block.labels bss, l.startsWith lp = Bool.false) ∧
          ss = [Stmt.loopPassive lp n g (Block.carriedVars bss) bss md] ∧
          CoreGenState.genAvoiding taken ("loop" : CoreIdent) γ = (⟨n, ()⟩, γ')
      | none => (∀ g m inv bss md, s ≠ .loop g m inv bss md) ∧ γ' = γ := by
  unfold removeLoop
  split
  · rename_i g m inv bss md
    dsimp only
    split
    · exact Transform.PostGen.bind (Q₁ := fun _ _ => False) Transform.PostGen.throw
        fun _ _ _ _ h _ => h.elim
    · rename_i hinv
      refine Transform.PostGen.bind (Q₁ := fun n γ' =>
        CoreGenState.genAvoiding taken ("loop" : CoreIdent) γ = (⟨n, ()⟩, γ'))
        (fun σ a σ' hσ hr => by
          obtain ⟨rfl, rfl⟩ := Transform.ok_pair_inj (show (Except.ok _, _) = _ from hr)
          subst hσ
          rfl) fun n => ?_
      split
      · exact Transform.PostGen.bind (Q₁ := fun _ _ => False) Transform.PostGen.throw
          fun _ _ _ _ h _ => h.elim
      · rename_i hl
        refine Transform.PostGen.bind (Q₁ := fun _ γ' =>
            CoreGenState.genAvoiding taken ("loop" : CoreIdent) γ = (⟨n, ()⟩, γ'))
          (Transform.PostGen.modify (by intro; rfl) fun _ h => h) fun _ =>
          Transform.PostGen.pure fun _ h => ?_
        simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem,
          Option.isSome_iff_exists, not_or, not_exists] at hinv
        obtain rfl : inv = [] := List.eq_nil_iff_forall_not_mem.2 hinv.1
        obtain rfl : m = none := Option.eq_none_iff_forall_ne_some.2 fun e h => hinv.2 e h
        exact ⟨g, bss, md, n, rfl, fun l hl' => by
          simpa using fun h => hl (List.any_eq_true.2 ⟨l, hl', h⟩), rfl, h⟩
  · rename_i hne
    exact Transform.PostGen.pure fun _ h => ⟨fun g m inv bss md he => hne g m inv bss md he, h⟩

/-- What one pass of `runStmtsRec removeLoop` over `ss` from the generator state `γ` to `γ'`
    returns, `r`: when `γ` is well formed, `ss` with some loops eliminated, numbered by names
    drawn in the pass; fewer loops when `r` reports a change, and none in `ss` when it reports
    none. -/
private def PassPost (lp : String) (ss : List Statement) (γ : CoreGenState)
    (r : Bool × List Statement)
    (γ' : CoreGenState) : Prop :=
  (γ.WF → BlockRelStep lp (Drawn γ) (Drawn γ') ss r.2) ∧
    Block.numLoops r.2 ≤ Block.numLoops ss ∧
    (r.1 = Bool.true → Block.numLoops r.2 < Block.numLoops ss) ∧
    (r.1 = Bool.false → Block.numLoops ss = 0)

/-- `PassPost` holds for any wider pair of generator states. -/
private theorem PassPost.widen {ss : List Statement} {γ₀ γ γ' γ₁ : CoreGenState}
    {r : Bool × List Statement} (h₀ : GenLe γ₀ γ) (h₁ : GenLe γ' γ₁) (h : PassPost lp ss γ r γ') :
    PassPost lp ss γ₀ r γ₁ :=
  ⟨fun hwf => (h.1 (h₀.1 hwf)).mono (fun _ hx => h₀.2 _ hx) fun _ hx => h₁.2 _ hx, h.2⟩

/-- One pass of `runStmtsRec removeLoop` over a list of size below `fuel` eliminates some of its
    loops, numbered by names it draws (`PassPost`). -/
private theorem runStmtsRec_removeLoop_aux : ∀ (fuel : Nat) (ss : List Statement)
    (γ : CoreGenState), sizeOf ss < fuel →
    Transform.PostGen (· = γ) (Transform.runStmtsRec (removeLoop lp taken) ss) fun r γ' =>
      GenLe γ γ' ∧ PassPost lp ss γ r γ'
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, [], γ, _ => by
    rw [Transform.runStmtsRec_eq]
    exact Transform.PostGen.pure fun _ h => h ▸
      ⟨GenLe.refl _, fun _ => .nil, Nat.le_refl _, by simp, fun _ => rfl⟩
  | fuel + 1, s :: rest, γ, hsz => by
    have ih := runStmtsRec_removeLoop_aux fuel
    simp only [List.cons.sizeOf_spec] at hsz
    rw [Transform.runStmtsRec_eq]
    dsimp only
    refine Transform.PostGen.bind (Q₁ := fun r γ₁ => GenLe γ γ₁ ∧ ∃ s', r.2 = [s'] ∧
        (γ.WF → StmtRelStep lp (Drawn γ) (Drawn γ₁) s s') ∧
        Stmt.numLoops s' ≤ Stmt.numLoops s ∧
        (r.1 = Bool.true → Stmt.numLoops s' < Stmt.numLoops s) ∧
        (r.1 = Bool.false → Stmt.numLoops s = 0)) ?_ fun r => ?_
    · refine Transform.PostGen.bind (removeLoop_postGen s γ) fun o => ?_
      cases o with
      | some ss =>
        refine Transform.PostGen.pure fun γ' ⟨g, bss, md, n, hs, hl, hss, hgen⟩ => ?_
        subst hs hss
        refine ⟨⟨fun hwf => (CoreGenState.genAvoiding_spec taken _ hwf hgen).1,
          fun _ hx => CoreGenState.genAvoiding_generated taken _ hgen hx⟩, _, rfl,
          fun hwf => .loop n hl (CoreGenState.genAvoiding_spec taken _ hwf hgen).2.2.1
            (CoreGenState.genAvoiding_spec taken _ hwf hgen).2.1, ?_, fun _ => ?_, nofun⟩ <;>
          simp only [Stmt.numLoops, Stmt.numLoops_loopPassive] <;> omega
      | none =>
        refine Transform.PostGen.of_forall fun γ₁ ⟨hnl, hγ⟩ => ?_
        subst hγ
        cases s with
        | cmd c => exact Transform.PostGen.pure fun _ h => h ▸ ⟨GenLe.refl _, _, rfl,
            fun _ => .cmd c, Nat.le_refl _, nofun, fun _ => rfl⟩
        | exit l md => exact Transform.PostGen.pure fun _ h => h ▸ ⟨GenLe.refl _, _, rfl,
            fun _ => .exit l md, Nat.le_refl _, nofun, fun _ => rfl⟩
        | loop g m inv b md => exact absurd rfl (hnl g m inv b md)
        | block l b md =>
          simp only [Stmt.block.sizeOf_spec] at hsz
          refine Transform.PostGen.bind (ih b _ (by omega)) fun r => Transform.PostGen.pure
            fun γ' ⟨hle, hb, h1, h2, h3⟩ => ⟨hle, _, rfl, fun hwf => .block (hb hwf), h1, h2, h3⟩
        | ite c t e md =>
          simp only [Stmt.ite.sizeOf_spec] at hsz
          refine Transform.PostGen.bind (ih t _ (by omega)) fun r => ?_
          refine Transform.PostGen.of_forall fun γ₂ ⟨hle₁, ht, ht1, ht2, ht3⟩ => ?_
          refine Transform.PostGen.bind (ih e γ₂ (by omega)) fun r' => Transform.PostGen.pure
            fun γ' ⟨hle₂, he, he1, he2, he3⟩ => ⟨hle₁.trans hle₂, _, rfl, fun hwf => ?_, ?_,
              fun h => ?_, fun h => ?_⟩
          · exact .ite ((ht hwf).mono (fun _ h => h) fun _ hx => hle₂.2 _ hx)
              ((he (hle₁.1 hwf)).mono (fun _ hx => hle₁.2 _ hx) fun _ h => h)
          · simp only [Stmt.numLoops]
            omega
          · simp only [Stmt.numLoops]
            cases h₁ : r.1 <;> cases h₂ : r'.1 <;> simp_all <;> omega
          · simp only [Stmt.numLoops]
            cases h₁ : r.1 <;> cases h₂ : r'.1 <;> simp_all
    · refine Transform.PostGen.of_forall fun γ₁ ⟨hle₁, s', hs', hr, h1, h2, h3⟩ => ?_
      refine Transform.PostGen.bind (ih rest γ₁ (by omega)) fun r' => Transform.PostGen.pure
        fun γ' ⟨hle₂, hr', h1', h2', h3'⟩ => ⟨hle₁.trans hle₂, fun hwf => ?_, ?_, fun h => ?_,
          fun h => ?_⟩
      · rw [hs']
        exact .cons ((hr hwf).mono (fun _ h => h) fun _ hx => hle₂.2 _ hx)
          ((hr' (hle₁.1 hwf)).mono (fun _ hx => hle₁.2 _ hx) fun _ h => h)
      · simp only [hs', List.singleton_append, Block.numLoops]
        omega
      · simp only [hs', List.singleton_append, Block.numLoops]
        cases h₁ : r.1 <;> cases h₂ : r'.1 <;> simp_all <;> omega
      · simp only [Block.numLoops]
        cases h₁ : r.1 <;> cases h₂ : r'.1 <;> simp_all

/-- One pass of `runStmtsRec removeLoop` eliminates some loops of a list, numbered by names it
    draws (`PassPost`). -/
private theorem runStmtsRec_removeLoop (ss : List Statement) (γ : CoreGenState) :
    Transform.PostGen (· = γ) (Transform.runStmtsRec (removeLoop lp taken) ss) fun r γ' =>
      GenLe γ γ' ∧ PassPost lp ss γ r γ' :=
  runStmtsRec_removeLoop_aux _ ss γ (Nat.lt_succ_self _)

/-- **The Core pass numbers each loop apart from the loops around it, and eliminates every
    loop.** When `Core.loopElim p` succeeds with `p'` from a state whose generator state is well
    formed, `p'` has the declarations of `p` in order, except that a procedure with a structured
    body `ss` gets a body `ss'` that is `ss` with its loops eliminated, each numbered by a name
    none of the loops around it has (`BlockRelSome _ [] ss ss'`), `p'` has no loop, and the final
    generator state is well formed. -/
theorem loopElim_declBodyRel_blockRelSome {p p' : Program} {c : Bool}
    {σ σ' : Transform.CoreTransformState} (hwf : σ.genState.WF)
    (h : loopElim p taken lp σ = (.ok (c, p'), σ')) :
    List.Rel₂ (Decl.BodyRel fun ss ss' => ∃ D, BlockRelSome lp D [] ss ss') p.decls p'.decls ∧
      numLoops p' = 0 ∧ σ'.genState.WF :=
  have ⟨hwf', hrel, hn⟩ := Transform.runProgramUntil_bodyRel (μ := Block.numLoops)
    (R := fun γ => BlockRelSome lp (Drawn γ) []) (Q := (PassPost lp))
        (fun _ _ => BlockRelSome.refl _)
    (fun hle h => h.mono fun _ hx => hle.2 _ hx) PassPost.widen runStmtsRec_removeLoop
    (fun hwf hle hrel hq =>
      hrel.trans_step (fun _ h => h) (fun _ hx => hle.2 _ hx) (by simp) (hq.1 hwf))
    (fun _ h => h.2.2) (numLoops_eq_sum p ▸ Nat.lt_succ_self (numLoops p)) σ _ σ' hwf h
  ⟨hrel.imp fun d _ h => by
    cases d
    case proc proc md =>
      cases hb : proc.body
      · rw [Decl.BodyRel.structured_iff hb] at h ⊢
        obtain ⟨ss', hss, rfl⟩ := h
        exact ⟨ss', ⟨_, hss⟩, rfl⟩
      · rw [Decl.BodyRel.cfg_iff hb] at h ⊢; exact h
      · rw [Decl.BodyRel.abstract_iff hb] at h ⊢; exact h
    all_goals exact h, numLoops_eq_sum p' ▸ hn, hwf'⟩

/-- **The Core pass eliminates loops as `Block.loopElim` does, up to loop numbers.**  When
    `Core.loopElim p` succeeds with `p'` from a state whose generator state is well formed, `p'`
    has the declarations of `p` in order, except that a procedure with a structured body `ss`
    gets a body `ss'` that is `ss` with every loop replaced by its passive encoding
    (`BlockRel ss ss'`).  Each pass of the Core pass eliminates the outermost loops it has not
    eliminated yet, so after at most `Core.numLoops p + 1` passes, the bound `Core.loopElim`
    iterates to, no loop is left. -/
theorem loopElim_blockRel {p p' : Program} {c : Bool} {σ σ' : Transform.CoreTransformState}
    (hwf : σ.genState.WF) (h : loopElim p taken lp σ = (.ok (c, p'), σ')) :
    List.Rel₂ (Decl.BodyRel (BlockRel lp)) p.decls p'.decls := by
  obtain ⟨hrel, hn, -⟩ := loopElim_declBodyRel_blockRelSome hwf h
  rw [numLoops_eq_sum] at hn
  generalize p.decls = ds at hrel
  generalize p'.decls = ds' at hrel hn
  induction hrel with
  | nil => exact .nil
  | @cons d d' _ _ hd _ ih =>
    simp only [List.map_cons, List.sum_cons] at hn
    refine .cons ?_ (ih (by omega))
    cases d
    case proc proc md =>
      cases hb : proc.body
      · rw [Decl.BodyRel.structured_iff hb] at hd ⊢
        obtain ⟨ss', ⟨_, hrel⟩, rfl⟩ := hd
        exact ⟨ss', hrel.blockRel (by simp only [Transform.declBodyMeasure] at hn; omega), rfl⟩
      · rw [Decl.BodyRel.cfg_iff hb] at hd ⊢; exact hd
      · rw [Decl.BodyRel.abstract_iff hb] at hd ⊢; exact hd
    all_goals exact hd

/-- When `Core.loopElim p` succeeds with `p'` from a state whose generator state is well formed,
    a procedure of `p` with a structured body `ss` has, at its position in `p'`, a body `ss'` that
    is `ss` with its loops eliminated. -/
theorem loopElim_body_blockRel {p p' : Program} {c : Bool}
    {σ σ' : Transform.CoreTransformState} (hwf : σ.genState.WF)
    (h : loopElim p taken lp σ = (.ok (c, p'), σ'))
    {i : Nat} {proc : Procedure} {md : MetaData Expression} {ss : Statements}
    (hproc : p.decls[i]? = some (.proc proc md)) (hbody : proc.body = .structured ss opq) :
    ∃ ss', p'.decls[i]? = some (.proc { proc with body := .structured ss' opq } md) ∧
      BlockRel lp ss ss' := by
  obtain ⟨d', hd', hrel⟩ := (loopElim_blockRel hwf h).getElem?_some hproc
  rw [Decl.BodyRel.structured_iff hbody] at hrel
  obtain ⟨ss', hrel, rfl⟩ := hrel
  exact ⟨ss', hd', hrel⟩

/-- `removeLoop` keeps the factory and the well-formedness of the generator. -/
private theorem good_removeLoop (F : Lambda.Factory CoreLParams) (taken : Std.HashSet String)
    (s : Statement) :
    Transform.Good (fun σ => σ.genState.WF ∧ σ.factory = F) (removeLoop lp taken s) := by
  unfold removeLoop genLoopNumAvoiding Transform.incrementStat
  repeat' first
    | exact Transform.Good.pure _
    | exact Transform.Good.throw _
    | exact .lift (Transform.GenOK.genAvoiding _ _) fun σ h => ⟨h.1, fun _ hγ => ⟨hγ, h.2⟩⟩
    | exact .modify (fun _ => rfl) fun _ h => h
    | dsimp only
    | refine Transform.Good.bind ?_ fun _ => ?_
    | split

/-- **The phase keeps the factory.** A successful run of `loopElimPipelinePhase` from a state whose
    generator is well formed ends in a state with the same factory. -/
theorem loopElimPipelinePhase_factory {p out : Program} {s s' : Transform.CoreTransformState}
    (hwf : s.genState.WF) (h : loopElimPipelinePhase.Runs s p s' out) : s'.factory = s.factory := by
  obtain ⟨c, h⟩ := h
  dsimp only [loopElimPipelinePhase, loopElim] at h
  exact Transform.withClaimedPrefixes_runProgramUntil_factory
    (fun _ => Transform.Good.rejectMarkerLabels _ _ _ _) (fun F _ st => good_removeLoop F _ st)
    hwf h

/-- The labels loop elimination generates are internal (`Strata.Name.isInternal`):
    `loopElimPrefix` starts with `$__`. -/
theorem loopElimPrefix_isInternal : Strata.Name.isInternal loopElimPrefix = Bool.true := by
  rw [Strata.Name.isInternal, String.startsWith_eq_isPrefixOf]; decide

/-- **A run of the loop-elimination phase is a run of `Core.loopElim`.** A successful run of
    `loopElimPipelinePhase` on `p` from the state `s` runs `Core.loopElim p {} (chosenPrefix p)`
    from a state with the generator of `s`, and returns its output with identifier prefixes
    recorded, which keeps its declarations. -/
theorem loopElim_of_loopElimPipelinePhase {p out : Program} {s s' : Transform.CoreTransformState}
    (h : loopElimPipelinePhase.Runs s p s' out) :
    ∃ c σ p', loopElim p {} (chosenPrefix p) σ = (.ok (c, p'), s') ∧
      σ.genState = s.genState ∧ out.decls = p'.decls := by
  obtain ⟨c, h⟩ := h
  simp only [loopElimPipelinePhase, StateT.run] at h
  obtain ⟨_, -, σ, p', ht, hg, rfl⟩ := Transform.withClaimedPrefixes_run h
  refine ⟨c, σ, p', ?_, hg, Program.addIdentPrefixes_decls _ _⟩
  cases h1 : Program.labelWithPrefix? loopElimAssumePrefix p <;>
    simp only [rejectMarkerLabels, h1, ExceptT.run, bind, ExceptT.bind, ExceptT.mk,
      ExceptT.bindCont, StateT.bind, throw, throwThe, MonadExceptOf.throw, ExceptT.pure, pure,
      StateT.pure] at ht
  · exact ht
  · cases ht

/-- The `exit` targets of a list satisfying the gate at parameters reserving
    the label prefix `lp` do not start with it. -/
private theorem labels_not_startsWith_of_gate {params : InitEnvWFParams} {ss : Statements}
    {ρ : Imperative.Env Expression}
    (hwf : BlockInitEnvWF (params.extendBlockLabels [lp]) ss ρ) :
    ∀ l ∈ Block.labels ss, l.startsWith lp = Bool.false := by
  intro l hl
  cases hs : l.startsWith lp
  · rfl
  · exact absurd (List.isPrefixOf_iff_prefix.mpr ((String.startsWith_string_iff ..).mp hs))
      (hwf.exitsNotReserved l hl _ (List.mem_cons_self ..))

/-- The pure pass eliminates the loops of a list satisfying the gate at parameters reserving
    `Core.loopElimPrefix` for block labels. -/
theorem blockRel_of_loopElim {params : InitEnvWFParams} {ss ss' : Statements}
    {ρ : Imperative.Env Expression} (ht : Imperative.Block.loopElim ss = some ss')
    (hwf : BlockInitEnvWF (params.extendBlockLabels [loopElimPrefix]) ss ρ) :
    BlockRel loopElimPrefix ss ss' :=
  Imperative.Block.loopElim_rel ht (labels_not_startsWith_of_gate hwf)

/-- Sending `ss` to `ss'` and rejecting every other list eliminates the loops of its input,
    from the entries where `ss'` is `ss` with its loops eliminated. -/
theorem single_blockRel {params : InitEnvWFParams} {L : List String} {ss ss' : Statements}
    (hrel : ∀ ρ, BlockInitEnvWF (params.extendBlockLabels L) ss ρ → BlockRel lp ss ss') :
    ∀ s s'' ρ, (if s = ss then some ss' else none) = some s'' →
      BlockInitEnvWF (params.extendBlockLabels L) s ρ → BlockRel lp s s'' := by
  intro s s'' ρ h hwf
  split at h
  · rename_i hs
    subst hs
    cases h
    exact hrel ρ hwf
  · cases h

/-- A list with the loops of `ss` eliminated satisfies the initial-environment gate
    `BlockInitEnvWF` at `params` wherever `ss` satisfies it at `params` with any block-label
    prefixes `L` reserved. -/
theorem blockInitEnvWF_of_blockRel {params : InitEnvWFParams} {L : List String}
    {ss ss' : Statements} {ρ : Imperative.Env Expression} (hrel : BlockRel lp ss ss')
    (hwf : BlockInitEnvWF (params.extendBlockLabels L) ss ρ) :
    BlockInitEnvWF params ss' ρ := by
  have hnotOps : ∀ g : Expression.Expr, ∀ o ∈ HasOps.getOps (HasBoolOps.not g),
      o ∈ HasOps.getOps g ∨ params.declaredFuncs o = Bool.true := fun g o ho =>
    (Core.not_getOps g o ho).imp_right fun h => by
      subst h
      exact hwf.factoryDeclared _ boolNot_isNameInFactory
  have hdu' := hrel.defUseWellFormed Core.not_getFvars hnotOps
    (by simp [HasFvars.getFvars, HasBool.tt, Core.true, Lambda.LExpr.boolConst])
    (by simp [HasOps.getOps, HasBool.tt, Core.true, Lambda.LExpr.boolConst]) hwf.defUseOk
  exact { hwf with
    readWritesDefined := fun _ hn hnd =>
      Imperative.Block.defined_of_mem_touchedVars (fun _ _ h => h) hdu' hn hnd
    defsUndefined := fun n hn => hwf.defsUndefined n ((hrel.mem_definedVars false n).1 hn)
    definedVarsNotReserved := fun n hn =>
      hwf.definedVarsNotReserved n ((hrel.mem_definedVars false n).1 hn)
    exitsNotReserved := fun l hl p hp =>
      hwf.exitsNotReserved l (hrel.labels ▸ hl) p (List.mem_append_right _ hp)
    defUseOk := hdu'
    initTypesInhabited := fun ty hty => hwf.initTypesInhabited ty (hrel.initTypes ty hty)
    fvarTypesOk := by
      obtain ⟨Γ, hσ, hw⟩ := hwf.fvarTypesOk
      exact ⟨Γ, hσ, hrel.fvarTypesWellAnnotated Core.not_getTypedFvars Core.true_getTypedFvars hw⟩
    measuresTyped := fun m hm => hwf.measuresTyped m (hrel.measures ▸ hm) }

/-! ## The typing of the encoding

The type checker types a block only when its label is not that of a block around it, so the
encoding of a loop is typed only when its labels are not those of the blocks around it: the source
labels, which do not start with the label prefix `lp` when the input names none so, and the labels
of the encodings of the loops around it, which carry other loop numbers. -/

section Typing

open Core.TypeSpec

/-- The havocs of variables declared at monotypes are typed, keeping the scopes. -/
private theorem havocs_wellTyped {P : Program} {C : Lambda.LContext CoreLParams} {ts : TypeScopes}
    {L : List String} (md : MetaData Expression) :
    ∀ (M : List Expression.Ident), (∀ x ∈ M, ∃ mty, ts.find? x = some (.forAll [] mty)) →
      StatementsWellTyped P C ts L
        (M.map fun x => Stmt.cmd (HasHavoc.havoc (P := Expression) (CmdT := Command) x md)) ts
  | [], _ => .nil _ _ _ _ (Strata.Util.HMaps.Equiv.refl _)
  | x :: M, hM => by
    obtain ⟨mty, hx⟩ := hM x List.mem_cons_self
    exact .cons _ _ _ _ _ _ _
      (.cmd _ _ _ _ _ (.cmd _ _ _ (.set_nondet _ _ mty _ _ hx (Strata.Util.HMaps.Equiv.refl _))))
      (havocs_wellTyped md M fun y hy => hM y (List.mem_cons_of_mem _ hy))

mutual

/-- **Eliminating loops keeps a statement typed**, in a program `P'` that gives every procedure of
    `P` one with its signature's instances and declares only type names of `P`, in a context whose
    `Bool.Not` is Core's and that registers the types of `Core.KnownTypes`, when no block label of
    the statement and of the blocks around it starts with the label prefix `lp`, and the labels
    around the output are those around the input and the labels of the encodings of the loops
    around it, numbered by `E`. -/
private theorem StmtRelSome.wellTyped {D : String → Prop} {E : List String} {s s' : Statement}
    (h : StmtRelSome lp D E s s') {P P' : Program}
    (hnames : ∀ n ∈ programNamesOfKind P' .type, n ∈ programNamesOfKind P .type)
    (hcalls : ∀ names, ProcedureCallsRel ProcSigInstOf P P' names)
    {C : Lambda.LContext CoreLParams} {ts ts' : TypeScopes} {L L' : List String}
    (hkt : Lambda.KnownTypesExtends Core.KnownTypes C.knownTypes)
    (hnot : C.functions["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func)
    (hsrc : ∀ l ∈ Block.getBlockLabels.stmtGetBlockLabels s,
      l.startsWith lp = Bool.false)
    (hLsrc : ∀ l ∈ L, l.startsWith lp = Bool.false)
    (hL : ∀ l ∈ L, l ∈ L') (hL' : ∀ l ∈ L', l ∈ L ∨ ∃ k ∈ E, l = arbitraryIterLabel lp k)
    (hs : StatementWellTyped P C ts L s ts') : StatementWellTyped P' C ts L' s' ts' := by
  -- A label of the source is neither one of the encodings around nor outside `L`.
  have hnew : ∀ l ∈ L', l ∉ L → l.startsWith lp = Bool.true := by
    intro l hl hnl
    rcases hL' l hl with h | ⟨k, -, rfl⟩
    · exact absurd h hnl
    · exact arbitraryIterLabel_startsWith k
  match h with
  | .keep =>
    refine (hs.of_labels hL fun l hl hnl hm => ?_).program_congr_calls hnames (hcalls _)
    have hpfx := hsrc l hm
    rw [hnew l hl hnl] at hpfx
    cases hpfx
  | .block (l := label) hb =>
    cases hs with
    | block _ _ _ _ _ _ _ hl hbody heq =>
      have hlab : label.startsWith lp = Bool.false :=
        hsrc label (by simp [Block.getBlockLabels.stmtGetBlockLabels])
      refine .block _ _ _ _ _ _ _ _ (fun hm => ?_)
        (BlockRelSome.wellTyped hb hnames hcalls hkt hnot
          (fun l hm => hsrc l (by simp [Block.getBlockLabels.stmtGetBlockLabels, hm]))
          (fun l hm => by
            rcases List.mem_cons.1 hm with rfl | hm
            · exact hlab
            · exact hLsrc l hm)
          (fun l hm => by
            rcases List.mem_cons.1 hm with rfl | hm
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hL l hm))
          (fun l hm => by
            rcases List.mem_cons.1 hm with rfl | hm
            · exact .inl List.mem_cons_self
            · exact (hL' l hm).imp_left (List.mem_cons_of_mem _))
          hbody) heq
      by_cases hmL : label ∈ L
      · exact hl hmL
      · have hpfx := hnew label hm hmL
        rw [hlab] at hpfx
        cases hpfx
  | .ite (tss := tss) (ess := ess) ht he =>
    have hst : ∀ l ∈ Block.getBlockLabels tss, l.startsWith lp = Bool.false :=
      fun l hm => hsrc l (by simp [Block.getBlockLabels.stmtGetBlockLabels, hm])
    have hse : ∀ l ∈ Block.getBlockLabels ess, l.startsWith lp = Bool.false :=
      fun l hm => hsrc l (by simp [Block.getBlockLabels.stmtGetBlockLabels, hm])
    cases hs with
    | ite_det _ _ _ _ _ _ _ _ _ hc htt hee heq =>
      exact .ite_det _ _ _ _ _ _ _ _ _ _ hc
        (BlockRelSome.wellTyped ht hnames hcalls hkt hnot hst hLsrc hL hL' htt)
        (BlockRelSome.wellTyped he hnames hcalls hkt hnot hse hLsrc hL hL' hee) heq
    | ite_nondet _ _ _ _ _ _ _ _ htt hee heq =>
      exact .ite_nondet _ _ _ _ _ _ _ _ _
        (BlockRelSome.wellTyped ht hnames hcalls hkt hnot hst hLsrc hL hL' htt)
        (BlockRelSome.wellTyped he hnames hcalls hkt hnot hse hLsrc hL hL' hee) heq
  | .loop (g := g) (body := body) (md := md) n _ _ hnE hb =>
    cases hs with
    | loop _ _ _ _ _ _ _ _ _ hg _ _ hbody heq =>
      -- The encoding: `if g { arb: { havoc: { havocs }; assume g; body' }; havoc: { havocs };
      -- assume ¬g }`.
      have harb : arbitraryIterLabel lp n ∉ L' := fun hm => by
        rcases hL' _ hm with h | ⟨k, hk, he⟩
        · have hpfx := hLsrc _ h
          rw [arbitraryIterLabel_startsWith] at hpfx
          cases hpfx
        · exact hnE (arbitraryIterLabel_inj he ▸ hk)
      have hhv : ∀ l ∈ L', havocLabel lp n ≠ l := fun l hm he => by
        subst he
        rcases hL' _ hm with h | ⟨k, -, he⟩
        · have hpfx := hLsrc _ h
          rw [havocLabel_startsWith] at hpfx
          cases hpfx
        · exact havocLabel_ne_arbitraryIterLabel n k he
      have hM : ∀ x ∈ Block.carriedVars body, ∃ mty, ts.find? x = some (.forAll [] mty) :=
        fun x hx => by
          simp only [Block.carriedVars, List.mem_filter, decide_eq_true_eq] at hx
          exact (hbody.find?_of_not_defined hx.2).2 hx.1
      have hhavoc : ∀ L₀ : List String, havocLabel lp n ∉ L₀ →
          StatementWellTyped P' C ts L₀ (LoopElim.havocBlock lp n (Block.carriedVars body) md)
            ts := fun L₀ hL₀ =>
        .block _ _ _ _ _ _ _ _ hL₀ (havocs_wellTyped _ _ hM)
          (Strata.Util.HMaps.Equiv.refl _)
      have hbody' := BlockRelSome.wellTyped hb hnames hcalls hkt hnot
        (L' := arbitraryIterLabel lp n :: L')
        (fun l hm => hsrc l (by simp [Block.getBlockLabels.stmtGetBlockLabels, hm])) hLsrc
        (fun l hm => List.mem_cons_of_mem _ (hL l hm))
        (fun l hm => by
          rcases List.mem_cons.1 hm with rfl | hm
          · exact .inr ⟨n, List.mem_cons_self, rfl⟩
          · exact (hL' l hm).imp_right fun ⟨k, hk, he⟩ => ⟨k, List.mem_cons_of_mem _ hk, he⟩)
        hbody
      have hhvArb : havocLabel lp n ∉ (arbitraryIterLabel lp) n :: L' := fun hm => by
        rcases List.mem_cons.1 hm with he | hm
        · exact havocLabel_ne_arbitraryIterLabel n n he
        · exact hhv _ hm rfl
      have hhvL : havocLabel lp n ∉ L' := fun hm => hhv _ hm rfl
      cases g with
      | det g =>
        have hgt := hg g rfl
        refine .ite_det _ _ ts ts _ _ _ _ _ _ hgt ?_
          (.nil _ _ _ _ (Strata.Util.HMaps.Equiv.refl _))
          heq
        refine .cons _ _ _ _ _ _ _ (.block _ _ _ _ _ _ _ _ harb
          (.cons _ _ _ _ _ _ _ (hhavoc _ hhvArb)
            (.cons _ _ _ _ _ _ _ (.cmd _ _ _ _ _ (.cmd _ _ _ (.assume _ _ _ _ _ hgt
              (Strata.Util.HMaps.Equiv.refl _)))) hbody'))
          (Strata.Util.HMaps.Equiv.refl _)) ?_
        exact .cons _ _ _ _ _ _ _ (hhavoc _ hhvL)
          (.cons _ _ _ _ _ _ _ (.cmd _ _ _ _ _ (.cmd _ _ _ (.assume _ _ _ _ _
            (ExprWellTyped.not hkt hnot hgt) (Strata.Util.HMaps.Equiv.refl _))))
            (.nil _ _ _ _ (Strata.Util.HMaps.Equiv.refl _)))
      | nondet =>
        refine .ite_nondet _ _ ts ts _ _ _ _ _ ?_
          (.nil _ _ _ _ (Strata.Util.HMaps.Equiv.refl _)) heq
        refine .cons _ _ _ _ _ _ _ (.block _ _ _ _ _ _ _ _ harb
          (.cons _ _ _ _ _ _ _ (hhavoc _ hhvArb)
            (.cons _ _ _ _ _ _ _ (.cmd _ _ _ _ _ (.cmd _ _ _ (.assume _ _ _ _ _
              (ExprWellTyped.tt C ts) (Strata.Util.HMaps.Equiv.refl _)))) hbody'))
          (Strata.Util.HMaps.Equiv.refl _)) ?_
        exact .cons _ _ _ _ _ _ _ (hhavoc _ hhvL)
          (.cons _ _ _ _ _ _ _ (.cmd _ _ _ _ _ (.cmd _ _ _ (.assume _ _ _ _ _
            (ExprWellTyped.tt C ts) (Strata.Util.HMaps.Equiv.refl _))))
            (.nil _ _ _ _ (Strata.Util.HMaps.Equiv.refl _)))

/-- **Eliminating loops keeps a statement list typed**, under the conditions of
    `StmtRelSome.wellTyped`. -/
theorem BlockRelSome.wellTyped {D : String → Prop} {E : List String} {ss ss' : Statements}
    (h : BlockRelSome lp D E ss ss') {P P' : Program}
    (hnames : ∀ n ∈ programNamesOfKind P' .type, n ∈ programNamesOfKind P .type)
    (hcalls : ∀ names, ProcedureCallsRel ProcSigInstOf P P' names)
    {C : Lambda.LContext CoreLParams} {ts ts' : TypeScopes} {L L' : List String}
    (hkt : Lambda.KnownTypesExtends Core.KnownTypes C.knownTypes)
    (hnot : C.functions["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func)
    (hsrc : ∀ l ∈ Block.getBlockLabels ss, l.startsWith lp = Bool.false)
    (hLsrc : ∀ l ∈ L, l.startsWith lp = Bool.false)
    (hL : ∀ l ∈ L, l ∈ L') (hL' : ∀ l ∈ L', l ∈ L ∨ ∃ k ∈ E, l = arbitraryIterLabel lp k)
    (hs : StatementsWellTyped P C ts L ss ts') : StatementsWellTyped P' C ts L' ss' ts' := by
  match h with
  | .nil =>
    cases hs with
    | nil _ _ _ heq => exact .nil _ _ _ _ heq
  | .cons hst hr =>
    cases hs with
    | cons _ _ _ _ _ _ hs1 hr1 =>
      exact .cons _ _ _ _ _ _ _
        (StmtRelSome.wellTyped hst hnames hcalls hkt hnot
          (fun l hm => hsrc l (by simp [Block.getBlockLabels, hm])) hLsrc hL hL' hs1)
        (BlockRelSome.wellTyped hr hnames hcalls
          hkt hnot
          (fun l hm => hsrc l (by simp [Block.getBlockLabels, hm])) hLsrc hL hL' hr1)

end

/-- A list of havocs has no annotation type variables. -/
private theorem havocs_collect (M : List Expression.Ident) (md : MetaData Expression) :
    stmtsCollect Lambda.annotTyVars Lambda.LMonoTy.freeVars
      (M.map fun n => Stmt.cmd (HasHavoc.havoc (P := Expression) (CmdT := Command) n md)) =
      [] := by
  induction M with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.map_cons, stmtsCollect, ih, List.append_nil]
    rfl

mutual
/-- A statement with some loops eliminated has no annotation type variables the statement does
    not have. -/
private theorem StmtRelSome.collect_subset {D : String → Prop} {E : List String} {s s' : Statement}
    (h : StmtRelSome lp D E s s') {v : String}
    (hv : v ∈ stmtCollect Lambda.annotTyVars Lambda.LMonoTy.freeVars s') :
    v ∈ stmtCollect Lambda.annotTyVars Lambda.LMonoTy.freeVars s := by
  match h with
  | .keep => exact hv
  | .block hb =>
    simp only [stmtCollect, stmtOwnCollect, List.nil_append] at hv ⊢
    exact BlockRelSome.collect_subset hb hv
  | .ite ht he =>
    simp only [stmtCollect, stmtOwnCollect, List.mem_append] at hv ⊢
    rcases hv with hv | hv | hv
    · exact .inl hv
    · exact .inr (.inl (BlockRelSome.collect_subset ht hv))
    · exact .inr (.inr (BlockRelSome.collect_subset he hv))
  | .loop (g := g) _ _ _ _ hb =>
    cases g <;>
      simp only [Stmt.loopPassive, havocBlock, enterAssume, HasPassiveCmds.assume,
        List.cons_append, List.nil_append, exitAssume, stmtCollect, stmtOwnCollect,
        ExprOrNondet.toList, List.flatMap_cons, List.flatMap_nil, List.append_nil, stmtsCollect,
        cmdCollect, CmdExt.initTypes, Cmd.initTypes, Statement.cmdTyArgs, Statement.cmdExprs,
        Cmd.readExprs, List.append_assoc, List.mem_append, Statement.loopExprs,
        Option.toList_none, List.map_nil, HasBool.tt] at hv ⊢
    · rcases hv with hv | hv | hv | hv | hv | hv
      · exact .inl hv
      · rw [havocs_collect] at hv; cases hv
      · exact .inl hv
      · exact .inr (BlockRelSome.collect_subset hb hv)
      · rw [havocs_collect] at hv; cases hv
      · exact .inl (Core.not_annotTyVars _ _ hv)
    · have htt : Lambda.annotTyVars (Core.true : Expression.Expr) = [] := Core.true_annotTyVars
      rw [htt, havocs_collect] at hv
      simp only [List.not_mem_nil, false_or, or_false] at hv
      exact BlockRelSome.collect_subset hb hv

/-- A list with some loops eliminated has no annotation type variables the list does not
    have. -/
private theorem BlockRelSome.collect_subset {D : String → Prop} {E : List String}
    {ss ss' : Statements}
    (h : BlockRelSome lp D E ss ss') {v : String}
    (hv : v ∈ stmtsCollect Lambda.annotTyVars Lambda.LMonoTy.freeVars ss') :
    v ∈ stmtsCollect Lambda.annotTyVars Lambda.LMonoTy.freeVars ss := by
  match h with
  | .nil => exact hv
  | .cons hs hr =>
    simp only [stmtsCollect, List.mem_append] at hv ⊢
    exact hv.imp (StmtRelSome.collect_subset hs) (BlockRelSome.collect_subset hr)
end

/-- **Eliminating some loops of a structured body keeps its procedure typed**, in a program `P'`
    that gives every procedure of `P` one with its signature's instances and declares only type
    names of `P`, in a context whose `Bool.Not` is Core's and that registers the types of
    `Core.KnownTypes`, when no block label of the body starts with the label prefix `lp`. -/
theorem procWellTyped_of_blockRelSome {P P' : Program}
    (hnames : ∀ n ∈ programNamesOfKind P' .type, n ∈ programNamesOfKind P .type)
    (hcalls : ∀ names, ProcedureCallsRel ProcSigInstOf P P' names)
    {C : Lambda.LContext CoreLParams} {ts : TypeScopes} {proc : Procedure} {ss ss' : Statements}
    {opq : Bool} {D : String → Prop} (hbody : proc.body = .structured ss opq)
    (hrel : BlockRelSome lp D [] ss ss')
    (hkt : Lambda.KnownTypesExtends Core.KnownTypes C.knownTypes)
    (hnot : C.functions["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func)
    (hsrc : ∀ l ∈ Block.getBlockLabels ss, l.startsWith lp = Bool.false)
    (h : ProcWellTyped P C ts proc) :
    ProcWellTyped P' C ts { proc with body := .structured ss' opq } := by
  have hann := h.bodyCollect_annotTyVars
  have hb := h.bodyTyped
  rw [hbody] at hann hb
  refine h.of_body (fun v hv => hann v (BlockRelSome.collect_subset hrel hv)) (fun v hv => ?_) ?_
  · have hm := h.modRights v (by rw [hbody]; exact BlockRelSome.mem_modifiedVars hrel hv)
    rw [hbody] at hm
    simp only [List.mem_append] at hm ⊢
    exact hm.imp_right (hrel.mem_definedVars v).2
  · cases hb with
    | structured _ _ _ hss =>
      exact .structured _ _ _ (BlockRelSome.wellTyped hrel hnames hcalls hkt hnot hsrc
        (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
        (fun _ h => absurd h List.not_mem_nil) hss)

end Typing

/-! ## Instances of polymorphic procedures

A procedure's instance at type arguments has its body's types substituted
(`Procedure.instantiateTypes`). Eliminating loops commutes with that substitution
(`BlockRel.mapStmtsTys_subst`). -/

section Instances

open Lambda

/-- Mapping types over the havoc block of a loop keeps it. -/
private theorem mapStmtTys_havocBlock (g : LMonoTy → LMonoTy) (n : String)
    (M : List Expression.Ident) (md : MetaData Expression) :
    mapStmtTys g (LoopElim.havocBlock lp (P := Expression) (C := Command) n M md) =
      LoopElim.havocBlock lp n M md := by
  simp only [LoopElim.havocBlock, mapStmtTys_block]
  congr 1
  induction M with
  | nil => simp only [List.map_nil, mapStmtsTys_nil]
  | cons x M ih =>
    rw [List.map_cons, mapStmtsTys_cons, ih, mapStmtTys_cmd]
    simp only [HasHavoc.havoc, mapCmdTys_set, ExprOrNondet.map]

/-- Substituting types in a loop's passive encoding substitutes them in its guard and body. -/
private theorem mapStmtTys_loopPassive (S : Subst) (n : String) (g : ExprOrNondet Expression)
    (M : List Expression.Ident) (body' : List Statement) (md : MetaData Expression) :
    mapStmtTys (LMonoTy.subst S) (Stmt.loopPassive lp n g M body' md) =
      Stmt.loopPassive lp n (g.map (mapExprTys (LMonoTy.subst S))) M
        (mapStmtsTys (LMonoTy.subst S) body') md := by
  cases g <;>
    simp only [Stmt.loopPassive, LoopElim.enterAssume,
      LoopElim.exitAssume, mapStmtTys_ite, mapStmtTys_block, mapStmtsTys_cons, mapStmtsTys_nil,
      mapStmtTys_havocBlock, mapStmtTys_cmd, ExprOrNondet.map,
      HasPassiveCmds.assume, mapCmdTys_assume, Core.mapExprTys_subst_not, Core.mapExprTys_subst_true,
      List.cons_append, List.nil_append] <;> rfl

mutual
/-- Substituting types keeps a statement related to its loop-free output. -/
theorem _root_.Imperative.LoopElim.StmtRel.mapStmtTys_subst (S : Subst) {s s' : Statement}
    (h : StmtRel lp s s') :
    StmtRel lp (mapStmtTys (LMonoTy.subst S) s) (mapStmtTys (LMonoTy.subst S) s') := by
  match h with
  | .cmd c => rw [mapStmtTys_cmd]; exact .cmd _
  | .exit l md => rw [mapStmtTys_exit]; exact .exit l md
  | .block hb => rw [mapStmtTys_block, mapStmtTys_block]; exact .block (hb.mapStmtsTys_subst S)
  | .ite ht he =>
    rw [mapStmtTys_ite, mapStmtTys_ite]
    exact .ite (ht.mapStmtsTys_subst S) (he.mapStmtsTys_subst S)
  | .loop (g := g) (body := body) (body' := body') (md := md) n hb hl =>
    rw [mapStmtTys_loop, mapStmtTys_loopPassive]
    have hc : Block.carriedVars (mapStmtsTys (LMonoTy.subst S) body) = Block.carriedVars body := by
      simp only [Block.carriedVars, mapStmtsTys_definedVars, mapStmtsTys_modifiedVars]
    rw [← hc]
    exact .loop n (hb.mapStmtsTys_subst S) (by rw [mapStmtsTys_labels]; exact hl)

/-- Substituting types keeps a list related to its loop-free output. -/
theorem _root_.Imperative.LoopElim.BlockRel.mapStmtsTys_subst (S : Subst)
    {ss ss' : List Statement} (h : BlockRel lp ss ss') :
    BlockRel lp (mapStmtsTys (LMonoTy.subst S) ss) (mapStmtsTys (LMonoTy.subst S) ss') := by
  match h with
  | .nil => rw [mapStmtsTys_nil]; exact .nil
  | .cons hs hr =>
    rw [mapStmtsTys_cons, mapStmtsTys_cons]
    exact .cons (hs.mapStmtTys_subst S) (hr.mapStmtsTys_subst S)
end

end Instances

end -- public section

end Core.LoopElim
