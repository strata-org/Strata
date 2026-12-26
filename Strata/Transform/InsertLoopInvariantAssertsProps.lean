/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.InsertLoopInvariantAsserts
public import Strata.DL.Imperative.StmtProps
public import Strata.DL.Imperative.CmdTrace
public import Strata.Languages.Core.Logic.LangDef
import Strata.Languages.Core.ExpressionsProps
import Strata.Languages.Core.Logic.LangDefProps
import all Strata.Languages.Core.Factory
import all Strata.Transform.InsertLoopInvariantAsserts
import all Strata.Languages.Core.AbstractionMarkers
public import Strata.Transform.CoreTransformProps
import all Strata.Transform.CoreTransform
import all Strata.Languages.Core.CoreGen
import all Strata.Transform.LoopElim
public import Strata.Transform.LoopElimProps
import Strata.Languages.Core.ProgramProps
import all Strata.Languages.Core.MarkerLabels
import Strata.Languages.Core.NameSetsProps
public import Strata.Languages.Core.Typing.Props.ProgramTypeProps
import Strata.Languages.Core.StatementProps
import all Strata.Languages.Core.Identifiers
import all Strata.Languages.Core.Statement
import all Strata.Languages.Core.Procedure
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.FactoryWF
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Imperative.Cmd
import all Strata.DL.Imperative.CmdCallFormals
import all Strata.Languages.Core.Expressions
import Strata.Util.StringProps
import Strata.Languages.Core.FactoryProps

/-! # Properties of the insertion of loop invariant checks

`InsertLoopInvAsserts.StmtRel` / `BlockRel` relate a statement and a statement list to the
statements with the checks of their loops inserted: each loop carrying invariants or a measure
becomes its checked form (`Stmt.invChecked`, which `Core.insertInvariantAsserts` builds), whose
measure snapshot variable is none of those of the enclosing loops, with the checks of its body's
loops inserted the same way.

The pass `Core.insertLoopInvariantAsserts` inserts the checks of the outermost loops not checked
yet in each of its passes, numbering them by names its generator has not drawn before
(`BlockRelStep`), and keeps the procedure bodies those of its input with the checks of some loops
inserted (`BlockRelSome`, `BlockRelSome.trans_step`); after its last pass no loop carrying
invariants or a measure is left, so each procedure body it returns is related to the input's by
`BlockRel` (`Core.InsertLoopInvAsserts.insertLoopInvariantAsserts_blockRel`, through
`BlockRelSome.blockRel`, and `Transform.runProgramUntil_bodyRel`).  The pass's generic runners
are followed through the generator state (`Transform.PostGen`). A successful run of the phase
is one of the pass (`Core.InsertLoopInvAsserts.insertLoopInvariantAsserts_of_pipelinePhase`).

Related lists have the same `exit` targets and no measure (`BlockRel.labels_measures`), define
the same variables at top level and, at any depth, only those and measure snapshots, with no
new `init` type but the integer type (`BlockRel.defs`).  When the measure snapshots are
reserved, the output is def-use well formed wherever the input is
(`BlockRel.defUseWellFormed`) and has its free-variable annotations checked wherever the input
does (`BlockRel.fvarTypesWellAnnotated`), provided the inserted conditions read, annotate and
refer to nothing new but the snapshots and declared operators (`CheckExprFacts`, which Core's
expressions satisfy).  For Core, the output satisfies the gate `BlockInitEnvWF` wherever the
input does with the prefix of the snapshots reserved
(`Core.InsertLoopInvAsserts.blockInitEnvWF_of_blockRel`).

Related lists are typed alike (`Core.TypeSpec.StatementsWellTyped`): the output is typed wherever
the input is, when every variable in scope is a snapshot of a loop around or not named like a
snapshot, no variable the input declares is named like a snapshot, and the context's `Bool.Not`
and `Int.Lt` are Core's and it registers the types of `Core.KnownTypes`
(`Core.InsertLoopInvAsserts.BlockRel.wellTyped`);
so is its procedure (`Core.InsertLoopInvAsserts.procWellTyped_of_blockRel`).

Key theorems: `BlockRel.labels_measures`, `BlockRel.defs`,
`BlockRel.defUseWellFormed`, `BlockRel.fvarTypesWellAnnotated`, `BlockRelSome.trans_step`,
`BlockRelSome.blockRel`, `Core.InsertLoopInvAsserts.insertLoopInvariantAsserts_blockRel`,
`Core.InsertLoopInvAsserts.insertLoopInvariantAsserts_body_blockRel`,
`Core.InsertLoopInvAsserts.blockInitEnvWF_of_blockRel`,
`Core.InsertLoopInvAsserts.BlockRel.wellTyped`,
`Core.InsertLoopInvAsserts.procWellTyped_of_blockRel`,
`Core.InsertLoopInvAsserts.procWellTyped_of_blockRel_prefix`. -/

namespace Imperative
namespace InsertLoopInvAsserts

public section

variable {mp : String}

variable {P : PureExpr} [HasIdent P] [HasFvar P] [HasFvars P] [HasBoolOps P] [HasInt P]
  [HasIntOps P]

/-! ## The relation -/

mutual
/-- `ss` is the statement `s` with the checks of its loops inserted: each loop with invariants
    or a measure is replaced by its checked form, numbered by some `n`, whose measure snapshot
    variable is not in `E` (the snapshot variables of the enclosing loops), with in place of
    its body a list that is its body with its loops' checks inserted. -/
inductive StmtRel (mp : String) :
    List P.Ident → Stmt P (CmdExt P) → List (Stmt P (CmdExt P)) → Prop where
  | cmd {E : List P.Ident} {c : CmdExt P} : StmtRel mp E (.cmd c) [.cmd c]
  | exit {E : List P.Ident} {l : String} {md : MetaData P} : StmtRel mp E (.exit l md) [.exit l md]
  | block {E : List P.Ident} {l : String} {bss bss' : List (Stmt P (CmdExt P))}
      {md : MetaData P} :
      BlockRel mp E bss bss' → StmtRel mp E (.block l bss md) [.block l bss' md]
  | ite {E : List P.Ident} {c : ExprOrNondet P} {tss tss' ess ess' : List (Stmt P (CmdExt P))}
      {md : MetaData P} :
      BlockRel mp E tss tss' → BlockRel mp E ess ess' →
      StmtRel mp E (.ite c tss ess md) [.ite c tss' ess' md]
  | loopBare {E : List P.Ident} {g : ExprOrNondet P} {body body' : List (Stmt P (CmdExt P))}
      {md : MetaData P} :
      BlockRel mp E body body' → StmtRel mp E (.loop g none [] body md) [.loop g none [] body' md]
  | loop {E : List P.Ident} {g : ExprOrNondet P} {m : Option P.Expr}
      {inv : List (String × P.Expr)} {body body' : List (Stmt P (CmdExt P))} {md : MetaData P}
      (n : String) :
      (∀ x ∈ (measureVars mp) n m, x ∉ E) → BlockRel mp (measureVars mp n m ++ E) body body' →
      StmtRel mp E (.loop g m inv body md) (Stmt.invChecked mp n g m inv body' md)

/-- `ss'` is the statement list `ss` with the checks of its loops inserted, statement by
    statement (`StmtRel`). -/
inductive BlockRel (mp : String) :
    List P.Ident → List (Stmt P (CmdExt P)) → List (Stmt P (CmdExt P)) →
    Prop where
  | nil {E : List P.Ident} : BlockRel mp E [] []
  | cons {E : List P.Ident} {s : Stmt P (CmdExt P)} {ss rest rest' : List (Stmt P (CmdExt P))} :
      StmtRel mp E s ss → BlockRel mp E rest rest' → BlockRel mp E (s :: rest) (ss ++ rest')
end

/-! ## The inserted assertions of invariants -/

/-- The labels of the assertions of the invariants of a loop that its checked form inserts:
    before the loop and at the end of an iteration.  The assumptions of the invariants follow
    them. -/
@[expose] def invCheckLabel (l : String) : Bool :=
  l.startsWith s!"{Core.insertLoopInvAssertPrefix}entry_invariant_" ||
    l.startsWith s!"{Core.insertLoopInvAssertPrefix}arbitrary_iter_maintain_invariant_"

/-- The condition of an assertion of an invariant that the checked form of a loop inserts
    (`invCheckLabel`). -/
@[expose] def InvCheck (c : EventArg P) : Prop := invCheckLabel c.label = Bool.true

/-! ## The inserted statements

The statements the checked form of a loop inserts are commands: assertions and assumptions of
the invariants, of the negated guard and of the measure checks (`PassiveOver`), and the measure
snapshot. -/

/-- Every statement of `ss` is an assertion, a check-only assertion or an assumption of a
    condition satisfying `R`. -/
def PassiveOver (R : P.Expr → Prop) (ss : List (Stmt P (CmdExt P))) : Prop :=
  ∀ s ∈ ss, ∃ l e md, R e ∧
    (s = .cmd (.cmd (.assert l e md)) ∨ s = .cmd (.cmd (.check l e md)) ∨
      s = .cmd (.cmd (.assume l e md)))

/-- The condition of one of the invariants `inv`. -/
def InvExpr (inv : List (String × P.Expr)) (e : P.Expr) : Prop := ∃ p ∈ inv, e = p.2

omit [HasIdent P] [HasFvar P] [HasFvars P] [HasBoolOps P] [HasInt P] [HasIntOps P] in
/-- A list of check-only assertions of the invariants is passive over them. -/
private theorem passiveOver_mapIdx_check (inv : List (String × P.Expr))
    (lab : Nat → String × P.Expr → String) (mdf : Nat → MetaData P) :
    PassiveOver (InvExpr inv) (inv.mapIdx fun i a =>
      Stmt.cmd (CmdExt.cmd (Cmd.check (lab i a) a.2 (mdf i)))) := fun _ hs => by
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hs
  exact ⟨_, _, _, ⟨_, List.getElem_mem hi, rfl⟩, .inr (.inl rfl)⟩

omit [HasIdent P] [HasFvar P] [HasFvars P] [HasBoolOps P] [HasInt P] [HasIntOps P] in
/-- A list of assumptions of the invariants is passive over them. -/
private theorem passiveOver_mapIdx_assume (inv : List (String × P.Expr))
    (lab : Nat → String × P.Expr → String) (mdf : Nat → String × P.Expr → MetaData P) :
    PassiveOver (InvExpr inv) (inv.mapIdx fun i a =>
      Stmt.cmd (CmdExt.cmd (Cmd.assume (lab i a) a.2 (mdf i a)))) := fun _ hs => by
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hs
  exact ⟨_, _, _, ⟨_, List.getElem_mem hi, rfl⟩, .inr (.inr rfl)⟩

omit [HasIdent P] [HasFvar P] [HasFvars P] [HasBoolOps P] [HasInt P] [HasIntOps P] in
/-- Passive lists concatenate. -/
private theorem PassiveOver.append {R : P.Expr → Prop} {a b : List (Stmt P (CmdExt P))}
    (ha : PassiveOver R a) (hb : PassiveOver R b) : PassiveOver R (a ++ b) := fun s hs =>
  (List.mem_append.1 hs).elim (ha s) (hb s)

omit [HasIdent P] [HasFvar P] [HasFvars P] [HasBoolOps P] [HasInt P] [HasIntOps P] in
/-- A passive list is passive over any weaker condition. -/
private theorem PassiveOver.mono {R R' : P.Expr → Prop} {ss : List (Stmt P (CmdExt P))}
    (h : PassiveOver R ss) (hR : ∀ e, R e → R' e) : PassiveOver R' ss := fun s hs =>
  have ⟨l, e, md, he, hs⟩ := h s hs; ⟨l, e, md, hR e he, hs⟩

omit [HasIdent P] [HasFvar P] [HasFvars P] [HasBoolOps P] [HasInt P] [HasIntOps P] in
/-- The checks of the invariants before loop `n` are passive over them. -/
private theorem entryAsserts_passive (n : String) (inv : List (String × P.Expr))
    (md : MetaData P) : PassiveOver (InvExpr inv) (entryAsserts n inv md) :=
  passiveOver_mapIdx_check inv (fun i a => entryAssertLabel n i a.1)
    fun i => (md.invariantMd i).markGenerated generatedMark

omit [HasFvar P] [HasFvars P] [HasBoolOps P] [HasInt P] [HasIntOps P] in
/-- The assumptions of the invariants before loop `n` are passive over them. -/
private theorem entryAssumes_passive (n : String) (inv : List (String × P.Expr))
    (md : MetaData P) : PassiveOver (InvExpr inv) (entryAssumes n inv md) :=
  passiveOver_mapIdx_assume inv (fun i a => entryAssumeLabel n i a.1)
    (fun i a => assumeMd n i a.1 md false)

omit [HasFvar P] [HasFvars P] [HasBoolOps P] [HasInt P] [HasIntOps P] in
/-- The assumptions of the invariants at the start of an iteration of loop `n` are passive
    over them. -/
private theorem midAssumes_passive (n : String) (inv : List (String × P.Expr))
    (md : MetaData P) : PassiveOver (InvExpr inv) (midAssumes n inv md) :=
  passiveOver_mapIdx_assume inv (fun i a => midAssumeLabel n i a.1)
    (fun i a => assumeMd n i a.1 md true)

omit [HasIdent P] [HasFvar P] [HasFvars P] [HasBoolOps P] [HasInt P] [HasIntOps P] in
/-- The checks of the invariants at the end of an iteration of loop `n` are passive over
    them. -/
private theorem maintainAsserts_passive (n : String) (inv : List (String × P.Expr))
    (md : MetaData P) : PassiveOver (InvExpr inv) (maintainAsserts n inv md) :=
  passiveOver_mapIdx_check inv (fun i a => maintainAssertLabel n i a.1)
    fun i => (md.invariantMd i).markGenerated generatedMark

omit [HasFvar P] [HasFvars P] [HasInt P] [HasIntOps P] in
/-- The checks after loop `n` are passive over its invariants and the negation of its
    guard. -/
private theorem exitAssumes_passive (n : String) (g : ExprOrNondet P)
    (inv : List (String × P.Expr)) (md : MetaData P) :
    PassiveOver (fun e => InvExpr inv e ∨ ∃ g', g = .det g' ∧ e = HasBoolOps.not g')
      (exitAssumes n g inv md) := by
  refine PassiveOver.append ((passiveOver_mapIdx_assume inv
    (fun i a => exitAssumeLabel n i a.1) (fun i a => assumeMd n i a.1 md true)).mono
    fun _ h => .inl h) ?_
  cases g with
  | det g =>
    intro s hs
    simp only [List.mem_singleton] at hs
    exact ⟨_, _, _, .inr ⟨g, rfl, rfl⟩, .inr (.inr hs)⟩
  | nondet => intro s hs; cases hs

/-- The condition asserted at the start of an iteration of loop `n`: its measure is not
    negative. -/
abbrev lbExpr (mp : String) (n : String) : P.Expr :=
  HasBoolOps.not (HasIntOps.lt (HasFvar.mkTypedFvar (measureIdent mp n) HasInt.intTy) HasInt.zero)

/-- The condition asserted at the end of an iteration of loop `n` with measure `m`: the
    measure decreased. -/
abbrev decExpr (mp : String) (n : String) (m : P.Expr) : P.Expr :=
  HasIntOps.lt m (HasFvar.mkTypedFvar (measureIdent mp n) HasInt.intTy)

/-- The checks of the measure at the end of an iteration of loop `n` are passive over the
    decrease of the measure. -/
private theorem measurePost_passive (n : String) (m : Option P.Expr) (md : MetaData P) :
    PassiveOver (fun e => ∃ m', m = some m' ∧ e = decExpr mp n m') (measurePost mp n m md) := by
  cases m with
  | none => intro s hs; cases hs
  | some m =>
    intro s hs
    simp only [measurePost, List.mem_singleton] at hs
    exact ⟨_, _, _, ⟨m, rfl, rfl⟩, .inr (.inl hs)⟩

omit [HasIdent P] [HasFvar P] [HasFvars P] [HasBoolOps P] [HasInt P] [HasIntOps P] in
/-- A list of commands has no `exit` and no loop measure. -/
private theorem labels_measures_of_cmds {ss : List (Stmt P (CmdExt P))}
    (h : ∀ s ∈ ss, ∃ c, s = .cmd c) : Block.labels ss = [] ∧ Block.measures ss = [] := by
  obtain ⟨cs, rfl⟩ : ∃ cs : List (CmdExt P), ss = cs.map Stmt.cmd := by
    induction ss with
    | nil => exact ⟨[], rfl⟩
    | cons s rest ih =>
      obtain ⟨c, rfl⟩ := h s List.mem_cons_self
      obtain ⟨cs, hcs⟩ := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
      exact ⟨c :: cs, by rw [hcs]; rfl⟩
  exact ⟨Block.labels_map_cmd id cs, Block.measures_map_cmd id cs⟩

omit [HasIdent P] [HasFvar P] [HasFvars P] [HasBoolOps P] [HasInt P] [HasIntOps P] in
/-- A passive list is a list of commands. -/
private theorem PassiveOver.cmds {R : P.Expr → Prop} {ss : List (Stmt P (CmdExt P))}
    (h : PassiveOver R ss) : ∀ s ∈ ss, ∃ c, s = .cmd c := fun s hs => by
  obtain ⟨l, e, md, -, hs | hs | hs⟩ := h s hs <;> exact ⟨_, hs⟩

/-- The measure snapshot and its check are commands. -/
private theorem measurePre_cmds (n : String) (m : Option P.Expr) (md : MetaData P) :
    ∀ s ∈ (measurePre mp n m md : List (Stmt P (CmdExt P))), ∃ c, s = .cmd c := by
  cases m <;> simp [measurePre]

/-- The labels and measures of the checked form of a loop are those of its body. -/
private theorem invChecked_labels_measures (n : String) (g : ExprOrNondet P)
    (m : Option P.Expr) (inv : List (String × P.Expr)) (body' : List (Stmt P (CmdExt P)))
    (md : MetaData P) :
    Block.labels (Stmt.invChecked mp n g m inv body' md) = Block.labels body' ∧
      Block.measures (Stmt.invChecked mp n g m inv body' md) = Block.measures body' := by
  have h1 := labels_measures_of_cmds (entryAsserts_passive n inv md).cmds
  have h2 := labels_measures_of_cmds (entryAssumes_passive n inv md).cmds
  have h3 := labels_measures_of_cmds (exitAssumes_passive n g inv md).cmds
  have h4 := labels_measures_of_cmds (midAssumes_passive n inv md).cmds
  have h5 := labels_measures_of_cmds (measurePre_cmds (mp := mp) n m md)
  have h6 := labels_measures_of_cmds (maintainAsserts_passive n inv md).cmds
  have h7 := labels_measures_of_cmds (measurePost_passive (mp := mp) n m md).cmds
  simp only [Stmt.invChecked, loopBody, Block.labels_append, Block.measures_append, Block.labels,
    Block.measures, Stmt.labels, Stmt.measures, h1, h2, h3, h4, h5, h6, h7, Option.toList_none,
    List.nil_append, List.append_nil]
  exact ⟨trivial, trivial⟩

mutual
/-- The statements with the checks of a statement's loops inserted have its `exit` targets and
    no loop measure. -/
private theorem StmtRel.labels_measures {E : List P.Ident} {s : Stmt P (CmdExt P)}
    {ss : List (Stmt P (CmdExt P))} (h : StmtRel mp E s ss) :
    Block.labels ss = Stmt.labels s ∧ Block.measures ss = [] := by
  match h with
  | .cmd | .exit => simp [Block.labels, Block.measures, Stmt.measures]
  | .block hb =>
    have hl := hb.labels_measures
    simp [Block.labels, Block.measures, Stmt.labels, Stmt.measures, hl.1, hl.2]
  | .ite ht he =>
    have h1 := ht.labels_measures
    have h2 := he.labels_measures
    simp [Block.labels, Block.measures, Stmt.labels, Stmt.measures, h1.1, h1.2, h2.1, h2.2]
  | .loopBare hb =>
    have hl := hb.labels_measures
    simp [Block.labels, Block.measures, Stmt.labels, Stmt.measures, hl.1, hl.2]
  | .loop n _ hb =>
    have hl := hb.labels_measures
    rw [(invChecked_labels_measures ..).1, (invChecked_labels_measures ..).2, hl.1, hl.2]
    exact ⟨rfl, rfl⟩

/-- The list with the checks of a list's loops inserted has its `exit` targets and no loop
    measure. -/
theorem BlockRel.labels_measures {E : List P.Ident} {ss ss' : List (Stmt P (CmdExt P))}
    (h : BlockRel mp E ss ss') : Block.labels ss' = Block.labels ss ∧ Block.measures ss' = [] := by
  match h with
  | .nil => exact ⟨rfl, rfl⟩
  | .cons hs hr =>
    have h1 := hs.labels_measures
    have h2 := hr.labels_measures
    simp [Block.labels_append, Block.measures_append, Block.labels, h1.1, h1.2, h2.1, h2.2]
end

omit [HasIdent P] [HasBoolOps P] [HasInt P] [HasIntOps P] in
/-- A passive list defines no variable and declares no `init` type. -/
private theorem PassiveOver.defs {R : P.Expr → Prop} {ss : List (Stmt P (CmdExt P))}
    (h : PassiveOver R ss) (b : Bool) :
    Block.definedVars ss b = [] ∧ Block.initTypes ss = [] := by
  induction ss with
  | nil => exact ⟨rfl, rfl⟩
  | cons s rest ih =>
    obtain ⟨l, e, md, -, rfl | rfl | rfl⟩ := h s List.mem_cons_self <;>
    obtain ⟨h1, h2⟩ := ih fun s hs => h s (List.mem_cons_of_mem _ hs) <;>
    simp [Block.definedVars, Block.initTypes, Stmt.initTypes, h1, h2, HasVarsImp.definedVars,
      CmdExt.definedVars, Cmd.definedVars, HasInitTypesImp.initTypes, CmdExt.initTypes,
      Cmd.initTypes]

/-- The measure snapshot defines only the snapshot variable, of the integer type. -/
private theorem measurePre_defs (n : String) (m : Option P.Expr) (md : MetaData P) (b : Bool) :
    (∀ x ∈ Block.definedVars (measurePre mp (C := CmdExt P) n m md) b, x = measureIdent mp n) ∧
      ∀ ty ∈ Block.initTypes (measurePre mp (C := CmdExt P) n m md), ty = HasInt.intTy := by
  cases m <;> simp [measurePre, Block.definedVars, Block.initTypes, Stmt.initTypes,
    HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars, HasInitTypesImp.initTypes,
    CmdExt.initTypes, Cmd.initTypes, HasInit.init, HasPassiveCmds.check]

/-- The checked form of a loop defines, at any depth, only the variables of its body and the
    measure snapshot, with no new type but the integer type, and nothing at top level. -/
private theorem invChecked_defs (n : String) (g : ExprOrNondet P) (m : Option P.Expr)
    (inv : List (String × P.Expr)) (body' : List (Stmt P (CmdExt P))) (md : MetaData P) :
    Block.definedVars (Stmt.invChecked mp n g m inv body' md) true = [] ∧
    (∀ x ∈ Block.definedVars (Stmt.invChecked mp n g m inv body' md) false,
      x ∈ Block.definedVars body' false ∨ x = measureIdent mp n) ∧
    ∀ ty ∈ Block.initTypes (Stmt.invChecked mp n g m inv body' md),
      ty ∈ Block.initTypes body' ∨ ty = HasInt.intTy := by
  have h1 := (entryAsserts_passive n inv md).defs
  have h2 := (entryAssumes_passive n inv md).defs
  have h3 := (exitAssumes_passive n g inv md).defs
  have h4 := (midAssumes_passive n inv md).defs
  have h6 := (maintainAsserts_passive n inv md).defs
  have h7 := (measurePost_passive (mp := mp) n m md).defs
  have h5 := measurePre_defs (mp := mp) n m md false
  simp only [Stmt.invChecked, loopBody, Block.definedVars_append, Block.initTypes_append,
    Block.definedVars, Block.initTypes, Stmt.definedVars, Stmt.initTypes, (h1 true).1,
    (h2 true).1, (h3 true).1, (h1 false).1, (h2 false).1, (h3 false).1, (h4 false).1,
    (h6 false).1, (h7 false).1, (h1 true).2, (h2 true).2, (h3 true).2, (h4 true).2,
    (h6 true).2, (h7 true).2, ite_true, Bool.false_eq_true, ite_false, List.nil_append,
    List.append_nil, List.mem_append]
  refine ⟨trivial, fun x hx => ?_, fun ty hty => ?_⟩
  · rcases hx with hx | hx
    · exact .inr (h5.1 x hx)
    · exact .inl hx
  · rcases hty with hty | hty
    · exact .inr (h5.2 ty hty)
    · exact .inl hty

mutual
/-- The statements with the checks of a statement's loops inserted define, at top level, the
    variables it defines, and at any depth, only those it defines and measure snapshots, with no
    new type but the integer type. -/
private theorem StmtRel.defs {E : List P.Ident} {s : Stmt P (CmdExt P)}
    {ss : List (Stmt P (CmdExt P))} (h : StmtRel mp E s ss) :
    (∀ x, x ∈ Block.definedVars ss true ↔ x ∈ Stmt.definedVars s true) ∧
    (∀ x ∈ Block.definedVars ss false, x ∈ Stmt.definedVars s false ∨ ∃ n, x = measureIdent mp n) ∧
    ∀ ty ∈ Block.initTypes ss, ty ∈ Stmt.initTypes s ∨ ty = HasInt.intTy := by
  match h with
  | .cmd | .exit =>
    exact ⟨fun x => by simp [Block.definedVars], fun x hx => .inl (by
      simp only [Block.definedVars, List.append_nil] at hx; exact hx), fun ty hty => .inl (by
      simp only [Block.initTypes, List.append_nil] at hty; exact hty)⟩
  | .block hb =>
    have hd := hb.defs
    refine ⟨fun x => by simp [Block.definedVars], fun x hx => ?_, fun ty hty => ?_⟩
    · simp only [Block.definedVars, Stmt.definedVars, Bool.false_eq_true, ite_false,
        List.append_nil] at hx ⊢
      exact hd.2.1 x hx
    · simp only [Block.initTypes, Stmt.initTypes, List.append_nil] at hty ⊢
      exact hd.2.2 ty hty
  | .ite ht he =>
    have h1 := ht.defs
    have h2 := he.defs
    refine ⟨fun x => by simp [Block.definedVars], fun x hx => ?_, fun ty hty => ?_⟩
    · simp only [Block.definedVars, Stmt.definedVars, Bool.false_eq_true, ite_false,
        List.append_nil, List.mem_append] at hx ⊢
      rcases hx with hx | hx
      · exact (h1.2.1 x hx).imp_left .inl
      · exact (h2.2.1 x hx).imp_left .inr
    · simp only [Block.initTypes, Stmt.initTypes, List.append_nil, List.mem_append] at hty ⊢
      rcases hty with hty | hty
      · exact (h1.2.2 ty hty).imp_left .inl
      · exact (h2.2.2 ty hty).imp_left .inr
  | .loopBare hb =>
    have hd := hb.defs
    refine ⟨fun x => by simp [Block.definedVars], fun x hx => ?_, fun ty hty => ?_⟩
    · simp only [Block.definedVars, Stmt.definedVars, Bool.false_eq_true, ite_false,
        List.append_nil] at hx ⊢
      exact hd.2.1 x hx
    · simp only [Block.initTypes, Stmt.initTypes, List.append_nil] at hty ⊢
      exact hd.2.2 ty hty
  | .loop (g := g) (m := m) (inv := inv) (body' := body') (md := md) n _ hb =>
    have hd := hb.defs
    have hc := invChecked_defs (mp := mp) n g m inv body' md
    refine ⟨fun x => by simp [hc.1], fun x hx => ?_, fun ty hty => ?_⟩
    · rcases hc.2.1 x hx with hx | hx
      · simpa [Stmt.definedVars] using hd.2.1 x hx
      · exact .inr ⟨n, hx⟩
    · rcases hc.2.2 ty hty with hty | hty
      · simpa [Stmt.initTypes] using hd.2.2 ty hty
      · exact .inr hty

/-- The list with the checks of a list's loops inserted defines, at top level, the variables
    it defines, and at any depth, only those it defines and measure snapshots, with no new type
    but the integer type. -/
theorem BlockRel.defs {E : List P.Ident} {ss ss' : List (Stmt P (CmdExt P))}
    (h : BlockRel mp E ss ss') :
    (∀ x, x ∈ Block.definedVars ss' true ↔ x ∈ Block.definedVars ss true) ∧
    (∀ x ∈ Block.definedVars ss' false,
      x ∈ Block.definedVars ss false ∨ ∃ n, x = measureIdent mp n) ∧
    ∀ ty ∈ Block.initTypes ss', ty ∈ Block.initTypes ss ∨ ty = HasInt.intTy := by
  match h with
  | .nil => exact ⟨fun _ => Iff.rfl, fun x hx => .inl hx, fun ty hty => .inl hty⟩
  | .cons hs hr =>
    have h1 := hs.defs
    have h2 := hr.defs
    refine ⟨fun x => ?_, fun x hx => ?_, fun ty hty => ?_⟩
    · simp only [Block.definedVars_append, Block.definedVars, List.mem_append, h1.1, h2.1]
    · simp only [Block.definedVars_append, Block.definedVars, List.mem_append] at hx ⊢
      rcases hx with hx | hx
      · exact (h1.2.1 x hx).imp_left .inl
      · exact (h2.2.1 x hx).imp_left .inr
    · simp only [Block.initTypes_append, Block.initTypes, List.mem_append] at hty ⊢
      rcases hty with hty | hty
      · exact (h1.2.2 ty hty).imp_left .inl
      · exact (h2.2.2 ty hty).imp_left .inr
end

/-! ## Def-use well-formedness -/

section DefUse
variable [HasOps P]

/-- What the def-use and annotation checks of the inserted conditions need of the expression
    constructors, under the operator declarations `df`: negation reads, annotates and refers to
    nothing new but the declared, the non-negativity check of a measure snapshot reads and
    annotates only the snapshot variable at the integer type and refers only to declared
    operators, and the decrease check of a measure reads and annotates only the measure's
    variables and the snapshot variable, and refers only to the measure's operators and the
    declared ones. -/
structure CheckExprFacts (mp : String) (df : P.Ident → Bool) : Prop where
  notFv : ∀ g : P.Expr, ∀ x ∈ HasFvars.getFvars (HasBoolOps.not g), x ∈ HasFvars.getFvars g
  notOps : ∀ g : P.Expr, ∀ o ∈ HasOps.getOps (HasBoolOps.not g),
    o ∈ HasOps.getOps g ∨ df o = Bool.true
  notTy : ∀ g : P.Expr, ∀ p ∈ HasFvars.getTypedFvars (HasBoolOps.not g),
    p ∈ HasFvars.getTypedFvars g
  lbFv : ∀ n, ∀ x ∈ HasFvars.getFvars (lbExpr mp (P := P) n), x = measureIdent mp n
  lbOps : ∀ n, ∀ o ∈ HasOps.getOps (lbExpr mp (P := P) n), df o = Bool.true
  lbTy : ∀ n, ∀ p ∈ HasFvars.getTypedFvars (lbExpr mp (P := P) n),
    p = (measureIdent mp n, HasInt.intTy)
  decFv : ∀ n (m : P.Expr), ∀ x ∈ HasFvars.getFvars (decExpr mp n m),
    x ∈ HasFvars.getFvars m ∨ x = measureIdent mp n
  decOps : ∀ n (m : P.Expr), ∀ o ∈ HasOps.getOps (decExpr mp n m),
    o ∈ HasOps.getOps m ∨ df o = Bool.true
  decTy : ∀ n (m : P.Expr), ∀ p ∈ HasFvars.getTypedFvars (decExpr mp n m),
    p ∈ HasFvars.getTypedFvars m ∨ p = (measureIdent mp n, HasInt.intTy)

omit [HasIdent P] [HasBoolOps P] [HasInt P] [HasIntOps P] in
/-- Def-use well-formedness depends only on which variables the predicate marks defined. -/
private theorem defUse_congr {D₁ D₂ df : P.Ident → Bool} (h : ∀ x, D₁ x = true ↔ D₂ x = true)
    (ss : List (Stmt P (CmdExt P))) :
    Block.defUseWellFormed D₁ df ss = Block.defUseWellFormed D₂ df ss := by
  have hD : D₁ = D₂ := funext fun x => Bool.eq_iff_iff.2 (h x)
  rw [hD]

omit [HasIdent P] [HasBoolOps P] [HasInt P] [HasIntOps P] in
/-- A list defining nothing at top level followed by another is def-use well formed when both
    are. -/
private theorem defUse_append_noDefs {D df : P.Ident → Bool} {a b : List (Stmt P (CmdExt P))}
    (ha : Block.definedVars a true = []) (h1 : Block.defUseWellFormed D df a = true)
    (h2 : Block.defUseWellFormed D df b = true) :
    Block.defUseWellFormed D df (a ++ b) = true := by
  rw [Block.defUseWellFormed_append, ha, h1, Bool.true_and, ← h2]
  exact defUse_congr (fun x => by simp) b

omit [HasIdent P] [HasBoolOps P] [HasInt P] [HasIntOps P] in
/-- A passive list over conditions reading defined variables and referring to declared operators
    is def-use well formed. -/
private theorem PassiveOver.defUse {R : P.Expr → Prop} {ss : List (Stmt P (CmdExt P))}
    (h : PassiveOver R ss) {D df : P.Ident → Bool}
    (hR : ∀ e, R e → (∀ x ∈ HasFvars.getFvars e, D x = true) ∧
      ∀ o ∈ HasOps.getOps e, df o = true) :
    Block.defUseWellFormed D df ss = true := by
  induction ss with
  | nil => rfl
  | cons s rest ih =>
    have ih' := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    obtain ⟨l, e, md, he, rfl | rfl | rfl⟩ := h s List.mem_cons_self <;>
    · obtain ⟨hv, ho⟩ := hR e he
      refine defUse_append_noDefs (a := [_]) (by simp [Block.definedVars, HasVarsImp.definedVars,
        CmdExt.definedVars, Cmd.definedVars]) ?_ ih'
      simp only [Block.defUseWellFormed, Stmt.defUseWellFormed, HasVarsImp.readVars,
        CmdExt.readVars, Cmd.getVars, HasVarsImp.modifiedVars, CmdExt.modifiedVars,
        Cmd.modifiedVars, HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars,
        HasOpsImp.getOps, CmdExt.getOps, Cmd.getOps, List.all_eq_true, List.all_nil,
        Bool.and_true, Bool.and_eq_true]
      exact ⟨hv, ho⟩

omit [HasOps P] in
/-- The top-level definitions of the measure snapshot are the snapshot variable. -/
private theorem measurePre_topDefs (n : String) (m : Option P.Expr) (md : MetaData P)
    (x : P.Ident) :
    x ∈ Block.definedVars (measurePre mp (C := CmdExt P) n m md) true ↔
      x ∈ (measureVars mp) n m := by
  cases m <;> simp [measurePre, measureVars, Block.definedVars, HasVarsImp.definedVars,
    CmdExt.definedVars, Cmd.definedVars, HasInit.init, HasPassiveCmds.check]

mutual
/-- **The checks of a def-use well-formed statement's loops keep it def-use well formed**, from
    a predicate marking defined the variables the source's does and the measure snapshots of the
    enclosing loops `E`, which satisfy `Res`, as the snapshot variables do and no variable of the
    statement or marked by the source's predicate does. -/
private theorem StmtRel.defUseWellFormed {E : List P.Ident} {s : Stmt P (CmdExt P)}
    {ss : List (Stmt P (CmdExt P))} (h : StmtRel mp E s ss) {Res : P.Ident → Prop}
    (hres : ∀ n, Res (measureIdent mp (P := P) n)) (hER : ∀ x ∈ E, Res x)
    (hid : ∀ x ∈ Stmt.idents s, ¬ Res x) {D D' df : P.Ident → Bool}
    (hDD : ∀ x, D' x = true ↔ D x = true ∨ x ∈ E) (hDR : ∀ x, D x = true → ¬ Res x)
    (hf : CheckExprFacts mp df) (hdu : Stmt.defUseWellFormed D df s = true) :
    Block.defUseWellFormed D' df ss = true := by
  have hmono : ∀ x, D x = true → D' x = true := fun x hx => (hDD x).2 (.inl hx)
  match h with
  | .cmd (c := c) =>
    simp only [Block.defUseWellFormed, Bool.and_true]
    simp only [Stmt.defUseWellFormed, Bool.and_eq_true, List.all_eq_true] at hdu ⊢
    obtain ⟨⟨⟨hr, hm⟩, hd⟩, ho⟩ := hdu
    refine ⟨⟨⟨fun x hx => hmono x (hr x hx), fun x hx => hmono x (hm x hx)⟩, fun x hx => ?_⟩,
      ho⟩
    have hx' := hd x hx
    have hR := hid x (Stmt.definedVars_subset_idents (.cmd c) false x hx)
    have hDx : D' x = D x := Bool.eq_iff_iff.2 ⟨fun h => ((hDD x).1 h).resolve_right
      fun hE => hR (hER x hE), hmono x⟩
    simpa [hDx] using hx'
  | .exit => simp [Block.defUseWellFormed, Stmt.defUseWellFormed]
  | .block hb =>
    simp only [Block.defUseWellFormed, Bool.and_true, Stmt.defUseWellFormed] at hdu ⊢
    exact hb.defUseWellFormed hres hER (fun x hx => hid x (by simpa [Stmt.idents])) hDD hDR hf
      hdu
  | .ite (c := c) ht he =>
    simp only [Block.defUseWellFormed, Bool.and_true, Stmt.defUseWellFormed, Bool.and_eq_true,
      List.all_eq_true] at hdu ⊢
    obtain ⟨⟨⟨hc, hco⟩, hdt⟩, hde⟩ := hdu
    exact ⟨⟨⟨fun x hx => hmono x (hc x hx), hco⟩,
      ht.defUseWellFormed hres hER (fun x hx => hid x (by simp [Stmt.idents, hx])) hDD hDR hf
        hdt⟩,
      he.defUseWellFormed hres hER (fun x hx => hid x (by simp [Stmt.idents, hx])) hDD hDR hf
        hde⟩
  | .loopBare hb =>
    simp only [Block.defUseWellFormed, Bool.and_true, Stmt.defUseWellFormed, Bool.and_eq_true,
      List.all_eq_true] at hdu ⊢
    obtain ⟨⟨⟨⟨⟨⟨hg, hgo⟩, hmv⟩, hmo⟩, hiv⟩, hio⟩, hbody⟩ := hdu
    exact ⟨⟨⟨⟨⟨⟨fun x hx => hmono x (hg x hx), hgo⟩, fun x hx => by simp at hx⟩, hmo⟩,
      fun x hx => by simp at hx⟩, hio⟩,
      hb.defUseWellFormed hres hER (fun x hx => hid x (by simp [Stmt.idents, hx])) hDD hDR hf
        hbody⟩
  | .loop (g := g) (m := m) (inv := inv) (body' := body') (md := md) n hfresh hb =>
    simp only [Stmt.defUseWellFormed, Bool.and_eq_true, List.all_eq_true] at hdu
    obtain ⟨⟨⟨⟨⟨⟨hg, hgo⟩, hmv⟩, hmo⟩, hiv⟩, hio⟩, hbody⟩ := hdu
    -- The conditions the checks read: the invariants and the negated guard, read where the loop
    -- starts.
    have hinv : ∀ (D₀ : P.Ident → Bool), (∀ x, D x = true → D₀ x = true) → ∀ e, InvExpr inv e →
        (∀ x ∈ HasFvars.getFvars e, D₀ x = true) ∧ ∀ o ∈ HasOps.getOps e, df o = true := by
      rintro D₀ hD₀ e ⟨p, hp, rfl⟩
      exact ⟨fun x hx => hD₀ x (hiv x (List.mem_flatMap.2 ⟨p, hp, hx⟩)),
        fun o ho => hio o (List.mem_flatMap.2 ⟨p, hp, ho⟩)⟩
    have hgD : ∀ g', g = .det g' → (∀ x ∈ HasFvars.getFvars g', D x = true) ∧
        ∀ o ∈ HasOps.getOps g', df o = true := by
      rintro g' rfl
      exact ⟨fun x hx => hg x (by simpa [ExprOrNondet.getVars] using hx),
        fun o ho => hgo o (by simpa [ExprOrNondet.getOps] using ho)⟩
    have hXA := (exitAssumes_passive n g inv md).defUse (D := D') (df := df) fun e he => by
      rcases he with he | ⟨g', rfl, rfl⟩
      · exact hinv D' hmono e he
      · obtain ⟨hv, ho⟩ := hgD g' rfl
        exact ⟨fun x hx => hmono x (hv x (hf.notFv g' x hx)),
          fun o ho' => (hf.notOps g' o ho').elim (ho o) id⟩
    have hEA := (entryAsserts_passive n inv md).defUse (D := D') (df := df) (hinv D' hmono)
    have hEAs := (entryAssumes_passive n inv md).defUse (D := D') (df := df) (hinv D' hmono)
    have hd1 := (entryAsserts_passive n inv md).defs true
    have hd2 := (entryAssumes_passive n inv md).defs true
    -- The predicates along the body of the checked loop.
    let D₁ : P.Ident → Bool := fun x =>
      D' x || decide (x ∈ Block.definedVars (measurePre mp (C := CmdExt P) n m md) true)
    let D₂ : P.Ident → Bool := fun x => D₁ x || decide (x ∈ Block.definedVars body' true)
    have hD₁ : ∀ x, D₁ x = true ↔ D x = true ∨ x ∈ (measureVars mp) n m ++ E := fun x => by
      simp only [D₁, Bool.or_eq_true, decide_eq_true_eq, measurePre_topDefs, hDD,
        List.mem_append]
      exact or_right_comm.trans or_assoc
    have hmold : ∀ x ∈ (measureVars mp) n m, D₁ x = true := fun x hx =>
      (hD₁ x).2 (.inr (List.mem_append_left _ hx))
    have hD₁D : ∀ x, D x = true → D₂ x = true := fun x hx => by
      simp only [D₂, Bool.or_eq_true]; exact .inl ((hD₁ x).2 (.inl hx))
    have hNB : Block.defUseWellFormed D' df (loopBody mp n m inv body' md) = true := by
      simp only [loopBody, List.append_assoc]
      refine defUse_append_noDefs ((midAssumes_passive n inv md).defs true).1
        ((midAssumes_passive n inv md).defUse (hinv D' hmono)) ?_
      rw [Block.defUseWellFormed_append, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · cases m with
        | none => rfl
        | some D_m =>
          have hm1 : ∀ x ∈ HasFvars.getFvars D_m, D x = true := fun x hx => hmv x (by simpa)
          have hm2 : ∀ o ∈ HasOps.getOps D_m, df o = true := fun o ho => hmo o (by simpa)
          have hnot : D' (measureIdent mp n) = false := by
            cases hm : D' (measureIdent mp n)
            · rfl
            · rcases (hDD _).1 hm with h | h
              · exact absurd (hres n) (hDR _ h)
              · exact absurd h (hfresh _ (List.mem_singleton_self _))
          have hlb := hf.lbFv n
          have hlbo := hf.lbOps n
          simp only [measurePre, HasInit.init, HasPassiveCmds.check, Block.defUseWellFormed,
            Stmt.defUseWellFormed, HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars,
            ExprOrNondet.getVars, HasVarsImp.modifiedVars, CmdExt.modifiedVars,
            Cmd.modifiedVars, HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars,
            HasOpsImp.getOps, CmdExt.getOps, Cmd.getOps, List.all_eq_true, Bool.and_eq_true,
            List.all_cons, List.all_nil, Bool.and_true, hnot, Stmt.definedVars,
            List.mem_singleton, decide_eq_true_eq, Bool.or_eq_true]
          exact ⟨⟨⟨fun x hx => hmono x (hm1 x hx), by simp⟩, hm2⟩,
            fun x hx => .inr (hlb x hx), hlbo⟩
      · rw [Block.defUseWellFormed_append, Bool.and_eq_true]
        refine ⟨?_, ?_⟩
        · exact (defUse_congr (fun x => by rfl) _).trans
            (hb.defUseWellFormed hres (fun x hx => by
                rcases List.mem_append.1 hx with hx | hx
                · cases m with
                  | none => cases hx
                  | some _ => rw [List.mem_singleton.1 hx]; exact hres n
                · exact hER x hx)
              (fun x hx => hid x (by simp [Stmt.idents, hx])) hD₁ hDR hf hbody)
        · refine defUse_append_noDefs ((maintainAsserts_passive n inv md).defs true).1
            ((maintainAsserts_passive n inv md).defUse (hinv D₂ hD₁D)) ?_
          refine (measurePost_passive n m md).defUse fun e ⟨m', hm, he⟩ => ?_
          subst hm he
          refine ⟨fun x hx => ?_, fun o ho => (hf.decOps n m' o ho).elim
            (fun ho => hmo o (by simpa using ho)) id⟩
          rcases hf.decFv n m' x hx with hx | rfl
          · exact hD₁D x (hmv x (by simpa using hx))
          · exact Bool.or_eq_true_iff.2 (.inl (hmold _ (List.mem_singleton_self _)))
    have hL : Block.defUseWellFormed D' df [.loop g none [] (loopBody mp n m inv body' md) md] =
        true := by
      simp only [Block.defUseWellFormed, Stmt.defUseWellFormed, Bool.and_true, Bool.and_eq_true,
        List.all_eq_true, Option.map_none, Option.getD_none, List.flatMap_nil, List.not_mem_nil,
        hNB]
      exact ⟨⟨⟨⟨⟨fun x hx => hmono x (hg x hx), hgo⟩, fun _ h => h.elim⟩, fun _ h => h.elim⟩,
        fun _ h => h.elim⟩, fun _ h => h.elim⟩
    simp only [Stmt.invChecked]
    refine defUse_append_noDefs ?_ ?_ hXA
    · simp [Block.definedVars_append, hd1.1, hd2.1, Block.definedVars, Stmt.definedVars]
    · refine defUse_append_noDefs (by simp [Block.definedVars_append, hd1.1, hd2.1]) ?_ hL
      exact defUse_append_noDefs hd1.1 hEA hEAs

/-- **The checks of a def-use well-formed list's loops keep it def-use well formed**, as
    `StmtRel.defUseWellFormed`. -/
theorem BlockRel.defUseWellFormed {E : List P.Ident} {ss ss' : List (Stmt P (CmdExt P))}
    (h : BlockRel mp E ss ss') {Res : P.Ident → Prop} (hres : ∀ n, Res (measureIdent mp (P := P) n))
    (hER : ∀ x ∈ E, Res x) (hid : ∀ x ∈ Block.idents ss, ¬ Res x) {D D' df : P.Ident → Bool}
    (hDD : ∀ x, D' x = true ↔ D x = true ∨ x ∈ E) (hDR : ∀ x, D x = true → ¬ Res x)
    (hf : CheckExprFacts mp df) (hdu : Block.defUseWellFormed D df ss = true) :
    Block.defUseWellFormed D' df ss' = true := by
  match h with
  | .nil => rfl
  | .cons (s := s) (ss := ss₁) hs hr =>
    simp only [Block.defUseWellFormed, Bool.and_eq_true] at hdu
    rw [Block.defUseWellFormed_append, Bool.and_eq_true]
    refine ⟨hs.defUseWellFormed hres hER (fun x hx => hid x (by simp [Block.idents, hx])) hDD
      hDR hf hdu.1, hr.defUseWellFormed hres hER
        (fun x hx => hid x (by simp [Block.idents, hx])) (fun x => ?_) (fun x hx => ?_) hf hdu.2⟩
    · simp only [Bool.or_eq_true, decide_eq_true_eq, hDD, hs.defs.1]
      exact or_right_comm
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hx
      rcases hx with hx | hx
      · exact hDR x hx
      · exact hid x (by
          simp only [Block.idents, List.mem_append]
          exact .inl (Stmt.definedVars_subset_idents s true x hx))
end

end DefUse

/-! ## Free-variable annotations -/

omit [HasIdent P] [HasBoolOps P] [HasInt P] [HasIntOps P] in
/-- A list of statements defining nothing at top level leaves the typing unchanged. -/
private theorem extendTyping_of_noDefs {Γ : VarTyping P} {a : List (Stmt P (CmdExt P))}
    (h : ∀ s ∈ a, Stmt.typedDefinedVars s = []) : Block.extendTyping Γ a = Γ := by
  induction a generalizing Γ with
  | nil => rfl
  | cons s a ih =>
    simp only [Block.extendTyping, h s List.mem_cons_self]
    exact ih fun s hs => h s (List.mem_cons_of_mem _ hs)

omit [HasIdent P] [HasBoolOps P] [HasInt P] [HasIntOps P] in
/-- The variables a statement defines with their types are among those it defines. -/
private theorem typedDefinedVars_names (s : Stmt P (CmdExt P)) :
    ∀ x ∈ (Stmt.typedDefinedVars s).map Prod.fst, x ∈ Stmt.definedVars s true := by
  rcases s with ((x | _ | _ | _ | _) | _) | _ | _ | _ | _ | _ <;>
    simp [Stmt.typedDefinedVars, HasTypedVarsImp.typedDefinedVars, CmdExt.typedDefinedVars,
      Cmd.typedDefinedVars, HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars]

omit [HasIdent P] [HasBoolOps P] [HasInt P] [HasIntOps P] in
/-- The typing after the definitions of a list types the variables it does not define at top
    level as before. -/
private theorem extendTyping_of_not_mem {Γ : VarTyping P} {a : List (Stmt P (CmdExt P))}
    {x : P.Ident} (hx : x ∉ Block.definedVars a true) : Block.extendTyping Γ a x = Γ x := by
  induction a generalizing Γ with
  | nil => rfl
  | cons s a ih =>
    simp only [Block.definedVars, List.mem_append, not_or] at hx
    simp only [Block.extendTyping]
    rw [ih hx.2]
    exact VarTyping.extend_of_not_mem fun h => hx.1 (typedDefinedVars_names s x h)

omit [HasIdent P] [HasBoolOps P] [HasInt P] [HasIntOps P] in
/-- A passive list over conditions whose annotations a typing gives has its annotations
    checked. -/
private theorem PassiveOver.fvarTypes {R : P.Expr → Prop} {ss : List (Stmt P (CmdExt P))}
    (h : PassiveOver R ss) {Γ : VarTyping P}
    (hR : ∀ e, R e → Γ.annotates (HasFvars.getTypedFvars e)) :
    Block.fvarTypesWellAnnotated Γ ss := by
  induction ss with
  | nil => trivial
  | cons s rest ih =>
    have ih' := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    obtain ⟨l, e, md, he, rfl | rfl | rfl⟩ := h s List.mem_cons_self <;>
    · exact ⟨by simpa [Stmt.fvarTypesWellAnnotated, HasTypedVarsImp.typedReadVars,
        CmdExt.typedReadVars, Cmd.getTypedVars] using hR e he,
        ih'⟩

omit [HasIdent P] [HasBoolOps P] [HasInt P] [HasIntOps P] in
/-- A passive list defines nothing with a type. -/
private theorem PassiveOver.typedDefs {R : P.Expr → Prop} {ss : List (Stmt P (CmdExt P))}
    (h : PassiveOver R ss) : ∀ s ∈ ss, Stmt.typedDefinedVars s = [] := fun s hs => by
  obtain ⟨l, e, md, -, rfl | rfl | rfl⟩ := h s hs <;> rfl

/-- The statements with the checks of a statement's loops inserted extend a typing as the
    statement does. -/
private theorem StmtRel.extendTyping {E : List P.Ident} {s : Stmt P (CmdExt P)}
    {ss : List (Stmt P (CmdExt P))} (h : StmtRel mp E s ss) (Γ : VarTyping P) :
    Block.extendTyping Γ ss = Γ.extend (Stmt.typedDefinedVars s) := by
  match h with
  | .cmd | .exit | .block _ | .ite _ _ | .loopBare _ => rfl
  | .loop (g := g) (m := m) (inv := inv) (body' := body') (md := md) n _ _ =>
    refine extendTyping_of_noDefs fun s hs => ?_
    simp only [Stmt.invChecked, List.mem_append, List.mem_singleton] at hs
    rcases hs with ((hs | hs) | hs) | hs
    · exact (entryAsserts_passive n inv md).typedDefs s hs
    · exact (entryAssumes_passive n inv md).typedDefs s hs
    · rw [hs]; rfl
    · exact (exitAssumes_passive n g inv md).typedDefs s hs

section Annot
variable [HasOps P]

mutual
/-- **The checks of a statement's loops keep its free-variable annotations checked**, under a
    typing agreeing with the source's outside the measure snapshots of the enclosing loops `E`,
    which it types as integers, when the source's typing and the predicate the statement is
    def-use well formed from mark no variable satisfying `Res`, which the snapshot variables
    and those of `E` satisfy and no variable of the statement does. -/
private theorem StmtRel.fvarTypesWellAnnotated [LawfulHasFvars P] {E : List P.Ident}
    {s : Stmt P (CmdExt P)}
    {ss : List (Stmt P (CmdExt P))} (h : StmtRel mp E s ss) {Res : P.Ident → Prop}
    (hres : ∀ n, Res (measureIdent mp (P := P) n)) (hER : ∀ x ∈ E, Res x)
    (hid : ∀ x ∈ Stmt.idents s, ¬ Res x) {D df : P.Ident → Bool}
    (hDR : ∀ x, D x = true → ¬ Res x) (hdu : Stmt.defUseWellFormed D df s = true)
    {Γ Γ' : VarTyping P} (hΓR : ∀ x ty, Γ x = some ty → ¬ Res x)
    (hΓ : ∀ x, x ∉ E → Γ' x = Γ x)
    (hΓE : ∀ x ∈ E, Γ' x = some HasInt.intTy) (hf : CheckExprFacts mp df)
    (hw : Stmt.fvarTypesWellAnnotated Γ s) : Block.fvarTypesWellAnnotated Γ' ss := by
  -- An annotation the source's typing gives is given by `Γ'` as well.
  have hann : ∀ {occs : List (P.Ident × P.Ty)}, Γ.annotates occs → Γ'.annotates occs :=
    fun ha x ty hx => by
      rw [hΓ x fun hE => hΓR x ty (ha x ty hx) (hER x hE)]; exact ha x ty hx
  match h with
  | .cmd => exact ⟨hann hw, trivial⟩
  | .exit => exact ⟨trivial, trivial⟩
  | .block hb =>
    simp only [Stmt.defUseWellFormed] at hdu
    exact ⟨hb.fvarTypesWellAnnotated hres hER (fun x hx => hid x (by simpa [Stmt.idents]))
      hDR hdu hΓR hΓ hΓE hf hw, trivial⟩
  | .ite ht he =>
    simp only [Stmt.defUseWellFormed, Bool.and_eq_true] at hdu
    obtain ⟨hc, hwt, hwe⟩ := hw
    exact ⟨⟨hann hc,
      ht.fvarTypesWellAnnotated hres hER (fun x hx => hid x (by simp [Stmt.idents, hx])) hDR
        hdu.1.2 hΓR hΓ hΓE hf hwt,
      he.fvarTypesWellAnnotated hres hER (fun x hx => hid x (by simp [Stmt.idents, hx])) hDR
        hdu.2 hΓR hΓ hΓE hf hwe⟩, trivial⟩
  | .loopBare hb =>
    simp only [Stmt.defUseWellFormed, Bool.and_eq_true] at hdu
    obtain ⟨hg, -, -, hbody⟩ := hw
    exact ⟨⟨hann hg, fun _ _ h => by simp at h, fun _ _ h => by simp at h,
      hb.fvarTypesWellAnnotated hres hER (fun x hx => hid x (by simp [Stmt.idents, hx])) hDR
        hdu.2 hΓR hΓ hΓE hf hbody⟩, trivial⟩
  | .loop (g := g) (m := m) (inv := inv) (body := body) (body' := body') (md := md) n hfresh
      hb =>
    have hdu' := hdu
    simp only [Stmt.defUseWellFormed, Bool.and_eq_true, List.all_eq_true] at hdu'
    obtain ⟨⟨⟨⟨⟨⟨-, -⟩, hmv⟩, -⟩, hiv⟩, -⟩, hbody⟩ := hdu'
    obtain ⟨hg, hm, hi, hwb⟩ := hw
    -- The annotations of the invariants, given by any typing agreeing with `Γ'` on their
    -- variables, which are defined where the loop starts.
    have hinvA : ∀ Γ₀ : VarTyping P, (∀ x, D x = true → Γ₀ x = Γ' x) → ∀ e, InvExpr inv e →
        Γ₀.annotates (HasFvars.getTypedFvars e) := by
      rintro Γ₀ hΓ₀ e ⟨p, hp, rfl⟩ x ty hx
      have hxv : x ∈ HasFvars.getFvars p.2 := LawfulHasFvars.mem_getFvars_of_typed _ x ty hx
      rw [hΓ₀ x (hiv x (List.mem_flatMap.2 ⟨p, hp, hxv⟩))]
      exact hann hi x ty (List.mem_flatMap.2 ⟨p, hp, hx⟩)
    have hXA := (exitAssumes_passive n g inv md).fvarTypes (Γ := Γ') fun e he => by
      rcases he with he | ⟨g', rfl, rfl⟩
      · exact hinvA Γ' (fun _ _ => rfl) e he
      · intro x ty hx
        exact hann hg x ty (by simpa [ExprOrNondet.getTypedVars] using hf.notTy g' _ hx)
    -- The typing inside the checked loop, after the measure snapshot.
    let Γ₁ : VarTyping P := Γ'.extend ((measureVars mp n m).map (·, HasInt.intTy))
    have hΓ₁ : ∀ x, x ∉ (measureVars mp) n m → Γ₁ x = Γ' x := fun x hx =>
      VarTyping.extend_of_not_mem (by cases m <;> simp_all [measureVars])
    have hΓ₁m : ∀ x ∈ (measureVars mp) n m, Γ₁ x = some HasInt.intTy := fun x hx => by
      cases m with
      | none => cases hx
      | some _ =>
        rw [List.mem_singleton.1 hx]
        simp [Γ₁, measureVars, VarTyping.extend]
    have hresm : ∀ x ∈ (measureVars mp) n m, Res x := fun x hx => by
      cases m with
      | none => cases hx
      | some _ => rw [List.mem_singleton.1 hx]; exact hres n
    -- The variables the source's predicate marks are not redefined by the body.
    have hnd : ∀ x, D x = true → x ∉ Block.definedVars body' true := fun x hx hd => by
      have hu := Block.not_defined_of_mem_definedVars hbody
        (Block.definedVars_true_subset_false (fun _ _ => id) ((hb.defs.1 x).1 hd))
      rw [hx] at hu; cases hu
    have hBody : Block.fvarTypesWellAnnotated Γ₁ body' :=
      hb.fvarTypesWellAnnotated hres (fun x hx => by
          rcases List.mem_append.1 hx with hx | hx
          · exact hresm x hx
          · exact hER x hx)
        (fun x hx => hid x (by simp [Stmt.idents, hx])) hDR hbody hΓR (fun x hx => by
          simp only [List.mem_append, not_or] at hx
          rw [hΓ₁ x hx.1, hΓ x hx.2])
        (fun x hx => by
          by_cases hm : x ∈ (measureVars mp) n m
          · exact hΓ₁m x hm
          · rw [hΓ₁ x hm]
            exact hΓE x ((List.mem_append.1 hx).resolve_left hm)) hf hwb
    have hMP : Block.fvarTypesWellAnnotated Γ' (measurePre mp (C := CmdExt P) n m md) ∧
        Block.extendTyping Γ' (measurePre mp (C := CmdExt P) n m md) = Γ₁ := by
      cases m with
      | none => exact ⟨trivial, rfl⟩
      | some D_m =>
        refine ⟨⟨by simpa [HasInit.init, Stmt.fvarTypesWellAnnotated,
            HasTypedVarsImp.typedReadVars, CmdExt.typedReadVars, Cmd.getTypedVars,
            ExprOrNondet.getTypedVars] using hann (by simpa using hm), ?_, trivial⟩, ?_⟩
        · intro x ty hx
          simp only [HasPassiveCmds.check, HasTypedVarsImp.typedReadVars,
            CmdExt.typedReadVars, Cmd.getTypedVars] at hx
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hf.lbTy n _ hx)
          simp [HasInit.init, Stmt.typedDefinedVars, HasTypedVarsImp.typedDefinedVars,
            CmdExt.typedDefinedVars, Cmd.typedDefinedVars, VarTyping.extend]
        · rfl
    have hΓ₂ : ∀ x, D x = true → Block.extendTyping Γ₁ body' x = Γ' x := fun x hx => by
      rw [extendTyping_of_not_mem (hnd x hx), hΓ₁ x fun hm => hDR x hx (hresm x hm)]
    have hNB : Block.fvarTypesWellAnnotated Γ' (loopBody mp n m inv body' md) := by
      simp only [loopBody, List.append_assoc, Block.fvarTypesWellAnnotated_append]
      rw [extendTyping_of_noDefs (midAssumes_passive n inv md).typedDefs, hMP.2,
        extendTyping_of_noDefs (maintainAsserts_passive n inv md).typedDefs]
      refine ⟨(midAssumes_passive n inv md).fvarTypes (hinvA Γ' fun _ _ => rfl), hMP.1, hBody,
        (maintainAsserts_passive n inv md).fvarTypes (hinvA _ hΓ₂),
        (measurePost_passive n m md).fvarTypes fun e ⟨m', hm', he⟩ => ?_⟩
      subst hm' he
      intro x ty hx
      rcases hf.decTy n m' _ hx with hx | hx
      · have hxv := LawfulHasFvars.mem_getFvars_of_typed _ x ty hx
        rw [hΓ₂ x (hmv x (by simpa using hxv))]
        exact hann (by simpa using hm) x ty hx
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
        rw [extendTyping_of_not_mem fun hd => hid _ (by
            simp only [Stmt.idents, List.mem_append]
            exact .inr (Block.definedVars_subset_idents body true _ ((hb.defs.1 _).1 hd)))
          (hres n)]
        exact hΓ₁m _ (List.mem_singleton_self _)
    have hEE := (entryAsserts_passive n inv md).append (entryAssumes_passive n inv md)
    have hEEL : ∀ s ∈ entryAsserts n inv md ++ entryAssumes n inv md ++
        [Stmt.loop g none [] (loopBody mp n m inv body' md) md], Stmt.typedDefinedVars s = [] :=
      fun s hs => by
        rcases List.mem_append.1 hs with hs | hs
        · exact hEE.typedDefs s hs
        · rw [List.mem_singleton.1 hs]; rfl
    simp only [Stmt.invChecked, Block.fvarTypesWellAnnotated_append]
    rw [extendTyping_of_noDefs (entryAsserts_passive n inv md).typedDefs,
      extendTyping_of_noDefs hEE.typedDefs, extendTyping_of_noDefs hEEL]
    refine ⟨⟨⟨(entryAsserts_passive n inv md).fvarTypes (hinvA Γ' fun _ _ => rfl),
      (entryAssumes_passive n inv md).fvarTypes (hinvA Γ' fun _ _ => rfl)⟩,
      ⟨hann hg, fun _ _ h => by simp at h, fun _ _ h => by simp at h, hNB⟩, trivial⟩, hXA⟩

/-- **The checks of a list's loops keep its free-variable annotations checked**, as
    `StmtRel.fvarTypesWellAnnotated`. -/
theorem BlockRel.fvarTypesWellAnnotated [LawfulHasFvars P] {E : List P.Ident}
    {ss ss' : List (Stmt P (CmdExt P))}
    (h : BlockRel mp E ss ss') {Res : P.Ident → Prop} (hres : ∀ n, Res (measureIdent mp (P := P) n))
    (hER : ∀ x ∈ E, Res x) (hid : ∀ x ∈ Block.idents ss, ¬ Res x) {D df : P.Ident → Bool}
    (hDR : ∀ x, D x = true → ¬ Res x) (hdu : Block.defUseWellFormed D df ss = true)
    {Γ Γ' : VarTyping P} (hΓR : ∀ x ty, Γ x = some ty → ¬ Res x)
    (hΓ : ∀ x, x ∉ E → Γ' x = Γ x)
    (hΓE : ∀ x ∈ E, Γ' x = some HasInt.intTy) (hf : CheckExprFacts mp df)
    (hw : Block.fvarTypesWellAnnotated Γ ss) : Block.fvarTypesWellAnnotated Γ' ss' := by
  match h with
  | .nil => trivial
  | .cons (s := s) hs hr =>
    simp only [Block.defUseWellFormed, Bool.and_eq_true] at hdu
    rw [Block.fvarTypesWellAnnotated_append, hs.extendTyping]
    have hnot : ∀ x, x ∈ (Stmt.typedDefinedVars s).map Prod.fst → ¬ Res x := fun x hx =>
      hid x (by
        simp only [Block.idents, List.mem_append]
        exact .inl (Stmt.definedVars_subset_idents s true x (typedDefinedVars_names s x hx)))
    refine ⟨hs.fvarTypesWellAnnotated hres hER (fun x hx => hid x (by simp [Block.idents, hx]))
      hDR hdu.1 hΓR hΓ hΓE hf hw.1, hr.fvarTypesWellAnnotated hres hER
        (fun x hx => hid x (by simp [Block.idents, hx])) (fun x hx => ?_) hdu.2
        (fun x ty hx => ?_)
        (fun x hx => VarTyping.extend_congr _ (hΓ x hx))
        (fun x hx => by
          rw [VarTyping.extend_of_not_mem fun h => hnot x h (hER x hx)]; exact hΓE x hx)
        hf hw.2⟩
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hx
      rcases hx with hx | hx
      · exact hDR x hx
      · exact hid x (by
          simp only [Block.idents, List.mem_append]
          exact .inl (Stmt.definedVars_subset_idents s true x hx))
    · by_cases hd : x ∈ (Stmt.typedDefinedVars s).map Prod.fst
      · exact hnot x hd
      · rw [VarTyping.extend_of_not_mem hd] at hx; exact hΓR x ty hx
end

end Annot

/-! ## Inserting the checks of some loops

Each pass of the Core pass inserts the checks of the outermost loops it has not checked yet,
leaving their bodies unchanged, and numbers them by names it draws from a generator.
`StmtRelStep N D s ss` says that `ss` is `s` with the checks of some loops carrying invariants
or a measure inserted, their bodies unchanged, each numbered by a name whose snapshot variable
does not satisfy `N` (the variables drawn before) and satisfies `D` (those drawn so far).
`StmtRelSome D E s ss` says that `ss` is `s` with the checks of some loops inserted as by
`StmtRel`, the other loops kept unchanged, body included, every snapshot variable satisfying
`D`.  A list related to `ss` by `BlockRelSome D []` and then to `ss'` by `BlockRelStep N D'`, with
`D` contained in `N` and in `D'`, is related to `ss'` by `BlockRelSome D' []`
(`BlockRelSome.trans_step`), and a list related to `ss` by `BlockRelSome D E` without loops
carrying invariants or a measure is related to it by `BlockRel E` (`BlockRelSome.blockRel`). -/

mutual
/-- The number of loops of a statement, at any depth, carrying invariants or a measure. -/
@[expose] def _root_.Imperative.Stmt.numCheckedLoops : Stmt P (CmdExt P) → Nat
  | .loop _ m inv body _ =>
    (if inv.isEmpty && m.isNone then 0 else 1) + Block.numCheckedLoops body
  | .block _ bss _ => Block.numCheckedLoops bss
  | .ite _ tss ess _ => Block.numCheckedLoops tss + Block.numCheckedLoops ess
  | .cmd _ | .exit _ _ => 0

/-- The number of loops of a statement list, at any depth, carrying invariants or a measure. -/
@[expose] def _root_.Imperative.Block.numCheckedLoops : List (Stmt P (CmdExt P)) → Nat
  | [] => 0
  | s :: rest => Stmt.numCheckedLoops s + Block.numCheckedLoops rest
end

mutual
/-- `ss` is `s` with the checks of some loops carrying invariants or a measure inserted, their
    bodies unchanged, each numbered by a name whose snapshot variable does not satisfy `N` and
    satisfies `D`, and the loops of the other loops' bodies treated the same way. -/
inductive StmtRelStep (mp : String) (N D : P.Ident → Prop) :
    Stmt P (CmdExt P) → List (Stmt P (CmdExt P)) → Prop where
  | cmd {c : CmdExt P} : StmtRelStep mp N D (.cmd c) [.cmd c]
  | exit {l : String} {md : MetaData P} : StmtRelStep mp N D (.exit l md) [.exit l md]
  | block {l : String} {bss bss' : List (Stmt P (CmdExt P))} {md : MetaData P} :
      BlockRelStep mp N D bss bss' → StmtRelStep mp N D (.block l bss md) [.block l bss' md]
  | ite {c : ExprOrNondet P} {tss tss' ess ess' : List (Stmt P (CmdExt P))}
      {md : MetaData P} :
      BlockRelStep mp N D tss tss' → BlockRelStep mp N D ess ess' →
      StmtRelStep mp N D (.ite c tss ess md) [.ite c tss' ess' md]
  | loopBare {g : ExprOrNondet P} {body body' : List (Stmt P (CmdExt P))} {md : MetaData P} :
      BlockRelStep mp N D body body' →
      StmtRelStep mp N D (.loop g none [] body md) [.loop g none [] body' md]
  | loop {g : ExprOrNondet P} {m : Option P.Expr} {inv : List (String × P.Expr)}
      {body : List (Stmt P (CmdExt P))} {md : MetaData P} (n : String) :
      ¬ (inv = [] ∧ m = none) → (∀ x ∈ (measureVars mp) n m, ¬ N x ∧ D x) →
      StmtRelStep mp N D (.loop g m inv body md) (Stmt.invChecked mp n g m inv body md)

/-- `ss'` is `ss` with the checks of some loops inserted, statement by statement
    (`StmtRelStep`). -/
inductive BlockRelStep (mp : String) (N D : P.Ident → Prop) :
    List (Stmt P (CmdExt P)) → List (Stmt P (CmdExt P)) → Prop where
  | nil : BlockRelStep mp N D [] []
  | cons {s : Stmt P (CmdExt P)} {ss rest rest' : List (Stmt P (CmdExt P))} :
      StmtRelStep mp N D s ss → BlockRelStep mp N D rest rest' →
      BlockRelStep mp N D (s :: rest) (ss ++ rest')
end

mutual
/-- `ss` is `s` with the checks of some loops inserted as by `StmtRel`, every snapshot variable
    satisfying `D` and none of those of the enclosing loops `E`, and the other loops kept
    unchanged, body included. -/
inductive StmtRelSome (mp : String) (D : P.Ident → Prop) :
    List P.Ident → Stmt P (CmdExt P) → List (Stmt P (CmdExt P)) → Prop where
  | keep {E : List P.Ident} {s : Stmt P (CmdExt P)} : StmtRelSome mp D E s [s]
  | block {E : List P.Ident} {l : String} {bss bss' : List (Stmt P (CmdExt P))}
      {md : MetaData P} :
      BlockRelSome mp D E bss bss' → StmtRelSome mp D E (.block l bss md) [.block l bss' md]
  | ite {E : List P.Ident} {c : ExprOrNondet P} {tss tss' ess ess' : List (Stmt P (CmdExt P))}
      {md : MetaData P} :
      BlockRelSome mp D E tss tss' → BlockRelSome mp D E ess ess' →
      StmtRelSome mp D E (.ite c tss ess md) [.ite c tss' ess' md]
  | loopBare {E : List P.Ident} {g : ExprOrNondet P} {body body' : List (Stmt P (CmdExt P))}
      {md : MetaData P} :
      BlockRelSome mp D E body body' →
      StmtRelSome mp D E (.loop g none [] body md) [.loop g none [] body' md]
  | loop {E : List P.Ident} {g : ExprOrNondet P} {m : Option P.Expr}
      {inv : List (String × P.Expr)} {body body' : List (Stmt P (CmdExt P))} {md : MetaData P}
      (n : String) :
      (∀ x ∈ (measureVars mp) n m, D x ∧ x ∉ E) →
        BlockRelSome mp D (measureVars mp n m ++ E) body body' →
      StmtRelSome mp D E (.loop g m inv body md) (Stmt.invChecked mp n g m inv body' md)

/-- `ss'` is `ss` with the checks of some loops inserted, statement by statement
    (`StmtRelSome`). -/
inductive BlockRelSome (mp : String) (D : P.Ident → Prop) :
    List P.Ident → List (Stmt P (CmdExt P)) → List (Stmt P (CmdExt P)) → Prop where
  | nil {E : List P.Ident} : BlockRelSome mp D E [] []
  | cons {E : List P.Ident} {s : Stmt P (CmdExt P)} {ss rest rest' : List (Stmt P (CmdExt P))} :
      StmtRelSome mp D E s ss → BlockRelSome mp D E rest rest' →
      BlockRelSome mp D E (s :: rest) (ss ++ rest')
end

/-- Every list is itself with the checks of none of its loops inserted. -/
private theorem BlockRelSome.refl {D : P.Ident → Prop} {E : List P.Ident} :
    ∀ ss : List (Stmt P (CmdExt P)), BlockRelSome mp D E ss ss
  | [] => .nil
  | _ :: rest => .cons .keep (BlockRelSome.refl rest)

mutual
/-- The relation keeps holding for more allowed snapshot variables. -/
private theorem StmtRelSome.mono {D D' : P.Ident → Prop} (hD : ∀ x, D x → D' x) {E : List P.Ident}
    {s : Stmt P (CmdExt P)} {ss : List (Stmt P (CmdExt P))} (h : StmtRelSome mp D E s ss) :
    StmtRelSome mp D' E s ss := by
  match h with
  | .keep => exact .keep
  | .block hb => exact .block (hb.mono hD)
  | .ite ht he => exact .ite (ht.mono hD) (he.mono hD)
  | .loopBare hb => exact .loopBare (hb.mono hD)
  | .loop n hn hb => exact .loop n (fun x hx => ⟨hD x (hn x hx).1, (hn x hx).2⟩) (hb.mono hD)

/-- The relation keeps holding for more allowed snapshot variables. -/
private theorem BlockRelSome.mono {D D' : P.Ident → Prop} (hD : ∀ x, D x → D' x) {E : List P.Ident}
    {ss ss' : List (Stmt P (CmdExt P))} (h : BlockRelSome mp D E ss ss') :
    BlockRelSome mp D' E ss ss' := by
  match h with
  | .nil => exact .nil
  | .cons hs hr => exact .cons (hs.mono hD) (hr.mono hD)
end

mutual
/-- The relation keeps holding for fewer forbidden and more allowed snapshot variables. -/
private theorem StmtRelStep.mono {N N' D D' : P.Ident → Prop} (hN : ∀ x, N' x → N x)
    (hD : ∀ x, D x → D' x) {s : Stmt P (CmdExt P)} {ss : List (Stmt P (CmdExt P))}
    (h : StmtRelStep mp N D s ss) : StmtRelStep mp N' D' s ss := by
  match h with
  | .cmd => exact .cmd
  | .exit => exact .exit
  | .block hb => exact .block (hb.mono hN hD)
  | .ite ht he => exact .ite (ht.mono hN hD) (he.mono hN hD)
  | .loopBare hb => exact .loopBare (hb.mono hN hD)
  | .loop n hc hn =>
    exact .loop n hc fun x hx => ⟨fun h => (hn x hx).1 (hN x h), hD x (hn x hx).2⟩

/-- The relation keeps holding for fewer forbidden and more allowed snapshot variables. -/
private theorem BlockRelStep.mono {N N' D D' : P.Ident → Prop} (hN : ∀ x, N' x → N x)
    (hD : ∀ x, D x → D' x) {ss ss' : List (Stmt P (CmdExt P))} (h : BlockRelStep mp N D ss ss') :
    BlockRelStep mp N' D' ss ss' := by
  match h with
  | .nil => exact .nil
  | .cons hs hr => exact .cons (hs.mono hN hD) (hr.mono hN hD)
end

mutual
/-- One pass inserting checks inserts some, when the snapshot variables of the enclosing loops
    are among the forbidden ones. -/
private theorem StmtRelStep.some {N D : P.Ident → Prop} {E : List P.Ident}
    (hE : ∀ x ∈ E, N x) {s : Stmt P (CmdExt P)} {ss : List (Stmt P (CmdExt P))}
    (h : StmtRelStep mp N D s ss) : StmtRelSome mp D E s ss := by
  match h with
  | .cmd | .exit => exact .keep
  | .block hb => exact .block (hb.some hE)
  | .ite ht he => exact .ite (ht.some hE) (he.some hE)
  | .loopBare hb => exact .loopBare (hb.some hE)
  | .loop n _ hn =>
    exact .loop n (fun x hx => ⟨(hn x hx).2, fun hx' => (hn x hx).1 (hE x hx')⟩)
      (BlockRelSome.refl _)

/-- One pass inserting checks inserts some, when the snapshot variables of the enclosing loops
    are among the forbidden ones. -/
private theorem BlockRelStep.some {N D : P.Ident → Prop} {E : List P.Ident}
    (hE : ∀ x ∈ E, N x) {ss ss' : List (Stmt P (CmdExt P))} (h : BlockRelStep mp N D ss ss') :
    BlockRelSome mp D E ss ss' := by
  match h with
  | .nil => exact .nil
  | .cons hs hr => exact .cons (hs.some hE) (hr.some hE)
end

/-- A list related to a concatenation is the concatenation of lists related to its parts. -/
private theorem BlockRelStep.append_inv {N D : P.Ident → Prop} :
    ∀ {a b c : List (Stmt P (CmdExt P))}, BlockRelStep mp N D (a ++ b) c →
      ∃ a' b', c = a' ++ b' ∧ BlockRelStep mp N D a a' ∧ BlockRelStep mp N D b b'
  | [], _, _, h => ⟨[], _, rfl, .nil, h⟩
  | _ :: _, _, _, .cons hs hr =>
    have ⟨a', b', h, ha, hb⟩ := BlockRelStep.append_inv hr
    ⟨_ ++ a', b', by rw [h, List.append_assoc], .cons hs ha, hb⟩

/-- A list of commands is related only to itself. -/
private theorem BlockRelStep.cmds_inv {N D : P.Ident → Prop} :
    ∀ {a c : List (Stmt P (CmdExt P))}, (∀ s ∈ a, ∃ c, s = .cmd c) → BlockRelStep mp N D a c →
      c = a
  | [], _, _, .nil => rfl
  | _ :: _, _, ha, .cons hs hr => by
    obtain ⟨c, rfl⟩ := ha _ List.mem_cons_self
    cases hs
    rw [BlockRelStep.cmds_inv (fun s hs => ha s (List.mem_cons_of_mem _ hs)) hr]
    rfl

/-- A list related to a one-statement list is a list related to the statement. -/
private theorem BlockRelStep.single_inv {N D : P.Ident → Prop} {s : Stmt P (CmdExt P)}
    {c : List (Stmt P (CmdExt P))} (h : BlockRelStep mp N D [s] c) : StmtRelStep mp N D s c := by
  cases h with
  | cons hs hr => cases hr; simpa using hs

/-- A list related to the checked form of a loop is the checked form of a list related to the
    loop's body. -/
private theorem BlockRelStep.invChecked_inv {N D : P.Ident → Prop} {n : String}
    {g : ExprOrNondet P} {m : Option P.Expr} {inv : List (String × P.Expr)}
    {body : List (Stmt P (CmdExt P))} {md : MetaData P} {c : List (Stmt P (CmdExt P))}
    (h : BlockRelStep mp N D (Stmt.invChecked mp n g m inv body md) c) :
    ∃ body', BlockRelStep mp N D body body' ∧ c = Stmt.invChecked mp n g m inv body' md := by
  simp only [Stmt.invChecked] at h ⊢
  obtain ⟨a₁, b₁, rfl, h₁, hX⟩ := h.append_inv
  obtain ⟨a₂, b₂, rfl, hAB, hL⟩ := h₁.append_inv
  rw [hX.cmds_inv (exitAssumes_passive n g inv md).cmds,
    hAB.cmds_inv ((entryAsserts_passive n inv md).append (entryAssumes_passive n inv md)).cmds]
  cases hL.single_inv with
  | loopBare hb =>
    simp only [loopBody] at hb
    obtain ⟨a₃, b₃, rfl, h₃, hPost⟩ := hb.append_inv
    obtain ⟨a₄, b₄, rfl, h₄, hMaint⟩ := h₃.append_inv
    obtain ⟨a₅, body', rfl, hMidPre, hBody⟩ := h₄.append_inv
    rw [hPost.cmds_inv (measurePost_passive n m md).cmds,
      hMaint.cmds_inv (maintainAsserts_passive n inv md).cmds,
      hMidPre.cmds_inv fun s hs => by
        rcases List.mem_append.1 hs with hs | hs
        · exact (midAssumes_passive n inv md).cmds s hs
        · exact measurePre_cmds n m md s hs]
    exact ⟨body', hBody, rfl⟩
  | loop _ hc _ => exact absurd ⟨rfl, rfl⟩ hc

mutual
/-- **Inserting the checks of some loops and then of some more inserts the checks of some
    loops**, when the snapshot variables allowed before are forbidden in the later pass and
    allowed after it, and those of the enclosing loops `E` are allowed before. -/
private theorem StmtRelSome.trans_step {D N D' : P.Ident → Prop} (hN : ∀ x, D x → N x)
    (hD : ∀ x, D x → D' x) {E : List P.Ident} (hE : ∀ x ∈ E, D x) {s : Stmt P (CmdExt P)}
    {c c' : List (Stmt P (CmdExt P))} (h₁ : StmtRelSome mp D E s c)
    (h₂ : BlockRelStep mp N D' c c') :
    StmtRelSome mp D' E s c' := by
  match h₁ with
  | .keep => exact h₂.single_inv.some fun x hx => hN x (hE x hx)
  | .block hb =>
    cases h₂.single_inv with
    | block hb' => exact .block (hb.trans_step hN hD hE hb')
  | .ite ht he =>
    cases h₂.single_inv with
    | ite ht' he' => exact .ite (ht.trans_step hN hD hE ht') (he.trans_step hN hD hE he')
  | .loopBare hb =>
    cases h₂.single_inv with
    | loopBare hb' => exact .loopBare (hb.trans_step hN hD hE hb')
    | loop _ hc _ => exact absurd ⟨rfl, rfl⟩ hc
  | .loop n hn hb =>
    obtain ⟨body', hb', rfl⟩ := h₂.invChecked_inv
    exact .loop n (fun x hx => ⟨hD x (hn x hx).1, (hn x hx).2⟩)
      (hb.trans_step hN hD (fun x hx => by
        rcases List.mem_append.1 hx with hx | hx
        · exact (hn x hx).1
        · exact hE x hx) hb')

/-- **Inserting the checks of some loops of a list and then of some more inserts the checks of
    some loops**, as `StmtRelSome.trans_step`. -/
theorem BlockRelSome.trans_step {D N D' : P.Ident → Prop} (hN : ∀ x, D x → N x)
    (hD : ∀ x, D x → D' x) {E : List P.Ident} (hE : ∀ x ∈ E, D x)
    {ss c c' : List (Stmt P (CmdExt P))} (h₁ : BlockRelSome mp D E ss c)
    (h₂ : BlockRelStep mp N D' c c') : BlockRelSome mp D' E ss c' := by
  match h₁ with
  | .nil => cases h₂; exact .nil
  | .cons hs hr =>
    obtain ⟨a', b', rfl, ha, hb⟩ := h₂.append_inv
    exact .cons (hs.trans_step hN hD hE ha) (hr.trans_step hN hD hE hb)
end

mutual
/-- A statement without loops carrying invariants or a measure is itself with the checks of its
    loops inserted. -/
private theorem StmtRel.refl_of_numCheckedLoops {E : List P.Ident} :
    ∀ s : Stmt P (CmdExt P), Stmt.numCheckedLoops s = 0 → StmtRel mp E s [s]
  | .cmd _, _ => .cmd
  | .exit _ _, _ => .exit
  | .block _ bss _, h => .block (BlockRel.refl_of_numCheckedLoops bss (by
      simpa [Stmt.numCheckedLoops] using h))
  | .ite _ tss ess _, h => by
    simp only [Stmt.numCheckedLoops] at h
    exact .ite (BlockRel.refl_of_numCheckedLoops tss (by omega))
      (BlockRel.refl_of_numCheckedLoops ess (by omega))
  | .loop g m inv body md, h => by
    simp only [Stmt.numCheckedLoops] at h
    split at h
    · rename_i hb
      simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .loopBare (BlockRel.refl_of_numCheckedLoops body (by omega))
    · omega

/-- A list without loops carrying invariants or a measure is itself with the checks of its loops
    inserted. -/
private theorem BlockRel.refl_of_numCheckedLoops {E : List P.Ident} :
    ∀ ss : List (Stmt P (CmdExt P)), Block.numCheckedLoops ss = 0 → BlockRel mp E ss ss
  | [], _ => .nil
  | s :: rest, h => by
    simp only [Block.numCheckedLoops] at h
    exact .cons (StmtRel.refl_of_numCheckedLoops s (by omega))
      (BlockRel.refl_of_numCheckedLoops rest (by omega))
end

omit [HasFvar P] [HasFvars P] [HasBoolOps P] [HasInt P] [HasIntOps P] [HasIdent P] in
/-- The loops carrying invariants or a measure of a concatenation are those of its parts. -/
private theorem _root_.Imperative.Block.numCheckedLoops_append :
    ∀ a b : List (Stmt P (CmdExt P)),
      Block.numCheckedLoops (a ++ b) = Block.numCheckedLoops a + Block.numCheckedLoops b
  | [], _ => by simp [Block.numCheckedLoops]
  | s :: rest, b => by
    simp only [List.cons_append, Block.numCheckedLoops, Block.numCheckedLoops_append rest b]
    omega

omit [HasFvar P] [HasFvars P] [HasBoolOps P] [HasInt P] [HasIntOps P] [HasIdent P] in
/-- A list of commands has no loop. -/
private theorem numCheckedLoops_of_cmds {ss : List (Stmt P (CmdExt P))}
    (h : ∀ s ∈ ss, ∃ c, s = .cmd c) : Block.numCheckedLoops ss = 0 := by
  induction ss with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨c, rfl⟩ := h s List.mem_cons_self
    simp [Block.numCheckedLoops, Stmt.numCheckedLoops,
      ih fun s hs => h s (List.mem_cons_of_mem _ hs)]

/-- The loops carrying invariants or a measure of the checked form of a loop are those of the
    list in place of its body. -/
private theorem _root_.Imperative.Block.numCheckedLoops_invChecked (n : String) (g : ExprOrNondet P)
    (m : Option P.Expr) (inv : List (String × P.Expr)) (body : List (Stmt P (CmdExt P)))
    (md : MetaData P) :
    Block.numCheckedLoops (Stmt.invChecked mp n g m inv body md) = Block.numCheckedLoops body := by
  have h1 := numCheckedLoops_of_cmds (entryAsserts_passive n inv md).cmds
  have h2 := numCheckedLoops_of_cmds (entryAssumes_passive n inv md).cmds
  have h3 := numCheckedLoops_of_cmds (exitAssumes_passive n g inv md).cmds
  have h4 := numCheckedLoops_of_cmds (midAssumes_passive n inv md).cmds
  have h5 := numCheckedLoops_of_cmds (measurePre_cmds (mp := mp) n m md)
  have h6 := numCheckedLoops_of_cmds (maintainAsserts_passive n inv md).cmds
  have h7 := numCheckedLoops_of_cmds (measurePost_passive (mp := mp) n m md).cmds
  simp [Stmt.invChecked, loopBody, Block.numCheckedLoops_append, Block.numCheckedLoops,
    Stmt.numCheckedLoops, h1, h2, h3, h4, h5, h6, h7]

mutual
/-- **A statement with the checks of some loops inserted into one without loops carrying
    invariants or a measure has the checks of all its loops inserted.** -/
private theorem StmtRelSome.stmtRel {D : P.Ident → Prop} {E : List P.Ident} {s : Stmt P (CmdExt P)}
    {ss : List (Stmt P (CmdExt P))} (h : StmtRelSome mp D E s ss)
    (hn : Block.numCheckedLoops ss = 0) : StmtRel mp E s ss := by
  match h with
  | .keep => exact StmtRel.refl_of_numCheckedLoops s (by simpa [Block.numCheckedLoops] using hn)
  | .block hb =>
    exact .block (hb.blockRel (by simpa [Block.numCheckedLoops, Stmt.numCheckedLoops] using hn))
  | .ite ht he =>
    simp only [Block.numCheckedLoops, Stmt.numCheckedLoops] at hn
    exact .ite (ht.blockRel (by omega)) (he.blockRel (by omega))
  | .loopBare hb =>
    exact .loopBare (hb.blockRel (by simpa [Block.numCheckedLoops, Stmt.numCheckedLoops] using hn))
  | .loop n hn' hb =>
    rw [Block.numCheckedLoops_invChecked] at hn
    exact .loop n (fun x hx => (hn' x hx).2) (hb.blockRel hn)

/-- **A list with the checks of some loops inserted into one without loops carrying invariants
    or a measure has the checks of all its loops inserted.** -/
theorem BlockRelSome.blockRel {D : P.Ident → Prop} {E : List P.Ident}
    {ss ss' : List (Stmt P (CmdExt P))} (h : BlockRelSome mp D E ss ss')
    (hn : Block.numCheckedLoops ss' = 0) : BlockRel mp E ss ss' := by
  match h with
  | .nil => exact .nil
  | .cons hs hr =>
    rw [Block.numCheckedLoops_append] at hn
    exact .cons (hs.stmtRel (by omega)) (hr.blockRel (by omega))
end

end -- public section

end InsertLoopInvAsserts
end Imperative

namespace Core.InsertLoopInvAsserts

open Core Core.Logic Imperative Imperative.InsertLoopInvAsserts
open Core.Transform (GenLe GenLe.refl GenLe.trans)

public section

variable {mp : String}

/-- The measure snapshot variables of different loop numbers differ. -/
private theorem measureIdent_inj (a b : String)
    (h : measureIdent mp (P := Expression) a = measureIdent mp b) : a = b := by
  have h' := congrArg (fun x : Expression.Ident => x.name.toList) h
  simp only [measureIdent, HasIdent.ident, String.toList_append,
    List.append_cancel_left_eq] at h'
  exact String.toList_inj.1 h'

/-- The name of a measure snapshot variable starts with the reserved prefix. -/
theorem measureIdent_reserved (n : String) :
    mp.toList.isPrefixOf
      (measureIdent mp (P := Expression) n).name.toList := by
  rw [List.isPrefixOf_iff_prefix]
  exact ⟨n.toList, by simp [measureIdent, HasIdent.ident, String.toList_append]⟩

/-- The conditions the checks insert read, annotate and refer to nothing new but the snapshot
    variables and the operators declared by a gate covering the factory's names. -/
private theorem checkExprFacts {df : Expression.Ident → Bool}
    (hfd : ∀ s, Core.isNameInFactory s = Bool.true → df ⟨s, ()⟩ = Bool.true) :
    CheckExprFacts mp (P := Expression) df := by
  have hnot : ∀ o, o = (⟨"Bool.Not", ()⟩ : Expression.Ident) → df o = Bool.true :=
    fun _ h => h ▸ hfd _ boolNot_isNameInFactory
  have hlt : ∀ o, o = (⟨"Int.Lt", ()⟩ : Expression.Ident) → df o = Bool.true :=
    fun _ h => h ▸ hfd _ intLt_isNameInFactory
  have hzFv : HasFvars.getFvars (HasInt.zero (P := Expression)) = [] := by
    simp [HasFvars.getFvars, HasInt.zero, Lambda.LExpr.intConst]
  have hzTy : HasFvars.getTypedFvars (HasInt.zero (P := Expression)) = [] := by
    simp [HasFvars.getTypedFvars, HasInt.zero, Expression.typedFvars, Lambda.LExpr.intConst]
  have hzOps : HasOps.getOps (HasInt.zero (P := Expression)) = [] := by
    simp [HasOps.getOps, HasInt.zero, Lambda.LExpr.intConst]
  have hmFv : ∀ (n : String) x, x ∈ HasFvars.getFvars
      (HasFvar.mkTypedFvar (P := Expression) (measureIdent mp n) HasInt.intTy) →
      x = measureIdent mp n := fun n x hx =>
    List.mem_singleton.1 (LawfulHasFvars.mkTypedFvar_getFvars _ _ hx)
  have hmTy : ∀ (n : String) p, p ∈ HasFvars.getTypedFvars
      (HasFvar.mkTypedFvar (P := Expression) (measureIdent mp n) HasInt.intTy) →
      p = (measureIdent mp n, HasInt.intTy) := fun n p hp =>
    List.mem_singleton.1 (LawfulHasFvars.mkTypedFvar_getTypedFvars _ _ hp)
  have hmOps : ∀ (n : String), HasOps.getOps
      (HasFvar.mkTypedFvar (P := Expression) (measureIdent mp n) HasInt.intTy) = [] :=
    fun _ => LawfulHasFvar.getOps_mkTypedFvar _ _
  refine ⟨Core.not_getFvars, fun g o ho => (Core.not_getOps g o ho).imp_right (hnot o),
    Core.not_getTypedFvars, fun n x hx => ?_, fun n o ho => ?_, fun n p hp => ?_,
    fun n m x hx => ?_, fun n m o ho => ?_, fun n m p hp => ?_⟩
  · rcases Core.lt_getFvars _ _ x (Core.not_getFvars _ x hx) with h | h
    · exact hmFv n x h
    · simp [hzFv] at h
  · rcases Core.not_getOps _ o ho with h | h
    · rcases Core.lt_getOps _ _ o h with h | h | h
      · simp [hmOps] at h
      · simp [hzOps] at h
      · exact hlt o h
    · exact hnot o h
  · rcases Core.lt_getTypedFvars _ _ p (Core.not_getTypedFvars _ p hp) with h | h
    · exact hmTy n p h
    · simp [hzTy] at h
  · exact (Core.lt_getFvars _ _ x hx).imp_right (hmFv n x)
  · rcases Core.lt_getOps _ _ o ho with h | h | h
    · exact .inl h
    · simp [hmOps] at h
    · exact .inr (hlt o h)
  · exact (Core.lt_getTypedFvars _ _ p hp).imp_right (hmTy n p)

/-- No variable of a list satisfying the gate with `prefixesReserved mp` reserved starts with the
    reserved prefix. -/
theorem idents_not_reserved {base : InitEnvWFParams} {ss : Statements}
    {ρ : Imperative.Env Expression}
    (hwf : BlockInitEnvWF (base.extend (prefixesReserved mp)) ss ρ) :
    ∀ x ∈ Block.idents ss,
      ¬ mp.toList.isPrefixOf x.name.toList := by
  have hp : mp ∈
      (base.extend (prefixesReserved mp)).prefixIdents := by
    simp [Imperative.Logic.InitEnvWFParams.extend, prefixesReserved]
  intro x hx
  rcases Block.idents_subset_vars ss x hx with h | h | h
  · exact hwf.getVarsNotReserved h hp
  · by_cases hd : x ∈ Block.definedVars ss false
    · exact hwf.definedVarsNotReservedCore x hd _ hp
    · exact hwf.reservedFreshCore x
        (hwf.readWritesDefined x (by simp [Block.touchedVars, h]) hd) _ hp
  · exact hwf.definedVarsNotReservedCore x h _ hp

/-! ## The Core pass

`insertInvariantAsserts` replaces a loop carrying invariants or a measure by its checked form
over its unchanged body (`Stmt.invChecked`), numbered by the name it draws from the generator,
and nothing else; the generator never draws a name twice.  So a pass of
`runStmtsRec (insertInvariantAsserts mp)` inserts the checks of some loops, numbered by names not
drawn before (`BlockRelStep`), and the iteration `insertLoopInvariantAsserts` the checks of all
loops of every procedure body (`insertLoopInvariantAsserts_blockRel`). Each holds whichever loop
numbers `taken` the pass avoids. -/

variable {taken : Std.HashSet String}

/-- The snapshot variable `x` is that of a name the generator state `γ` has drawn. -/
private def Drawn (mp : String) (γ : CoreGenState) (x : Expression.Ident) : Prop :=
  ∃ n, (⟨n, ()⟩ : CoreIdent) ∈ γ.generated ∧ x = measureIdent mp n

/-- A snapshot variable of a drawn name stays one in an extending generator state. -/
private theorem Drawn.mono {γ γ' : CoreGenState}
    (h : GenLe γ γ') {x : Expression.Ident}
    (hx : Drawn mp γ x) : Drawn mp γ' x :=
  have ⟨n, hn, he⟩ := hx; ⟨n, h.2 _ hn, he⟩

/-- Drawing a name avoiding `taken` extends the generator state, and from a well-formed state
    draws one it has not drawn before. -/
private theorem gen_fresh {γ γ' : CoreGenState} {n : String}
    (h : CoreGenState.genAvoiding taken ("loop" : CoreIdent) γ = (⟨n, ()⟩, γ')) :
    GenLe γ γ' ∧ (γ.WF → (⟨n, ()⟩ : CoreIdent) ∈ γ'.generated) ∧
      (γ.WF → (⟨n, ()⟩ : CoreIdent) ∉ γ.generated) :=
  ⟨⟨fun hwf => (CoreGenState.genAvoiding_spec taken _ hwf h).1,
      fun _ hx => CoreGenState.genAvoiding_generated taken _ h hx⟩,
    fun hwf => (CoreGenState.genAvoiding_spec taken _ hwf h).2.1,
    fun hwf => (CoreGenState.genAvoiding_spec taken _ hwf h).2.2.1⟩

/-- What `insertInvariantAsserts` returns on a statement `s`: for a loop carrying invariants or
    a measure, its checked form over its unchanged body, numbered by the name it draws; nothing
    when `s` is not such a loop, the generator state unchanged. -/
private theorem insertInvariantAsserts_post (s : Statement) (γ : CoreGenState) :
    Transform.PostGen (· = γ) (insertInvariantAsserts mp taken s) fun o γ' => match o with
      | some ss => ∃ g m inv bss md n, s = .loop g m inv bss md ∧ ¬ (inv = [] ∧ m = none) ∧
          ss = Stmt.invChecked mp n g m inv bss md ∧
          CoreGenState.genAvoiding taken ("loop" : CoreIdent) γ = (⟨n, ()⟩, γ')
      | none => (∀ g m inv bss md, s = .loop g m inv bss md → inv = [] ∧ m = none) ∧
          γ' = γ := by
  unfold insertInvariantAsserts
  split
  · rename_i g m inv bss md
    dsimp only
    split
    · rename_i hb
      simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at hb
      exact Transform.PostGen.pure fun _ h => ⟨fun _ _ _ _ _ he => by
        cases he; exact hb, h⟩
    · rename_i hb
      refine Transform.PostGen.bind (Q₁ := fun n γ' =>
        CoreGenState.genAvoiding taken ("loop" : CoreIdent) γ = (⟨n, ()⟩, γ'))
        (fun σ a σ' hσ hr => by
          obtain ⟨rfl, rfl⟩ := Transform.ok_pair_inj (show (Except.ok _, _) = _ from hr)
          subst hσ
          rfl) fun n => ?_
      refine Transform.PostGen.bind (Q₁ := fun _ γ' =>
          CoreGenState.genAvoiding taken ("loop" : CoreIdent) γ = (⟨n, ()⟩, γ'))
        (Transform.PostGen.modify (by intro; rfl) fun _ h => h) fun _ =>
        Transform.PostGen.pure fun _ h => ⟨g, m, inv, bss, md, n, rfl, fun ⟨h₁, h₂⟩ => hb (by
          simp [h₁, h₂]), rfl, h⟩
  · rename_i hne
    exact Transform.PostGen.pure fun _ h =>
      ⟨fun g m inv bss md he => absurd he (hne g m inv bss md), h⟩

/-- What one pass of `runStmtsRec (insertInvariantAsserts mp)` over `ss` from the generator state
    `γ` to `γ'` returns, `r`, when `γ` is well formed: `ss` with the checks of some loops
    inserted, numbered by names drawn in the pass (`BlockRelStep`), with fewer loops carrying
    invariants or a measure when `r` reports a change; and `ss` has none when `r` reports
    none. -/
private def PassPost (mp : String) (ss : List Statement) (γ : CoreGenState)
    (r : Bool × List Statement)
    (γ' : CoreGenState) : Prop :=
  γ.WF → BlockRelStep mp (Drawn mp γ) (Drawn mp γ') ss r.2 ∧
    Block.numCheckedLoops r.2 ≤ Block.numCheckedLoops ss ∧
    (r.1 = Bool.true → Block.numCheckedLoops r.2 < Block.numCheckedLoops ss) ∧
    (r.1 = Bool.false → Block.numCheckedLoops ss = 0)

/-- `PassPost` holds for any wider pair of generator states. -/
private theorem PassPost.widen {ss : List Statement} {γ₀ γ γ' γ₁ : CoreGenState}
    {r : Bool × List Statement} (h₀ : GenLe γ₀ γ) (h₁ : GenLe γ' γ₁) (h : PassPost mp ss γ r γ') :
    PassPost mp ss γ₀ r γ₁ := fun hwf =>
  have ⟨hs, h2⟩ := h (h₀.1 hwf)
  ⟨hs.mono (fun _ hx => Drawn.mono h₀ hx) fun _ hx => Drawn.mono h₁ hx, h2⟩

/-- One pass of `runStmtsRec (insertInvariantAsserts mp)` over a list of size below `fuel` inserts
    the checks of some of its loops, numbered by names it draws (`PassPost`). -/
private theorem runStmtsRec_insert_aux : ∀ (fuel : Nat) (ss : List Statement) (γ : CoreGenState),
    sizeOf ss < fuel →
    Transform.PostGen (· = γ)
      (Transform.runStmtsRec (insertInvariantAsserts mp taken) ss) fun r γ' =>
      GenLe γ γ' ∧ PassPost mp ss γ r γ'
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, [], γ, _ => by
    rw [Transform.runStmtsRec_eq]
    exact Transform.PostGen.pure fun _ h => h ▸ ⟨GenLe.refl _, fun _ =>
      ⟨.nil, Nat.le_refl _, by simp, fun _ => rfl⟩⟩
  | fuel + 1, s :: rest, γ, hsz => by
    have ih := runStmtsRec_insert_aux fuel
    simp only [List.cons.sizeOf_spec] at hsz
    rw [Transform.runStmtsRec_eq]
    dsimp only
    refine Transform.PostGen.bind (Q₁ := fun r γ₁ => GenLe γ γ₁ ∧ (γ.WF →
        StmtRelStep mp (Drawn mp γ) (Drawn mp γ₁) s r.2 ∧
        Block.numCheckedLoops r.2 ≤ Stmt.numCheckedLoops s ∧
        (r.1 = Bool.true → Block.numCheckedLoops r.2 < Stmt.numCheckedLoops s) ∧
        (r.1 = Bool.false → Stmt.numCheckedLoops s = 0))) ?_ fun r => ?_
    · refine Transform.PostGen.bind (insertInvariantAsserts_post s γ) fun o => ?_
      cases o with
      | some ss =>
        refine Transform.PostGen.pure fun γ' ⟨g, m, inv, bss, md, n, hs, hc, hss, hgen⟩ => ?_
        subst hs hss
        obtain ⟨hle, hmem, hfresh⟩ := gen_fresh hgen
        refine ⟨hle, fun hwf => ⟨.loop n hc fun x hx => ?_, ?_, fun _ => ?_, nofun⟩⟩
        · cases m with
          | none => simp [measureVars] at hx
          | some _ =>
            simp only [measureVars, List.mem_singleton] at hx
            subst hx
            exact ⟨fun ⟨k, hk, he⟩ => hfresh hwf (measureIdent_inj _ _ he ▸ hk), n, hmem hwf, rfl⟩
        all_goals
          have hcl : ¬ (inv.isEmpty && m.isNone) = Bool.true := fun h => hc (by
            simpa [Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] using h)
          simp only [Block.numCheckedLoops_invChecked, Stmt.numCheckedLoops, hcl,
            Bool.false_eq_true, ↓reduceIte]
          omega
      | none =>
        refine Transform.PostGen.of_forall fun γ₁ ⟨hnl, hγ⟩ => ?_
        subst hγ
        cases s with
        | cmd c => exact Transform.PostGen.pure fun _ h => h ▸ ⟨GenLe.refl _, fun _ =>
            ⟨.cmd, by simp [Block.numCheckedLoops], nofun, fun _ => rfl⟩⟩
        | exit l md => exact Transform.PostGen.pure fun _ h => h ▸ ⟨GenLe.refl _, fun _ =>
            ⟨.exit, by simp [Block.numCheckedLoops], nofun, fun _ => rfl⟩⟩
        | loop g m inv b md =>
          obtain ⟨rfl, rfl⟩ := hnl g m inv b md rfl
          simp only [Stmt.loop.sizeOf_spec] at hsz
          refine Transform.PostGen.bind (ih b _ (by omega)) fun r => Transform.PostGen.pure
            fun γ' ⟨hle, hb⟩ => ⟨hle, fun hwf => ?_⟩
          obtain ⟨hb, h1, h2, h3⟩ := hb hwf
          exact ⟨.loopBare hb, by simpa [Block.numCheckedLoops, Stmt.numCheckedLoops] using h1,
            fun h => by simpa [Block.numCheckedLoops, Stmt.numCheckedLoops] using h2 h,
            fun h => by simpa [Stmt.numCheckedLoops] using h3 h⟩
        | block l b md =>
          simp only [Stmt.block.sizeOf_spec] at hsz
          refine Transform.PostGen.bind (ih b _ (by omega)) fun r => Transform.PostGen.pure
            fun γ' ⟨hle, hb⟩ => ⟨hle, fun hwf => ?_⟩
          obtain ⟨hb, h1, h2, h3⟩ := hb hwf
          exact ⟨.block hb, by simpa [Block.numCheckedLoops, Stmt.numCheckedLoops] using h1,
            fun h => by simpa [Block.numCheckedLoops, Stmt.numCheckedLoops] using h2 h,
            fun h => by simpa [Stmt.numCheckedLoops] using h3 h⟩
        | ite c t e md =>
          simp only [Stmt.ite.sizeOf_spec] at hsz
          refine Transform.PostGen.bind (ih t _ (by omega)) fun r => ?_
          refine Transform.PostGen.of_forall fun γ₂ ⟨hle₁, ht⟩ => ?_
          refine Transform.PostGen.bind (ih e γ₂ (by omega)) fun r' => Transform.PostGen.pure
            fun γ' ⟨hle₂, he⟩ => ⟨GenLe.refl _ |>.trans (hle₁.trans hle₂), fun hwf => ?_⟩
          obtain ⟨ht, ht1, ht2, ht3⟩ := ht hwf
          obtain ⟨he, he1, he2, he3⟩ := he (hle₁.1 hwf)
          refine ⟨.ite (ht.mono (fun _ h => h) fun _ hx => Drawn.mono hle₂ hx)
            (he.mono (fun _ hx => Drawn.mono hle₁ hx) fun _ h => h), ?_, fun h => ?_, fun h => ?_⟩
          · simp only [Block.numCheckedLoops, Stmt.numCheckedLoops]
            omega
          · simp only [Block.numCheckedLoops, Stmt.numCheckedLoops]
            cases h₁ : r.1 <;> cases h₂ : r'.1 <;> simp_all <;> omega
          · simp only [Stmt.numCheckedLoops]
            cases h₁ : r.1 <;> cases h₂ : r'.1 <;> simp_all
    · refine Transform.PostGen.of_forall fun γ₁ ⟨hle₁, hr⟩ => ?_
      refine Transform.PostGen.bind (ih rest γ₁ (by omega)) fun r' => Transform.PostGen.pure
        fun γ' ⟨hle₂, hr'⟩ => ⟨hle₁.trans hle₂, fun hwf => ?_⟩
      obtain ⟨hs, h1, h2, h3⟩ := hr hwf
      obtain ⟨hrr, h1', h2', h3'⟩ := hr' (hle₁.1 hwf)
      refine ⟨.cons (hs.mono (fun _ h => h) fun _ hx => Drawn.mono hle₂ hx)
        (hrr.mono (fun _ hx => Drawn.mono hle₁ hx) fun _ h => h), ?_, fun h => ?_, fun h => ?_⟩
      · simp only [Block.numCheckedLoops_append, Block.numCheckedLoops]
        omega
      · simp only [Block.numCheckedLoops_append, Block.numCheckedLoops]
        cases h₁ : r.1 <;> cases h₂ : r'.1 <;> simp_all <;> omega
      · simp only [Block.numCheckedLoops]
        cases h₁ : r.1 <;> cases h₂ : r'.1 <;> simp_all

/-- One pass of `runStmtsRec (insertInvariantAsserts mp)` inserts the checks of some loops of a
    list, numbered by names it draws (`PassPost`). -/
private theorem runStmtsRec_insert (ss : List Statement) (γ : CoreGenState) :
    Transform.PostGen (· = γ)
      (Transform.runStmtsRec (insertInvariantAsserts mp taken) ss) fun r γ' =>
      GenLe γ γ' ∧ PassPost mp ss γ r γ' :=
  runStmtsRec_insert_aux _ ss γ (Nat.lt_succ_self _)

/-- The number of loops carrying invariants or a measure in the structured procedure bodies of a
    program. -/
private def numChecked (p : Program) : Nat :=
  (p.decls.map (Transform.declBodyMeasure Block.numCheckedLoops)).sum

mutual
/-- A statement has no more loops carrying invariants or a measure than loops. -/
private theorem Stmt.numCheckedLoops_le : ∀ s : Statement,
    Stmt.numCheckedLoops s ≤ Stmt.numLoops s
  | .loop _ m inv body _ => by
    have hb := Block.numCheckedLoops_le body
    simp only [Stmt.numCheckedLoops, Stmt.numLoops]
    split <;> omega
  | .block _ bss _ => by
    simpa [Stmt.numCheckedLoops, Stmt.numLoops] using Block.numCheckedLoops_le bss
  | .ite _ tss ess _ => by
    have ht := Block.numCheckedLoops_le tss
    have he := Block.numCheckedLoops_le ess
    simp only [Stmt.numCheckedLoops, Stmt.numLoops]
    omega
  | .cmd _ | .exit _ _ => by simp [Stmt.numCheckedLoops]

/-- A list has no more loops carrying invariants or a measure than loops. -/
private theorem Block.numCheckedLoops_le : ∀ ss : List Statement,
    Block.numCheckedLoops ss ≤ Block.numLoops ss
  | [] => by simp [Block.numCheckedLoops]
  | s :: rest => by
    have hs := Stmt.numCheckedLoops_le s
    have hr := Block.numCheckedLoops_le rest
    simp only [Block.numCheckedLoops, Block.numLoops]
    omega
end

/-- A program has no more loops carrying invariants or a measure than loops. -/
private theorem numChecked_le (p : Program) : numChecked p ≤ numLoops p := by
  unfold numChecked numLoops
  rw [← Nat.zero_add (List.sum _)]
  generalize 0 = k
  generalize p.decls = ds
  induction ds generalizing k with
  | nil => simp
  | cons d ds ih =>
    rw [List.foldl_cons, List.map_cons, List.sum_cons]
    refine Nat.le_trans ?_ (ih _)
    cases d <;> simp only [Transform.declBodyMeasure] <;> try omega
    split <;> rename_i h <;> simp only [h]
    · have hb := Block.numCheckedLoops_le ‹_›
      omega
    all_goals omega

/-- A program whose procedure bodies are those of `p` with the checks of some loops inserted,
    and which has no loop carrying invariants or a measure, has the procedure bodies of `p` with
    the checks of all their loops inserted. -/
private theorem declBodyRel_blockRel {D : Expression.Ident → Prop} {p p' : Program}
    (h : List.Rel₂ (Decl.BodyRel (BlockRelSome mp D [])) p.decls p'.decls)
    (hn : numChecked p' = 0) :
    List.Rel₂ (Decl.BodyRel (BlockRel mp [])) p.decls p'.decls := by
  unfold numChecked at hn
  generalize p.decls = ds at h
  generalize p'.decls = ds' at h hn
  induction h with
  | nil => exact .nil
  | @cons d d' _ _ hd _ ih =>
    simp only [List.map_cons, List.sum_cons] at hn
    refine .cons ?_ (ih (by omega))
    cases d
    case proc proc md =>
      cases hb : proc.body
      · simp only [Decl.BodyRel, hb] at hd ⊢
        obtain ⟨ss', hrel, rfl⟩ := hd
        exact ⟨ss', hrel.blockRel (by simp only [Transform.declBodyMeasure] at hn; omega), rfl⟩
      all_goals
        simp only [Decl.BodyRel, hb] at hd ⊢
        exact hd
    all_goals exact hd

/-- **The Core pass inserts the checks of loop invariants and measures.** When
    `Core.insertLoopInvariantAsserts p` succeeds with `p'` from a state whose generator state is
    well formed, `p'` has the declarations of `p` in order, except that a procedure with a
    structured body `ss` gets a body `ss'` that is `ss` with the checks of its loops inserted
    (`BlockRel [] ss ss'`). Each pass of the Core pass inserts the checks of the outermost loops not
    checked yet, numbered by names the generator has not drawn before, so the snapshot variable of a
    loop is none of those of the loops around it; after at most `Core.numLoops p + 1` passes, the
    bound the Core pass iterates to, no loop carrying invariants or a measure is left. The final
    generator state is well formed. -/
theorem insertLoopInvariantAsserts_blockRel {p p' : Program} {c : Bool}
    {σ σ' : Transform.CoreTransformState} (hwf : σ.genState.WF)
    (h : insertLoopInvariantAsserts p taken mp σ = (.ok (c, p'), σ')) :
    List.Rel₂ (Decl.BodyRel (BlockRel mp [])) p.decls p'.decls ∧ σ'.genState.WF := by
  obtain ⟨hwf', hrel, hn⟩ := Transform.runProgramUntil_bodyRel (μ := Block.numCheckedLoops)
    (R := fun γ => BlockRelSome mp (Drawn mp γ) []) (Q := (PassPost mp))
        (fun _ _ => BlockRelSome.refl _)
    (fun hle h => h.mono fun _ hx => Drawn.mono hle hx) PassPost.widen runStmtsRec_insert
    (fun hwf hle hrel hq =>
      hrel.trans_step (fun _ h => h) (fun _ hx => Drawn.mono hle hx) (by simp) (hq hwf).1)
    (fun hwf h => (h hwf).2.2) (Nat.lt_succ_of_le (numChecked_le p)) σ _ σ' hwf h
  exact ⟨declBodyRel_blockRel hrel hn, hwf'⟩

/-- When `Core.insertLoopInvariantAsserts p` succeeds with `p'` from a state whose generator
    state is well formed, a procedure of `p` with a structured body `ss` has, at its position in
    `p'`, a body `ss'` that is `ss` with the checks of its loops inserted. -/
theorem insertLoopInvariantAsserts_body_blockRel {p p' : Program} {c : Bool}
    {σ σ' : Transform.CoreTransformState} (hwf : σ.genState.WF)
    (h : insertLoopInvariantAsserts p taken mp σ = (.ok (c, p'), σ'))
    {i : Nat} {proc : Procedure} {md : MetaData Expression} {ss : Statements}
    (hproc : p.decls[i]? = some (.proc proc md)) (hbody : proc.body = .structured ss opq) :
    ∃ ss', p'.decls[i]? = some (.proc { proc with body := .structured ss' opq } md) ∧
      BlockRel mp [] ss ss' := by
  obtain ⟨d', hd', hrel⟩ := (insertLoopInvariantAsserts_blockRel hwf h).1.getElem?_some hproc
  rw [Decl.BodyRel.structured_iff hbody] at hrel
  obtain ⟨ss', hrel, rfl⟩ := hrel
  exact ⟨ss', hd', hrel⟩

/-- `insertInvariantAsserts` keeps the factory and the well-formedness of the generator. -/
private theorem good_insertInvariantAsserts (F : Lambda.Factory CoreLParams)
    (taken : Std.HashSet String) (s : Statement) :
    Transform.Good (fun σ => σ.genState.WF ∧ σ.factory = F)
      (insertInvariantAsserts mp taken s) := by
  unfold insertInvariantAsserts genLoopNumAvoiding Transform.incrementStat
  repeat' first
    | exact Transform.Good.pure _
    | exact Transform.Good.throw _
    | exact .lift (Transform.GenOK.genAvoiding _ _) fun σ h => ⟨h.1, fun _ hγ => ⟨hγ, h.2⟩⟩
    | exact .modify (fun _ => rfl) fun _ h => h
    | dsimp only
    | refine Transform.Good.bind ?_ fun _ => ?_
    | split

/-- **The phase keeps the factory.** A successful run of
    `insertLoopInvariantAssertsPipelinePhase` from a state whose generator is well formed ends in
    a state with the same factory. -/
theorem insertLoopInvariantAssertsPipelinePhase_factory {p out : Program}
    {s s' : Transform.CoreTransformState} (hwf : s.genState.WF)
    (h : insertLoopInvariantAssertsPipelinePhase.Runs s p s' out) : s'.factory = s.factory := by
  obtain ⟨c, h⟩ := h
  dsimp only [insertLoopInvariantAssertsPipelinePhase, insertLoopInvariantAsserts] at h
  exact Transform.withClaimedPrefixes_runProgramUntil_factory
    (fun _ => Transform.Good.rejectMarkerLabels _ _ _ _)
    (fun F _ st => good_insertInvariantAsserts F _ st) hwf h

/-- **A run of the phase inserting loop invariant checks is a run of
    `Core.insertLoopInvariantAsserts`.** A successful run of
    `insertLoopInvariantAssertsPipelinePhase` on `p` from the state `s` runs
    `Core.insertLoopInvariantAsserts p taken (chosenPrefix p)` from a state with the generator
    of `s`, and returns its output with identifier prefixes recorded, which keeps its
    declarations. -/
theorem insertLoopInvariantAsserts_of_pipelinePhase {p out : Program}
    {s s' : Transform.CoreTransformState}
    (h : insertLoopInvariantAssertsPipelinePhase.Runs s p s' out) :
    ∃ c taken σ p', insertLoopInvariantAsserts p taken (chosenPrefix p) σ = (.ok (c, p'), s') ∧
      σ.genState = s.genState ∧ out.decls = p'.decls := by
  obtain ⟨c, h⟩ := h
  simp only [insertLoopInvariantAssertsPipelinePhase, StateT.run] at h
  obtain ⟨_, -, σ, p', ht, hg, rfl⟩ := Transform.withClaimedPrefixes_run h
  refine ⟨c, avoidedLoopNums p.internalNames (chosenPrefix p) p, σ, p', ?_, hg,
    Program.addIdentPrefixes_decls _ _⟩
  cases h1 : Program.labelWithPrefix? insertLoopInvAssumePrefix p <;>
    simp only [rejectMarkerLabels, h1, ExceptT.run, bind, ExceptT.bind, ExceptT.mk,
      ExceptT.bindCont, StateT.bind, throw, throwThe, MonadExceptOf.throw, ExceptT.pure, pure,
      StateT.pure] at ht
  · exact ht
  · cases ht

/-- A list with the checks of the loops of `ss` inserted satisfies the initial-environment gate
    `BlockInitEnvWF` at `base` wherever `ss` satisfies it at `base` with `prefixesReserved mp`
    reserved, when no prefix `base` reserves is a prefix of `mp` or starts with it:
    then no measure snapshot name starts with one. -/
theorem blockInitEnvWF_of_blockRel {base : InitEnvWFParams}
    (hprefixes : ∀ p ∈ base.prefixIdents,
      ¬ p.toList.isPrefixOf mp.toList ∧ ¬ mp.toList.isPrefixOf p.toList)
    {ss ss' : Statements}
    (hrel : BlockRel mp [] ss ss') {ρ : Imperative.Env Expression}
    (hwf : BlockInitEnvWF (base.extend (prefixesReserved mp)) ss ρ) :
    BlockInitEnvWF base ss' ρ := by
  have hp : mp ∈
      (base.extend (prefixesReserved mp)).prefixIdents := by
    simp [Imperative.Logic.InitEnvWFParams.extend, prefixesReserved]
  have hbase : ∀ p ∈ base.prefixIdents, p ∈ (base.extend (prefixesReserved mp)).prefixIdents :=
    fun p h => List.mem_append_right _ h
  let Res : Expression.Ident → Prop := fun x =>
    mp.toList.isPrefixOf x.name.toList
  have hid := idents_not_reserved hwf
  have hDR : ∀ x, (ρ.store x).isSome = Bool.true → ¬ Res x :=
    fun x hx => hwf.reservedFreshCore x hx _ hp
  have hf := checkExprFacts (mp := mp) (df := base.declaredFuncs) hwf.factoryDeclared
  have hdu' := hrel.defUseWellFormed (Res := Res) measureIdent_reserved (by simp) hid
    (D' := fun x => (ρ.store x).isSome) (fun x => by simp) hDR hf hwf.defUseOk
  have hdefs := hrel.defs
  exact { hwf with
    readWritesDefined := fun _ hn hnd =>
      Imperative.Block.defined_of_mem_touchedVars (fun _ _ h => h) hdu' hn hnd
    defsUndefined := fun x hx => by
      rcases hdefs.2.1 x hx with hx | ⟨n, rfl⟩
      · exact hwf.defsUndefined x hx
      · cases hs : ρ.store (measureIdent mp n) with
        | none => rfl
        | some _ => exact absurd (measureIdent_reserved n) (hDR _ (by simp [hs]))
    definedVarsNotReserved := fun x hx name hname p hpb => by
      rcases hdefs.2.1 x hx with hx | ⟨n, rfl⟩
      · exact hwf.definedVarsNotReserved x hx name hname p (hbase p hpb)
      · rw [← LawfulHasIdent.ident_inj hname, List.isPrefixOf_iff_prefix]
        intro hp
        have hm : mp.toList <+: (mp ++ n).toList :=
          ⟨n.toList, by rw [String.toList_append]⟩
        rcases List.prefix_or_prefix_of_prefix hp hm with h | h
        · exact (hprefixes p hpb).1 (List.isPrefixOf_iff_prefix.2 h)
        · exact (hprefixes p hpb).2 (List.isPrefixOf_iff_prefix.2 h)
    reservedFresh := fun x hx name hname p hpb =>
      hwf.reservedFresh x hx name hname p (hbase p hpb)
    exitsNotReserved := fun l hl p hpl =>
      hwf.exitsNotReserved l (hrel.labels_measures.1 ▸ hl) p hpl
    defUseOk := hdu'
    initTypesInhabited := fun ty hty => by
      rcases hdefs.2.2 ty hty with hty | rfl
      · exact hwf.initTypesInhabited ty hty
      · exact ⟨Lambda.SemValue.ofInt ρ.factory.model.tcInterp 0, rfl, rfl⟩
    fvarTypesOk := by
      obtain ⟨Γ, hσ, hw⟩ := hwf.fvarTypesOk
      refine ⟨Γ, hσ, hrel.fvarTypesWellAnnotated (Res := Res) measureIdent_reserved (by simp)
        hid hDR hwf.defUseOk (fun x ty hx => ?_) (fun _ _ => rfl) (by simp) hf hw⟩
      obtain ⟨v, hv, -⟩ := hσ x ty hx
      exact hDR x (by simp [hv])
    measuresTyped := fun m hm => by simp [hrel.labels_measures.2] at hm }

/-! ## The typing of the checks

The type checker types the `init` of a measure snapshot only when no variable of its name is in
scope. In scope at a loop are the variables of the scopes the body is typed in, those the
statements before the loop declare, and the snapshots of the loops around it; no name of the first
two starts with `mp` when the input names none so, and the snapshots around carry other
loop numbers. -/

section Typing

open Core.TypeSpec

/-- The snapshot names are internal (`Strata.Name.isInternal`): `measurePrefix` starts
    with `$__`. -/
theorem measurePrefix_isInternal : Strata.Name.isInternal measurePrefix = Bool.true := by
  rw [Strata.Name.isInternal, String.startsWith_eq_isPrefixOf]; decide

/-- No `old` copy of a parameter is named like a measure snapshot under a snapshot prefix `mp`
    that starts with `measurePrefix`. -/
private theorem mkOld_not_reserved (hmp : mp.startsWith measurePrefix = Bool.true) (s : String) :
    mp.toList.isPrefixOf (CoreIdent.mkOld s).name.toList = Bool.false := by
  rw [String.startsWith_eq_isPrefixOf] at hmp
  rw [Bool.eq_false_iff]
  intro h
  have h2 := (List.isPrefixOf_iff_prefix.1 hmp).trans (List.isPrefixOf_iff_prefix.1 h)
  obtain ⟨t, ht⟩ := h2
  have hb : measurePrefix.toList.head? = some '$' := by decide
  have ho := congrArg List.head? ht
  rw [List.head?_append, hb] at ho
  simp [CoreIdent.mkOld, CoreIdent.oldStr] at ho

attribute [local irreducible] Core.insertLoopInvAssertPrefix Core.insertLoopInvAssumePrefix
  Core.insertLoopInvAssertReservedPrefix

/-- Assertions, check-only assertions and assumptions of booleans typed in the scopes, followed
    by a list typed from them, are typed from them. -/
private theorem passive_prepend {P : Program} {C : Lambda.LContext CoreLParams}
    {ts ts'' : TypeScopes} {L : List String} :
    ∀ {cs rest : Statements}, PassiveOver (fun e => ExprWellTyped C ts e .bool) cs →
      StatementsWellTyped P C ts L rest ts'' →
      StatementsWellTyped P C ts L (cs ++ rest) ts''
  | [], _, _, hr => hr
  | _ :: _, _, hcs, hr => by
    obtain ⟨l, e, md, he, rfl | rfl | rfl⟩ := hcs _ List.mem_cons_self
    · exact .cons _ _ _ _ _ _ _
        (.cmd _ _ _ _ _ (.cmd _ _ _ (.assert _ _ _ _ _ he (Strata.Util.HMaps.Equiv.refl _))))
        (passive_prepend (fun s hs => hcs s (List.mem_cons_of_mem _ hs)) hr)
    · exact .cons _ _ _ _ _ _ _
        (.cmd _ _ _ _ _ (.cmd _ _ _ (.check _ _ _ _ _ he (Strata.Util.HMaps.Equiv.refl _))))
        (passive_prepend (fun s hs => hcs s (List.mem_cons_of_mem _ hs)) hr)
    · exact .cons _ _ _ _ _ _ _
        (.cmd _ _ _ _ _ (.cmd _ _ _ (.assume _ _ _ _ _ he (Strata.Util.HMaps.Equiv.refl _))))
        (passive_prepend (fun s hs => hcs s (List.mem_cons_of_mem _ hs)) hr)

mutual

/-- **Inserting the checks of a statement's loops keeps it typed**, followed by any list typed
    from where the statement ends, in a program that gives every procedure of `P` one with its
    signature's instances and declares only type names `P` declares, in a context whose
    `Bool.Not` and `Int.Lt` are Core's and that registers the types of `Core.KnownTypes`, when
    every variable in scope is a snapshot of a loop around (`E`) or not named like a snapshot, and
    no variable the statement declares is named like a snapshot. -/
private theorem StmtRel.wellTyped {E : List Expression.Ident} {s : Statement} {ss : Statements}
    (h : StmtRel mp E s ss) {P P' : Program}
    (hnames : ∀ n ∈ programNamesOfKind P' .type, n ∈ programNamesOfKind P .type)
    (hcalls : ∀ names, ProcedureCallsRel ProcSigInstOf P P' names)
    {C : Lambda.LContext CoreLParams} {ts ts' ts'' : TypeScopes} {L : List String}
    {tail : Statements}
    (hnot : C.functions["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func)
    (hlt : C.functions["Int.Lt"]? = some (Lambda.intLtFunc (T := CoreLParams)).func)
    (hkt : Lambda.KnownTypesExtends Core.KnownTypes C.knownTypes)
    (hscope : ∀ y, (ts.find? y).isSome = Bool.true →
      y ∈ E ∨ mp.toList.isPrefixOf y.name.toList = Bool.false)
    (hsrc : ∀ y ∈ Stmt.definedVars s false,
      mp.toList.isPrefixOf y.name.toList = Bool.false)
    (hs : StatementWellTyped P C ts L s ts')
    (ht : StatementsWellTyped P' C ts' L tail ts'') :
    StatementsWellTyped P' C ts L (ss ++ tail) ts'' := by
  have htr := fun {s'} (hs' : StatementWellTyped P C ts L s' ts') =>
    hs'.program_congr_calls hnames (hcalls _)
  match h with
  | .cmd => exact .cons _ _ _ _ _ _ _ (htr hs) ht
  | .exit => exact .cons _ _ _ _ _ _ _ (htr hs) ht
  | .block hb =>
    cases hs with
    | block _ _ _ _ _ _ _ hl hbody heq =>
      exact .cons _ _ _ _ _ _ _ (.block _ _ _ _ _ _ _ _ hl
        (BlockRel.wellTyped hb hnames hcalls hnot hlt hkt hscope
          (fun y hy => hsrc y (by simpa [Stmt.definedVars] using hy)) hbody) heq) ht
  | .ite (tss := tss) (ess := ess) ht' he' =>
    have hsrc' : ∀ y ∈ Block.definedVars tss false ++ Block.definedVars ess false,
        mp.toList.isPrefixOf y.name.toList = Bool.false :=
      fun y hy => hsrc y (by simpa [Stmt.definedVars] using hy)
    cases hs with
    | ite_det _ _ _ _ _ _ _ _ _ hc htt hee heq =>
      exact .cons _ _ _ _ _ _ _ (.ite_det _ _ _ _ _ _ _ _ _ _ hc
        (BlockRel.wellTyped ht' hnames hcalls hnot hlt hkt hscope
          (fun y hy => hsrc' y (List.mem_append_left _ hy)) htt)
        (BlockRel.wellTyped he' hnames hcalls hnot hlt hkt hscope
          (fun y hy => hsrc' y (List.mem_append_right _ hy)) hee) heq) ht
    | ite_nondet _ _ _ _ _ _ _ _ htt hee heq =>
      exact .cons _ _ _ _ _ _ _ (.ite_nondet _ _ _ _ _ _ _ _ _
        (BlockRel.wellTyped ht' hnames hcalls hnot hlt hkt hscope
          (fun y hy => hsrc' y (List.mem_append_left _ hy)) htt)
        (BlockRel.wellTyped he' hnames hcalls hnot hlt hkt hscope
          (fun y hy => hsrc' y (List.mem_append_right _ hy)) hee) heq) ht
  | .loopBare hb =>
    cases hs with
    | loop _ _ _ _ _ _ _ _ _ hg hm hi hbody heq =>
      exact .cons _ _ _ _ _ _ _ (.loop _ _ _ _ _ _ _ _ _ _ hg hm hi
        (BlockRel.wellTyped hb hnames hcalls hnot hlt hkt hscope
          (fun y hy => hsrc y (by simpa [Stmt.definedVars] using hy)) hbody) heq) ht
  | .loop (g := g) (m := m) (inv := inv) (body := body) (body' := body') (md := md) n hfresh hb =>
    cases hs with
    | loop _ _ _ _ _ _ _ _ _ hg hm hi hbody heq =>
      have hinv : ∀ e, InvExpr inv e → ExprWellTyped C ts e .bool := by
        rintro _ ⟨p, hp, rfl⟩
        exact hi p hp
      have hsrcb : ∀ y ∈ Block.definedVars body false,
          mp.toList.isPrefixOf y.name.toList = Bool.false :=
        fun y hy => hsrc y (by simpa [Stmt.definedVars] using hy)
      -- The body of the checked loop is typed from `ts`.
      have hloopBody : ∃ tsb, StatementsWellTyped P' C ts L (loopBody mp n m inv body' md)
          tsb := by
        simp only [loopBody, List.append_assoc]
        cases m with
        | none =>
          simp only [measurePre, measurePost, List.nil_append, List.append_nil]
          have hbody' := BlockRel.wellTyped hb hnames hcalls hnot hlt hkt
            (fun y hy => by simpa [measureVars] using hscope y hy) hsrcb hbody
          have hsc := hbody.scopeExtends
          have hmaint := passive_prepend (P := P') (L := L) ((maintainAsserts_passive n inv md).mono
            fun e he => (hinv e he).of_scopeExtends hsc)
            (.nil _ _ _ _ (Strata.Util.HMaps.Equiv.refl _))
          rw [List.append_nil] at hmaint
          exact ⟨_, passive_prepend ((midAssumes_passive n inv md).mono hinv)
            (hbody'.append hmaint)⟩
        | some e =>
          have hme := hm e rfl
          have hxfresh : ts.find? (measureIdent mp (P := Expression) n) = none := by
            cases hx : ts.find? (measureIdent mp (P := Expression) n) with
            | none => rfl
            | some _ =>
              rcases hscope _ (by rw [hx]; rfl) with hE | hR
              · exact absurd hE (hfresh _ (by simp [measureVars]))
              · rw [measureIdent_reserved n] at hR; cases hR
          have hadd : ScopesAddFresh ts
              (ts.insert (measureIdent mp (P := Expression) n) (.forAll [] .int))
              (measureIdent mp n) (.forAll [] .int) :=
            ⟨hxfresh, Strata.Util.HMaps.find?_insert_self _ _ _,
              fun y hy => Strata.Util.HMaps.find?_insert_ne _ _ _ _ hy⟩
          obtain ⟨tsb2, hbody2, haddb⟩ := hbody.addFresh hadd fun hm' => by
            have hres := hsrcb _ hm'
            rw [measureIdent_reserved n] at hres
            cases hres
          have hbody' := BlockRel.wellTyped hb hnames hcalls hnot hlt hkt
            (fun y hy => by
              by_cases hyx : y = measureIdent mp (P := Expression) n
              · exact .inl (by simp [measureVars, hyx])
              · rw [hadd.others y hyx] at hy
                exact (hscope y hy).imp_left fun h => by simp [measureVars, h])
            hsrcb hbody2
          have hsc : ScopeExtends ts tsb2 := fun y yty h =>
            hbody2.scopeExtends _ _ (hadd.scopeExtends _ _ h)
          have hpost : StatementsWellTyped P' _ tsb2 L (measurePost mp n (some e) md) tsb2 :=
            .cons _ _ _ _ _ _ _
              (.cmd _ _ _ _ _ (.cmd _ _ _ (.check _ _ _ _ _
                (ExprWellTyped.lt hkt hlt
                  (hme.of_scopeExtends hsc)
                  (ExprWellTyped.intFvar haddb.found)) (Strata.Util.HMaps.Equiv.refl _))))
              (.nil _ _ _ _ (Strata.Util.HMaps.Equiv.refl _))
          have hmaint := passive_prepend (P := P') (L := L)
            ((maintainAsserts_passive n inv md).mono
              fun e he => (hinv e he).of_scopeExtends hsc) hpost
          have hrest := hbody'.append hmaint
          have hlb : StatementsWellTyped P' C ts L (measurePre mp n (some e) md ++
              (body' ++ (maintainAsserts n inv md ++ measurePost mp n (some e) md))) tsb2 :=
            .cons _ _ _ _ _ _ _
              (.cmd _ _ _ _ _ (.cmd _ _ _ (.init_det _ _ _ e .int md _ hxfresh
                (hme.not_mem_getFvars hxfresh) rfl
                (Lambda.LContext.wellKindedTy_int (hkt _ _ Core.knownTypes_int)) hme
                (Strata.Util.HMaps.Equiv.refl _))))
              (.cons _ _ _ _ _ _ _
                (.cmd _ _ _ _ _ (.cmd _ _ _ (.check _ _ _ _ _
                  (ExprWellTyped.not hkt hnot (ExprWellTyped.lt hkt hlt
                    (ExprWellTyped.intFvar hadd.found) (ExprWellTyped.zero _ _)))
                  (Strata.Util.HMaps.Equiv.refl _)))) hrest)
          exact ⟨_, passive_prepend ((midAssumes_passive n inv md).mono hinv) hlb⟩
      obtain ⟨tsb, hlb⟩ := hloopBody
      simp only [Stmt.invChecked, List.append_assoc, List.singleton_append]
      refine passive_prepend ((entryAsserts_passive n inv md).mono hinv)
        (passive_prepend ((entryAssumes_passive n inv md).mono hinv) ?_)
      refine .cons _ _ _ _ _ _ _
        (.loop _ _ _ _ _ _ _ _ _ _ hg (fun _ h => nomatch h) (fun _ h => nomatch h) hlb
          (Strata.Util.HMaps.Equiv.refl _)) ?_
      refine passive_prepend ((exitAssumes_passive n g inv md).mono fun e he => ?_)
        (ht.of_equiv_start heq.symm)
      rcases he with he | ⟨g', rfl, rfl⟩
      · exact hinv e he
      · exact ExprWellTyped.not hkt hnot (hg g' rfl)

/-- **Inserting the checks of a list's loops keeps it typed**, under the conditions of
    `StmtRel.wellTyped`. -/
theorem BlockRel.wellTyped {E : List Expression.Ident} {ss ss' : Statements}
    (h : BlockRel mp E ss ss') {P P' : Program}
    (hnames : ∀ n ∈ programNamesOfKind P' .type, n ∈ programNamesOfKind P .type)
    (hcalls : ∀ names, ProcedureCallsRel ProcSigInstOf P P' names)
    {C : Lambda.LContext CoreLParams} {ts ts' : TypeScopes} {L : List String}
    (hnot : C.functions["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func)
    (hlt : C.functions["Int.Lt"]? = some (Lambda.intLtFunc (T := CoreLParams)).func)
    (hkt : Lambda.KnownTypesExtends Core.KnownTypes C.knownTypes)
    (hscope : ∀ y, (ts.find? y).isSome = Bool.true →
      y ∈ E ∨ mp.toList.isPrefixOf y.name.toList = Bool.false)
    (hsrc : ∀ y ∈ Block.definedVars ss false,
      mp.toList.isPrefixOf y.name.toList = Bool.false)
    (hs : StatementsWellTyped P C ts L ss ts') : StatementsWellTyped P' C ts L ss' ts' := by
  match h with
  | .nil =>
    cases hs with
    | nil _ _ _ heq => exact .nil _ _ _ _ heq
  | .cons (s := s₁) hst hr =>
    cases hs with
    | cons _ _ _ _ _ _ hs1 hr1 =>
      exact StmtRel.wellTyped hst hnames hcalls hnot hlt hkt hscope
        (fun y hy => hsrc y (by simp [Block.definedVars, hy])) hs1
        (BlockRel.wellTyped hr hnames hcalls hnot
          hlt hkt
          (fun y hy => by
            by_cases hd : y ∈ Stmt.definedVars s₁ false
            · exact .inr (hsrc y (by simp [Block.definedVars, hd]))
            · exact hscope y ((hs1.find?_of_not_defined hd).1 ▸ hy))
          (fun y hy => hsrc y (by simp [Block.definedVars, hy])) hr1)

end

/-! ### The type variables and variables of the checks -/

/-- The annotation type variables of the conditions a passive list checks are those of
    conditions satisfying `R`. -/
private theorem PassiveOver.collect {R : Expression.Expr → Prop} :
    ∀ {cs : Statements}, PassiveOver R cs →
      ∀ v ∈ stmtsCollect Lambda.annotTyVars Lambda.LMonoTy.freeVars cs,
        ∃ e, R e ∧ v ∈ Lambda.annotTyVars e
  | [], _, _, hv => by simp [stmtsCollect] at hv
  | _ :: _, hcs, v, hv => by
    obtain ⟨l, e, md, he, rfl | rfl | rfl⟩ := hcs _ List.mem_cons_self <;>
    simp only [stmtsCollect, stmtCollect, stmtOwnCollect, cmdCollect, CmdExt.initTypes,
      Cmd.initTypes, Statement.cmdTyArgs, Statement.cmdExprs, Cmd.readExprs, List.flatMap_nil,
      List.flatMap_cons, List.nil_append, List.append_nil, List.mem_append] at hv <;>
    rcases hv with hv | hv
    all_goals first
      | exact ⟨e, he, hv⟩
      | exact PassiveOver.collect (fun s hs => hcs s (List.mem_cons_of_mem _ hs)) v hv

/-- A snapshot variable annotated with the integer type has no annotation type variable. -/
private theorem annotTyVars_snapshot (n : String) :
    Lambda.annotTyVars (HasFvar.mkTypedFvar (P := Expression) (measureIdent mp n) HasInt.intTy) =
      [] := by
  have hty : (HasInt.intTy (P := Expression)).toMonoType? = some (.tcons "int" []) := rfl
  simp [HasFvar.mkTypedFvar, hty, Lambda.annotTyVars]
  rfl

/-- The integer literal `0` has no annotation type variable. -/
private theorem annotTyVars_zero :
    Lambda.annotTyVars (HasInt.zero (P := Expression)) = [] := by
  simp [HasInt.zero, Lambda.LExpr.intConst, Lambda.annotTyVars]

mutual
/-- The statements with the checks of a statement's loops inserted have no annotation type
    variables the statement does not have. -/
private theorem StmtRel.collect_subset {E : List Expression.Ident} {s : Statement}
    {ss : Statements} (h : StmtRel mp E s ss) {v : String}
    (hv : v ∈ stmtsCollect Lambda.annotTyVars Lambda.LMonoTy.freeVars ss) :
    v ∈ stmtCollect Lambda.annotTyVars Lambda.LMonoTy.freeVars s := by
  match h with
  | .cmd | .exit => simpa [stmtsCollect] using hv
  | .block hb =>
    simp only [stmtsCollect, stmtCollect, stmtOwnCollect, List.nil_append,
      List.append_nil] at hv ⊢
    exact BlockRel.collect_subset hb hv
  | .ite ht he =>
    simp only [stmtsCollect, stmtCollect, stmtOwnCollect, List.append_nil,
      List.mem_append] at hv ⊢
    rcases hv with hv | hv | hv
    · exact .inl hv
    · exact .inr (.inl (BlockRel.collect_subset ht hv))
    · exact .inr (.inr (BlockRel.collect_subset he hv))
  | .loopBare hb =>
    simp only [stmtsCollect, stmtCollect, stmtOwnCollect, List.append_nil,
      List.mem_append] at hv ⊢
    exact hv.imp_right (BlockRel.collect_subset hb)
  | .loop (g := g) (m := m) (inv := inv) (body := body) (body' := body') (md := md) n _ hb =>
    -- Every condition the checks read is an invariant, the measure, the guard or its negation,
    -- or a measure check, whose type variables are those of the measure.
    have hsrc : ∀ e, (InvExpr inv e ∨ (∃ m', m = some m' ∧ e = m') ∨ (∃ g', g = .det g' ∧
        (e = g' ∨ e = HasBoolOps.not g')) ∨ e = lbExpr mp n ∨
          ∃ m', m = some m' ∧ e = decExpr mp n m') →
        ∀ w ∈ Lambda.annotTyVars e,
          w ∈ stmtCollect Lambda.annotTyVars Lambda.LMonoTy.freeVars (.loop g m inv body md) := by
      intro e he w hw
      simp only [stmtCollect, stmtOwnCollect, Statement.loopExprs, List.flatMap_append,
        List.mem_append, List.mem_flatMap]
      rcases he with ⟨p, hp, he⟩ | ⟨m', hm', he⟩ | ⟨g', hg', he | he⟩ | he | ⟨m', hm', he⟩ <;>
        subst he
      · exact .inl (.inr ⟨_, List.mem_map_of_mem hp, hw⟩)
      · exact .inl (.inl (.inr ⟨_, by simp [hm'], hw⟩))
      · exact .inl (.inl (.inl ⟨_, by simp [hg', ExprOrNondet.toList], hw⟩))
      · exact .inl (.inl (.inl ⟨_, by simp [hg', ExprOrNondet.toList],
          Core.not_annotTyVars _ w hw⟩))
      · rcases Core.lt_annotTyVars _ _ w (Core.not_annotTyVars _ w hw) with hw | hw
        · rw [annotTyVars_snapshot] at hw; cases hw
        · rw [annotTyVars_zero] at hw; cases hw
      · rcases Core.lt_annotTyVars _ _ w hw with hw | hw
        · exact .inl (.inl (.inr ⟨_, by simp [hm'], hw⟩))
        · rw [annotTyVars_snapshot] at hw; cases hw
    have hbody : ∀ w ∈ stmtsCollect Lambda.annotTyVars Lambda.LMonoTy.freeVars body,
        w ∈ stmtCollect Lambda.annotTyVars Lambda.LMonoTy.freeVars (.loop g m inv body md) :=
      fun w hw => by
        simp only [stmtCollect, List.mem_append]
        exact .inr hw
    have hpass : ∀ {R : Expression.Expr → Prop} {cs : Statements}, PassiveOver R cs →
        (∀ e, R e → (InvExpr inv e ∨ (∃ m', m = some m' ∧ e = m') ∨ (∃ g', g = .det g' ∧
          (e = g' ∨ e = HasBoolOps.not g')) ∨ e = lbExpr mp n ∨
          ∃ m', m = some m' ∧ e = decExpr mp n m')) →
        ∀ w ∈ stmtsCollect Lambda.annotTyVars Lambda.LMonoTy.freeVars cs,
          w ∈ stmtCollect Lambda.annotTyVars Lambda.LMonoTy.freeVars (.loop g m inv body md) :=
      fun hcs hR w hw =>
        have ⟨e, he, hwe⟩ := PassiveOver.collect hcs w hw
        hsrc e (hR e he) w hwe
    simp only [Stmt.invChecked, Core.stmtsCollect_append, List.mem_append] at hv
    rcases hv with ((hv | hv) | hv) | hv
    · exact hpass (entryAsserts_passive n inv md) (fun e he => .inl he) v hv
    · exact hpass (entryAssumes_passive n inv md) (fun e he => .inl he) v hv
    · simp only [stmtsCollect, stmtCollect, stmtOwnCollect, Statement.loopExprs,
        List.flatMap_append, List.append_nil, List.mem_append, List.mem_flatMap] at hv
      rcases hv with ((⟨a, ha, hva⟩ | ⟨a, ha, -⟩) | ⟨a, ha, -⟩) | hv
      · cases g with
        | det g' =>
          simp only [ExprOrNondet.toList, List.mem_singleton] at ha
          subst ha
          exact hsrc _ (.inr (.inr (.inl ⟨_, rfl, .inl rfl⟩))) v hva
        | nondet => simp [ExprOrNondet.toList] at ha
      · simp at ha
      · simp at ha
      · simp only [loopBody, Core.stmtsCollect_append, List.mem_append] at hv
        rcases hv with (((hv | hv) | hv) | hv) | hv
        · exact hpass (midAssumes_passive n inv md) (fun e he => .inl he) v hv
        · cases m with
          | none => simp [measurePre, stmtsCollect] at hv
          | some e =>
            simp only [measurePre, stmtsCollect, stmtCollect, stmtOwnCollect, cmdCollect,
              HasInit.init, HasPassiveCmds.check, CmdExt.initTypes, Cmd.initTypes,
              Statement.cmdTyArgs, Statement.cmdExprs, Cmd.readExprs, ExprOrNondet.toList,
              List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
              List.mem_append] at hv
            rcases hv with (hv | hv) | hv
            · simp [HasInt.intTy, Lambda.LTy.toMonoTypeUnsafe, Lambda.LMonoTy.freeVars,
                Lambda.LMonoTys.freeVars] at hv
            · exact hsrc _ (.inr (.inl ⟨_, rfl, rfl⟩)) v hv
            · exact hsrc _ (.inr (.inr (.inr (.inl rfl)))) v hv
        · exact hbody v (BlockRel.collect_subset hb hv)
        · exact hpass (maintainAsserts_passive n inv md) (fun e he => .inl he) v hv
        · exact hpass (measurePost_passive n m md) (fun e he => .inr (.inr (.inr (.inr he))))
            v hv
    · exact hpass (exitAssumes_passive n g inv md) (fun e he => by
        rcases he with he | ⟨g', hg', rfl⟩
        · exact .inl he
        · exact .inr (.inr (.inl ⟨g', hg', .inr rfl⟩))) v hv

/-- The list with the checks of a list's loops inserted has no annotation type variables the
    list does not have. -/
private theorem BlockRel.collect_subset {E : List Expression.Ident} {ss ss' : Statements}
    (h : BlockRel mp E ss ss') {v : String}
    (hv : v ∈ stmtsCollect Lambda.annotTyVars Lambda.LMonoTy.freeVars ss') :
    v ∈ stmtsCollect Lambda.annotTyVars Lambda.LMonoTy.freeVars ss := by
  match h with
  | .nil => exact hv
  | .cons hs hr =>
    rw [Core.stmtsCollect_append, List.mem_append] at hv
    simp only [stmtsCollect, List.mem_append]
    exact hv.imp (StmtRel.collect_subset hs) (BlockRel.collect_subset hr)
end

/-- A passive list modifies no variable. -/
private theorem PassiveOver.modifiedVars {R : Expression.Expr → Prop} :
    ∀ {cs : Statements}, PassiveOver R cs → Block.modifiedVars cs = []
  | [], _ => rfl
  | _ :: _, hcs => by
    obtain ⟨l, e, md, -, rfl | rfl | rfl⟩ := hcs _ List.mem_cons_self <;>
    simp [Block.modifiedVars, Stmt.modifiedVars, HasVarsImp.modifiedVars, CmdExt.modifiedVars,
      Cmd.modifiedVars, PassiveOver.modifiedVars fun s hs => hcs s (List.mem_cons_of_mem _ hs)]

/-- The measure snapshot modifies no variable. -/
private theorem measurePre_modifiedVars (n : String) (m : Option Expression.Expr)
    (md : MetaData Expression) :
    Block.modifiedVars (measurePre mp (C := Command) n m md) = [] := by
  cases m <;> simp [measurePre, Block.modifiedVars, Stmt.modifiedVars, HasVarsImp.modifiedVars,
    CmdExt.modifiedVars, Cmd.modifiedVars, HasInit.init, HasPassiveCmds.check]

mutual
/-- The statements with the checks of a statement's loops inserted modify only variables the
    statement modifies, and define every variable it defines. -/
private theorem StmtRel.vars {E : List Expression.Ident} {s : Statement} {ss : Statements}
    (h : StmtRel mp E s ss) :
    (∀ x ∈ Block.modifiedVars ss, x ∈ Stmt.modifiedVars s) ∧
      ∀ x ∈ Stmt.definedVars s false, x ∈ Block.definedVars ss false := by
  match h with
  | .cmd | .exit =>
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [Block.modifiedVars, Block.modifiedVars, List.append_nil] at hx; exact hx
    · rw [Block.definedVars, Block.definedVars, List.append_nil]; exact hx
  | .block hb =>
    have ⟨h1, h2⟩ := BlockRel.vars hb
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · simp only [Block.modifiedVars, Stmt.modifiedVars, List.append_nil] at hx ⊢
      exact h1 x hx
    · simp only [Block.definedVars, Stmt.definedVars, Bool.false_eq_true, ↓reduceIte,
        List.append_nil] at hx ⊢
      exact h2 x hx
  | .ite ht he =>
    have ⟨h1, h2⟩ := BlockRel.vars ht
    have ⟨h3, h4⟩ := BlockRel.vars he
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · simp only [Block.modifiedVars, Stmt.modifiedVars, List.append_nil,
        List.mem_append] at hx ⊢
      exact hx.imp (h1 x) (h3 x)
    · simp only [Block.definedVars, Stmt.definedVars, Bool.false_eq_true, ↓reduceIte,
        List.append_nil, List.mem_append] at hx ⊢
      exact hx.imp (h2 x) (h4 x)
  | .loopBare hb =>
    have ⟨h1, h2⟩ := BlockRel.vars hb
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · simp only [Block.modifiedVars, Stmt.modifiedVars, List.append_nil] at hx ⊢
      exact h1 x hx
    · simp only [Block.definedVars, Stmt.definedVars, Bool.false_eq_true, ↓reduceIte,
        List.append_nil] at hx ⊢
      exact h2 x hx
  | .loop (g := g) (m := m) (inv := inv) (body' := body') (md := md) n _ hb =>
    have ⟨h1, h2⟩ := BlockRel.vars hb
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · simp only [Stmt.invChecked, loopBody, Block.modifiedVars_append, Block.modifiedVars,
        Stmt.modifiedVars, PassiveOver.modifiedVars (entryAsserts_passive n inv md),
        PassiveOver.modifiedVars (entryAssumes_passive n inv md),
        PassiveOver.modifiedVars (exitAssumes_passive n g inv md),
        PassiveOver.modifiedVars (midAssumes_passive n inv md),
        PassiveOver.modifiedVars (maintainAsserts_passive n inv md),
        PassiveOver.modifiedVars (measurePost_passive n m md), measurePre_modifiedVars,
        List.nil_append,
        List.append_nil] at hx ⊢
      exact h1 x hx
    · simp only [Stmt.definedVars, Bool.false_eq_true, ↓reduceIte] at hx
      simp only [Stmt.invChecked, loopBody, Block.definedVars_append, Block.definedVars,
        Stmt.definedVars, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.append_nil]
      simp [h2 x hx]

/-- The list with the checks of a list's loops inserted modifies only variables the list
    modifies, and defines every variable it defines. -/
private theorem BlockRel.vars {E : List Expression.Ident} {ss ss' : Statements}
    (h : BlockRel mp E ss ss') :
    (∀ x ∈ Block.modifiedVars ss', x ∈ Block.modifiedVars ss) ∧
      ∀ x ∈ Block.definedVars ss false, x ∈ Block.definedVars ss' false := by
  match h with
  | .nil => exact ⟨fun _ h => h, fun _ h => h⟩
  | .cons hs hr =>
    have ⟨h1, h2⟩ := StmtRel.vars hs
    have ⟨h3, h4⟩ := BlockRel.vars hr
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · simp only [Block.modifiedVars_append, Block.modifiedVars, List.mem_append] at hx ⊢
      exact hx.imp (h1 x) (h3 x)
    · simp only [Block.definedVars_append, Block.definedVars, List.mem_append] at hx ⊢
      exact hx.imp (h2 x) (h4 x)
end

/-- **Inserting the checks of a structured body's loops under a snapshot prefix `mp` keeps its
    procedure typed**, in a program `P'` that gives every procedure of `P` one with its
    signature's instances and declares only type names of `P`, in a context whose `Bool.Not`
    and `Int.Lt` are Core's and that registers the types of `Core.KnownTypes`, when no variable
    of the global scopes, no formal and no variable the body declares starts with `mp`, and `mp`
    starts with `measurePrefix`. -/
theorem procWellTyped_of_blockRel_prefix {P P' : Program}
    (hnames : ∀ n ∈ programNamesOfKind P' .type, n ∈ programNamesOfKind P .type)
    (hcalls : ∀ names, ProcedureCallsRel ProcSigInstOf P P' names)
    {C : Lambda.LContext CoreLParams} {ts : TypeScopes} {proc : Procedure} {ss ss' : Statements}
    {opq : Bool} (hbody : proc.body = .structured ss opq) (hrel : BlockRel mp [] ss ss')
    (hnot : C.functions["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func)
    (hlt : C.functions["Int.Lt"]? = some (Lambda.intLtFunc (T := CoreLParams)).func)
    (hkt : Lambda.KnownTypesExtends Core.KnownTypes C.knownTypes)
    (hmp : mp.startsWith measurePrefix = Bool.true)
    (hts : ∀ y, (ts.find? y).isSome = Bool.true → y.name.startsWith mp = Bool.false)
    (hformals : ∀ y ∈ proc.header.inputs.keys ++ proc.header.outputs.keys,
      y.name.startsWith mp = Bool.false)
    (hsrc : ∀ y ∈ Block.definedVars ss false, y.name.startsWith mp = Bool.false)
    (h : ProcWellTyped P C ts proc) :
    ProcWellTyped P' C ts { proc with body := .structured ss' opq } := by
  simp only [String.startsWith_eq_isPrefixOf] at hts hformals hsrc
  have hann := h.bodyCollect_annotTyVars
  have hb := h.bodyTyped
  rw [hbody] at hann hb
  refine h.of_body (fun v hv => hann v (BlockRel.collect_subset hrel hv)) (fun v hv => ?_) ?_
  · have hm := h.modRights v (by rw [hbody]; exact (BlockRel.vars hrel).1 v hv)
    rw [hbody] at hm
    simp only [List.mem_append] at hm ⊢
    exact hm.imp_right ((BlockRel.vars hrel).2 v)
  · cases hb with
    | structured _ _ _ hss =>
      refine .structured _ _ _ (BlockRel.wellTyped hrel hnames hcalls hnot hlt hkt
        (fun y hy => .inr ?_) hsrc hss)
      cases hy0 : ts.find? y with
      | some _ => exact hts y (by rw [hy0]; rfl)
      | none =>
        obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.1 hy
        have hkey : ∀ {l : @Lambda.LMonoTySignature Unit} {t}, (y, t) ∈ l.toList → y ∈ l.keys :=
          fun hm => by rw [ListMap.keys_eq_map_fst]; exact List.mem_map_of_mem (f := Prod.fst) hm
        rcases procBodyScopes_find?_some hy0 h.inputsNodup h.outputsNodup hty with
          ⟨t, hm, -⟩ | ⟨-, t, hm, -⟩ | ⟨-, -, g, t, -, rfl, -⟩
        · exact hformals y (List.mem_append_left _ (hkey hm))
        · exact hformals y (List.mem_append_right _ (hkey hm))
        · exact mkOld_not_reserved hmp _

/-- **Inserting the checks of a structured body's loops keeps its procedure typed**, in a program
    `P'` that gives every procedure of `P` one with its signature's instances and declares only
    type names of `P`, in a context whose `Bool.Not` and `Int.Lt` are Core's and that registers
    the types of `Core.KnownTypes`, when no variable of the global scopes, no formal and no
    variable the body declares is named like a measure snapshot under `measurePrefix`. -/
theorem procWellTyped_of_blockRel {P P' : Program}
    (hnames : ∀ n ∈ programNamesOfKind P' .type, n ∈ programNamesOfKind P .type)
    (hcalls : ∀ names, ProcedureCallsRel ProcSigInstOf P P' names)
    {C : Lambda.LContext CoreLParams} {ts : TypeScopes} {proc : Procedure} {ss ss' : Statements}
    {opq : Bool} (hbody : proc.body = .structured ss opq)
    (hrel : BlockRel measurePrefix [] ss ss')
    (hnot : C.functions["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func)
    (hlt : C.functions["Int.Lt"]? = some (Lambda.intLtFunc (T := CoreLParams)).func)
    (hkt : Lambda.KnownTypesExtends Core.KnownTypes C.knownTypes)
    (hts : ∀ y, (ts.find? y).isSome = Bool.true → y.name.startsWith measurePrefix = Bool.false)
    (hformals : ∀ y ∈ proc.header.inputs.keys ++ proc.header.outputs.keys,
      y.name.startsWith measurePrefix = Bool.false)
    (hsrc : ∀ y ∈ Block.definedVars ss false, y.name.startsWith measurePrefix = Bool.false)
    (h : ProcWellTyped P C ts proc) :
    ProcWellTyped P' C ts { proc with body := .structured ss' opq } :=
  procWellTyped_of_blockRel_prefix hnames hcalls hbody hrel hnot hlt hkt
    (by
      rw [String.startsWith_eq_isPrefixOf]
      exact List.isPrefixOf_iff_prefix.2 (List.prefix_refl _))
    hts hformals hsrc h

end Typing

/-! ## Instances of polymorphic procedures

A procedure's instance at type arguments has its body's types substituted
(`Procedure.instantiateTypes`). Inserting the checks of loops commutes with that substitution
(`BlockRel.mapStmtsTys_subst`). -/

section Instances

open Lambda

/-- Substituting types in the checked form of a loop substitutes them in its guard, measure,
    invariants and body. -/
private theorem mapStmtsTys_invChecked (S : Subst) (n : String) (g : ExprOrNondet Expression)
    (m : Option Expression.Expr) (inv : List (String × Expression.Expr)) (body : List Statement)
    (md : MetaData Expression) :
    mapStmtsTys (LMonoTy.subst S) (Stmt.invChecked mp (C := Command) n g m inv body md) =
      Stmt.invChecked mp n (g.map (mapExprTys (LMonoTy.subst S)))
        (m.map (mapExprTys (LMonoTy.subst S)))
        (inv.map fun (l, e) => (l, mapExprTys (LMonoTy.subst S) e))
        (mapStmtsTys (LMonoTy.subst S) body) md := by
  have hasrt : ∀ (L : Nat → String → String) (M : Nat → String → MetaData Expression) i l e,
      mapStmtTys (LMonoTy.subst S) (Stmt.cmd (HasPassiveCmds.check (L i l) e (M i l))) =
        Stmt.cmd (HasPassiveCmds.check (L i l) (mapExprTys (LMonoTy.subst S) e) (M i l)) :=
    fun _ _ _ _ _ => by simp only [mapStmtTys_cmd, HasPassiveCmds.check, mapCmdTys_check]
  have hasm : ∀ (L : Nat → String → String) (M : Nat → String → MetaData Expression) i l e,
      mapStmtTys (LMonoTy.subst S) (Stmt.cmd (HasPassiveCmds.assume (L i l) e (M i l))) =
        Stmt.cmd (HasPassiveCmds.assume (L i l) (mapExprTys (LMonoTy.subst S) e) (M i l)) :=
    fun _ _ _ _ _ => by simp only [mapStmtTys_cmd, HasPassiveCmds.assume, mapCmdTys_assume]
  have hint : mapLTyTys (LMonoTy.subst S) (HasInt.intTy (P := Expression)) =
      HasInt.intTy (P := Expression) := by
    simp only [HasInt.intTy, mapLTyTys]
    exact congrArg _ (LMonoTy.subst_int S)
  have hzero : mapExprTys (LMonoTy.subst S) (HasInt.zero (P := Expression)) =
      HasInt.zero (P := Expression) := by
    simp [HasInt.zero, Lambda.LExpr.intConst, mapExprTys]
  simp only [Stmt.invChecked, entryAsserts, entryAssumes, exitAssumes, loopBody, midAssumes,
    maintainAsserts, mapStmtsTys_append,
    mapStmtsTys_mapIdx _ _ _ (hasrt (fun i l => entryAssertLabel n i l) fun i _ =>
      (md.invariantMd i).markGenerated generatedMark),
    mapStmtsTys_mapIdx _ _ _ (hasm (fun i l => entryAssumeLabel n i l) fun i l =>
      assumeMd n i l md false),
    mapStmtsTys_mapIdx _ _ _ (hasm (fun i l => midAssumeLabel n i l) fun i l =>
      assumeMd n i l md true),
    mapStmtsTys_mapIdx _ _ _ (hasrt (fun i l => maintainAssertLabel n i l) fun i _ =>
      (md.invariantMd i).markGenerated generatedMark),
    mapStmtsTys_mapIdx _ _ _ (hasm (fun i l => exitAssumeLabel n i l) fun i l =>
      assumeMd n i l md true),
    mapStmtsTys_cons, mapStmtsTys_nil, mapStmtTys_loop, Option.map_none, List.map_nil]
  cases g <;> cases m <;>
    simp only [measurePre, measurePost, ExprOrNondet.map, Option.map_some, Option.map_none,
      mapStmtsTys_cons, mapStmtsTys_nil, mapStmtTys_cmd, HasInit.init,
      HasPassiveCmds.check, HasPassiveCmds.assume, mapCmdTys_init, mapCmdTys_check,
      mapCmdTys_assume, hint, Core.mapExprTys_subst_lt, Core.mapExprTys_subst_mkTypedFvar_int,
      Core.mapExprTys_subst_not, hzero, List.append_nil]

mutual
/-- Substituting types keeps a statement related to its checked output. -/
theorem _root_.Imperative.InsertLoopInvAsserts.StmtRel.mapStmtTys_subst (S : Subst)
    {E : List Expression.Ident} {s : Statement} {ss : List Statement} (h : StmtRel mp E s ss) :
    StmtRel mp E (mapStmtTys (LMonoTy.subst S) s) (mapStmtsTys (LMonoTy.subst S) ss) := by
  match h with
  | .cmd => rw [mapStmtTys_cmd, mapStmtsTys_cons, mapStmtsTys_nil, mapStmtTys_cmd]; exact .cmd
  | .exit => rw [mapStmtsTys_cons, mapStmtsTys_nil, mapStmtTys_exit]; exact .exit
  | .block hb =>
    rw [mapStmtsTys_cons, mapStmtsTys_nil, mapStmtTys_block, mapStmtTys_block]
    exact .block (hb.mapStmtsTys_subst S)
  | .ite ht he =>
    rw [mapStmtsTys_cons, mapStmtsTys_nil, mapStmtTys_ite, mapStmtTys_ite]
    exact .ite (ht.mapStmtsTys_subst S) (he.mapStmtsTys_subst S)
  | .loopBare hb =>
    rw [mapStmtsTys_cons, mapStmtsTys_nil, mapStmtTys_loop, mapStmtTys_loop]
    exact .loopBare (hb.mapStmtsTys_subst S)
  | .loop (m := m) n hfresh hb =>
    rw [mapStmtTys_loop, mapStmtsTys_invChecked]
    have hmv : measureVars mp (P := Expression) n (m.map (mapExprTys (LMonoTy.subst S))) =
        measureVars mp n m := by cases m <;> rfl
    exact .loop n (hmv ▸ hfresh) (hmv ▸ hb.mapStmtsTys_subst S)

/-- Substituting types keeps a list related to its checked output. -/
theorem _root_.Imperative.InsertLoopInvAsserts.BlockRel.mapStmtsTys_subst (S : Subst)
    {E : List Expression.Ident} {ss ss' : List Statement} (h : BlockRel mp E ss ss') :
    BlockRel mp E (mapStmtsTys (LMonoTy.subst S) ss) (mapStmtsTys (LMonoTy.subst S) ss') := by
  match h with
  | .nil => rw [mapStmtsTys_nil]; exact .nil
  | .cons hs hr =>
    rw [mapStmtsTys_cons, mapStmtsTys_append]
    exact .cons (hs.mapStmtTys_subst S) (hr.mapStmtsTys_subst S)
end

end Instances

end -- public section

end Core.InsertLoopInvAsserts
