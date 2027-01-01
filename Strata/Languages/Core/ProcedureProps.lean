/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Procedure
public import Strata.DL.Imperative.StmtCFGCallSemantics
public import Strata.Languages.Core.StatementSemantics
import Strata.DL.Imperative.StmtCFGCallSemanticsProps
import all Strata.Languages.Core.Procedure
import all Strata.Languages.Core.StatementSemanticsProps
import Strata.Languages.Core.StatementProps
import Strata.DL.Lambda.LTyUnifyProps
import Strata.Util.ListUtilsProps
import Strata.Languages.Core.CallWFProps
public import Strata.Languages.Core.CallWF
public import Strata.Languages.Core.WF
import all Strata.Languages.Core.CallWF
import Strata.Util.OrderedSetProps
import Strata.DL.Imperative.MetaDataProps
import Strata.DL.Imperative.BasicBlockProps
import Strata.Util.ListMapProps
import Strata.Languages.Core.StatementProps
import Strata.DL.Lambda.LExprWFProps
import Strata.Languages.Core.FactoryOpsEvalProps.IntEvalProps
import Strata.DL.Lambda.LTyUnifyProps

/-! # Properties of Core procedures

Key results:

- `Procedure.mapExprs_id` — `Procedure.mapExprs` with the identity is the
  identity (the procedure-level analog of `Statements.mapExprs_id`).
- `Procedure.Spec.mem_getCheckExprs`, `Procedure.Spec.mem_getDefaultCheckExprs` — the
  expressions `Procedure.Spec.getCheckExprs` lists are those of the clauses, and the ones
  `Procedure.Spec.getDefaultCheckExprs` lists are those of the clauses that are not `free`.
- `Procedure.Header.keys_getInoutParams`, `Procedure.Header.keys_getOutputOnlyParams` —
  the keys of Core's inout and output-only formals are the generic
  `Calls.inoutParams` / `Calls.outputOnlyParams`.
- `Procedure.withOldSnapshots_inoutParams_eq` — saving `old` copies of the in-out parameters
  leaves every input and output slot unchanged.
- `Procedure.renameTypeArgs_names` — renaming type parameters keeps a
  procedure's name and parameter names.
- `DetCFG.CmdsRel.flatMap_eq` — control-flow graphs whose commands correspond one to one agree
  on every per-command list, such as the variables the commands modify or define.
- `DetCFG.BlocksRel.lookup` — graphs with related blocks have, at each label, related commands,
  transfers and metadata.
- `DetCFG.mapCmdsGuards_targets` — mapping a control-flow graph's commands and guards keeps
  each block's label and branch targets; `DetCFG.lookup_mapCmdsGuards` — its block at a label is
  the map of the original's.
- `Procedure.calledProcedureNames_eraseAnnots` — erasing a procedure's annotations keeps the
  procedures it calls.
- `DetCFG.mapCmdsGuards_calledProcedureNames` — mapping its commands by a map that keeps each
  command's callees keeps the procedures the graph calls.
- `DetCFG.mapCmdsGuards_eq_of_blocksRel` — control-flow graphs with related blocks agree after
  mapping their commands, guards and block metadata expressions by functions that identify
  related ones.
- `Procedure.oldAliases_mem` — every alias `(old x, x)` has `x` among the parameters.
- `instantiateTypes_noCalls` — instantiating a call-free procedure keeps it call-free.
- `Procedure.instantiateTypes_of_typeArgs_nil` — a monomorphic procedure's only instance is
  itself, at `[]`, and `Procedure.instantiateTypes_of_typeArgs_singleton` (with
  `_singleton_inv`) gives the instances of a procedure with one type parameter, and
  `Procedure.instantiateTypes_of_typeArgs_pair` (with `_pair_inv`) those of a procedure with
  two;
  `Procedure.instantiateTypes_own_typeArgs` gives a
  procedure's instance at its own type parameters, the procedure without them
  (`Procedure.mapTys_id`); `Procedure.forall_instance_of_typeArgs_nil`,
  `Procedure.forall_instance_of_typeArgs_singleton` and `_pair` turn a property of the procedure
  into one of all its instances, `Procedure.typeInstantiatedCallee_of_typeArgs_nil`,
  `Procedure.typeInstantiatedCallee_of_typeArgs_singleton` and `_pair` give the procedure a call
  to it runs,
  and `Procedure.forall_typeInstantiatedCallee_of_typeArgs_nil` does
  the same for every procedure of a table without polymorphic procedures.
  `Procedure.typeInstantiatedCallee_eq_some_iff` says a call runs an instance of the procedure,
  `Procedure.instantiateTypes_spec` gives the formals and body of an instance as those of the
  procedure under a substitution of monotypes for its type parameters, and
  `Procedure.instantiateTypes_keys` says an instance keeps the names of the formals.
  `Procedure.instantiateTypes_abstract_formalTypes`: the instance, with an abstract body, at
  the images of the type parameters under a substitution exists and has the formal types under
  it, when the type parameters are distinct and cover the formals' type variables.
  `Procedure.instantiateTypes_exists`: a procedure whose declarations are at monotypes has an
  instance at any monotype arguments.
- The callee's entry frame of a call: `callEntry_frame` (its parts), `callEntry_input_slot` (an
  input formal holds the value of the argument's expression, `Transform.typedInputArgExpr`) and
  `Transform.typedInputExprs_getElem?`, `Transform.typedInputArgExpr_fvars`;
  `callEntry_output_slot` (an output formal holds the value of the result variable at its
  position) and `typedInputExprs_length` (one input expression per input formal).
  `CallEntry.domIn_entryScope`: the frame binds only the callee's entry scope, whose members
  `Procedure.mem_entryScope_of_input`, `Procedure.mem_entryScope_of_output` and
  `Procedure.mkOld_mem_entryScope` name, and which depends only on the header
  (`Procedure.entryScope_of_header_eq`, `Procedure.entryScope_eq_of_keys`), and which an
  instance of the procedure keeps (`Procedure.entryScope_of_instantiateTypes`).
- `Procedure.Spec.updateCheckExprs_map` — replacing the expressions of checks by their images.
-/

public section

namespace Core

open Lambda

/-- The keys of Core's inout formals are the generic `Calls.inoutParams`. -/
theorem Procedure.Header.keys_getInoutParams (h : Procedure.Header) :
    ListMap.keys h.getInoutParams = Imperative.Calls.inoutParams (P := Expression) h :=
  listMap_keys_filter _ _

/-- A name is an in-out parameter exactly when it is both an input and an output. -/
theorem Procedure.Header.mem_keys_getInoutParams (h : Procedure.Header) (g : CoreIdent) :
    g ∈ h.getInoutParams.keys ↔ g ∈ h.inputs.keys ∧ g ∈ h.outputs.keys := by
  unfold Procedure.Header.getInoutParams Core.getInoutParams
  rw [listMap_keys_filter _ h.inputs]
  simp only [List.mem_filter, List.contains_iff_mem]

/-- No input or output of a header whose `old` names are fresh is the `old` name of one of its
    in-out parameters. -/
theorem Procedure.Header.oldNamesFresh.inout {h : Procedure.Header} (hf : h.oldNamesFresh) :
    ∀ g ∈ h.getInoutParams.keys, CoreIdent.mkOld g.name ∉ h.inputs.keys ++ h.outputs.keys :=
  fun g hg => hf g ((Procedure.Header.mem_keys_getInoutParams h g).1 hg).1

/-- Saving `old` copies of the in-out parameters of a procedure whose inputs and outputs are not
    named like such copies leaves every input and output slot unchanged. -/
theorem Procedure.withOldSnapshots_inoutParams_eq {p : Procedure}
    {σ : Imperative.SemanticStore Expression} {z : Expression.Ident}
    (hold : p.header.oldNamesFresh)
    (hz : z ∈ p.header.inputs.keys ++ p.header.outputs.keys) :
    Imperative.Calls.withOldSnapshots (P := Expression)
        (Imperative.Calls.inoutParams (P := Expression) p.header) σ z = σ z := by
  apply Imperative.Calls.withOldSnapshots_eq
  intro g hg hgz
  have hg1 : g ∈ p.header.getInoutParams.keys := by
    rw [Procedure.Header.keys_getInoutParams]
    exact hg
  refine hold.inout g hg1 ?_
  have hgz' : CoreIdent.mkOld g.name = z := hgz
  rw [hgz']
  exact hz

/-- A procedure's entry scope lists its inputs, its outputs, then `old x` for each in-out
    parameter `x`. -/
theorem Procedure.entryScope_eq (p : Procedure) :
    p.entryScope = p.header.inputs.keys ++ p.header.outputs.keys ++
      p.header.getInoutParams.keys.map (fun y => CoreIdent.mkOld y.name) := by
  simp only [Procedure.entryScope, Procedure.paramTys, List.map_append, ListMap.keys_eq_map_fst]
  congr 1
  · exact List.map_map.trans List.map_append
  · exact List.map_map.trans
      (List.map_map (g := fun y : CoreIdent => CoreIdent.mkOld y.name) (f := Prod.fst)).symm

/-- A name is in a procedure's entry scope exactly when it is a parameter, or `old x` for an
    in-out parameter `x`. -/
theorem Procedure.mem_entryScope (proc : Procedure) (x : CoreIdent) :
    x ∈ proc.entryScope ↔ (x ∈ proc.header.inputs.keys ∨ x ∈ proc.header.outputs.keys) ∨
      ∃ y, (y ∈ proc.header.inputs.keys ∧ y ∈ proc.header.outputs.keys) ∧
        x = CoreIdent.mkOld y.name := by
  rw [Procedure.entryScope_eq, List.mem_append, List.mem_append, List.mem_map]
  simp only [Procedure.Header.mem_keys_getInoutParams, eq_comm (a := x)]

/-- Procedures with the same header have the same entry scope. -/
theorem Procedure.entryScope_of_header_eq {p q : Procedure} (h : p.header = q.header) :
    p.entryScope = q.entryScope := by
  simp [Procedure.entryScope, Procedure.paramTys, h]

/-- Procedures whose inputs, outputs and in-out parameters have the same names have the same
    entry scope. -/
theorem Procedure.entryScope_eq_of_keys {p q : Procedure}
    (hi : ListMap.keys p.header.inputs = ListMap.keys q.header.inputs)
    (ho : ListMap.keys p.header.outputs = ListMap.keys q.header.outputs)
    (hio : ListMap.keys p.header.getInoutParams = ListMap.keys q.header.getInoutParams) :
    p.entryScope = q.entryScope := by
  rw [Procedure.entryScope_eq, Procedure.entryScope_eq, hi, ho, hio]

/-- An input of a procedure is in its entry scope. -/
theorem Procedure.mem_entryScope_of_input {p : Procedure} {x : Expression.Ident}
    (h : x ∈ ListMap.keys p.header.inputs) : x ∈ p.entryScope :=
  (Procedure.mem_entryScope _ _).2 (.inl (.inl h))

/-- An output of a procedure is in its entry scope. -/
theorem Procedure.mem_entryScope_of_output {p : Procedure} {x : Expression.Ident}
    (h : x ∈ ListMap.keys p.header.outputs) : x ∈ p.entryScope :=
  (Procedure.mem_entryScope _ _).2 (.inl (.inr h))

/-- The `old` copy of an in-out parameter of a procedure is in its entry scope. -/
theorem Procedure.mkOld_mem_entryScope {p : Procedure} {x : Expression.Ident}
    (h : x ∈ ListMap.keys p.header.getInoutParams) : CoreIdent.mkOld x.name ∈ p.entryScope :=
  (Procedure.mem_entryScope _ _).2
    (.inr ⟨x, (Procedure.Header.mem_keys_getInoutParams _ x).1 h, rfl⟩)

/-- The keys of Core's output-only formals are the generic `Calls.outputOnlyParams`. -/
theorem Procedure.Header.keys_getOutputOnlyParams (h : Procedure.Header) :
    ListMap.keys h.getOutputOnlyParams = Imperative.Calls.outputOnlyParams (P := Expression) h :=
  listMap_keys_filter (fun _ => !_) _

/-- Renaming type parameters keeps a procedure's name and parameter names. -/
theorem Procedure.renameTypeArgs_names (proc : Procedure) (ren : List (String × String)) :
    (proc.renameTypeArgs ren).header.name = proc.header.name ∧
    (proc.renameTypeArgs ren).header.inputs.keys = proc.header.inputs.keys ∧
    (proc.renameTypeArgs ren).header.outputs.keys = proc.header.outputs.keys :=
  ⟨rfl, ListMap.keys_map_values _ _, ListMap.keys_map_values _ _⟩

/-- `Procedure.mapExprs` with the identity is the identity. -/
theorem Procedure.mapExprs_id (p : Procedure) : Procedure.mapExprs id p = p := by
  have hmap : ∀ (lm : ListMap CoreLabel Procedure.Check),
      lm.map (fun (l, c) => (l, { c with expr := id c.expr })) = lm := by
    intro lm
    have : ∀ x : CoreLabel × Procedure.Check,
        (fun (l, c) => (l, { c with expr := id c.expr })) x = x := by
      rintro ⟨l, c⟩; rfl
    exact (List.map_congr_left (fun x _ => this x)).trans (List.map_id lm)
  cases p with
  | mk header spec body =>
    cases spec with
    | mk pre post =>
      simp only [Procedure.mapExprs, hmap]
      cases body with
      | structured ss =>
        simp only [Imperative.Procedure.mk.injEq, Imperative.Body.structured.injEq, true_and,
            and_true]
        exact Statements.mapExprs_id ss
      | cfg c => rfl
      | abstract => rfl

/-- The expressions `Procedure.Spec.getCheckExprs` lists are the expressions of the clauses. -/
theorem Procedure.Spec.mem_getCheckExprs {conds : ListMap CoreLabel Procedure.Check}
    {e : Expression.Expr} :
    e ∈ Procedure.Spec.getCheckExprs conds ↔
      ∃ label check, (label, check) ∈ conds.toList ∧ check.expr = e := by
  unfold Procedure.Spec.getCheckExprs
  rw [ListMap.values_eq_map_snd]
  constructor
  · intro h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    obtain ⟨⟨l, c'⟩, hm, rfl⟩ := List.mem_map.mp hc
    exact ⟨l, c', hm, rfl⟩
  · rintro ⟨l, c, hm, rfl⟩
    exact List.mem_map.mpr ⟨c, List.mem_map.mpr ⟨(l, c), hm, rfl⟩, rfl⟩

/-- The expressions `Procedure.Spec.getDefaultCheckExprs` lists are the expressions of the
    clauses that are not `free`. -/
theorem Procedure.Spec.mem_getDefaultCheckExprs {conds : ListMap CoreLabel Procedure.Check}
    {e : Expression.Expr} :
    e ∈ Procedure.Spec.getDefaultCheckExprs conds ↔
      ∃ label check, (label, check) ∈ conds.toList ∧
        check.attr = Procedure.CheckAttr.Default ∧ check.expr = e := by
  unfold Procedure.Spec.getDefaultCheckExprs
  rw [ListMap.values_eq_map_snd]
  constructor
  · intro h
    obtain ⟨c, hc, hsome⟩ := List.mem_filterMap.mp h
    obtain ⟨⟨l, c'⟩, hm, rfl⟩ := List.mem_map.mp hc
    split at hsome
    · next hattr => exact ⟨l, c', hm, hattr, Option.some.inj hsome⟩
    · cases hsome
  · rintro ⟨l, c, hm, hattr, rfl⟩
    exact List.mem_filterMap.mpr ⟨c, List.mem_map.mpr ⟨(l, c), hm, rfl⟩, by simp [hattr]⟩

/-- A structured body calls exactly the procedures called by its statements. -/
@[simp] theorem Procedure.Body.calledProcedureNames_structured (ss : Statements) :
    Procedure.Body.calledProcedureNames (.structured ss opq)
      = Statements.calledProcedureNames ss := by
  rw [Procedure.Body.calledProcedureNames]

/-- A control-flow-graph body calls the procedures its blocks' commands call. -/
@[simp] theorem Procedure.Body.calledProcedureNames_cfg (g : DetCFG) :
    Procedure.Body.calledProcedureNames (.cfg g opq) =
      g.blocks.flatMap fun lb => lb.2.cmds.flatMap CmdExt.calledProcedureNames := by
  rw [Procedure.Body.calledProcedureNames]

/-- Mapping a control-flow graph's commands by a map that keeps each command's callees keeps
    the procedures the graph calls. -/
theorem DetCFG.mapCmdsGuards_calledProcedureNames (g : DetCFG) (fc : Command → Command)
    (fe : Expression.Expr → Expression.Expr)
    (hfc : ∀ c, CmdExt.calledProcedureNames (fc c) = CmdExt.calledProcedureNames c) :
    (DetCFG.mapCmdsGuards g fc fe).blocks.flatMap
        (fun lb => lb.2.cmds.flatMap CmdExt.calledProcedureNames) =
      g.blocks.flatMap fun lb => lb.2.cmds.flatMap CmdExt.calledProcedureNames := by
  simp only [DetCFG.mapCmdsGuards, List.flatMap_map, hfc]

/-- Mapping the commands, guards and block metadata of a control-flow graph keeps each block's
    label and branch targets. -/
theorem DetCFG.mapCmdsGuards_targets (g : DetCFG) (fc : Command → Command)
    (fe : Expression.Expr → Expression.Expr) :
    (DetCFG.mapCmdsGuards g fc fe).blocks.map (fun lb => (lb.1, lb.2.transfer.targets)) =
      g.blocks.map fun lb => (lb.1, lb.2.transfer.targets) := by
  simp only [DetCFG.mapCmdsGuards, List.map_map]
  exact List.map_congr_left fun ⟨l, b⟩ _ => by simp

/-- The block a graph with its commands, guards and metadata mapped has at a label is the map of
    the original's block there. -/
theorem DetCFG.lookup_mapCmdsGuards (g : DetCFG) (fc : Command → Command)
    (fe : Expression.Expr → Expression.Expr) (t : String) :
    (DetCFG.mapCmdsGuards g fc fe).blocks.lookup t = (g.blocks.lookup t).map fun blk =>
      { blk with cmds := blk.cmds.map fc, md := blk.md.mapExprs fe,
                 transfer := blk.transfer.mapGuard fe } := by
  show List.lookup t (g.blocks.map fun p =>
    (p.1, { p.2 with cmds := p.2.cmds.map fc, md := p.2.md.mapExprs fe,
                     transfer := p.2.transfer.mapGuard fe })) = _
  exact List.lookup_map_snd_map (fun _ (blk : Imperative.BasicBlock String Command Expression) =>
    { blk with cmds := blk.cmds.map fc, md := blk.md.mapExprs fe,
               transfer := blk.transfer.mapGuard fe }) t g.blocks

/-- A block of a graph with its commands, guards and metadata mapped declares the locals the
    original's block with the same label declares, when the command map keeps the variables each
    command defines. -/
theorem DetCFG.lookup_mapCmdsGuards_initVars {g : DetCFG} {fc : Command → Command}
    {fe : Expression.Expr → Expression.Expr}
    (h : ∀ c, Command.definedVars (fc c) = Command.definedVars c) :
    ∀ t b', (DetCFG.mapCmdsGuards g fc fe).blocks.lookup t = some b' →
      ∃ b, g.blocks.lookup t = some b ∧ WF.blockInitVars b' = WF.blockInitVars b := by
  intro t b' hb'
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ((DetCFG.lookup_mapCmdsGuards g fc fe t) ▸ hb')
  exact ⟨b, hb, by simp only [WF.blockInitVars, List.flatMap_map, h]⟩

/-- A graph with its commands, guards and metadata mapped has a block at each label the original
    has one at. -/
theorem DetCFG.lookup_mapCmdsGuards_isSome {g : DetCFG} {fc : Command → Command}
    {fe : Expression.Expr → Expression.Expr} {t : String}
    {b : Imperative.BasicBlock String Command Expression}
    (hb : g.blocks.lookup t = some b) :
    ∃ b', (DetCFG.mapCmdsGuards g fc fe).blocks.lookup t = some b' :=
  ⟨_, by rw [DetCFG.lookup_mapCmdsGuards, hb]; rfl⟩

/-- Erasing a procedure's annotations keeps the procedures it calls. -/
theorem Procedure.calledProcedureNames_eraseAnnots (q : Procedure) :
    q.eraseAnnots.calledProcedureNames = q.calledProcedureNames := by
  rcases q with ⟨h, sp, b⟩
  cases b <;> simp only [Procedure.eraseAnnots, Procedure.calledProcedureNames,
    Procedure.Body.calledProcedureNames, DetCFG.eraseAnnots]
  · exact Statements.calledProcedureNames_eraseAnnots _
  · exact DetCFG.mapCmdsGuards_calledProcedureNames _ _ _ Command.calledProcedureNames_eraseAnnots

/-- A procedure's callees are exactly the callees of its body. -/
@[simp] theorem Procedure.calledProcedureNames_eq_body (p : Procedure) :
    Procedure.calledProcedureNames p = Procedure.Body.calledProcedureNames p.body := by
  rw [Procedure.calledProcedureNames]

/-! ### Control-flow graphs with corresponding commands -/

/-- `c'` has the blocks of `c` with the same labels in the same order, and each command of `c'`
    is related by `R` to the command of `c` at the same position. -/
def DetCFG.CmdsRel (R : Command → Command → Prop) (c c' : DetCFG) : Prop :=
  List.Rel₂ (fun lb lb' => lb.1 = lb'.1 ∧ List.Rel₂ R lb.2.cmds lb'.2.cmds) c.blocks c'.blocks

/-- Two block transfers branch or finish alike: the same targets and metadata, and guards related
    by `G`. -/
def DetCFG.TransferRel (G : Expression.Expr → Expression.Expr → Prop) :
    Imperative.TransferCmd String Expression → Imperative.TransferCmd String Expression →
    Prop
  | .condGoto p lt lf md, .condGoto p' lt' lf' md' => G p p' ∧ lt = lt' ∧ lf = lf' ∧ md = md'
  | .finish md, .finish md' => md = md'
  | .nondetGoto lt lf md, .nondetGoto lt' lf' md' => lt = lt' ∧ lf = lf' ∧ md = md'
  | _, _ => False

/-- Transfers that branch or finish alike have the same targets. -/
theorem DetCFG.TransferRel.targets_eq {G : Expression.Expr → Expression.Expr → Prop} :
    ∀ {t t' : Imperative.TransferCmd String Expression}, DetCFG.TransferRel G t t' →
      t.targets = t'.targets
  | .condGoto _ _ _ _, .condGoto _ _ _ _, ⟨_, rfl, rfl, _⟩ => rfl
  | .finish _, .finish _, _ => rfl
  | .nondetGoto _ _ _, .nondetGoto _ _ _, ⟨rfl, rfl, _⟩ => rfl
  | .condGoto _ _ _ _, .finish _, h | .condGoto _ _ _ _, .nondetGoto _ _ _, h
  | .finish _, .condGoto _ _ _ _, h | .finish _, .nondetGoto _ _ _, h
  | .nondetGoto _ _ _, .condGoto _ _ _ _, h | .nondetGoto _ _ _, .finish _, h => h.elim

/-- `c'` has the blocks of `c` with the same labels in the same order and the same entry; each
    command of `c'` is related by `R` to the command of `c` at the same position, each transfer
    by `G` on its guard, and each block's metadata by `G` on its expressions. -/
def DetCFG.BlocksRel (R : Command → Command → Prop)
    (G : Expression.Expr → Expression.Expr → Prop) (c c' : DetCFG) : Prop :=
  c'.entry = c.entry ∧
  List.Rel₂ (fun lb lb' => lb.1 = lb'.1 ∧ List.Rel₂ R lb.2.cmds lb'.2.cmds ∧
    DetCFG.TransferRel G lb.2.transfer lb'.2.transfer ∧ Imperative.MetaData.Rel G lb.2.md lb'.2.md)
    c.blocks c'.blocks

/-- Control-flow graphs whose blocks are related by `BlocksRel` agree after mapping their
    commands by `fc` and their guards and block metadata expressions by `fe`, when `fc`
    identifies related commands and `fe` identifies related expressions. -/
theorem DetCFG.mapCmdsGuards_eq_of_blocksRel {R : Command → Command → Prop}
    {G : Expression.Expr → Expression.Expr → Prop} {c c' : DetCFG}
    (fc : Command → Command) (fe : Expression.Expr → Expression.Expr)
    (hR : ∀ x y, R x y → fc y = fc x) (hG : ∀ p q, G p q → fe q = fe p)
    (h : DetCFG.BlocksRel R G c c') :
    DetCFG.mapCmdsGuards c' fc fe = DetCFG.mapCmdsGuards c fc fe := by
  obtain ⟨hentry, hblocks⟩ := h
  simp only [DetCFG.mapCmdsGuards, hentry]
  congr 1
  refine (List.Rel₂.map_eq ?_ hblocks).symm
  intro lb lb' hq
  rcases lb with ⟨l, ⟨cs, tr, bmd⟩⟩
  rcases lb' with ⟨l', ⟨cs', tr', bmd'⟩⟩
  obtain ⟨hl, hcs, htr, hmd⟩ := hq
  simp only at hl hcs htr hmd
  have hmdEq : bmd'.mapExprs fe = bmd.mapExprs fe :=
    Imperative.MetaData.mapExprs_eq_of_rel fe hG hmd
  have hcmds : cs.map fc = cs'.map fc :=
    List.Rel₂.map_eq (fun _ _ hxy => (hR _ _ hxy).symm) hcs
  subst hl
  cases tr with
  | condGoto p lt lf md =>
    cases tr' with
    | condGoto p' lt' lf' md' =>
      obtain ⟨hguard, rfl, rfl, rfl⟩ := htr
      simp only [hcmds, Imperative.TransferCmd.mapGuard_condGoto, hG p p' hguard, hmdEq]
    | finish md' => exact htr.elim
    | nondetGoto _ _ _ => exact htr.elim
  | finish md =>
    cases tr' with
    | condGoto p' lt' lf' md' => exact htr.elim
    | finish md' =>
      simp only [DetCFG.TransferRel] at htr
      subst htr
      simp only [hcmds, Imperative.TransferCmd.mapGuard_finish, hmdEq]
    | nondetGoto _ _ _ => exact htr.elim
  | nondetGoto lt lf md =>
    cases tr' with
    | condGoto _ _ _ _ => exact htr.elim
    | finish _ => exact htr.elim
    | nondetGoto lt' lf' md' =>
      obtain ⟨rfl, rfl, rfl⟩ := htr
      simp only [hcmds, Imperative.TransferCmd.mapGuard_nondetGoto, hmdEq]

/-- Mapping the commands and branch guards of a control-flow graph relates each command to its
    image. -/
theorem DetCFG.cmdsRel_mapCmdsGuards (c : DetCFG) (fc : Command → Command)
    (fe : Expression.Expr → Expression.Expr) :
    DetCFG.CmdsRel (fun x y => y = fc x) c (DetCFG.mapCmdsGuards c fc fe) := by
  unfold DetCFG.CmdsRel DetCFG.mapCmdsGuards
  refine List.Rel₂.map_right _ ?_ (List.Rel₂.refl (R := Eq) (fun _ => rfl) c.blocks)
  intro lb lb' heq
  subst heq
  exact ⟨rfl, List.Rel₂.map_right (R := Eq) (S := fun x y => y = fc x) fc
    (fun _ _ hab => congrArg fc hab.symm) (List.Rel₂.refl (R := Eq) (fun _ => rfl) _)⟩

/-- Mapping functions that fix every command and every guard over a control-flow graph changes
    nothing. -/
theorem DetCFG.mapCmdsGuards_id {fc : Command → Command}
    {fe : Expression.Expr → Expression.Expr} (hfc : ∀ c, fc c = c) (hfe : ∀ e, fe e = e)
    (c : DetCFG) : DetCFG.mapCmdsGuards c fc fe = c := by
  obtain ⟨entry, blocks⟩ := c
  simp only [DetCFG.mapCmdsGuards]
  congr 1
  refine List.map_id'' (fun x => ?_) blocks
  obtain ⟨l, ⟨cmds, tr, md⟩⟩ := x
  have hcmds : cmds.map fc = cmds := List.map_id'' hfc cmds
  have hmd : md.mapExprs fe = md := by
    rw [show fe = id from funext hfe]; exact Imperative.MetaData.mapExprs_id md
  cases tr <;> simp only [hcmds, Imperative.TransferCmd.mapGuard_condGoto,
    Imperative.TransferCmd.mapGuard_finish,
      Imperative.TransferCmd.mapGuard_nondetGoto, hfe, hmd]

/-- A command relation that implies another lifts to control-flow graphs. -/
theorem DetCFG.CmdsRel.imp {R S : Command → Command → Prop} (hRS : ∀ x y, R x y → S x y)
    {c c' : DetCFG} (h : DetCFG.CmdsRel R c c') : DetCFG.CmdsRel S c c' :=
  List.Rel₂.imp (fun _ _ hlb => ⟨hlb.1, List.Rel₂.imp hRS hlb.2⟩) h

/-- Command correspondences between control-flow graphs compose. -/
theorem DetCFG.CmdsRel.comp {R S : Command → Command → Prop} {c₁ c₂ c₃ : DetCFG}
    (h₁₂ : DetCFG.CmdsRel R c₁ c₂) (h₂₃ : DetCFG.CmdsRel S c₂ c₃) :
    DetCFG.CmdsRel (fun x z => ∃ y, R x y ∧ S y z) c₁ c₃ :=
  List.Rel₂.imp (fun _ _ ⟨_, ⟨hl₁, hc₁⟩, ⟨hl₂, hc₂⟩⟩ => ⟨hl₁.trans hl₂, List.Rel₂.comp hc₁ hc₂⟩)
    (List.Rel₂.comp h₁₂ h₂₃)

/-- Control-flow graphs whose commands correspond agree on a per-command list that corresponding
    commands agree on. -/
theorem DetCFG.CmdsRel.flatMap_eq {α : Type} {R : Command → Command → Prop} {c c' : DetCFG}
    (f : Command → List α) (hf : ∀ x y, R x y → f y = f x) (h : DetCFG.CmdsRel R c c') :
    c'.blocks.flatMap (fun lb => lb.2.cmds.flatMap f)
      = c.blocks.flatMap (fun lb => lb.2.cmds.flatMap f) :=
  (List.Rel₂.flatMap_eq (fun _ _ hlb => (List.Rel₂.flatMap_eq
    (fun x y hxy => (hf x y hxy).symm) hlb.2)) h).symm

/-- Two block lists related entry by entry have, at each label of the second, a block of the first
    with related commands, transfer and metadata; and every label of the first is one of the
    second. -/
private theorem blocksRel_lookup_aux {Q : Command → Command → Prop}
    {G : Expression.Expr → Expression.Expr → Prop} :
    ∀ {bs bs' : List (String × Imperative.BasicBlock String Command Expression)},
      List.Rel₂ (fun lb lb' => lb.1 = lb'.1 ∧ List.Rel₂ Q lb.2.cmds lb'.2.cmds ∧
        DetCFG.TransferRel G lb.2.transfer lb'.2.transfer ∧
          Imperative.MetaData.Rel G lb.2.md lb'.2.md) bs bs' →
      ∀ t, ((∀ b', bs'.lookup t = some b' →
          ∃ b, bs.lookup t = some b ∧ List.Rel₂ Q b.cmds b'.cmds ∧
            DetCFG.TransferRel G b.transfer b'.transfer ∧ Imperative.MetaData.Rel G b.md b'.md) ∧
        ((bs.lookup t).isSome = true → (bs'.lookup t).isSome = true))
  | _, _, .nil, _ => ⟨fun _ h => by simp at h, fun h => by simp at h⟩
  | (l, b) :: bs, (l', b') :: bs', .cons ⟨hl, hcs, htr, hmd⟩ hrest, t => by
    simp only at hl
    subst hl
    obtain ⟨ih1, ih2⟩ := blocksRel_lookup_aux hrest t
    by_cases htl : t = l
    · subst htl
      simp only [List.lookup_cons_self, Option.some.injEq, Option.isSome_some, imp_self, and_true]
      intro b'' hb''
      subst hb''
      exact ⟨b, rfl, hcs, htr, hmd⟩
    · have hne : (t == l) = false := beq_false_of_ne htl
      simp only [List.lookup_cons, hne]
      exact ⟨ih1, ih2⟩

/-- Under `BlocksRel`, each block of the second graph has a block at the same label in the first
    with related commands, transfers and metadata, and each label of the first graph has a block
    in the second. -/
theorem DetCFG.BlocksRel.lookup {Q : Command → Command → Prop}
    {G : Expression.Expr → Expression.Expr → Prop} {c c' : DetCFG} (h : DetCFG.BlocksRel Q G c c')
    (t : String) :
    (∀ b', c'.blocks.lookup t = some b' →
        ∃ b, c.blocks.lookup t = some b ∧ List.Rel₂ Q b.cmds b'.cmds ∧
          DetCFG.TransferRel G b.transfer b'.transfer ∧ Imperative.MetaData.Rel G b.md b'.md) ∧
      ((c.blocks.lookup t).isSome = true → (c'.blocks.lookup t).isSome = true) :=
  blocksRel_lookup_aux h.2 t

/-- Every command of the second of two control-flow graphs with corresponding commands
    corresponds to a command of the first. -/
theorem DetCFG.CmdsRel.exists_of_mem {R : Command → Command → Prop} {c c' : DetCFG}
    (h : DetCFG.CmdsRel R c c') {lb' : String × Imperative.BasicBlock String Command Expression}
    (hlb : lb' ∈ c'.blocks) {y : Command} (hy : y ∈ lb'.2.cmds) : ∃ x, R x y := by
  obtain ⟨lb, -, -, hcmds⟩ := List.Rel₂.exists_of_mem_right h hlb
  obtain ⟨x, -, hxy⟩ := List.Rel₂.exists_of_mem_right hcmds hy
  exact ⟨x, hxy⟩

/-- Every alias `(old x, x)` of `p` has `x` among the parameters of `p`
    (`Procedure.entryParams`). -/
theorem Procedure.oldAliases_mem (p : Procedure) :
    ∀ q ∈ Procedure.oldAliases p, q.2 ∈ Procedure.entryParams p := fun _ hq => by
  obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.1 hq
  have hk := ((p.header.mem_keys_getInoutParams x).1
    (ListMap.keys_eq_map_fst _ ▸ List.mem_map_of_mem (f := Prod.fst) hx)).1
  obtain ⟨⟨y, ty⟩, hy, rfl⟩ := List.mem_map.1 (ListMap.keys_eq_map_fst _ ▸ hk)
  exact Strata.Util.OrderedSet.mem_eraseDups.2
    (List.mem_map.2 ⟨(y, ty), List.mem_append_left _ hy, rfl⟩)

/-- A procedure without type parameters has exactly one instance: itself, at `[]`. -/
theorem Procedure.instantiateTypes_of_typeArgs_nil {proc inst : Procedure}
    {tys : List Expression.Ty}
    (h : proc.header.typeArgs = []) :
    proc.instantiateTypes tys = some inst ↔ tys = [] ∧ inst = proc := by
  cases tys <;> simp [Procedure.instantiateTypes, h, eq_comm]

/-- Every instance of a procedure with one type parameter `a` is the procedure with some
    monotype `T` substituted for `a` throughout and no type parameters, at `[T]`. -/
theorem Procedure.instantiateTypes_of_typeArgs_singleton_inv {proc inst : Procedure}
    {a : Lambda.TyIdentifier} {tys : List Expression.Ty} (h : proc.header.typeArgs = [a])
    (hi : proc.instantiateTypes tys = some inst) :
    ∃ T, tys = [.forAll [] T] ∧
      inst = proc.mapTys (Lambda.LMonoTy.subst (Lambda.Subst.singleton a T)) [] := by
  have hS : ∀ T, Strata.Util.HMaps.ofScopes [[(a, T)]] = Lambda.Subst.singleton a T :=
    fun T => by
      simp [Strata.Util.HMaps.ofScopes, Strata.Util.HMap.ofList_singleton,
        Lambda.Subst.singleton]
  match tys, hi with
  | [], hi => simp [Procedure.instantiateTypes, h] at hi
  | [.forAll [] T], hi =>
    simp only [Procedure.instantiateTypes, h, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.length_cons, List.length_nil, Nat.zero_add, ne_eq, not_true_eq_false,
      Bool.not_eq_eq_eq_not, Bool.not_true, List.mapM_cons, Lambda.LTy.toMonoType?, List.mapM_nil,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some, List.zip_cons_cons,
      List.zip_nil_right, hS, Option.ite_none_left_eq_some, Bool.not_eq_false,
      Option.some.injEq] at hi
    exact ⟨T, rfl, hi.2.symm⟩
  | [.forAll (_ :: _) _], hi =>
    simp [Procedure.instantiateTypes, h, Lambda.LTy.toMonoType?] at hi
  | _ :: _ :: _, hi => simp [Procedure.instantiateTypes, h] at hi

/-- A procedure with one type parameter `a`, whose body declares variables only at monotypes,
    has an instance at each monotype `T` and no other: the procedure with `T` substituted for
    `a` throughout and no type parameters. -/
theorem Procedure.instantiateTypes_of_typeArgs_singleton {proc inst : Procedure}
    {a : Lambda.TyIdentifier} {tys : List Expression.Ty} (h : proc.header.typeArgs = [a])
    (hm : proc.initTypesMono = true) :
    proc.instantiateTypes tys = some inst ↔
      ∃ T, tys = [.forAll [] T] ∧
        inst = proc.mapTys (Lambda.LMonoTy.subst (Lambda.Subst.singleton a T)) [] := by
  have hS : ∀ T, Strata.Util.HMaps.ofScopes [[(a, T)]] = Lambda.Subst.singleton a T :=
    fun T => by
      simp [Strata.Util.HMaps.ofScopes, Strata.Util.HMap.ofList_singleton,
        Lambda.Subst.singleton]
  refine ⟨Procedure.instantiateTypes_of_typeArgs_singleton_inv h, ?_⟩
  rintro ⟨T, rfl, rfl⟩
  simp [Procedure.instantiateTypes, h, hm, Lambda.LTy.toMonoType?, hS]

/-- Every instance of a procedure with two type parameters `a` and `b` is the procedure with
    some monotypes `T₁` and `T₂` substituted for them throughout and no type parameters, at
    `[T₁, T₂]`. -/
theorem Procedure.instantiateTypes_of_typeArgs_pair_inv {proc inst : Procedure}
    {a b : Lambda.TyIdentifier} {tys : List Expression.Ty} (h : proc.header.typeArgs = [a, b])
    (hi : proc.instantiateTypes tys = some inst) :
    ∃ T₁ T₂, tys = [.forAll [] T₁, .forAll [] T₂] ∧
      inst = proc.mapTys
        (Lambda.LMonoTy.subst (Strata.Util.HMaps.ofScopes [[(a, T₁), (b, T₂)]])) [] := by
  match tys, hi with
  | [], hi => simp [Procedure.instantiateTypes, h] at hi
  | [_], hi => simp [Procedure.instantiateTypes, h] at hi
  | [.forAll [] T₁, .forAll [] T₂], hi =>
    simp only [Procedure.instantiateTypes, h, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.length_cons, List.length_nil, ne_eq, not_true_eq_false, List.mapM_cons,
      Lambda.LTy.toMonoType?, List.mapM_nil, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some, Option.map_some, List.zip_cons_cons, List.zip_nil_right,
      Option.ite_none_left_eq_some, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false,
      Option.some.injEq] at hi
    exact ⟨T₁, T₂, rfl, hi.2.symm⟩
  | [.forAll (_ :: _) _, _], hi =>
    simp [Procedure.instantiateTypes, h, Lambda.LTy.toMonoType?] at hi
  | [.forAll [] _, .forAll (_ :: _) _], hi =>
    simp [Procedure.instantiateTypes, h, Lambda.LTy.toMonoType?] at hi
  | _ :: _ :: _ :: _, hi => simp [Procedure.instantiateTypes, h] at hi

/-- A procedure with two type parameters `a` and `b`, whose body declares variables only at
    monotypes, has an instance at each pair of monotypes `T₁` and `T₂` and no other: the
    procedure with them substituted for `a` and `b` throughout and no type parameters. -/
theorem Procedure.instantiateTypes_of_typeArgs_pair {proc inst : Procedure}
    {a b : Lambda.TyIdentifier} {tys : List Expression.Ty} (h : proc.header.typeArgs = [a, b])
    (hm : proc.initTypesMono = true) :
    proc.instantiateTypes tys = some inst ↔
      ∃ T₁ T₂, tys = [.forAll [] T₁, .forAll [] T₂] ∧
        inst = proc.mapTys
          (Lambda.LMonoTy.subst (Strata.Util.HMaps.ofScopes [[(a, T₁), (b, T₂)]])) [] := by
  refine ⟨Procedure.instantiateTypes_of_typeArgs_pair_inv h, ?_⟩
  rintro ⟨T₁, T₂, rfl, rfl⟩
  simp [Procedure.instantiateTypes, h, hm, Lambda.LTy.toMonoType?]

/-- The keys of the inputs and outputs of an instance of a procedure are those of the
    procedure. -/
theorem Procedure.instantiateTypes_keys {proc inst : Procedure} {tys : List Expression.Ty}
    (h : proc.instantiateTypes tys = some inst) :
    inst.header.inputs.keys = proc.header.inputs.keys ∧
      inst.header.outputs.keys = proc.header.outputs.keys := by
  unfold Procedure.instantiateTypes at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨ms, -, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨ListMap.keys_map_values _ _, ListMap.keys_map_values _ _⟩

/-- An instance of a procedure has the procedure's entry scope. -/
theorem Procedure.entryScope_of_instantiateTypes {proc inst : Procedure}
    {tys : List Expression.Ty} (h : proc.instantiateTypes tys = some inst) :
    inst.entryScope = proc.entryScope := by
  obtain ⟨hin, hout⟩ := Procedure.instantiateTypes_keys h
  refine Procedure.entryScope_eq_of_keys hin hout ?_
  have hk : ∀ q : Procedure, ListMap.keys q.header.getInoutParams =
      (ListMap.keys q.header.inputs).filter fun x => (ListMap.keys q.header.outputs).contains x :=
    fun q => Procedure.Header.keys_getInoutParams q.header
  rw [hk, hk, hin, hout]

/-- No parameter of an instance of a procedure is the `old` name of one of its input or in-out
    parameters when none of the procedure's is. -/
theorem Procedure.instantiateTypes_oldNamesFresh {proc inst : Procedure}
    {tys : List Expression.Ty} (h : proc.instantiateTypes tys = some inst)
    (hold : proc.header.oldNamesFresh) : inst.header.oldNamesFresh := by
  obtain ⟨hin, hout⟩ := Procedure.instantiateTypes_keys h
  intro g hg
  rw [hin, hout]
  rw [hin] at hg
  exact hold g hg

/-- A procedure has an instance at `tys` only if it has no type parameters, or `tys` has as many
    types as the procedure has type parameters. -/
theorem Procedure.instantiateTypes_length {proc inst : Procedure} {tys : List Expression.Ty}
    (h : proc.instantiateTypes tys = some inst) :
    proc.header.typeArgs = [] ∨ tys.length = proc.header.typeArgs.length := by
  unfold Procedure.instantiateTypes at h
  split at h
  · rename_i hempty
    exact .inl (List.isEmpty_iff.1 hempty)
  · split at h
    · cases h
    · rename_i hlen
      exact .inr (Decidable.of_not_not hlen)

/-- An instance of a procedure at type arguments `tys` comes from monotypes `ms` for them: its
    input and output types are those of the procedure with each type parameter replaced by its
    monotype, and a structured body is mapped the same way.  A procedure without type
    parameters is its own instance, where the substitution (of no parameters) is the identity. -/
theorem Procedure.instantiateTypes_spec {proc inst : Procedure} {tys : List Expression.Ty}
    (h : proc.instantiateTypes tys = some inst) :
    ∃ ms, tys.mapM Lambda.LTy.toMonoType? = some ms ∧
      inst.header.inputs = proc.header.inputs.map (fun q => (q.1, Lambda.LMonoTy.subst
        (Strata.Util.HMaps.ofScopes [proc.header.typeArgs.zip ms]) q.2)) ∧
      inst.header.outputs = proc.header.outputs.map (fun q => (q.1, Lambda.LMonoTy.subst
        (Strata.Util.HMaps.ofScopes [proc.header.typeArgs.zip ms]) q.2)) ∧
      ∀ ss opq, proc.body = .structured ss opq → inst.body = .structured (mapStmtsTys
        (Lambda.LMonoTy.subst (Strata.Util.HMaps.ofScopes [proc.header.typeArgs.zip ms])) ss)
          opq := by
  unfold Procedure.instantiateTypes at h
  split at h
  · rename_i hempty
    split at h
    · rename_i htys
      cases h
      have hnil : proc.header.typeArgs = [] := List.isEmpty_iff.1 hempty
      have htysnil : tys = [] := List.isEmpty_iff.1 htys
      subst htysnil
      have hid : Lambda.LMonoTy.subst
          (Strata.Util.HMaps.ofScopes [proc.header.typeArgs.zip ([] : List Lambda.LMonoTy)]) =
          id := by
        funext m
        refine Lambda.LMonoTy.subst_of_hasEmptyScopes ?_ m
        simp [hnil, Lambda.Subst.hasEmptyScopes, Strata.Util.HMaps.ofScopes]
      refine ⟨[], rfl, ?_, ?_, ?_⟩
      · rw [hid]; simp only [id_eq, List.map_id_fun']; rfl
      · rw [hid]; simp only [id_eq, List.map_id_fun']; rfl
      · intro ss _ hss
        rw [hid, mapStmtsTys_id]
        exact hss
    · cases h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨ms, hms, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨ms, hms, rfl, rfl, ?_⟩
  intro ss _ hss
  simp only [Procedure.mapTys, hss]

/-- Mapping the types of a procedure by the identity changes only its type parameters, to
    `typeArgs`. -/
theorem Procedure.mapTys_id (proc : Procedure) (typeArgs : List Lambda.TyIdentifier) :
    proc.mapTys id typeArgs =
      { proc with header := { proc.header with typeArgs := typeArgs } } := by
  have hcmd : mapCmdTys id = id := funext mapCmdTys_id
  obtain ⟨⟨name, ta, inputs, outputs, lemmas⟩, ⟨pre, post⟩, body⟩ := proc
  cases body with
  | structured ss =>
    simp only [Procedure.mapTys, id_eq, List.map_id_fun', Lambda.mapExprTys_id, mapStmtsTys_id,
      Imperative.Procedure.mk.injEq, and_true]
    exact ⟨rfl, rfl⟩
  | cfg c =>
    have hcfg : DetCFG.mapCmdsGuards c (mapCmdTys id) id = c := by
      obtain ⟨entry, blocks⟩ := c
      simp only [DetCFG.mapCmdsGuards, hcmd, List.map_id_fun, id_eq]
      congr 1
      exact List.map_id'' (fun ⟨l, b⟩ => by cases b with
        | mk cmds tr md => cases tr <;>
            simp only [Imperative.TransferCmd.mapGuard_condGoto,
              Imperative.TransferCmd.mapGuard_finish,
      Imperative.TransferCmd.mapGuard_nondetGoto, id_eq] <;>
            rw [Imperative.MetaData.mapExprs_id]) blocks
    simp only [Procedure.mapTys, id_eq, List.map_id_fun', Lambda.mapExprTys_id, hcfg,
      Imperative.Procedure.mk.injEq, and_true]
    exact ⟨rfl, rfl⟩
  | abstract =>
    simp only [Procedure.mapTys, id_eq, List.map_id_fun', Lambda.mapExprTys_id,
      Imperative.Procedure.mk.injEq, and_true]
    exact ⟨rfl, rfl⟩

/-- **An instance of a procedure with another structured body.** When `proc`, with structured
    body `ss`, has the instance `inst` at `tys`, a body `ss'` declaring variables only at
    monotypes when `ss` does gives `proc` with body `ss'` the instance `inst` with body `ss'`
    mapped as `ss` is in `inst`: by the substitution `S` of the type arguments for the type
    parameters, which is empty when `proc` has none. -/
theorem Procedure.instantiateTypes_withBody {proc inst : Procedure} {tys : List Expression.Ty}
    {ss ss' : Statements} {opq : Bool} (h : proc.instantiateTypes tys = some inst)
    (hb : proc.body = .structured ss opq)
    (hmono : (Imperative.Block.initTypes ss).all LTy.isMonoType = Bool.true →
      (Imperative.Block.initTypes ss').all LTy.isMonoType = Bool.true) :
    ∃ S : Lambda.Subst,
      inst.body = .structured (mapStmtsTys (Lambda.LMonoTy.subst S) ss) opq ∧
      Procedure.instantiateTypes { proc with body := .structured ss' opq } tys =
        some { inst with body := .structured (mapStmtsTys (Lambda.LMonoTy.subst S) ss') opq } := by
  unfold Procedure.instantiateTypes at h ⊢
  simp only at ⊢
  split at h
  · rename_i hempty
    rw [ite_eq_left hempty]
    split at h
    · rename_i htys
      cases h
      refine ⟨Lambda.Subst.empty, ?_, ?_⟩
      · rw [Statements.mapStmtsTys_subst_empty, hb]
      · rw [ite_eq_left htys, Statements.mapStmtsTys_subst_empty]
    · cases h
  · rename_i hne
    rw [ite_eq_right hne]
    split at h
    · cases h
    · rename_i hlen
      rw [ite_eq_right hlen]
      split at h
      · cases h
      · rename_i hm0
        have hm1 : Procedure.initTypesMono { proc with body := .structured ss' opq } =
            Bool.true := by
          simp only [Bool.not_eq_true', Bool.not_eq_false] at hm0
          simp only [Procedure.initTypesMono, hb] at hm0 ⊢
          exact hmono hm0
        rw [ite_eq_right (by simp [hm1])]
        obtain ⟨ms, hms, rfl⟩ := Option.map_eq_some_iff.1 h
        refine ⟨Strata.Util.HMaps.ofScopes [proc.header.typeArgs.zip ms], ?_, ?_⟩
        · simp only [Procedure.mapTys, hb]
        · simp only [hms, Option.map_some, Procedure.mapTys]

/-- An instance of a procedure is the procedure with its types mapped by the substitution of
    monotypes for its type parameters, and no type parameters. -/
theorem Procedure.instantiateTypes_eq_mapTys {proc inst : Procedure} {tys : List Expression.Ty}
    (h : proc.instantiateTypes tys = some inst) :
    ∃ ms, tys.mapM Lambda.LTy.toMonoType? = some ms ∧
      inst = proc.mapTys (Lambda.LMonoTy.subst
        (Strata.Util.HMaps.ofScopes [proc.header.typeArgs.zip ms])) [] := by
  unfold Procedure.instantiateTypes at h
  split at h
  · rename_i hempty
    split at h
    · rename_i htys
      cases h
      have hnil : proc.header.typeArgs = [] := List.isEmpty_iff.1 hempty
      have htysnil : tys = [] := List.isEmpty_iff.1 htys
      subst htysnil
      have hid : Lambda.LMonoTy.subst
          (Strata.Util.HMaps.ofScopes [proc.header.typeArgs.zip ([] : List Lambda.LMonoTy)]) =
          id := by
        funext m
        refine Lambda.LMonoTy.subst_of_hasEmptyScopes ?_ m
        simp [hnil, Lambda.Subst.hasEmptyScopes, Strata.Util.HMaps.ofScopes]
      refine ⟨[], rfl, ?_⟩
      rw [hid, Procedure.mapTys_id, ← hnil]
    · cases h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨ms, hms, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨ms, hms, rfl⟩

/-- A procedure whose body declares variables only at monotypes, instantiated at its own type
    parameters read as type variables, is the procedure without type parameters. -/
theorem Procedure.instantiateTypes_own_typeArgs (proc : Procedure)
    (hm : proc.initTypesMono = true) :
    proc.instantiateTypes (proc.header.typeArgs.map fun a => .forAll [] (.ftvar a)) =
      some { proc with header := { proc.header with typeArgs := [] } } := by
  by_cases h : proc.header.typeArgs = []
  · obtain ⟨⟨name, ta, inputs, outputs, lemmas⟩, spec, body⟩ := proc
    simp only at h
    subst h
    simp [Procedure.instantiateTypes]
  · have hmapM : (proc.header.typeArgs.map fun a => Lambda.LTy.forAll [] (.ftvar a)).mapM
        Lambda.LTy.toMonoType? = some (proc.header.typeArgs.map .ftvar) :=
      Lambda.mapM_toMonoType?_map_forAll .ftvar proc.header.typeArgs
    have hsubst : Lambda.LMonoTy.subst
        (Strata.Util.HMaps.ofScopes [proc.header.typeArgs.zip (proc.header.typeArgs.map .ftvar)]) =
        id := funext (Lambda.LMonoTy.subst_ofScopes_self _)
    simp [Procedure.instantiateTypes, h, hm, hmapM, hsubst, Procedure.mapTys_id]

/-- A property of a procedure without type parameters holds of every instance of it. -/
theorem Procedure.forall_instance_of_typeArgs_nil {proc : Procedure} {Q : Procedure → Prop}
    (h : proc.header.typeArgs = []) (hq : Q proc) :
    ∀ tys inst, proc.instantiateTypes tys = some inst → Q inst := by
  intro tys inst hinst
  obtain ⟨-, rfl⟩ := (Procedure.instantiateTypes_of_typeArgs_nil h).1 hinst
  exact hq

/-- A property of a procedure with one type parameter `a` holds of every instance of it when it
    holds of `mk T` for every monotype `T`, where `mk T` is the procedure with `T` substituted for
    `a`. -/
theorem Procedure.forall_instance_of_typeArgs_singleton {proc : Procedure}
    {a : Lambda.TyIdentifier} {mk : Lambda.LMonoTy → Procedure} {Q : Procedure → Prop}
    (h : proc.header.typeArgs = [a])
    (hmk : ∀ T, proc.mapTys (Lambda.LMonoTy.subst (Lambda.Subst.singleton a T)) [] = mk T)
    (hq : ∀ T, Q (mk T)) :
    ∀ tys inst, proc.instantiateTypes tys = some inst → Q inst := by
  intro tys inst hinst
  obtain ⟨T, -, rfl⟩ := Procedure.instantiateTypes_of_typeArgs_singleton_inv h hinst
  exact hmk T ▸ hq T

/-- A property of a procedure with two type parameters `a` and `b` holds of every instance of
    it when it holds of `mk T₁ T₂` for all monotypes `T₁` and `T₂`, where `mk T₁ T₂` is the
    procedure with `T₁` and `T₂` substituted for `a` and `b`. -/
theorem Procedure.forall_instance_of_typeArgs_pair {proc : Procedure}
    {a b : Lambda.TyIdentifier} {mk : Lambda.LMonoTy → Lambda.LMonoTy → Procedure}
    {Q : Procedure → Prop} (h : proc.header.typeArgs = [a, b])
    (hmk : ∀ T₁ T₂, proc.mapTys
      (Lambda.LMonoTy.subst (Strata.Util.HMaps.ofScopes [[(a, T₁), (b, T₂)]])) [] = mk T₁ T₂)
    (hq : ∀ T₁ T₂, Q (mk T₁ T₂)) :
    ∀ tys inst, proc.instantiateTypes tys = some inst → Q inst := by
  intro tys inst hinst
  obtain ⟨T₁, T₂, -, rfl⟩ := Procedure.instantiateTypes_of_typeArgs_pair_inv h hinst
  exact hmk T₁ T₂ ▸ hq T₁ T₂

/-- A call at type arguments `tyArgs` to the procedure that the table holds under `n` runs `inst`
    exactly when `inst` is that procedure's instance at `tyArgs`. -/
theorem Procedure.typeInstantiatedCallee_eq_some_iff {π : String → Option Procedure}
    {n : String} {proc inst : Procedure} {tyArgs : Option (List Expression.Ty)}
    (hπ : π n = some proc) :
    Imperative.Calls.typeInstantiatedCallee π n tyArgs = some inst ↔
      proc.instantiateTypes (tyArgs.getD []) = some inst := by
  simp only [Imperative.Calls.typeInstantiatedCallee, hπ, Option.bind_some]
  exact Iff.rfl

/-- A call at the one type argument `T` to a procedure with one type parameter `a`, whose body
    declares variables only at monotypes, runs `mk T`, the procedure with `T` substituted for
    `a`. -/
theorem Procedure.typeInstantiatedCallee_of_typeArgs_singleton {π : String → Option Procedure}
    {n : String} {proc : Procedure} {a : Lambda.TyIdentifier} {mk : Lambda.LMonoTy → Procedure}
    (hπ : π n = some proc) (h : proc.header.typeArgs = [a]) (hm : proc.initTypesMono = true)
    (hmk : ∀ T, proc.mapTys (Lambda.LMonoTy.subst (Lambda.Subst.singleton a T)) [] = mk T)
    (T : Lambda.LMonoTy) :
    Imperative.Calls.typeInstantiatedCallee π n (some [.forAll [] T]) = some (mk T) := by
  simp only [Imperative.Calls.typeInstantiatedCallee, hπ, Option.bind_some, Option.getD_some]
  exact (Procedure.instantiateTypes_of_typeArgs_singleton h hm).2 ⟨T, rfl, (hmk T).symm⟩

/-- A call at the type arguments `T₁` and `T₂` to a procedure with two type parameters `a` and
    `b`, whose body declares variables only at monotypes, runs `mk T₁ T₂`, the procedure with
    them substituted for `a` and `b`. -/
theorem Procedure.typeInstantiatedCallee_of_typeArgs_pair {π : String → Option Procedure}
    {n : String} {proc : Procedure} {a b : Lambda.TyIdentifier}
    {mk : Lambda.LMonoTy → Lambda.LMonoTy → Procedure}
    (hπ : π n = some proc) (h : proc.header.typeArgs = [a, b]) (hm : proc.initTypesMono = true)
    (hmk : ∀ T₁ T₂, proc.mapTys
      (Lambda.LMonoTy.subst (Strata.Util.HMaps.ofScopes [[(a, T₁), (b, T₂)]])) [] = mk T₁ T₂)
    (T₁ T₂ : Lambda.LMonoTy) :
    Imperative.Calls.typeInstantiatedCallee π n (some [.forAll [] T₁, .forAll [] T₂]) =
      some (mk T₁ T₂) := by
  simp only [Imperative.Calls.typeInstantiatedCallee, hπ, Option.bind_some, Option.getD_some]
  exact (Procedure.instantiateTypes_of_typeArgs_pair h hm).2 ⟨T₁, T₂, rfl, (hmk T₁ T₂).symm⟩

/-- A call to a procedure without type parameters runs that procedure exactly when the call has
    no type arguments (`none` or `some []`). -/
theorem Procedure.typeInstantiatedCallee_of_typeArgs_nil {π : String → Option Procedure}
    {n : String} {proc inst : Procedure} {tyArgs : Option (List Expression.Ty)}
    (hπ : π n = some proc) (h : proc.header.typeArgs = []) :
    Imperative.Calls.typeInstantiatedCallee π n tyArgs = some inst ↔
      tyArgs.getD [] = [] ∧ inst = proc := by
  simp only [Imperative.Calls.typeInstantiatedCallee, hπ, Option.bind_some]
  exact Procedure.instantiateTypes_of_typeArgs_nil h

/-- A property of every procedure of a table without polymorphic procedures holds of every
    procedure a call can run in it. -/
theorem Procedure.forall_typeInstantiatedCallee_of_typeArgs_nil {π : String → Option Procedure}
    {Q : Procedure → Prop} (hmono : ∀ n p, π n = some p → p.header.typeArgs = [])
    (h : ∀ n p, π n = some p → Q p) :
    ∀ n tyArgs p, Imperative.Calls.typeInstantiatedCallee π n tyArgs = some p → Q p := by
  intro n tyArgs p hp
  obtain ⟨p₀, hp₀, hinst⟩ := Option.bind_eq_some_iff.1 hp
  obtain ⟨-, rfl⟩ := (Procedure.instantiateTypes_of_typeArgs_nil (hmono n p₀ hp₀)).1 hinst
  exact h n _ hp₀

/-- Renaming no type parameter leaves a procedure unchanged. -/
theorem Procedure.renameTypeArgs_nil (proc : Procedure) : proc.renameTypeArgs [] = proc := by
  have hta : renameTyArgList [] proc.header.typeArgs = proc.header.typeArgs :=
    List.map_id'' (fun a => by simp only [List.lookup_nil, Option.getD_none]) _
  unfold Procedure.renameTypeArgs
  rw [LMonoTy.subst_ofRenaming_nil, hta, Procedure.mapTys_id]

/-- Renaming type parameters renames the type variables of a procedure's parameter types. -/
theorem Procedure.renameTypeArgs_values (proc : Procedure) (ren : List (String × String)) :
    (proc.renameTypeArgs ren).header.inputs.values =
        proc.header.inputs.values.map (LMonoTy.subst (Subst.ofRenaming ren)) ∧
      (proc.renameTypeArgs ren).header.outputs.values =
        proc.header.outputs.values.map (LMonoTy.subst (Subst.ofRenaming ren)) := by
  have hmap : ∀ sig : @LMonoTySignature Unit, ListMap.values
      (sig.map fun p => (p.1, LMonoTy.subst (Subst.ofRenaming ren) p.2)) =
      sig.values.map (LMonoTy.subst (Subst.ofRenaming ren)) := by
    intro sig
    induction sig with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.map_cons, ListMap.values, ih]
  exact ⟨hmap _, hmap _⟩

/-- When the expression collector returns nothing, a procedure body collects exactly what its
    commands collect. -/
theorem Procedure.bodyCollect_noExprs_eq_cmds {β : Type} (ft : LMonoTy → List β)
    (body : Procedure.Body) :
    bodyCollect (fun _ => []) ft body = (bodyCmds body).flatMap (cmdCollect (fun _ => []) ft) := by
  match body with
  | .structured ss _ =>
    simp only [bodyCollect, bodyCmds, stmtsCollect_noExprs_eq_cmds ft ss]
  | .cfg c _ =>
    have hblk : ∀ x : String × Imperative.BasicBlock String Command Expression,
        x.2.md.exprs.flatMap (fun _ => ([] : List β)) ++
          x.2.cmds.flatMap (cmdCollect (fun _ => []) ft) ++
          (match x.2.transfer with
            | .condGoto _ _ _ _ => ([] : List β)
            | .finish _ | .nondetGoto .. => []) =
            x.2.cmds.flatMap (cmdCollect (fun _ => []) ft) := by
      intro x
      rw [flatMap_const_nil]
      cases x.2.transfer <;> simp only [List.nil_append, List.append_nil]
    have hsum : ∀ bs : List (String × Imperative.BasicBlock String Command Expression),
        bs.flatMap (fun x => x.2.cmds.flatMap (cmdCollect (fun _ => []) ft)) =
          (bs.flatMap fun x => x.2.cmds).flatMap (cmdCollect (fun _ => []) ft) := by
      intro bs
      rw [List.flatMap_assoc]
    simp only [bodyCollect, bodyCmds]
    rw [← hsum]
    congr 1
    funext x
    exact hblk x
  | .abstract => rfl

/-- Collecting with collectors followed by `h` collects what the collectors collect, followed
    by `h`, from a procedure body. -/
theorem Procedure.bodyCollect_flatMap {β γ : Type} (fe : Expression.Expr → List β)
    (ft : LMonoTy → List β) (h : β → List γ) (body : Procedure.Body) :
    bodyCollect (fun e => (fe e).flatMap h) (fun t => (ft t).flatMap h) body =
      (bodyCollect fe ft body).flatMap h := by
  match body with
  | .structured ss _ => simp only [bodyCollect, stmtsCollect_flatMap]
  | .cfg c _ =>
    simp only [bodyCollect, List.flatMap_assoc, List.flatMap_append]
    congr 1; funext x
    have hc : (cmdCollect (fun e => (fe e).flatMap h) fun t => (ft t).flatMap h) =
        fun c => (cmdCollect fe ft c).flatMap h := funext (cmdCollect_flatMap fe ft h)
    rw [hc]
    cases x.2.transfer <;> simp only [List.flatMap_nil]
  | .abstract => rfl

/-- Collecting with collectors followed by `h` collects what the collectors collect, followed
    by `h`, from a procedure. -/
theorem Procedure.procCollect_flatMap {β γ : Type} (fe : Expression.Expr → List β)
    (ft : LMonoTy → List β) (h : β → List γ) (proc : Procedure) :
    procCollect (fun e => (fe e).flatMap h) (fun t => (ft t).flatMap h) proc =
      (procCollect fe ft proc).flatMap h := by
  simp only [procCollect, Procedure.bodyCollect_flatMap, List.flatMap_append,
    List.flatMap_assoc]

/-- Mapping the expressions of a procedure by `E` (`Procedure.mapExprs`) keeps what
    `procCollect` lists, when `fe` collects the same from `E e` as from `e`. -/
theorem Procedure.procCollect_mapExprs {β : Type} {fe : Expression.Expr → List β}
    {ft : LMonoTy → List β} {E : Expression.Expr → Expression.Expr} (hE : ∀ e, fe (E e) = fe e)
    (proc : Procedure) : procCollect fe ft (proc.mapExprs E) = procCollect fe ft proc := by
  have hchk : ∀ cs : ListMap CoreLabel Procedure.Check,
      (ListMap.values (List.map (fun p => (p.1,
        (⟨E p.2.expr, p.2.attr, p.2.md⟩ : Procedure.Check))) cs)).flatMap
          (fun chk => fe chk.expr) = cs.values.flatMap fun chk => fe chk.expr := by
    intro cs
    rw [ListMap.values_map_snd cs fun c => (⟨E c.expr, c.attr, c.md⟩ : Procedure.Check)]
    simp only [List.flatMap_map, hE]
  unfold procCollect Procedure.mapExprs
  simp only [hchk]
  cases proc.body with
  | structured ss o => simp only [bodyCollect, stmtsCollect_mapExprs hE]
  | cfg c o => rfl
  | abstract => rfl

/-- Mapping every expression of a procedure by `E` (`Procedure.mapAllExprs`), control-flow graph
    bodies included, keeps what `procCollect` lists, when `fe` collects the same from `E e` as
    from `e`. -/
theorem Procedure.procCollect_mapAllExprs {β : Type} {fe : Expression.Expr → List β}
    {ft : LMonoTy → List β} {E : Expression.Expr → Expression.Expr} (hE : ∀ e, fe (E e) = fe e)
    (proc : Procedure) : procCollect fe ft (proc.mapAllExprs E) = procCollect fe ft proc := by
  rw [← Procedure.procCollect_mapExprs (ft := ft) hE proc]
  unfold Procedure.mapAllExprs
  dsimp only
  generalize Procedure.mapExprs E proc = q
  unfold procCollect
  congr 1
  split
  · rename_i G o heq
    rw [heq]
    simp only [bodyCollect, DetCFG.mapCmdsGuards, List.flatMap_map,
      Imperative.MetaData.exprs_mapExprs, hE, cmdCollect_mapExpr hE]
    congr 1
    funext lb
    cases lb.2.transfer <;> simp [Imperative.TransferCmd.mapGuard, Imperative.ExprOrNondet.map, hE]
  · rfl

/-- A list of types that are all monotypes converts to monotypes. -/
private theorem mapM_toMonoType_of_mono :
    ∀ tys : List Expression.Ty, (∀ ty ∈ tys, ∃ m, ty = .forAll [] m) →
      ∃ ms, tys.mapM LTy.toMonoType? = some ms := by
  intro tys
  induction tys with
  | nil => intro _; exact ⟨[], rfl⟩
  | cons ty rest ih =>
    intro hm
    obtain ⟨m, rfl⟩ := hm ty List.mem_cons_self
    obtain ⟨ms, hms⟩ := ih (fun ty' hty' => hm ty' (List.mem_cons_of_mem _ hty'))
    have hcons : (LTy.forAll [] m :: rest).mapM LTy.toMonoType? = some (m :: ms) := by
      simp only [List.mapM_cons, LTy.toMonoType?, hms]
      rfl
    exact ⟨m :: ms, hcons⟩

/-- An instance of an abstract procedure is abstract. -/
theorem Procedure.instantiateTypes_body_abstract {proc inst : Procedure} {tys : List Expression.Ty}
    (h : proc.instantiateTypes tys = some inst) (hbody : proc.body = .abstract) :
    inst.body = .abstract := by
  unfold Procedure.instantiateTypes at h
  split at h
  · split at h
    · cases h
      exact hbody
    · cases h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨ms, -, rfl⟩ := Option.map_eq_some_iff.1 h
  simp only [Procedure.mapTys, hbody]

/-- A procedure whose declarations are all at monotypes has an instance at monotype arguments, one
    per type parameter. -/
theorem Procedure.instantiateTypes_exists {proc : Procedure} {tys : List Expression.Ty}
    (hlen : tys.length = proc.header.typeArgs.length)
    (hmono : ∀ ty ∈ tys, ∃ m, ty = .forAll [] m) (hinits : proc.initTypesMono = true) :
    ∃ inst, proc.instantiateTypes tys = some inst := by
  obtain ⟨ms, hms⟩ := mapM_toMonoType_of_mono tys hmono
  by_cases hempty : proc.header.typeArgs.isEmpty = true
  · have hzero : proc.header.typeArgs.length = 0 := by
      rw [List.isEmpty_iff.1 hempty]
      rfl
    have htys : tys = [] := List.length_eq_zero_iff.1 (hlen.trans hzero)
    subst htys
    exact ⟨proc, by simp only [Procedure.instantiateTypes, hempty, List.isEmpty_nil, ite_true]⟩
  · exact ⟨proc.mapTys
        (LMonoTy.subst (Strata.Util.HMaps.ofScopes [proc.header.typeArgs.zip ms])) [], by
      simp only [Procedure.instantiateTypes, hempty, Bool.false_eq_true, ↓reduceIte, hlen,
        ne_eq, not_true_eq_false, hinits, Bool.not_true, hms, Option.map_some]⟩

/-- Instantiating a procedure with a structured body, whose declarations are all at monotypes,
    at monotype arguments, one per type parameter, gives a procedure with a structured body. -/
theorem Procedure.instantiateTypes_structured {proc : Procedure} {tys : List Expression.Ty}
    {ss : List Statement} (hlen : tys.length = proc.header.typeArgs.length)
    (hmono : ∀ ty ∈ tys, ∃ m, ty = .forAll [] m) (hinits : proc.initTypesMono = true)
    {opq : Bool} (hbody : proc.body = .structured ss opq) :
    ∃ inst ss', proc.instantiateTypes tys = some inst ∧ inst.body = .structured ss' opq := by
  obtain ⟨inst, hinst⟩ := Procedure.instantiateTypes_exists hlen hmono hinits
  obtain ⟨_, -, -, -, hb⟩ := Procedure.instantiateTypes_spec hinst
  exact ⟨inst, _, hinst, hb ss opq hbody⟩

/-- Instantiating an abstract procedure at monotype arguments, one per type parameter, gives an
    abstract procedure. -/
theorem Procedure.instantiateTypes_abstract {proc : Procedure} {tys : List Expression.Ty}
    (hlen : tys.length = proc.header.typeArgs.length)
    (hmono : ∀ ty ∈ tys, ∃ m, ty = .forAll [] m) (hbody : proc.body = .abstract) :
    ∃ inst, proc.instantiateTypes tys = some inst ∧ inst.body = .abstract := by
  have hinits : proc.initTypesMono = true := by
    simp only [Procedure.initTypesMono, hbody, List.all_nil]
  obtain ⟨inst, hinst⟩ := Procedure.instantiateTypes_exists hlen hmono hinits
  exact ⟨inst, hinst, Procedure.instantiateTypes_body_abstract hinst hbody⟩

/-- An instance of a procedure with a CFG body has a CFG body. -/
theorem Procedure.instantiateTypes_body_cfg {proc inst : Procedure} {tys : List Expression.Ty}
    {g : DetCFG} {opq : Bool} (h : proc.instantiateTypes tys = some inst)
    (hbody : proc.body = .cfg g opq) : ∃ g', inst.body = .cfg g' opq := by
  unfold Procedure.instantiateTypes at h
  split at h
  · split at h
    · cases h
      exact ⟨g, hbody⟩
    · cases h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨ms, -, rfl⟩ := Option.map_eq_some_iff.1 h
  simp only [Procedure.mapTys, hbody]
  exact ⟨_, rfl⟩

/-- The CFG body of an instance of a procedure at type arguments `tys`, with monotypes `ms`, is
    the procedure's graph with each type parameter replaced by its monotype, as
    `Procedure.instantiateTypes_spec` says of a structured body. -/
theorem Procedure.instantiateTypes_body_cfg_eq {proc inst : Procedure}
    {tys : List Expression.Ty} {ms : List Lambda.LMonoTy} {g : DetCFG} {opq : Bool}
    (h : proc.instantiateTypes tys = some inst)
    (hms : tys.mapM Lambda.LTy.toMonoType? = some ms) (hbody : proc.body = .cfg g opq) :
    inst.body = .cfg (DetCFG.mapCmdsGuards g
      (mapCmdTys (Lambda.LMonoTy.subst (Strata.Util.HMaps.ofScopes
        [proc.header.typeArgs.zip ms])))
      (mapExprTys (Lambda.LMonoTy.subst (Strata.Util.HMaps.ofScopes
        [proc.header.typeArgs.zip ms])))) opq := by
  unfold Procedure.instantiateTypes at h
  split at h
  · rename_i hempty
    split at h
    · cases h
      have hnil : proc.header.typeArgs = [] := List.isEmpty_iff.1 hempty
      have hid : Lambda.LMonoTy.subst
          (Strata.Util.HMaps.ofScopes [proc.header.typeArgs.zip ms]) = id := by
        funext m
        refine Lambda.LMonoTy.subst_of_hasEmptyScopes ?_ m
        simp [hnil, Lambda.Subst.hasEmptyScopes, Strata.Util.HMaps.ofScopes]
      rw [hid, hbody, Lambda.mapExprTys_id,
        DetCFG.mapCmdsGuards_id (fe := id) (fun c => mapCmdTys_id c) (fun _ => rfl)]
    · cases h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨ms', hms', rfl⟩ := Option.map_eq_some_iff.1 h
  obtain rfl : ms' = ms := Option.some.inj (hms'.symm.trans hms)
  simp only [Procedure.mapTys, hbody]

/-- Mapping the types of the commands of a graph maps the types it declares. -/
theorem DetCFG.initTypes_mapCmdsGuards_mapCmdTys (g : DetCFG)
    (f : Lambda.LMonoTy → Lambda.LMonoTy) (fe : Expression.Expr → Expression.Expr) :
    Imperative.DetCFG.initTypes (DetCFG.mapCmdsGuards g (mapCmdTys f) fe) =
      (Imperative.DetCFG.initTypes g).map (mapLTyTys f) := by
  have hc : ∀ c : Command,
      Imperative.HasInitTypesImp.initTypes (P := Expression) (mapCmdTys f c) =
        (Imperative.HasInitTypesImp.initTypes (P := Expression) c).map (mapLTyTys f) := by
    intro c
    cases c with
    | cmd cc =>
      cases cc <;> simp [mapCmdTys, mapCmdWith, Imperative.HasInitTypesImp.initTypes,
        Imperative.CmdExt.initTypes, Imperative.Cmd.initTypes]
    | call => simp [mapCmdTys, mapCmdWith, Imperative.HasInitTypesImp.initTypes,
        Imperative.CmdExt.initTypes]
  simp only [Imperative.DetCFG.initTypes, DetCFG.mapCmdsGuards, List.flatMap_map,
    List.map_flatMap, hc]

/-- A free variable bound to a value of the factory's sorts evaluates to it, whatever its
    annotation. -/
theorem eval_createFvar {fac : Expression.Factory} {σ : Imperative.SemanticStore Expression}
    {x : Expression.Ident}
    {ty : Option Lambda.LMonoTy} {v : Expression.Val} (hx : σ x = some v)
    (hv : Imperative.HasVal.value fac v) :
    Expression.eval fac σ (Transform.createFvar x ty) = some v := by
  unfold Transform.createFvar
  exact Core.eval_fvar fac hx hv

/-- A reference to a variable holding a value another store holds at another name evaluates to
    that value. -/
theorem eval_createFvar_of_eq {fac : Expression.Factory} {τ σ : Imperative.SemanticStore Expression}
    (hσ : Imperative.WellFormedStore σ fac) {a x : Expression.Ident} (h : τ a = σ x)
    (hs : (σ x).isSome)
    (ty : Option Lambda.LMonoTy) : Expression.eval fac τ (Transform.createFvar a ty) = σ x := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hs
  rw [hv]
  exact eval_createFvar (h.trans hv) (hσ x v hv)

/-- Instantiating a procedure and replacing its body by an abstract one commute. -/
theorem Procedure.instantiateTypes_with_abstract {proc q : Procedure} {tys : List Expression.Ty}
    (h : proc.instantiateTypes tys = some q) :
    Procedure.instantiateTypes { proc with body := .abstract } tys =
      some { q with body := .abstract } := by
  unfold Procedure.instantiateTypes at h ⊢
  have hm : Procedure.initTypesMono { proc with body := .abstract } = Bool.true := rfl
  rw [hm]
  dsimp only
  by_cases h1 : proc.header.typeArgs.isEmpty = Bool.true
  · simp only [h1, ite_true] at h ⊢
    by_cases h2 : tys.isEmpty = Bool.true
    · simp only [h2, ite_true, Option.some.injEq] at h ⊢
      subst h; rfl
    · simp [h2] at h
  · simp only [h1, Bool.false_eq_true, ite_false] at h ⊢
    by_cases h2 : tys.length ≠ proc.header.typeArgs.length
    · simp [h2] at h
    · simp only [h2, ite_false] at h ⊢
      by_cases h3 : proc.initTypesMono = Bool.true
      · simp only [h3, Bool.not_true, Bool.false_eq_true, ite_false] at h
        obtain ⟨ms, hms, rfl⟩ := Option.map_eq_some_iff.1 h
        simp only [Bool.not_true, Bool.false_eq_true, ite_false, hms, Option.map_some]
        rfl
      · simp [h3] at h

/-- A procedure without calls has a call-free structured body. -/
theorem Procedure.noCalls_structured {proc : Procedure}
    (h : proc.body.allStatements Statements.noCalls = true) :
    ∀ ss o, proc.body = .structured ss o → Statements.noCalls ss = true := by
  intro ss o hb
  simpa [Imperative.Body.allStatements, Imperative.Body.statements, hb] using h

/-- A procedure without calls has a CFG whose commands are all base commands. -/
theorem Procedure.noCalls_cfg {proc : Procedure}
    (h : proc.body.allStatements Statements.noCalls = true) :
    ∀ g o, proc.body = .cfg g o → ∀ lb ∈ g.blocks, ∀ c ∈ lb.2.cmds, ∃ c', c = .cmd c' := by
  intro g o hb lb hlb c hc
  have hall : Statements.noCalls (g.blocks.flatMap fun (_, blk) => blk.cmds.map .cmd) = true := by
    simpa [Imperative.Body.allStatements, Imperative.Body.statements, hb] using h
  exact exists_baseCmd_of_noCalls (noCalls_of_mem hall (List.mem_flatMap.mpr
    ⟨lb, hlb, List.mem_map.mpr ⟨c, hc, rfl⟩⟩))

section CallEntry

open Imperative Transform

/-! ## The callee's entry frame of a call -/

/-- The frame a call builds binds only the entry scope of its callee: its formals and the `old`
    copies of its in-out formals. -/
theorem CallEntry.domIn_entryScope {fac : Expression.Factory} {σ σAO : CoreStore}
    {q : Procedure} {args : List (CallArg Expression)} (hent : CallEntry fac σ q args σAO) :
    σAO.DomIn q.entryScope := by
  obtain ⟨inputVals, outOnlyVals, -, -, σA, σIO, hinitA, hinitIO, hAO⟩ := hent
  have hinitA' : InitStates emptyStore q.header.inputs.keys inputVals σA := hinitA
  have hinitIO' : InitStates σA (q.header.outputs.keys.filter
      (fun x => !q.header.inputs.keys.contains x)) outOnlyVals σIO := hinitIO
  have hG : Calls.inoutParams (P := Expression) q.header = q.header.getInoutParams.keys :=
    (Procedure.Header.keys_getInoutParams q.header).symm
  intro x hx
  refine Classical.byContradiction fun hxs => ?_
  rw [Procedure.entryScope_eq] at hxs
  simp only [List.mem_append, List.mem_map, not_or, not_exists, not_and] at hxs
  obtain ⟨⟨hxI, hxO⟩, hxold⟩ := hxs
  rw [hAO] at hx
  unfold Calls.withOldSnapshots at hx
  cases hf : (Calls.inoutParams (P := Expression) q.header).find?
      (fun g => HasOldIdent.mkOld g == x) with
  | some g =>
    have hp0 := List.find?_some hf
    exact hxold g (hG ▸ List.mem_of_find?_eq_some hf) (beq_iff_eq.1 hp0)
  | none =>
    rw [hf] at hx
    have hIO : σIO x = σA x :=
      InitStates.eq_of_not_mem hinitIO' (fun hm => hxO (List.mem_filter.1 hm).1)
    simp only [hIO, InitStates.eq_of_not_mem hinitA' hxI] at hx
    cases hx

/-- The parts of a call's entry: the values of its input expressions, and the frame they and the
    caller's `out` variables build. -/
theorem callEntry_frame {fac : Expression.Factory} {σ σAO : CoreStore} {q : Procedure}
    {callArgs : List (CallArg Expression)} (hentry : CallEntry fac σ q callArgs σAO)
    (hold : q.header.oldNamesFresh) :
    ∃ (inputVals : List Expression.Val) (σA σIO : CoreStore),
      EvalExpressions fac σ (Calls.getInputExprs callArgs) inputVals ∧
      InitStates emptyStore q.header.inputs.keys inputVals σA ∧
      (∀ z, z ∈ q.header.inputs.keys ++ q.header.outputs.keys → σAO z = σIO z) ∧
      (∀ z, z ∉ Calls.outputOnlyParams (P := Expression) q.header → σIO z = σA z) ∧
      (∀ g ∈ q.header.getInoutParams.keys, σAO (CoreIdent.mkOld g.name) = σIO g) := by
  obtain ⟨inputVals, _, hev, -, σA, σIO, hinitA, hinitIO, hAO⟩ := hentry
  refine ⟨inputVals, σA, σIO, hev, hinitA, fun z hz => ?_, fun z hz =>
    InitStates.eq_of_not_mem hinitIO hz, fun g hg => ?_⟩
  · rw [hAO]
    exact Procedure.withOldSnapshots_inoutParams_eq hold hz
  · rw [hAO, ← Procedure.Header.keys_getInoutParams]
    exact withOldSnapshots_mkOld hg

/-- The expressions `typedInputExprs` gives are those of the input arguments, position by
    position, each `inout` variable annotated with its formal's type (`typedInputArgExpr`). -/
theorem Transform.typedInputExprs_getElem? (inputs : @Lambda.LMonoTySignature Unit)
    (args : List (CallArg Expression)) (i : Nat) :
    (typedInputExprs inputs args)[i]? =
      ((CallArg.inputArgs args).zip inputs.values)[i]?.bind typedInputArgExpr := by
  have h : typedInputExprs inputs args =
      ((CallArg.inputArgs args).zip inputs.values).filterMap typedInputArgExpr := by
    simp only [typedInputExprs]
    congr 1
  rw [h]
  refine List.filterMap_getElem?_of_isSome _ _ (fun x hx => ?_) i
  obtain ⟨a, ty⟩ := x
  cases a with
  | inArg => rfl
  | inoutArg => rfl
  | outArg w => exact absurd rfl (CallArg.inputArgs_not_outArg args _ (List.of_mem_zip hx).1 w)

/-- The expression `typedInputArgExpr` gives for an input argument reads the variables of the
    argument's input expression. -/
theorem Transform.typedInputArgExpr_fvars {a : CallArg Expression} {ty : Lambda.LMonoTy}
    {e : Expression.Expr} (h : typedInputArgExpr (a, ty) = some e) :
    ∃ ge, Calls.inputArgExpr a = some ge ∧
      HasFvars.getFvars (P := Expression) e = HasFvars.getFvars (P := Expression) ge := by
  cases a with
  | inArg e' => cases h; exact ⟨_, rfl, rfl⟩
  | inoutArg x =>
    cases h
    exact ⟨_, rfl, by simp [HasFvars.getFvars, HasFvar.mkFvar, createFvar]⟩
  | outArg => cases h

/-- **The input formals in the callee's entry frame.**  The input formal `x` at position `i`, of
    type `ty`, holds in the frame of a call the value that the expression `typedInputArgExpr`
    gives for the argument at position `i` has in the caller's store. -/
theorem callEntry_input_slot {fac : Expression.Factory} {σ σAO : CoreStore} {q : Procedure}
    {callArgs : List (CallArg Expression)} (hentry : CallEntry fac σ q callArgs σAO)
    (hold : q.header.oldNamesFresh) (hσ : WellFormedStore σ fac) {i : Nat} {x : Expression.Ident}
    {ty : Lambda.LMonoTy} {a : CallArg Expression} (hx : q.header.inputs.toList[i]? = some (x, ty))
    (ha : (CallArg.inputArgs callArgs)[i]? = some a) :
    ∃ e v, typedInputArgExpr (a, ty) = some e ∧ σAO x = some v ∧
      Expression.eval fac σ e = some v := by
  obtain ⟨inputVals, σA, σIO, hev, hinitA, hAO, hIO, -⟩ := callEntry_frame hentry hold
  obtain ⟨hkey, -⟩ := ListMap.keys_values_getElem?_of_toList hx
  have hxin : x ∈ q.header.inputs.keys := List.mem_of_getElem? hkey
  obtain ⟨ge, hge⟩ : ∃ ge, Calls.inputArgExpr a = some ge := by
    cases a with
    | inArg e => exact ⟨_, rfl⟩
    | inoutArg y => exact ⟨_, rfl⟩
    | outArg w =>
      exact absurd rfl (CallArg.inputArgs_not_outArg callArgs _ (List.mem_of_getElem? ha) w)
  have hgi : (Calls.getInputExprs callArgs)[i]? = some ge := by
    rw [Calls.getInputExprs_getElem?, ha]
    exact hge
  obtain ⟨v, hv, hevv⟩ := EvalExpressions.getElem?_eval hev hgi
  obtain ⟨v', hv', hσA⟩ := InitStates.getElem?_store hinitA hkey
  obtain rfl : v' = v := Option.some.inj (hv'.symm.trans hv)
  have hσAOx : σAO x = some v' := by
    rw [hAO x (List.mem_append_left _ hxin), hIO x fun hm => ?_]
    · exact hσA
    · have hm' : x ∈ q.header.outputs.keys.filter (fun z => !q.header.inputs.keys.contains z) := hm
      simp [List.mem_filter, hxin] at hm'
  cases a with
  | inArg e =>
    cases hge
    exact ⟨_, v', rfl, hσAOx, hevv⟩
  | inoutArg y =>
    cases hge
    refine ⟨_, v', rfl, hσAOx, ?_⟩
    have h1 : Expression.eval fac σ (HasFvar.mkFvar y) = σ y :=
      Core.eval_fvar_of_wellFormedStore (x := y) (ty := none) hσ
    unfold createFvar
    rw [Core.eval_fvar_of_wellFormedStore hσ, ← h1]
    exact hevv
  | outArg w => cases hge

/-- Replacing the expressions of the checks `conds` by their images under `F` maps each check to
    itself with its expression replaced. -/
theorem Procedure.Spec.updateCheckExprs_map (F : Procedure.Check → Expression.Expr) :
    ∀ conds : ListMap CoreLabel Procedure.Check,
      Procedure.Spec.updateCheckExprs (conds.values.map F) conds =
        conds.map fun lc => (lc.1, { lc.2 with expr := F lc.2 })
  | [] => rfl
  | (l, c) :: conds => by
    have hmap := Procedure.Spec.updateCheckExprs_map F conds
    simp only [Procedure.Spec.updateCheckExprs] at hmap ⊢
    simp only [ListMap.values, ListMap.keys, List.map_cons, Procedure.Spec.updateCheckExprs.go,
      List.zip_cons_cons, hmap]
    rfl

/-- **The output formals in the callee's entry frame.**  The output formal `z` at position `k`
    holds in the frame of a call the value the result variable at position `k` holds in the
    caller's store. -/
theorem callEntry_output_slot {fac : Expression.Factory} {σ σAO : CoreStore} {q : Procedure}
    {callArgs : List (CallArg Expression)} (hentry : CallEntry fac σ q callArgs σAO)
    (hold : q.header.oldNamesFresh) (hσ : WellFormedStore σ fac)
    (hm : WF.ArgsMatchSignature q callArgs) (houtNd : q.header.outputs.keys.Nodup)
    {k : Nat} {z y : Expression.Ident} (hz : q.header.outputs.keys[k]? = some z)
    (hy : (CallArg.getLhs callArgs)[k]? = some y) : σAO z = σ y := by
  have hklt : k < (CallArg.resultArgs callArgs).length := by
    rw [CallArg.resultArgs_length_eq]; exact (List.getElem?_eq_some_iff.1 hy).1
  obtain ⟨r, hr⟩ : ∃ r, (CallArg.resultArgs callArgs)[k]? = some r :=
    ⟨_, List.getElem?_eq_getElem hklt⟩
  have hmz := WF.outputArgMatches_of_zip hm.outputsMatch
  have hmatchz := hmz k z r hz hr
  have hzo : z ∈ q.header.outputs.keys := List.mem_of_getElem? hz
  cases r with
  | inArg ex => simp only [WF.outputArgMatches, Bool.false_eq_true] at hmatchz
  | outArg w =>
    obtain rfl : w = y := Option.some.inj
      ((CallArg.getLhs_getElem?_of_resultArgs callArgs (Or.inr hr)).symm.trans hy)
    obtain ⟨j, hj1, hj2⟩ := WF.outArg_aligned q.header.inputs.keys q.header.outputs.keys _
      hmz k z w hz hr
    rw [CallArg.getOutArgs_resultArgs] at hj2
    obtain ⟨_, _, -, hreadOut, σA, σIO, -, hinitIO, hAO⟩ := hentry
    obtain ⟨pc, hpcj, hσw, -⟩ := ReadValues.getElem?_store hreadOut hj2
    obtain ⟨v1, hv1, hσIOz⟩ := InitStates.getElem?_store hinitIO hj1
    obtain rfl : v1 = pc := Option.some.inj (hv1.symm.trans hpcj)
    rw [hAO, Procedure.withOldSnapshots_inoutParams_eq hold (List.mem_append_right _ hzo),
      hσIOz, hσw]
  | inoutArg w =>
    obtain rfl : w = y := Option.some.inj
      ((CallArg.getLhs_getElem?_of_resultArgs callArgs (Or.inl hr)).symm.trans hy)
    have hzi : z ∈ q.header.inputs.keys := by
      simpa only [WF.outputArgMatches, List.contains_iff_mem] using hmatchz
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hzi
    have hilt : i < (CallArg.inputArgs callArgs).length := by
      rw [Calls.inputArgs_length_eq]
      have : (CallArg.getInputExprs callArgs).length = q.header.inputs.keys.length := by
        rw [hm.inputCount, ListMap.keys.length]
      exact this ▸ (List.getElem?_eq_some_iff.1 hi).1
    obtain ⟨a, ha⟩ : ∃ a, (CallArg.inputArgs callArgs)[i]? = some a :=
      ⟨_, List.getElem?_eq_getElem hilt⟩
    have hia := hm.inputsMatch (z, a)
      (List.mem_iff_getElem?.2 ⟨i, List.getElem?_zip_eq_some.2 ⟨hi, ha⟩⟩)
    obtain ⟨ty, hxty⟩ : ∃ ty, q.header.inputs.toList[i]? = some (z, ty) := by
      have h1 : q.header.inputs.keys = q.header.inputs.toList.map Prod.fst :=
        ListMap.keys_eq_map_fst _
      rw [h1, List.getElem?_map] at hi
      obtain ⟨⟨z', ty⟩, h2, h3⟩ := Option.map_eq_some_iff.1 hi
      cases h3
      exact ⟨ty, h2⟩
    obtain ⟨e, v, he, hσAOz, hev⟩ := callEntry_input_slot hentry hold hσ hxty ha
    rw [hσAOz]
    have hidx : q.header.outputs.keys.idxOf? z = some k := by
      cases h : q.header.outputs.keys.idxOf? z with
      | none => exact absurd hzo (List.idxOf?_eq_none_iff.1 h)
      | some k' => rw [List.idxOf?_of_nodup houtNd hz h]
    simp only [WF.inputArgMatches, hidx] at hia
    cases a with
    | inArg _ => simp at hia
    | outArg _ => simp at hia
    | inoutArg v' =>
      obtain rfl : w = v' := by
        simp only [beq_iff_eq] at hia
        exact Option.some.inj (hy.symm.trans hia)
      cases he
      unfold createFvar at hev
      rw [Core.eval_fvar_of_wellFormedStore hσ] at hev
      exact hev.symm

/-- `typedInputExprs` gives one expression per input formal of a call matching the signature. -/
theorem typedInputExprs_length {q : Procedure} {callArgs : List (CallArg Expression)}
    (hm : WF.ArgsMatchSignature q callArgs) :
    (typedInputExprs q.header.inputs callArgs).length = q.header.inputs.length := by
  have h : typedInputExprs q.header.inputs callArgs =
      ((CallArg.inputArgs callArgs).zip q.header.inputs.values).filterMap typedInputArgExpr := by
    simp only [typedInputExprs]
    congr 1
  rw [h, List.length_filterMap_of_isSome _ _ (fun x hx => ?_), List.length_zip,
    WF.ArgsMatchSignature.inputArgs_length hm,
    ListMap.values_length]
  · omega
  obtain ⟨a, ty⟩ := x
  cases a with
  | inArg => rfl
  | inoutArg => rfl
  | outArg w => exact absurd rfl (CallArg.inputArgs_not_outArg callArgs _ (List.of_mem_zip hx).1 w)

end CallEntry

/-- The instance of `proc`, with an abstract body, at the type arguments its type parameters
    take under `S` exists, and its formal types are those of `proc` under `S`, when its type
    parameters are distinct and cover the type variables of its formals. -/
theorem Procedure.instantiateTypes_abstract_formalTypes {proc : Procedure} {S : Subst}
    (hnd : proc.header.typeArgs.Nodup)
    (hfv : ∀ v ∈ LMonoTys.freeVars proc.header.inputs.values ++
      LMonoTys.freeVars proc.header.outputs.values, v ∈ proc.header.typeArgs) :
    ∃ inst, Procedure.instantiateTypes { proc with body := .abstract }
        (proc.header.typeArgs.map fun a => .forAll [] (LMonoTy.subst S (.ftvar a))) = some inst ∧
      inst.header.inputs.values = proc.header.inputs.values.map (LMonoTy.subst S) ∧
      inst.header.outputs.values = proc.header.outputs.values.map (LMonoTy.subst S) := by
  have hfv' : ∀ t ∈ proc.header.inputs.values ++ proc.header.outputs.values,
      ∀ v ∈ LMonoTy.freeVars t, v ∈ proc.header.typeArgs := by
    intro t ht v hv
    apply hfv
    rcases List.mem_append.1 ht with ht | ht
    · exact List.mem_append_left _ (LMonoTys.freeVars_mem_subset ht hv)
    · exact List.mem_append_right _ (LMonoTys.freeVars_mem_subset ht hv)
  by_cases he : proc.header.typeArgs = []
  · have hfix : ∀ t ∈ proc.header.inputs.values ++ proc.header.outputs.values,
        t = LMonoTy.subst S t := by
      intro t ht
      have hg : LMonoTy.subst S t = t := by
        apply LMonoTy.subst_ground
        apply List.eq_nil_iff_forall_not_mem.2
        intro v hv
        have hfvt := hfv' t ht v hv
        simp [he] at hfvt
      exact hg.symm
    refine ⟨{ proc with body := .abstract }, ?_, ?_⟩
    · simp only [Procedure.instantiateTypes, he, List.isEmpty_nil, List.map_nil, ↓reduceIte]
    · constructor <;> refine (List.map_id _).symm.trans (List.map_congr_left fun t ht => ?_) <;>
        exact hfix t (by simp [ht])
  · have hms := mapM_toMonoType?_map_forAll (fun a => LMonoTy.subst S (.ftvar a))
      proc.header.typeArgs
    have hmono : Procedure.initTypesMono { proc with body := .abstract } = Bool.true := rfl
    have hsub : ∀ t ∈ proc.header.inputs.values ++ proc.header.outputs.values,
        LMonoTy.subst (Strata.Util.HMaps.ofScopes [proc.header.typeArgs.zip
          (proc.header.typeArgs.map fun a => LMonoTy.subst S (.ftvar a))]) t =
          LMonoTy.subst S t := fun t ht =>
      LMonoTy.subst_congr_vars _ _ t fun x hx =>
        LMonoTy.subst_ofScopes_zip_map_ftvar _ hnd (hfv' t ht x hx)
    refine ⟨Procedure.mapTys { proc with body := .abstract }
      (LMonoTy.subst (Strata.Util.HMaps.ofScopes [proc.header.typeArgs.zip
        (proc.header.typeArgs.map fun a => LMonoTy.subst S (.ftvar a))])) [], ?_, ?_⟩
    · simp only [Procedure.instantiateTypes, List.isEmpty_iff, he, ↓reduceIte, List.length_map,
        ne_eq, not_true_eq_false, hmono, Bool.not_true, Bool.false_eq_true, hms, Option.map_some]
    · simp only [Procedure.mapTys, ListMap.values_map_snd]
      constructor <;> refine List.map_congr_left fun t ht => ?_ <;> exact hsub t (by simp [ht])

/-- An instance of a procedure whose structured body is call-free has a call-free body. -/
theorem instantiateTypes_noCalls {q qi : Procedure} {tys : List Expression.Ty}
    (hq : ∀ ss opq, q.body = .structured ss opq → Statements.noCalls ss = Bool.true)
    (hi : q.instantiateTypes tys = some qi) {ss : Statements} {opq : Bool}
    (hb : qi.body = .structured ss opq) : Statements.noCalls ss = Bool.true := by
  unfold Procedure.instantiateTypes at hi
  split at hi
  · split at hi <;> cases hi
    exact hq _ _ hb
  split at hi
  · cases hi
  split at hi
  · cases hi
  obtain ⟨ms, -, rfl⟩ := Option.map_eq_some_iff.1 hi
  revert hb
  simp only [Procedure.mapTys]
  split <;> intro hb <;> cases hb
  rename_i ss₀ _ hb₀
  simpa [noCalls_mapStmtsTys] using hq _ _ hb₀

/-- An instance of a procedure whose structured body has no `assert` has a structured body
    without `assert`. -/
theorem instantiateTypes_noAsserts {q qi : Procedure} {tys : List Expression.Ty}
    (hq : ∀ ss opq, q.body = .structured ss opq → Imperative.Block.noAsserts ss = Bool.true)
    (hi : q.instantiateTypes tys = some qi) {ss : Statements} {opq : Bool}
    (hb : qi.body = .structured ss opq) : Imperative.Block.noAsserts ss = Bool.true := by
  unfold Procedure.instantiateTypes at hi
  split at hi
  · split at hi <;> cases hi
    exact hq _ _ hb
  split at hi
  · cases hi
  split at hi
  · cases hi
  obtain ⟨ms, -, rfl⟩ := Option.map_eq_some_iff.1 hi
  revert hb
  simp only [Procedure.mapTys]
  split <;> intro hb <;> cases hb
  rename_i ss₀ _ hb₀
  simpa [noAsserts_mapStmtsTys] using hq _ _ hb₀

end Core

end -- public section
