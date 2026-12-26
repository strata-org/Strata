/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.UnreservedGate
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.UnreservedGate
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.NamesAvoid
public import Strata.Languages.Core.Analysis.WPPipelineSoundness
public import Strata.Languages.Core.Logic.StoreFrame
public import Strata.Transform.NondetElimCoreCorrect
public import Strata.Transform.InsertLoopInvariantAssertsCoreCorrect
public import Strata.Languages.Core.Logic.ContractToHoareTriple
import Strata.Transform.NondetElimProps
import Strata.Transform.InsertLoopInvariantAssertsCoreProps
import Strata.DL.Imperative.Logic.TraceRelationsProps
import Strata.DL.Imperative.StoreRelationsProps
import Strata.Transform.DeadDefElimProps

/-! # Body triples of the loop checks at every gate

The mainline triple transport of `insertLoopInvariantAsserts`
(`Core.InsertLoopInvAsserts.triple_of_blockRel`) reads the source from entries whose gate
reserves the snapshot prefix `mp` the run chose, and the output from entries whose gate reserves
no prefix comparable with the names the pass generates. For a source body that mentions no name
with the pass's prefixes, dropping such names from the entry store (`Core.Logic.triple_of_dropEnv`)
removes the first restriction: the output's triple at a gate without the prefixes comparable with
the pass's names (`insertLoopGate`) gives the source's triple at every gate
(`insertLoopChecks_triple_anyGate`), for the body and for the body wrapped in a block, as a
procedure contract reads it (`insertLoopChecks_wrapped_triple_anyGate`). With the contract facts
on the entry with the names dropped (`contractPre_dropEnv`, `contractPost_of_dropEnv`,
`axiomsBefore_dropEnv`), the contract triple of a body carries back
(`insertLoopChecks_contract_anyGate`). A triple of a call-free list does not depend on the
procedures calls would run (`triple_procMap`).

Key theorems: `insertLoopChecks_contract_anyGate`, `insertLoopChecks_triple_anyGate`,
`insertLoopChecks_wrapped_triple_anyGate`, `triple_procMap`.

Key definitions: `insertLoopReservedOf`, `insertLoopGate`. -/

public section

namespace Core.Specification.Analysis.WPPipeline

open Core Core.Logic Imperative

variable {gb mp : String}

/-- The names starting with the prefix the loop checks reserve under the measure snapshot prefix
    `mp` (`InsertLoopInvAsserts.prefixesReserved`). -/
@[expose] def insertLoopReservedOf (mp : String) (x : Expression.Ident) : Bool :=
  (InsertLoopInvAsserts.prefixesReserved mp).any fun p => p.toList.isPrefixOf x.name.toList

/-! ## Loop invariant checks -/

/-- The gate `params` without the reserved prefixes comparable with
    `InsertLoopInvAsserts.measurePrefix`, which every prefix of the measure snapshots the phase
    can choose starts with (`InsertLoopInvAsserts.chosenPrefix`). -/
@[expose] def insertLoopGate (params : InitEnvWFParams) : InitEnvWFParams :=
  { params with
    prefixIdents := params.prefixIdents.filter fun p =>
      !p.toList.isPrefixOf InsertLoopInvAsserts.measurePrefix.toList &&
        !InsertLoopInvAsserts.measurePrefix.toList.isPrefixOf p.toList }

/-- **Inserting loop checks transports a triple back at every gate.** For a call-free statement
    list `ss` mentioning no name with the measure snapshot prefix, `ss'` with its loops' checks
    inserted, a precondition over `F` that survives dropping such names, and a postcondition
    that holds of an environment over `F` when it holds of its copy with those names dropped: the
    triple of `ss'` at `insertLoopGate params` gives the triple of `ss` at `params`. -/
theorem insertLoopChecks_triple_anyGate (π : String → Option Procedure)
    (params : InitEnvWFParams) (hmp : InsertLoopInvAsserts.measurePrefix.toList <+: mp.toList)
    {ss ss' : Statements}
    (hrel : InsertLoopInvAsserts.BlockRel mp [] ss ss') (hnc : Statements.noCalls ss = Bool.true)
    (hav : blockNamesAvoid (insertLoopReservedOf mp) ss) {F : Lambda.Factory CoreLParams}
    {Pre Post : Imperative.Env Expression → Prop} (hpin : ∀ ρ, Pre ρ → ρ.factory.factory = F)
    (hpre : ∀ ρ, Pre ρ → Pre (dropEnv (insertLoopReservedOf mp) ρ))
    (hpost : ∀ ρ, ρ.factory.factory = F → Post (dropEnv (insertLoopReservedOf mp) ρ) → Post ρ)
    (h : Hoare.Triple π (insertLoopGate params) Pre ss' Post F) :
    Hoare.Triple π params Pre ss Post F := by
  refine triple_of_dropEnv π (params' := (insertLoopGate params).extend
    (InsertLoopInvAsserts.prefixesReserved mp)) (fun p hp => ?_) rfl rfl hnc hav hpin hpre hpost
    (InsertLoopInvAsserts.triple_of_blockRel π _ (fun p hp => ?_) hrel hnc hpin h)
  · exact (List.mem_append.1 hp).elim (fun hp => .inr fun _ hx => List.any_eq_false.1 hx _ hp)
      fun hp => .inl (List.mem_filter.1 hp).1
  · have h := (List.mem_filter.1 hp).2
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, ← Bool.not_eq_true,
      List.isPrefixOf_iff_prefix] at h ⊢
    exact ⟨fun h' => (List.prefix_or_prefix_of_prefix h' hmp).elim h.1 h.2,
      fun h' => h.2 (hmp.trans h')⟩

/-- **`insertLoopChecks_triple_anyGate` for a body wrapped in a block**, the form a procedure
    contract reads. -/
theorem insertLoopChecks_wrapped_triple_anyGate (π : String → Option Procedure)
    (params : InitEnvWFParams) (hmp : InsertLoopInvAsserts.measurePrefix.toList <+: mp.toList)
    {ss ss' : Statements}
    (hrel : InsertLoopInvAsserts.BlockRel mp [] ss ss') (hnc : Statements.noCalls ss = Bool.true)
    (hav : blockNamesAvoid (insertLoopReservedOf mp) ss) {F : Lambda.Factory CoreLParams}
    {Pre Post : Imperative.Env Expression → Prop} (hpin : ∀ ρ, Pre ρ → ρ.factory.factory = F)
    (hpre : ∀ ρ, Pre ρ → Pre (dropEnv (insertLoopReservedOf mp) ρ))
    (hpost : ∀ ρ, ρ.factory.factory = F → Post (dropEnv (insertLoopReservedOf mp) ρ) → Post ρ)
    (h : Hoare.Triple π (insertLoopGate params) Pre [Stmt.block "" ss' #[]] Post F) :
    Hoare.Triple π params Pre [Stmt.block "" ss #[]] Post F :=
  insertLoopChecks_triple_anyGate π params hmp (by simpa using .cons (.block hrel) .nil)
    (noCalls_wrap hnc) (blockNamesAvoid_wrap hav) hpin hpre hpost h

/-! ## Contracts on the dropped entry -/

/-- A Core triple of a call-free statement list does not depend on the procedures calls would
    run. -/
theorem triple_procMap {π π' : String → Option Procedure} {params : InitEnvWFParams}
    {ss : Statements} {F : Lambda.Factory CoreLParams} {Pre Post : Imperative.Env Expression → Prop}
    (hnc : Statements.noCalls ss = Bool.true) (h : Hoare.Triple π' params Pre ss Post F) :
    Hoare.Triple π params Pre ss Post F := fun ρ hp hwf =>
  have hcf : CallFree (.stmts ss ρ) := hnc
  have ⟨hv, hpo⟩ := h ρ hp hwf
  ⟨fun _ _ hrun => hv _ _ (star_core π' (star_evalE hrun hcf)),
    fun _ _ hrun => hpo _ _ (hrun.imp (fun h => star_core π' (star_evalE h hcf))
      (Exists.imp fun _ h => star_core π' (star_evalE h hcf)))⟩

/-- **The contract triple of a body carries back through inserting loop checks at every
    gate.** For a call-free structured body `ss` of a procedure `q` whose contract and body
    mention no name with the measure snapshot prefix, `ss'` with its loops' checks inserted,
    and entry facts `Ax` that survive dropping such names: the contract triple of `ss'` at
    `insertLoopGate params` over the procedures `π'` gives the contract triple of `ss` at
    `params` over `π`. -/
theorem insertLoopChecks_contract_anyGate (π π' : String → Option Procedure)
    (params : InitEnvWFParams) (hmp : InsertLoopInvAsserts.measurePrefix.toList <+: mp.toList)
    {q : Procedure} {ss ss' : Statements}
    {F : Lambda.Factory CoreLParams} {Ax : Imperative.Env Expression → Prop}
    (hrel : InsertLoopInvAsserts.BlockRel mp [] ss ss') (hnc : Statements.noCalls ss = Bool.true)
    (hnc' : Statements.noCalls ss' = Bool.true) (hav : blockNamesAvoid (insertLoopReservedOf mp) ss)
    (hcav : ContractNamesAvoid (insertLoopReservedOf mp) q)
    (hAx : ∀ ρ, Ax ρ → Ax (dropEnv (insertLoopReservedOf mp) ρ))
    (h : Hoare.Triple π' (insertLoopGate params)
      (fun ρ => Hoare.Procedure.contractPreUnscoped F q ρ ∧ Ax ρ) [Stmt.block "" ss' #[]]
      (Hoare.Procedure.contractPost F q) F) :
    Hoare.Triple π params (fun ρ => Hoare.Procedure.contractPreUnscoped F q ρ ∧ Ax ρ)
      [Stmt.block "" ss #[]] (Hoare.Procedure.contractPost F q) F :=
  insertLoopChecks_wrapped_triple_anyGate π params hmp hrel hnc hav (fun _ hp => hp.1.2.1)
    (fun _ hp => ⟨contractPre_dropEnv hcav hp.1, hAx _ hp.2⟩)
    (fun _ hF hp => contractPost_of_dropEnv hcav hF hp)
    (triple_procMap (noCalls_wrap hnc') h)

end Core.Specification.Analysis.WPPipeline

end -- public section
