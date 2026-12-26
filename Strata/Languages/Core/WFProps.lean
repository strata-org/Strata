/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.ProcedureType
public import Strata.Languages.Core.WF
public import Strata.Languages.Core.IdentifiersProps
public import Strata.DL.Lambda.LExprTypeSpec
public import Strata.DL.Lambda.LExprTProps
public import Strata.DL.Lambda.Denote.LExprResolveAnnotated
public import Strata.DL.Lambda.LExprWF
import all Strata.Languages.Core.Identifiers
import all Strata.DL.Lambda.LExprTypeSpec
import all Strata.DL.Lambda.LExprTProps
import all Strata.DL.Lambda.Denote.LExprResolveAnnotated
import all Strata.DL.Lambda.LExprWF
import all Strata.Languages.Core.Procedure
import Strata.Languages.Core.ProcedureProps
import Strata.Languages.Core.ProgramProps
import Strata.Languages.Core.StatementProps
import Strata.Util.ListMapProps

public section

/-!
# Properties of well-formed programs

### Key results
* `WFSpecProp.pre_fvars`, `WFSpecProp.post_fvars` — what a well-formed contract reads: its
  preconditions only formals, its postconditions only formals and `old` names of in-out
  formals; `WFSpecProp.of_header_eq` — this depends only on the procedure's header.
* `WFProcedureProp.mapTys` and `WFProcedureProp.instantiateTypes` — mapping or instantiating the
  types of a well-formed procedure with no body keeps it well formed.
-/

namespace Core
namespace WF

open Lambda Lambda.LExpr.Proofs Imperative

/-! ## What a well-formed contract reads -/

/-- The free variables of the preconditions of a procedure with a well-formed contract are its
    formals. -/
theorem WFSpecProp.pre_fvars {p : Program} {d : Procedure} (h : WFSpecProp p d.spec d) :
    ∀ lc ∈ d.spec.preconditions.toList,
      ∀ x ∈ Imperative.HasFvars.getFvars (P := Expression) lc.2.expr,
        x ∈ ListMap.keys d.header.inputs ++ ListMap.keys d.header.outputs :=
  fun lc hlc => (List.Forall_mem_iff.1 h.wfpre lc hlc).fvarsFormals

/-- The free variables of the postconditions of a procedure with a well-formed contract are its
    formals and the `old` names of its in-out formals. -/
theorem WFSpecProp.post_fvars {p : Program} {d : Procedure} (h : WFSpecProp p d.spec d) :
    ∀ lc ∈ d.spec.postconditions.toList,
      ∀ x ∈ Imperative.HasFvars.getFvars (P := Expression) lc.2.expr,
        x ∈ ListMap.keys d.header.inputs ++ ListMap.keys d.header.outputs ∨
          ∃ g ∈ ListMap.keys d.header.getInoutParams, x = CoreIdent.mkOld g.name :=
  fun lc hlc => (List.Forall_mem_iff.1 h.wfpost lc hlc).fvarsFormalsOrOld

/-- The well-formedness of a contract reads only the header of the procedure. -/
theorem WFSpecProp.of_header_eq {p : Program} {s : Procedure.Spec} {d d' : Procedure}
    (hh : d'.header = d.header) (h : WFSpecProp p s d) : WFSpecProp p s d' := by
  obtain ⟨hpre, hpost⟩ := h
  refine ⟨List.Forall_mem_iff.2 fun x hx => ?_, List.Forall_mem_iff.2 fun x hx => ?_⟩
  · have h := List.Forall_mem_iff.1 hpre x hx
    exact { fvarsFormals := hh ▸ h.fvarsFormals }
  · have h := List.Forall_mem_iff.1 hpost x hx
    exact { fvarsFormalsOrOld := hh ▸ h.fvarsFormalsOrOld }

/-! ## Well-formed procedures -/

/-- Mapping the types of a well-formed procedure without a body keeps it well formed: the names
    of its formals and the free variables of its contract do not change. -/
theorem WFProcedureProp.mapTys {p : Program} {d : Procedure} (h : WFProcedureProp p d)
    (hb : d.body = .abstract) (f : Lambda.LMonoTy → Lambda.LMonoTy)
    (ta : List Lambda.TyIdentifier) : WFProcedureProp p (d.mapTys f ta) := by
  have hb' : (d.mapTys f ta).body = .abstract := by simp [Procedure.mapTys, hb]
  have hin : (d.mapTys f ta).header.inputs.keys = d.header.inputs.keys :=
    ListMap.keys_map_values _ _
  have hout : (d.mapTys f ta).header.outputs.keys = d.header.outputs.keys :=
    ListMap.keys_map_values _ _
  have hio : ∀ g, g ∈ (d.mapTys f ta).header.getInoutParams.keys ↔
      g ∈ d.header.getInoutParams.keys := fun g => by
    rw [Procedure.Header.mem_keys_getInoutParams, Procedure.Header.mem_keys_getInoutParams, hin,
      hout]
  refine {
    wfstmts := fun _ _ h' => by rw [hb'] at h'; cases h'
    wfloclnd := fun _ _ h' => by rw [hb'] at h'; cases h'
    inputsNodup := hin ▸ h.inputsNodup
    outputsNodup := hout ▸ h.outputsNodup
    oldNamesFresh := by unfold Procedure.Header.oldNamesFresh; rw [hin, hout]; exact h.oldNamesFresh
    wfspec := ⟨List.Forall_mem_iff.2 fun lc hlc => ?_, List.Forall_mem_iff.2 fun lc hlc => ?_⟩
    bodyExitsCovered := fun _ _ h' => by rw [hb'] at h'; cases h'
    wfcfg := fun _ _ h' => by rw [hb'] at h'; cases h'
    writesAllowed := fun _ h' => by rw [hb'] at h'; exact absurd h' List.not_mem_nil }
  · simp only [Procedure.mapTys] at hlc
    obtain ⟨lc0, hlc0, rfl⟩ := List.mem_map.1 hlc
    have h0 := List.Forall_mem_iff.1 h.wfspec.wfpre lc0 hlc0
    refine { fvarsFormals := fun id hid => ?_ }
    simp only [getFvars_mapExprTys] at hid
    rw [hin, hout]; exact h0.fvarsFormals id hid
  · simp only [Procedure.mapTys] at hlc
    obtain ⟨lc0, hlc0, rfl⟩ := List.mem_map.1 hlc
    have h0 := List.Forall_mem_iff.1 h.wfspec.wfpost lc0 hlc0
    refine { fvarsFormalsOrOld := fun id hid => ?_ }
    simp only [getFvars_mapExprTys] at hid
    rcases h0.fvarsFormalsOrOld id hid with h1 | ⟨g, hg, rfl⟩
    · rw [hin, hout]; exact .inl h1
    · exact .inr ⟨g, (hio g).2 hg, rfl⟩

/-- An instance of a well-formed procedure without a body is well formed. -/
theorem WFProcedureProp.instantiateTypes {p : Program} {d q : Procedure}
    {tys : List Expression.Ty} (h : WFProcedureProp p d) (hb : d.body = .abstract)
    (hi : d.instantiateTypes tys = some q) : WFProcedureProp p q := by
  unfold Procedure.instantiateTypes at hi
  split at hi
  · split at hi
    · cases hi; exact h
    · cases hi
  split at hi
  · cases hi
  split at hi
  · cases hi
  obtain ⟨ms, -, rfl⟩ := Option.map_eq_some_iff.1 hi
  exact h.mapTys hb _ _

end WF
end Core

end -- public section
