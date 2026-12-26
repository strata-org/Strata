/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.PassiveVCGenCoreProgram
public import Strata.Transform.CoreTypeCheckBody
public import Strata.Transform.FilterProceduresProps
public import Strata.Languages.Core.Typing.Soundness.Program
import all Strata.Transform.PassiveVCGenCoreProgram
import all Strata.Languages.Core.Typing.Soundness.Core
import all Strata.Languages.Core.Typing.Props.TypingSpecProps
import all Strata.Languages.Core.Statement
import all Strata.DL.Imperative.Cmd
import Strata.DL.Lambda.Denote.LExprAnnotatedProps
import Strata.DL.Lambda.LExprWFProps

/-! # Type checking establishes the contract conditions of the passive VC bracketing

The passive VC phase brackets a CFG body with declarations of the parameters and of the `old`
snapshots of the in-out parameters (`headerTypeDecls`, `oldSnapshotDecls`), the `assume`s of
the preconditions (`requiresAssumes`) and the `assert`s of the checked postconditions
(`ensuresCmds`).  For every procedure of a program that `Core.typeCheck` returns, the names those
declarations declare are distinct, and every variable the contract commands read is one of them
(`Core.PassiveVC.typeCheck_bracketConditions`): the type checker types the preconditions over the
inputs and the postconditions over the inputs, the outputs and the `old` copies of the in-out
parameters, and every free variable of a well-typed expression is annotated with its declared
type.

The procedure filter keeps them (`Core.PassiveVC.filter_bracketConditions`).

Key theorems: `Core.PassiveVC.typeCheck_bracketConditions`,
`Core.PassiveVC.filter_bracketConditions`. -/

namespace Core
namespace PassiveVC

open Lambda Imperative TypeSpec

/-- The names the declarations of the parameters and of the `old` snapshots declare: the inputs,
    the output-only parameters, and the `old` copies of the in-out parameters. -/
public theorem declNames_eq (h : Procedure.Header) :
    (headerTypeDecls h ++ oldSnapshotDecls h).flatMap
        (HasVarsImp.definedVars (P := Expression) · false) =
      (h.inputs.toList ++ h.getOutputOnlyParams.toList).map Prod.fst ++
        h.getInoutParams.toList.map fun q => CoreIdent.mkOld q.1.name := by
  have hfm : ∀ {α β : Type} (f : α → β) (l : List α), (l.flatMap fun a => [f a]) = l.map f :=
    fun f l => by induction l <;> simp_all
  simp [hfm, headerTypeDecls, oldSnapshotDecls, ProcBodyVerify.paramInits, ProcBodyVerify.oldInits,
    Statements.commands, HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars,
    List.filterMap_map, List.flatMap_append, List.flatMap_map, Function.comp_def]


/-- The names of the parameters and `old` copies of a well-typed procedure are distinct. -/
private theorem declNames_nodup {P : Program} {C : LContext CoreLParams} {ts : TypeScopes}
    {p : Procedure} (hp : ProcWellTyped P C ts p) :
    ((p.header.inputs.toList ++ p.header.getOutputOnlyParams.toList).map Prod.fst ++
      p.header.getInoutParams.toList.map fun q => CoreIdent.mkOld q.1.name).Nodup := by
  have hin := hp.inputsNodup
  have hout := hp.outputsNodup
  have hfresh := hp.oldNamesFresh.inout
  rw [ListMap.keys_eq_map_fst] at hin hout
  have hoo : p.header.getOutputOnlyParams.toList.Sublist p.header.outputs.toList :=
    List.filter_sublist
  have hio : p.header.getInoutParams.toList.Sublist p.header.inputs.toList := List.filter_sublist
  have hG : (p.header.getInoutParams.toList.map fun q => CoreIdent.mkOld q.1.name).Nodup := by
    have h2 : (List.map (fun id : CoreIdent => CoreIdent.mkOld id.name)
        (p.header.getInoutParams.toList.map Prod.fst)).Nodup :=
      ((hio.map Prod.fst).nodup hin).map _ fun _ _ hab hfab => hab (CoreIdent.eq_of_mkOld_eq hfab)
    simpa only [List.map_map, Function.comp_def] using h2
  refine List.nodup_append.2 ⟨?_, hG, ?_⟩
  · rw [List.map_append]
    refine List.nodup_append.2 ⟨hin, (hoo.map Prod.fst).nodup hout, ?_⟩
    rintro a ha b hb rfl
    obtain ⟨⟨y, t⟩, hy, rfl⟩ := List.mem_map.1 hb
    have hy' := (List.mem_filter.1 hy).2
    simp only [ListMap.keys_eq_map_fst, Bool.not_eq_eq_eq_not, Bool.not_true,
      List.contains_eq_mem, decide_eq_false_iff_not] at hy'
    exact hy' ha
  · rintro a ha b hb rfl
    obtain ⟨⟨g, t⟩, hg, he⟩ := List.mem_map.1 hb
    have hk : g ∈ p.header.getInoutParams.keys := by
      rw [ListMap.keys_eq_map_fst]
      exact List.mem_map_of_mem (f := Prod.fst) hg
    refine hfresh g hk ?_
    rw [he, ListMap.keys_eq_map_fst, ListMap.keys_eq_map_fst]
    rw [List.map_append, List.mem_append] at ha
    exact ha.elim (List.mem_append_left _) fun h => List.mem_append_right _
      ((hoo.map Prod.fst).subset h)

/-- A variable a well-typed expression reads is declared, at its annotation, in the scopes the
    expression is typed in. -/
private theorem declared_of_wt {C : LContext CoreLParams} {ts : TypeScopes}
    {e : Expression.Expr} {mty : LMonoTy} (h : ExprWellTyped C ts e mty) {x : Expression.Ident}
    (hx : x ∈ HasFvars.getFvars (P := Expression) e) : ∃ T, ts.find? x = some T := by
  change x ∈ LExpr.LExpr.getVars e at hx
  rw [getVars_eq_freeVars_idents] at hx
  obtain ⟨⟨y, τ?⟩, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨τ, rfl⟩ := Option.isSome_iff_exists.1 (h.1.freeVars_annotated _ _ hy)
  exact ⟨_, h.2.2.fvarsDeclared _ τ hy⟩

/-- **Type checking establishes the contract conditions of the passive VC bracketing**: for
    every procedure `p` of a program that `Core.typeCheck` returns, given a factory or not and
    whatever extra functions it adds, the names that the declarations of its parameters and of
    the `old` snapshots of its in-out parameters declare are distinct, and every variable that
    its preconditions' `assume`s and its checked postconditions' `assert`s read is one of
    them. -/
public theorem typeCheck_bracketConditions (options : VerifyOptions) (program program' : Program)
    (factory : Option (Lambda.Factory CoreLParams)) (moreFns : Lambda.Factory CoreLParams)
    (h : Core.typeCheck options program factory moreFns = .ok program')
    (hana : program.CFGAnalysesCorrect) :
    ∀ p md, Decl.proc p md ∈ program'.decls →
      ((headerTypeDecls p.header ++ oldSnapshotDecls p.header).flatMap
        (HasVarsImp.definedVars (P := Expression) · false)).Nodup ∧
      ∀ x ∈ (requiresAssumes p.spec ++ ensuresCmds p.spec).flatMap
          (HasVarsImp.readVars (P := Expression)),
        x ∈ (headerTypeDecls p.header ++ oldSnapshotDecls p.header).flatMap
          (HasVarsImp.definedVars (P := Expression) · false) := by
  intro p md hp
  obtain ⟨C, -, -, ⟨hwt, -⟩, -⟩ :=
    typeCheck_sound_output_extraFunctions options program program' factory moreFns h hana
  obtain ⟨C0, hproc⟩ := hwt.procWellTyped hp
  rw [declNames_eq]
  refine ⟨declNames_nodup hproc, fun x hx => ?_⟩
  have hcl : ∀ (checks : ListMap String (Imperative.Check Expression)) l chk,
      (l, chk) ∈ checks.toList → chk ∈ checks.values := fun checks l chk hm => by
    rw [ListMap.values_eq_map_snd]
    exact List.mem_map_of_mem (f := Prod.snd) hm
  have hin : x ∈ p.header.inputs.toList.map Prod.fst → x ∈
      (p.header.inputs.toList ++ p.header.getOutputOnlyParams.toList).map Prod.fst ++
        p.header.getInoutParams.toList.map fun q => CoreIdent.mkOld q.1.name := fun h =>
    List.mem_append_left _ (by rw [List.map_append]; exact List.mem_append_left _ h)
  obtain ⟨c, hc, hx⟩ := List.mem_flatMap.1 hx
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨⟨l, chk⟩, hm, rfl⟩ := List.mem_map.1 hc
    obtain ⟨T, hT⟩ := declared_of_wt (hproc.preconditionsTyped chk (hcl _ l chk hm)) hx
    rw [procInputScopes, Strata.Util.HMaps.find?_push, default_types_find?, Option.or_none] at hT
    have hk : x ∈ p.header.inputs.keys := Classical.byContradiction fun hn => by
      rw [formalsScope_find?_of_not_mem _ hn] at hT
      cases hT
    rw [ListMap.keys_eq_map_fst] at hk
    exact hin hk
  · obtain ⟨⟨l, ⟨e, attr, md'⟩⟩, hm, rfl⟩ := List.mem_map.1 hc
    obtain ⟨hm, hd⟩ := List.mem_filter.1 hm
    cases attr with
    | Free => cases hd
    | Default =>
    obtain ⟨T, hT⟩ := declared_of_wt (hproc.postconditionsTyped _ (hcl _ l _ hm)) hx
    rcases procBodyScopes_find?_some (default_types_find? x) hproc.inputsNodup
        hproc.outputsNodup hT with ⟨t, ht, -⟩ | ⟨hx, t, ht, -⟩ | ⟨-, -, g, t, hg, rfl, -⟩
    · exact hin (List.mem_map_of_mem (f := Prod.fst) ht)
    · refine List.mem_append_left _ ?_
      rw [List.map_append]
      refine List.mem_append_right _ (List.mem_map_of_mem (f := Prod.fst) (a := (x, t)) ?_)
      refine List.mem_filter.2 ⟨ht, ?_⟩
      simpa [ListMap.keys_eq_map_fst] using hx
    · exact List.mem_append_right _
        (List.mem_map_of_mem (f := fun q => CoreIdent.mkOld q.1.name) hg)

/-- **The contract conditions pass through the procedure filter**: every procedure of the
    program a run of `filterProceduresPipelinePhase` returns on the output of `Core.typeCheck`
    meets the conditions of `typeCheck_bracketConditions`. -/
public theorem filter_bracketConditions {options : VerifyOptions} {program program' out : Program}
    {factory : Option (Lambda.Factory CoreLParams)} {moreFns : Lambda.Factory CoreLParams}
    (h : Core.typeCheck options program factory moreFns = .ok program')
    (hana : program.CFGAnalysesCorrect) {ps : List String}
    {k b : Bool} {s s' : Transform.CoreTransformState}
    (hf : ((filterProceduresPipelinePhase ps k).transform program').run s = (.ok (b, out), s')) :
    ∀ p md, Decl.proc p md ∈ out.decls →
      ((headerTypeDecls p.header ++ oldSnapshotDecls p.header).flatMap
        (HasVarsImp.definedVars (P := Expression) · false)).Nodup ∧
      ∀ x ∈ (requiresAssumes p.spec ++ ensuresCmds p.spec).flatMap
          (HasVarsImp.readVars (P := Expression)),
        x ∈ (headerTypeDecls p.header ++ oldSnapshotDecls p.header).flatMap
          (HasVarsImp.definedVars (P := Expression) · false) :=
  fun p md hp => typeCheck_bracketConditions options program program' factory moreFns h hana p md
    (FilterProcedures.pipelinePhase_decls hf _ hp)

end PassiveVC
end Core
