/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SimplifyTypingSweep
import all Strata.Transform.Simplify
import all Strata.Languages.Core.Procedure
import all Strata.Languages.Core.Statement
import all Strata.Languages.Core.Typing.Spec.TypeSpecShared
import Strata.Languages.Core.Typing.Props.ProgramTypeProps
import Strata.Languages.Core.StatementProps
import Strata.DL.Imperative.StmtProps
import Strata.Util.ListMapProps

/-! # Simplifying a procedure keeps it typed

`simplifyProcedure` simplifies the conditions of a procedure and installs either its body
simplified and swept or, when the swept body fails `gateOK`, its original body. In a context
`C` whose expressions Simplify keeps `Good` (`CtxOK`), a typed procedure without type parameters
stays typed: each condition stays a typed boolean (`Setup.simp_base`), the simplified body is
typed (`simpStmts_base_typed`) and so is its sweep (`sweepStmts_typed`), and the swept body
modifies only outputs and variables it declares, since a variable it modifies without declaring
it is declared on entry, so the original body could not declare it.

Key definitions: `CtxOK`. Key theorems: `simplifyProcedure_typed`. -/

public section

namespace Core.SimplifyTyping

open Lambda Imperative TypeSpec Simplify

/-- What the results on procedures and lemmas assume of a context `C` a declaration is typed in,
    with `base` the context Simplify starts from: `Setup C base`, and `base` records no value. -/
structure CtxOK (C : LContext CoreLParams) (base : Ctx) : Prop extends Setup C base where
  values : base.values.toList = []

/-- A context recording no value has `ValuesOK` values over any scopes. -/
private theorem CtxOK.valuesOK {C : LContext CoreLParams} {base : Ctx} (h : CtxOK C base)
    (ts : TypeScopes) : ValuesOK C ts base.foldFactory base.values := fun _ _ hm => by
  rw [h.values] at hm
  cases hm

/-- **Simplifying a typed, operator-consistent expression with ground annotations from a `CtxOK`
    context keeps it typed with ground annotations.** -/
theorem CtxOK.simplifyExpr_typed {C : LContext CoreLParams} {base : Ctx} (h : CtxOK C base)
    {ts : TypeScopes} {e : Expression.Expr} {τ : LMonoTy} (he : ExprWellTyped C ts e τ)
    (hops : OpsConsistent base.foldFactory e) (hg : annotTyVars e = []) :
    ExprWellTyped C ts (simplifyExpr base e) τ ∧ annotTyVars (simplifyExpr base e) = [] :=
  have hgood := h.simp_base (h.valuesOK ts) (Good.of_exprWellTyped he hops hg)
  ⟨hgood.exprWellTyped, hgood.annotTyVars⟩

/-- A value of a map with its values mapped by `g` is the image of a value of the map. -/
private theorem mem_values_map {α β : Type} {m : ListMap α β} {g : β → β} {c : β}
    (h : c ∈ ListMap.values (m.map fun x => (x.1, g x.2))) : ∃ c₀ ∈ m.values, c = g c₀ := by
  rw [ListMap.values_map_snd] at h
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 h
  exact ⟨c₀, hc₀, rfl⟩

mutual
/-- A statement without calls calls no procedure. -/
private theorem calledProcedureNames_stmt :
    ∀ s : Statement, Statement.noCalls s = true → Statement.calledProcedureNames s = []
  | .cmd (.cmd c), _ => by simp
  | .cmd (.call ..), h => by obtain ⟨_, hc⟩ := exists_baseCmd_of_noCalls h; cases hc
  | .block l ss md, h => by
    rw [Statement.calledProcedureNames_block]; exact calledProcedureNames_stmts ss (noCalls_block h)
  | .ite c ts es md, h => by
    rw [Statement.calledProcedureNames_ite, calledProcedureNames_stmts ts (noCalls_ite h).1,
      calledProcedureNames_stmts es (noCalls_ite h).2]; rfl
  | .loop g m i b md, h => by
    rw [Statement.calledProcedureNames_loop]; exact calledProcedureNames_stmts b (noCalls_loop h)
  | .exit l md, _ => Statement.calledProcedureNames_exit l md

/-- A statement list without calls calls no procedure. -/
private theorem calledProcedureNames_stmts :
    ∀ ss : List Statement, Statements.noCalls ss = true → Statements.calledProcedureNames ss = []
  | [], _ => Statements.calledProcedureNames_nil
  | s :: rest, h => by
    rw [Statements.calledProcedureNames_cons, calledProcedureNames_stmt s (noCalls_cons h).1,
      calledProcedureNames_stmts rest (noCalls_cons h).2]; rfl
end

/-- A variable a typed statement list modifies without declaring it is declared on entry; so the
    swept, simplified body of a procedure whose original body modifies only outputs and variables
    it declares does too. -/
private theorem modRights_out {P P' : Program} {C : LContext CoreLParams}
    {ts₀ ts' ts'' : TypeScopes} {ss out : List Statement} {outs : List CoreIdent}
    (hty : StatementsWellTyped P C ts₀ [] ss ts') (hout : StatementsWellTyped P' C ts₀ [] out ts'')
    (hmod : ∀ v ∈ Block.modifiedVars out, v ∈ Block.modifiedVars ss)
    (hm : ∀ v ∈ Block.modifiedVars ss, v ∈ outs ++ Block.definedVars ss false) :
    ∀ v ∈ Block.modifiedVars out, v ∈ outs ++ Block.definedVars out false := by
  intro v hv
  by_cases hd : v ∈ Block.definedVars out false
  · exact List.mem_append_right _ hd
  · obtain ⟨mty, hmty⟩ := (hout.find?_of_not_defined hd).2 hv
    rcases List.mem_append.1 (hm v (hmod v hv)) with h | h
    · exact List.mem_append_left _ h
    · rw [hty.defined_fresh v h] at hmty
      cases hmty

/-- Simplifying a procedure keeps its header. -/
theorem simplifyProcedure_header (base : Ctx) (proc : Procedure) :
    (simplifyProcedure base proc).header = proc.header := by
  cases hb : proc.body <;> (unfold simplifyProcedure; simp only [simplifySpec, hb])

/-- **Simplifying a procedure keeps it typed.** In a context `C` that is `CtxOK` for `base`, a
    procedure without type parameters or control-flow graph body, typed in `C`, whose structured
    body has no loops or calls and has its expressions `ExprOK` over the factory of `base`, is
    typed in any program once simplified, when its conditions are operator-consistent over the
    fold factory of `base`. -/
theorem simplifyProcedure_typed {C : LContext CoreLParams} {base : Ctx} (hC : CtxOK C base)
    {P P' : Program} {ts : TypeScopes} {proc : Procedure} (h : ProcWellTyped P C ts proc)
    (hnames : ∀ n ∈ programNamesOfKind P' .type, n ∈ programNamesOfKind P .type)
    (hops : ∀ c ∈ proc.spec.preconditions.values ++ proc.spec.postconditions.values,
      OpsConsistent base.foldFactory c.expr)
    (hta : proc.header.typeArgs = []) (hcfg : ∀ g o, proc.body ≠ .cfg g o)
    (hss : ∀ ss opq, proc.body = .structured ss opq →
      Block.exprsOKIn base.factory (fun x => proc.paramTys.lookup x) ss ∧
        Block.noLoops ss = true ∧ Statements.noCalls ss = true) :
    ProcWellTyped P' C ts (simplifyProcedure base proc) := by
  have hground : ∀ v ∈ procCollect annotTyVars LMonoTy.freeVars proc, False := fun v hv => by
    have h' := h.annotTyVarsBound v hv
    rw [hta] at h'
    cases h'
  have hcond : ∀ c ∈ proc.spec.preconditions.values ++ proc.spec.postconditions.values,
      annotTyVars c.expr = [] := fun c hc => List.eq_nil_iff_forall_not_mem.2 fun v hv => by
    refine hground v ?_
    simp only [procCollect, List.mem_append, List.mem_flatMap]
    rcases List.mem_append.1 hc with hc | hc
    · exact .inl (.inl ⟨c, hc, hv⟩)
    · exact .inl (.inr ⟨c, hc, hv⟩)
  -- The simplified conditions.
  have hpre : ∀ c ∈ (simplifySpec base proc).spec.preconditions.values,
      ExprWellTyped C (procInputScopes ts proc) c.expr .bool ∧ annotTyVars c.expr = [] := by
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := mem_values_map
      (g := fun c : Procedure.Check => { c with expr := simplifyExpr base c.expr }) hc
    exact hC.simplifyExpr_typed (h.preconditionsTyped c₀ hc₀)
      (hops c₀ (List.mem_append_left _ hc₀)) (hcond c₀ (List.mem_append_left _ hc₀))
  have hpost : ∀ c ∈ (simplifySpec base proc).spec.postconditions.values,
      ExprWellTyped C (procBodyScopes ts proc) c.expr .bool ∧ annotTyVars c.expr = [] := by
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := mem_values_map
      (g := fun c : Procedure.Check => { c with expr := simplifyExpr base c.expr }) hc
    exact hC.simplifyExpr_typed (h.postconditionsTyped c₀ hc₀)
      (hops c₀ (List.mem_append_right _ hc₀)) (hcond c₀ (List.mem_append_right _ hc₀))
  -- The installed body, typed, with ground annotations and the modification rights.
  have hbody : ProcBodyWellTyped P' C (procBodyScopes ts proc) (simplifyProcedure base proc).body ∧
      bodyCollect annotTyVars LMonoTy.freeVars (simplifyProcedure base proc).body = [] ∧
      ∀ v ∈ HasVarsImp.modifiedVars (P := Expression) (simplifyProcedure base proc).body,
        v ∈ proc.header.outputs.keys ++
          HasVarsImp.definedVars (P := Expression) (simplifyProcedure base proc).body false := by
    have hbt := h.bodyTyped
    have hm := h.modRights
    have hbc : bodyCollect annotTyVars LMonoTy.freeVars proc.body = [] :=
      List.eq_nil_iff_forall_not_mem.2 fun v hv => hground v (by
        simp only [procCollect, List.mem_append]; exact .inr hv)
    cases hb : proc.body with
    | cfg g o => exact absurd hb (hcfg g o)
    | abstract =>
      have hs : (simplifyProcedure base proc).body = .abstract := by
        unfold simplifyProcedure; simp only [simplifySpec, hb]
      rw [hs]
      exact ⟨.abstract, rfl, fun v hv => nomatch hv⟩
    | structured ss opq =>
      obtain ⟨hok, hnl, hnc⟩ := hss ss opq hb
      rw [hb] at hbt hm hbc
      obtain ⟨_, ts', _, hty⟩ := hbt
      have hs : (simplifyProcedure base proc).body =
          .structured (checkedBody base (simplifySpec base proc) ss) opq := by
        unfold simplifyProcedure; simp only [simplifySpec, hb]
      rw [hs]
      simp only [checkedBody]
      split
      · obtain ⟨hty₁, hgr₁, hnl₁, hnc₁, hmod₁, -⟩ := simpStmts_base_typed hC.toSetup (P' := P')
          (hC.valuesOK _) hnl hnc hty hok hbc
        obtain ⟨_, hty₂, -, -, hmod₂, hgr₂⟩ := sweepStmts_typed base.factory _ _ [] hty₁ hnl₁ hnc₁
        refine ⟨.structured _ _ _ hty₂, hgr₂ hgr₁, fun v hv => ?_⟩
        exact modRights_out hty hty₂ (fun v hv => hmod₁ ▸ hmod₂ v hv) hm v hv
      · exact ⟨.structured _ _ _ (hty.program_congr_calls hnames (by
          intro n hn
          rw [calledProcedureNames_stmts ss hnc] at hn
          cases hn)), hbc, hm⟩
  have hhdr := simplifyProcedure_header base proc
  have hspec : (simplifyProcedure base proc).spec = (simplifySpec base proc).spec := by
    cases hb : proc.body <;> (unfold simplifyProcedure; simp only [simplifySpec, hb])
  have hin : procInputScopes ts (simplifyProcedure base proc) = procInputScopes ts proc := by
    unfold procInputScopes; rw [hhdr]
  have hbs : procBodyScopes ts (simplifyProcedure base proc) = procBodyScopes ts proc := by
    unfold procBodyScopes; rw [hhdr]
  refine { inputsNodup := hhdr ▸ h.inputsNodup, outputsNodup := hhdr ▸ h.outputsNodup,
           oldNamesFresh := hhdr ▸ h.oldNamesFresh, inoutTypesEqual := hhdr ▸ h.inoutTypesEqual,
           typeArgsNodup := hhdr ▸ h.typeArgsNodup, noUndeclaredVars := hhdr ▸ h.noUndeclaredVars,
           annotTyVarsBound := fun v hv => ?_,
           signatureWellKinded := hhdr ▸ h.signatureWellKinded,
           modRights := hhdr ▸ hbody.2.2,
           preconditionsTyped := fun c hc => ?_, postconditionsTyped := fun c hc => ?_,
           bodyTyped := hbs ▸ hbody.1 }
  · exfalso
    simp only [procCollect, hspec, hbody.2.1, List.append_nil, List.mem_append,
      List.mem_flatMap] at hv
    rcases hv with ⟨c, hc, hv⟩ | ⟨c, hc, hv⟩
    · rw [(hpre c hc).2] at hv; cases hv
    · rw [(hpost c hc).2] at hv; cases hv
  · rw [hin]; rw [hspec] at hc; exact (hpre c hc).1
  · rw [hbs]; rw [hspec] at hc; exact (hpost c hc).1

end Core.SimplifyTyping

end
