/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.PassiveVCOverapproxSpec
public import Strata.Transform.ProcBodyVerifyTypeCheck
import all Strata.Transform.WP.WPCoreTypeCheck
import all Strata.Transform.PassiveVCContractTypeCheck
import all Strata.Transform.PassiveVCOverapproxSpec
import all Strata.Languages.Core.Typing.Soundness.Core
import all Strata.Languages.Core.Typing.Props.TypingSpecProps
import all Strata.Transform.ProcBodyVerify
import all Strata.DL.Imperative.Cmd
import Strata.Util.ListMapProps

/-! # Type checking establishes the precondition of the structured passive VC phase

For every procedure with a structured body of a monomorphic program that `Core.typeCheck`
returns, the statement list that checks the body against the contract (`verifyStmts`) meets
`StructuredPre` (`Core.PassiveVC.typeCheck_structuredPre`): it reads only variables it declares
before and every `exit` names an enclosing block (`ProcBodyVerify.typeCheck_verifyStmts_closed`),
and, each `old` snapshot reading its parameter at the parameter's type, it is well typed with
nothing in scope at its entry: the declarations of the parameters and of the snapshots give the
typing under which the contract-wrapped body is well typed (`WP.contractWrapped_wt`).
`StructuredPre` holds for a well-typed procedure without type parameters in any global scopes
that bind nothing (`structuredPre_verifyStmts_of_procWellTyped`, from
`ProcBodyVerify.verifyStmts_closed_of_procWellTyped`, `wellTyped_verifyStmts_of_procWellTyped`
and the check redeclaring no name in scope), whose body then has no snapshot read to type
(`typeOldSnapshots_body_of_procWellTyped`).

Key theorems: `Core.PassiveVC.typeCheck_structuredPre`,
`Core.PassiveVC.structuredPre_verifyStmts_of_procWellTyped`,
`Core.PassiveVC.wellTyped_verifyStmts_of_procWellTyped`. -/

namespace Core
namespace PassiveVC

open Lambda Imperative Imperative.WP TypeSpec WP

/-- The typing `Γ` extended with the declarations `D`, one after the other, each at the
    monomorphic scheme of its type. -/
private def extAll (Γ : VarTyping Expression) (D : List (CoreIdent × LMonoTy)) :
    VarTyping Expression :=
  D.foldl (fun Γ q => Γ.extend [(q.1, .forAll [] q.2)]) Γ

/-- A name no declaration of `D` declares keeps its type. -/
private theorem extAll_of_not_mem {Γ : VarTyping Expression} {D : List (CoreIdent × LMonoTy)}
    {y : CoreIdent} (h : y ∉ D.map Prod.fst) : extAll Γ D y = Γ y := by
  induction D generalizing Γ with
  | nil => rfl
  | cons q D ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [extAll, List.foldl_cons] at ih ⊢
    rw [ih h.2, VarTyping.extend_singleton]
    simp [h.1]

/-- A name `D` declares once has the type of its declaration. -/
private theorem extAll_of_mem {Γ : VarTyping Expression} {D : List (CoreIdent × LMonoTy)}
    {y : CoreIdent} {t : LMonoTy} (hnd : (D.map Prod.fst).Nodup) (h : (y, t) ∈ D) :
    extAll Γ D y = some (.forAll [] t) := by
  induction D generalizing Γ with
  | nil => cases h
  | cons q D ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [extAll, List.foldl_cons] at ih ⊢
    rcases List.mem_cons.1 h with rfl | h
    · have h1 := extAll_of_not_mem (Γ := Γ.extend [(y, .forAll [] t)]) hnd.1
      simp only [extAll] at h1
      rw [h1, VarTyping.extend_singleton]
      simp
    · exact ih hnd.2 h

/-- Declarations at ground types keep a typing ground. -/
private theorem extAll_ground {Γ : VarTyping Expression} {D : List (CoreIdent × LMonoTy)}
    (hD : ∀ q ∈ D, q.2.IsGround) (hΓ : ∀ x T, Γ x = some T → Ground T) :
    ∀ x T, extAll Γ D x = some T → Ground T := by
  induction D generalizing Γ with
  | nil => exact hΓ
  | cons q D ih =>
    refine ih (fun q h => hD q (List.mem_cons_of_mem _ h)) fun x T h => ?_
    change Γ.extend [(q.1, .forAll [] q.2)] x = some T at h
    rw [VarTyping.extend_singleton] at h
    dsimp only at h
    split at h
    · cases h
      exact ⟨q.2, rfl, hD q List.mem_cons_self⟩
    · exact hΓ x T h

/-- A statement list whose deterministic declarations have typed right-hand sides has no
    snapshot read to type: an unannotated variable is not a typed expression. -/
private theorem typeOldSnapshots_of_rhsTyped {Γ : VarTyping Expression} :
    ∀ {ss : Statements}, Block.rhsTyped Expression.Typed Γ ss → typeOldSnapshots ss = ss
  | [], _ => rfl
  | s :: ss, h => by
    have ih := typeOldSnapshots_of_rhsTyped h.2
    simp only [typeOldSnapshots, List.map_cons] at ih ⊢
    rw [ih]
    congr 1
    rcases s with c | _ | _ | _ | _ | _ <;> try rfl
    have hc := h.1
    simp only [Command.typeOldSnapshot]
    split
    · rename_i hcm
      cases hcm
      obtain ⟨_, -, -, ha, -⟩ := hc
      obtain ⟨_, h, -⟩ := ha _ none (by
        rw [Lambda.LExpr.freeVars_read_identifier]; exact List.mem_singleton_self _)
      cases h
    · rfl

/-- The snapshot of each in-out parameter, its read typed at the parameter's type. -/
private theorem typeOldSnapshots_oldInits (h : Procedure.Header) :
    typeOldSnapshots (ProcBodyVerify.oldInits h) = h.getInoutParams.toList.map fun q =>
      Statement.init (CoreIdent.mkOld q.1.name) (LTy.forAll [] q.2)
        (.det (LExpr.read (ExprSourceLoc.synthesized "transform") q.1 (some q.2))) #[] := by
  simp only [typeOldSnapshots, ProcBodyVerify.oldInits, List.map_map, Function.comp_def]
  exact List.map_congr_left fun q _ => by simp [Command.typeOldSnapshot]

/-- The declarations of the parameters have no snapshot read to type. -/
private theorem typeOldSnapshots_paramInits (h : Procedure.Header) :
    typeOldSnapshots (ProcBodyVerify.paramInits h) = ProcBodyVerify.paramInits h := by
  simp only [typeOldSnapshots, ProcBodyVerify.paramInits, List.map_map, Function.comp_def]
  rfl

/-- Unconstrained declarations at ground types, followed by `rest`, meet the parts of
    `Statements.WellTyped` under `Γ` when `rest` meets them under `Γ` extended with the
    declarations. -/
private theorem wt_nondetInits {Γ : VarTyping Expression} {D : List (CoreIdent × LMonoTy)}
    {rest : Statements} (hD : ∀ q ∈ D, q.2.IsGround) (hr : WT (extAll Γ D) rest) :
    WT Γ (D.map (fun q => Statement.init q.1 (.forAll [] q.2) .nondet #[]) ++ rest) := by
  induction D generalizing Γ with
  | nil => exact hr
  | cons q D ih =>
    have ih := ih (fun q h => hD q (List.mem_cons_of_mem _ h)) hr
    exact ⟨⟨trivial, ih.1⟩, ⟨trivial, ih.2.1⟩, ⟨(fun _ _ h => nomatch h : Γ.annotates []),
      ih.2.2.1⟩, ⟨⟨fun _ => trivial, fun _ => ⟨q.2, rfl, hD q List.mem_cons_self⟩⟩, ih.2.2.2⟩⟩

/-- Snapshot declarations, each reading a variable that `Γ` types at the snapshot's ground
    type and that no snapshot declares, followed by `rest`, meet the parts of
    `Statements.WellTyped` under `Γ` when `rest` meets them under `Γ` extended with the
    snapshots. -/
private theorem wt_snapshots {Γ : VarTyping Expression} {G : List (CoreIdent × LMonoTy)}
    {rest : Statements}
    (hG : ∀ q ∈ G, q.2.IsGround ∧ Γ q.1 = some (.forAll [] q.2) ∧
      ∀ q' ∈ G, CoreIdent.mkOld q'.1.name ≠ q.1)
    (hr : WT (extAll Γ (G.map fun q => (CoreIdent.mkOld q.1.name, q.2))) rest) :
    WT Γ (G.map (fun q => Statement.init (CoreIdent.mkOld q.1.name) (LTy.forAll [] q.2)
      (.det (LExpr.read (ExprSourceLoc.synthesized "transform") q.1 (some q.2))) #[]) ++
      rest) := by
  induction G generalizing Γ with
  | nil => exact hr
  | cons q G ih =>
    obtain ⟨hg, hq, -⟩ := hG q List.mem_cons_self
    have ih := ih (Γ := Γ.extend [(CoreIdent.mkOld q.1.name, .forAll [] q.2)]) (fun q' h => by
      obtain ⟨hg', hq', hn⟩ := hG q' (List.mem_cons_of_mem _ h)
      refine ⟨hg', ?_, fun q'' h'' => hn q'' (List.mem_cons_of_mem _ h'')⟩
      rw [VarTyping.extend_singleton]
      simp [Ne.symm (hn q List.mem_cons_self), hq']) hr
    refine ⟨⟨⟨q.2, rfl, hg, fun x τ? hx => ⟨q.2, ?_, hg⟩, .read (fun c hc => by simp at hc)⟩, ih.1⟩, ⟨trivial, ih.2.1⟩,
      ⟨fun x ty hx => ?_, ih.2.2.1⟩,
      ⟨⟨fun _ => trivial, fun _ => ⟨q.2, rfl, hg⟩⟩, ih.2.2.2⟩⟩
    · simp only [Lambda.LExpr.freeVars_read_identifier, List.mem_singleton, Prod.mk.injEq] at hx
      exact hx.2
    · simp only [HasTypedVarsImp.typedReadVars, CmdExt.typedReadVars, Cmd.getTypedVars,
        ExprOrNondet.getTypedVars, HasFvars.getTypedFvars, Expression.typedFvars,
        LExpr.freeVars_read, LocShape.toVar?_identifier, Option.toList_some, List.map_cons,
        List.map_nil, LocShape.children_identifier, List.flatMap_nil, List.append_nil,
        Option.map_some, Option.some.injEq, List.filterMap_cons_some, List.filterMap_nil,
        List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact hq

/-- A well-typed statement declares in its scope only names in scope at its end. -/
private theorem scopeDefs_found {P : Program} {C : LContext CoreLParams} {ts ts' : TypeScopes}
    {L : List String} {s : Statement} (h : StatementWellTyped P C ts L s ts')
    {x : Expression.Ident} (hx : x ∈ Stmt.scopeDefs s) : (ts'.find? x).isSome := by
  cases h with
  | cmd =>
    rename_i hc
    cases hc with
    | cmd =>
      rename_i hc
      cases hc <;> simp only [Stmt.scopeDefs, Command.definedVars, CmdExt.definedVars,
        Cmd.definedVars, List.mem_singleton, List.not_mem_nil] at hx
      all_goals subst hx; rw [Strata.Util.HMaps.Equiv.find? ‹_› _,
        Strata.Util.HMaps.find?_insert_self]; rfl
    | call => simp [Stmt.scopeDefs, Command.definedVars, CmdExt.definedVars] at hx
  | _ => simp [Stmt.scopeDefs] at hx

mutual

/-- **A well-typed statement redeclares no name in scope**: with the names `D` in its entry
    scopes, it meets `Stmt.NoShadow D`. -/
private theorem stmt_noShadow {P : Program} {C : LContext CoreLParams} {ts ts' : TypeScopes}
    {L : List String} {s : Statement} (h : StatementWellTyped P C ts L s ts')
    {D : List Expression.Ident} (hD : ∀ x ∈ D, (ts.find? x).isSome) : Stmt.NoShadow D s :=
  match h with
  | .cmd _ _ _ _ _ hc => by
    intro x hx hxD
    cases hc with
    | cmd =>
      rename_i hc
      cases hc <;> simp only [Command.definedVars, CmdExt.definedVars, Cmd.definedVars,
        List.mem_singleton, List.not_mem_nil] at hx
      all_goals subst hx; exact absurd (hD _ hxD) (by simp_all)
    | call => simp [Command.definedVars, CmdExt.definedVars] at hx
  | .block _ _ _ _ _ _ _ _ _ hb _ => stmts_noShadow hb hD
  | .ite_det _ _ _ _ _ _ _ _ _ _ _ ht he _ => ⟨stmts_noShadow ht hD, stmts_noShadow he hD⟩
  | .ite_nondet _ _ _ _ _ _ _ _ _ ht he _ => ⟨stmts_noShadow ht hD, stmts_noShadow he hD⟩
  | .loop _ _ _ _ _ _ _ _ _ _ _ _ _ hb _ => stmts_noShadow hb hD
  | .exit _ _ _ _ _ _ _ _ => trivial

/-- **A well-typed statement list redeclares no name in scope**: with the names `D` in its
    entry scopes, it meets `Block.NoShadow D`. -/
private theorem stmts_noShadow {P : Program} {C : LContext CoreLParams} {ts ts' : TypeScopes}
    {L : List String} {ss : Statements} (h : StatementsWellTyped P C ts L ss ts')
    {D : List Expression.Ident} (hD : ∀ x ∈ D, (ts.find? x).isSome) : Block.NoShadow D ss :=
  match h with
  | .nil _ _ _ _ _ => trivial
  | .cons _ _ _ _ _ _ _ hs hss => ⟨stmt_noShadow hs hD, stmts_noShadow hss fun x hx =>
      (List.mem_append.1 hx).elim (scopeDefs_found hs) fun hx => by
        obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 (hD x hx)
        simp [StatementWellTyped.scopeExtends hs x T hT]⟩

end

/-- **The check of a well-typed procedure's structured body redeclares no name in scope**
    (`Block.NoShadow [] (verifyStmts p body)`): the parameters and the snapshots have distinct
    names, the contract's commands declare nothing, and the body, typed over the scopes of the
    parameters and the snapshots, redeclares none of them. -/
private theorem noShadow_verifyStmts {P : Program} {C : LContext CoreLParams} {ts : TypeScopes}
    {p : Procedure} (hproc : ProcWellTyped P C ts p) {body : Statements} {opq : Bool}
    (hb : p.body = .structured body opq) : Block.NoShadow [] (verifyStmts p body) := by
  have hbody := hproc.bodyTyped
  rw [hb] at hbody
  cases hbody with
  | structured _ ts' _ hss =>
  have hsplit : verifyStmts p body = (ProcBodyVerify.paramInits p.header ++
      ProcBodyVerify.oldInits p.header ++ (Check.assumes p.spec.preconditions).map Stmt.cmd) ++
      (body ++ (Check.asserts p.spec.postconditions).map Stmt.cmd) := by
    simp [verifyStmts, Procedure.contractWrapped]
  have hdefs : (ProcBodyVerify.paramInits p.header ++ ProcBodyVerify.oldInits p.header ++
      (Check.assumes (C := Command) p.spec.preconditions).map Stmt.cmd).flatMap Stmt.scopeDefs =
      (p.header.inputs.toList ++ p.header.getOutputOnlyParams.toList).map Prod.fst ++
        p.header.getInoutParams.toList.map fun q => CoreIdent.mkOld q.1.name := by
    simp [ProcBodyVerify.paramInits, ProcBodyVerify.oldInits, Statement.init, Stmt.scopeDefs,
      Command.definedVars, CmdExt.definedVars, Cmd.definedVars, Check.assumes,
      HasPassiveCmds.assume, List.flatMap_map, ← List.map_eq_flatMap]
  have hpost : ∀ D', Block.NoShadow D'
      ((Check.asserts (C := Command) p.spec.postconditions).map Stmt.cmd) := fun D' => by
    have hnil : ((Check.asserts (C := Command) p.spec.postconditions).map Stmt.cmd).flatMap
        Stmt.scopeDefs = [] := List.flatMap_eq_nil_iff.2 fun s hs => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hs
      obtain ⟨⟨l, e, attr, md⟩, -, rfl⟩ := List.mem_map.1 hc
      cases attr <;> rfl
    have h := Block.NoShadow.cmds_append (X := []) (D := D')
      (fun s hs => (List.mem_map.1 hs).imp fun c h => h.2.symm) (hnil ▸ List.nodup_nil)
      (fun x hx => by simp [hnil] at hx) trivial
    rwa [List.append_nil] at h
  have hnd := declNames_nodup hproc
  rw [← hdefs] at hnd
  rw [hsplit]
  refine Block.NoShadow.cmds_append (fun s hs => ?_) hnd (fun _ _ h => nomatch h)
    (Block.NoShadow.append_of_forall (stmts_noShadow hss fun x hx => ?_) hpost)
  · simp only [ProcBodyVerify.paramInits, ProcBodyVerify.oldInits, List.mem_append,
      List.mem_map] at hs
    rcases hs with (⟨q, -, rfl⟩ | ⟨q, -, rfl⟩) | ⟨c, -, rfl⟩ <;> exact ⟨_, rfl⟩
  rw [List.append_nil, hdefs] at hx
  rw [procBodyScopes_find?]
  simp only [List.map_append, List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · obtain ⟨t, ht⟩ := formalsScope_find?_isSome_of_mem_keys _ (ListMap.keys_eq_map_fst _ ▸ hx)
    rw [show (formalsScope p.header.inputs).find? x = some t from ht]; rfl
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    obtain ⟨t, ht⟩ := formalsScope_find?_isSome_of_mem_keys p.header.outputs
      (ListMap.keys_eq_map_fst _ ▸ List.mem_map_of_mem (List.mem_filter.1 hq).1)
    rw [ht]
    cases (formalsScope p.header.inputs).find? q.1 <;> rfl
  · obtain ⟨t, ht⟩ := formalsScope_find?_isSome_of_mem_keys
      (oldInoutSig p.header.getInoutParams.toList)
      (by rw [ListMap.keys_eq_map_fst]; simpa [oldInoutSig, List.map_map] using hx)
    rw [ht]
    cases (formalsScope p.header.inputs).find? x <;>
      cases (formalsScope p.header.outputs).find? x <;> rfl

public section

/-- **The checking list of a well-typed procedure is well typed**: for a procedure `p` without
    type parameters, well typed in global scopes that bind nothing, with a structured body
    `body`, `verifyStmts p body` is well typed with nothing in scope at its entry once its
    snapshot reads are typed (the typing part of `StructuredPre`). -/
theorem wellTyped_verifyStmts_of_procWellTyped {P : Program} {C0 : LContext CoreLParams}
    {ts : TypeScopes} {p : Procedure} (hproc : ProcWellTyped P C0 ts p)
    (hts : ∀ x, ts.find? x = none) (hta : p.header.typeArgs = []) {body : Statements}
    {opq : Bool} (hb : p.body = .structured body opq) :
    Statements.WellTyped (fun _ => none) (typeOldSnapshots (verifyStmts p body)) := by
  have hgr : ∀ t ∈ p.header.inputs.values ++ p.header.outputs.values, t.IsGround := fun t ht =>
    isGround_of_freeVars_nil t (List.eq_nil_iff_forall_not_mem.2
      fun a ha => by simpa [hta] using hproc.typeArg_of_mem_freeVars_formal ht ha)
  have hin : ∀ q ∈ p.header.inputs.toList, q.2.IsGround := fun q hq => hgr q.2
    (List.mem_append_left _ (by rw [ListMap.values_eq_map_snd]; exact List.mem_map_of_mem hq))
  have hout : ∀ q ∈ p.header.outputs.toList, q.2.IsGround := fun q hq => hgr q.2
    (List.mem_append_right _ (by rw [ListMap.values_eq_map_snd]; exact List.mem_map_of_mem hq))
  have hnd := declNames_nodup hproc
  rw [List.nodup_append] at hnd
  obtain ⟨hndP, hndO, hdis⟩ := hnd
  have hsubG : ∀ q ∈ p.header.getInoutParams.toList, q ∈ p.header.inputs.toList :=
    fun q hq => (List.mem_filter.1 hq).1
  have hinP : ∀ q ∈ p.header.inputs.toList,
      q ∈ p.header.inputs.toList ++ p.header.getOutputOnlyParams.toList :=
    fun q hq => List.mem_append_left _ hq
  have hDP : ∀ q ∈ p.header.inputs.toList ++ p.header.getOutputOnlyParams.toList,
      q.2.IsGround := fun q hq => (List.mem_append.1 hq).elim (hin q)
    fun hq => hout q (List.mem_filter.1 hq).1
  have hndO' : ((p.header.getInoutParams.toList.map fun q => (CoreIdent.mkOld q.1.name, q.2)).map
      Prod.fst).Nodup := by simpa [List.map_map, Function.comp_def] using hndO
  have hnotO : ∀ q ∈ p.header.inputs.toList ++ p.header.getOutputOnlyParams.toList,
      q.1 ∉ (p.header.getInoutParams.toList.map
        fun q => (CoreIdent.mkOld q.1.name, q.2)).map Prod.fst := fun q hq hm => by
    rw [List.map_map] at hm
    exact hdis _ (List.mem_map_of_mem hq) _ hm rfl
  have hI2 : Inv (procBodyScopes ts p)
      (extAll (extAll (fun _ => none) (p.header.inputs.toList ++
        p.header.getOutputOnlyParams.toList))
        (p.header.getInoutParams.toList.map fun q => (CoreIdent.mkOld q.1.name, q.2))) := by
    refine ⟨fun x T hT => ?_, extAll_ground (fun q hq => ?_) (extAll_ground hDP
      fun _ _ h => nomatch h)⟩
    · rcases procBodyScopes_find?_some (hts x) hproc.inputsNodup
          hproc.outputsNodup hT with ⟨t, ht, rfl⟩ | ⟨hx, t, ht, rfl⟩ | ⟨-, -, g, t, hg, rfl, rfl⟩
      · rw [extAll_of_not_mem (hnotO _ (hinP _ ht)), extAll_of_mem hndP (hinP _ ht)]
      · have hm : (x, t) ∈ p.header.inputs.toList ++ p.header.getOutputOnlyParams.toList :=
          List.mem_append_right _ (List.mem_filter.2 ⟨ht, by
            simpa [ListMap.keys_eq_map_fst] using hx⟩)
        rw [extAll_of_not_mem (hnotO _ hm), extAll_of_mem hndP hm]
      · exact extAll_of_mem hndO' (List.mem_map.2 ⟨(g, t), hg, rfl⟩)
    · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      exact hin q' (hsubG q' hq')
  have hW := contractWrapped_wt hproc hts hta hb hI2
  have happ : ∀ a b : Statements, typeOldSnapshots (a ++ b) =
      typeOldSnapshots a ++ typeOldSnapshots b := fun a b => List.map_append
  have hWall : WT (fun _ => none) (typeOldSnapshots (verifyStmts p body)) := by
    rw [verifyStmts, happ, happ, typeOldSnapshots_paramInits, typeOldSnapshots_oldInits,
      typeOldSnapshots_of_rhsTyped hW.1, List.append_assoc]
    refine wt_nondetInits hDP (wt_snapshots (fun q hq => ⟨hin q (hsubG q hq), ?_, ?_⟩) hW)
    · exact extAll_of_mem hndP (hinP _ (hsubG q hq))
    · intro q' hq' he
      exact hnotO q (hinP _ (hsubG q hq)) (he ▸ List.mem_map.2 ⟨_, List.mem_map.2 ⟨q', hq', rfl⟩,
        rfl⟩)
  exact ⟨⟨hWall.1, hWall.2.1, hWall.2.2.1⟩, _, hWall.2.2.2⟩

/-- **The body of a well-typed procedure has no snapshot read to type**: for a procedure `p`
    without type parameters, well typed in global scopes that bind nothing, with a structured
    body `body`, `typeOldSnapshots body = body`. -/
theorem typeOldSnapshots_body_of_procWellTyped {P : Program} {C0 : LContext CoreLParams}
    {ts : TypeScopes} {p : Procedure} (hproc : ProcWellTyped P C0 ts p)
    (hts : ∀ x, ts.find? x = none) (hta : p.header.typeArgs = []) {body : Statements}
    {opq : Bool} (hb : p.body = .structured body opq) : typeOldSnapshots body = body := by
  have hW := contractWrapped_wt (Γ := fun x => Tys.get? p.paramTys x) hproc hts hta hb
    ⟨fun _ _ h => paramTys_of_procBodyScopes hproc hts h,
      fun _ _ h => ground_paramTys hproc hta h⟩
  have hr := hW.1
  simp only [Procedure.contractWrapped] at hr
  have h := typeOldSnapshots_of_rhsTyped hr
  simp only [typeOldSnapshots, List.map_append] at h
  obtain ⟨h1, -⟩ := List.append_inj h (by simp)
  exact (List.append_inj h1 (by simp)).2

/-- **The checking list of a well-typed procedure meets `StructuredPre`**: for a procedure `p`
    without type parameters, well typed in global scopes that bind nothing, with a structured
    body `body`, `verifyStmts p body` reads only variables it declares before, every `exit` in it
    names an enclosing block, it is well typed with nothing in scope once its snapshot reads are
    typed, and it redeclares no name in scope. -/
theorem structuredPre_verifyStmts_of_procWellTyped {P : Program} {C0 : LContext CoreLParams}
    {ts : TypeScopes} {p : Procedure} (hproc : ProcWellTyped P C0 ts p)
    (hts : ∀ x, ts.find? x = none) (hta : p.header.typeArgs = []) {body : Statements}
    {opq : Bool} (hb : p.body = .structured body opq) : StructuredPre (verifyStmts p body) := by
  obtain ⟨hfv, hex⟩ := ProcBodyVerify.verifyStmts_closed_of_procWellTyped hproc hts hb
  exact ⟨hfv, wellTyped_verifyStmts_of_procWellTyped hproc hts hta hb, hex,
    noShadow_verifyStmts hproc hb⟩

/-- **Type checking establishes the precondition of the structured passive VC phase**: for a
    monomorphic program that `Core.typeCheck` returns, given a factory or not and whatever extra
    functions it adds, the statement list `verifyStmts p body` that checks the structured body
    `body` of each of its procedures `p` against the contract meets `StructuredPre`. -/
theorem typeCheck_structuredPre (options : VerifyOptions) (program program' : Program)
    (factory : Option (Lambda.Factory CoreLParams)) (moreFns : Lambda.Factory CoreLParams)
    (h : Core.typeCheck options program factory moreFns = .ok program')
    (hana : program.CFGAnalysesCorrect)
    (hmono : program'.noPolymorphicProcedures = Bool.true) :
    ∀ p md body opq, Decl.proc p md ∈ program'.decls → p.body = .structured body opq →
      StructuredPre (verifyStmts p body) := by
  intro p md body opq hp hb
  obtain ⟨C, -, -, ⟨hwt, -⟩, -⟩ :=
    typeCheck_sound_output_extraFunctions options program program' factory moreFns h hana
  obtain ⟨C0, hproc⟩ := hwt.procWellTyped hp
  have hta : p.header.typeArgs = [] := by simpa using List.all_eq_true.1 hmono _ hp
  exact structuredPre_verifyStmts_of_procWellTyped hproc default_types_find? hta hb

end -- public section

end PassiveVC
end Core
