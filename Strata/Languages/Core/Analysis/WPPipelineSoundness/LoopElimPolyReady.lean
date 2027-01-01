/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.Transform.LoopElimProps
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.NamesAvoid

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.FactoryTransportFilter
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.LoopElimLabels
public import Strata.Languages.Core.Analysis.WPPipelineSoundness
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.PrefixesRecordedDef
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.LoopElimChecked
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.LoopCondsSimplifyOK
import Strata.Languages.Core.StatementProps
import Strata.Languages.Core.Analysis.WPPipelineSoundness.TypedOverStatePhases
import Strata.Languages.Core.Analysis.WPPipelineSoundness.LoopElimPrefixes
import Strata.Languages.Core.Analysis.WPPipelineSoundness.PrefixesRecorded
import Strata.Languages.Core.Analysis.WPPipelineSoundness.GroundAnnotsFacts
import Strata.DL.Imperative.StmtProps
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.LoopElimChecked
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.LoopElim
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.InsertLoopPolyReady
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.InsertLoopSimplifyReady
import all Strata.Transform.LoopElim
import all Strata.Transform.Simplify.Precondition
import all Strata.Languages.Core.Typing.Spec.TypingSpec
import all Strata.DL.Imperative.Stmt
import all Strata.DL.Imperative.Cmd
import all Strata.DL.Imperative.CmdCallFormals
import all Strata.Languages.Core.Statement
import all Strata.DL.Lambda.LExpr

/-! # Loop elimination keeps `PolyReady`

Loop elimination replaces each loop by its passive encoding (`Stmt.loopPassive`): a conditional on
the guard whose first branch is a block, labelled `arbLabel lp n`, of the havocs of the
loop-carried variables, the assumption of the guard and the body; then the havocs again and the
assumption of the negated guard. Over a context whose function table gives `Bool.Not` the scheme
`∀ a. a` (`univCtx`), a body typed by the type checker's rules stays typed with its loops
eliminated (`blockRel_wt`) when no block of the output is labelled like an enclosing one: the
havocs assign variables the scopes at the loop declare at monotypes (`block_modified`), and the
negation is an instance of `∀ a. a`. A run of the phase from a well-formed generator state labels
no block like an enclosing one where its input does not (`loopElimPhase_labelsOK`), so the phase
keeps `PolyBodiesTypeSpec` (`loopElimPhase_polyBodiesTypeSpec`). The encoding asks Simplify only
to accept the guard, its negation and `true` and to type the carried variables
(`blockRel_simpOK`), so the phase keeps `SimplifyReadyAtInstances` given the loop conditions type
checking accepts (`loopElimPhase_simplifyReady`). So, from the invariant of the totalized
segment, the phase keeps `PolyReady` (`loopElimPhase_polyReady`), ends every run in the
loop-free invariant (`loopElimPhase_inv`) and meets its obligation `LoopElimSound`
(`loopElim_holds`).

Key theorems: `blockRel_wt`, `blockRel_simpOK`, `loopElimPhase_polyBodiesTypeSpec`,
`loopElimPhase_simplifyReady`, `loopElimPhase_polyReady`, `loopElimPhase_inv`,
`loopElim_holds`. -/

public section

namespace Core.Specification.Analysis.WPPipeline.LoopElim

open Core Imperative Lambda TypeSpec InsertLoopPhase InsertLoopPhaseFacts
open Strata.Util (HMaps)

variable {lp : String}

/-! ## Typing of the encoding -/

/-- An imperative command typed by the type checker's rules is typed over `univCtx`, in a context
    with no constructor under a name of `loopCheckOpNames`. -/
private theorem cmd_univ {C : LContext CoreLParams} {ts ts' : TypeScopes} {c : Cmd Expression}
    (h : CmdWellTyped C ts c ts')
    (hc : ∀ n ∈ loopCheckOpNames, ∀ f, C.functions[n]? = some f → f.isConstr = Bool.false) :
    CmdWellTyped (univCtx C) ts c ts' := by
  have hu : ∀ {e mty}, ExprWellTyped C ts e mty → ExprWellTyped (univCtx C) ts e mty :=
    fun h => exprWellTyped_univ h (fun _ _ _ => rfl) hc
  cases h with
  | init_det x _ _ mty _ _ h1 h2 h3 h4 h5 h6 => exact .init_det _ _ _ _ _ _ _ h1 h2 h3 h4 (hu h5) h6
  | init_nondet x _ mty _ _ h1 h2 h3 h4 => exact .init_nondet _ _ _ _ _ _ h1 h2 h3 h4
  | set_det x _ _ _ _ h1 h2 h3 => exact .set_det _ _ _ _ _ _ h1 (hu h2) h3
  | set_nondet x _ _ _ h1 h2 => exact .set_nondet _ _ _ _ _ h1 h2
  | assert _ _ _ _ h1 h2 => exact .assert _ _ _ _ _ (hu h1) h2
  | check _ _ _ _ h1 h2 => exact .check _ _ _ _ _ (hu h1) h2
  | assume _ _ _ _ h1 h2 => exact .assume _ _ _ _ _ (hu h1) h2
  | cover _ _ _ _ h1 h2 => exact .cover _ _ _ _ _ (hu h1) h2


/-- A typed statement keeps the scopes' declaration of a variable it does not define. -/
private theorem find_of_not_defined {P : Program} {C : LContext CoreLParams} {ts ts' : TypeScopes}
    {L : List String} {s : Statement} (h : StatementWellTyped P C ts L s ts')
    {x : Expression.Ident} (hx : x ∉ Stmt.definedVars s false) : ts'.find? x = ts.find? x := by
  cases h with
  | cmd _ _ _ _ hc =>
    cases hc with
    | cmd _ _ hc =>
      cases hc with
      | init_det y _ _ _ _ _ _ _ _ _ _ hE | init_nondet y _ _ _ _ _ _ _ hE =>
        rw [hE.find? x, HMaps.find?_insert_ne _ _ _ _ fun h => hx (by
          simp [h, Stmt.definedVars, HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars])]
      | set_det _ _ _ _ _ _ _ hE | set_nondet _ _ _ _ _ hE | assert _ _ _ _ _ hE
      | check _ _ _ _ _ hE | assume _ _ _ _ _ hE | cover _ _ _ _ _ hE => exact hE.find? x
    | call _ _ _ _ _ _ _ _ _ _ _ _ _ _ hE => exact hE.find? x
  | block _ _ _ _ _ _ _ _ _ hE | ite_det _ _ _ _ _ _ _ _ _ _ _ _ hE
  | ite_nondet _ _ _ _ _ _ _ _ _ _ hE | loop _ _ _ _ _ _ _ _ _ _ _ _ _ hE
  | exit _ _ _ _ _ _ hE => exact hE.find? x

mutual
/-- **A variable a typed call-free statement assigns and does not define is declared at a
    monotype by the scopes before it.** -/
private theorem stmt_modified {P : Program} : ∀ {C : LContext CoreLParams} {ts ts' : TypeScopes}
    {L : List String} {s : Statement}, StatementWellTyped P C ts L s ts' →
    Statement.noCalls s = Bool.true → ∀ x ∈ Stmt.modifiedVars s, x ∉ Stmt.definedVars s false →
    ∃ mty, ts.find? x = some (.forAll [] mty)
  | _, _, _, _, _, .cmd _ _ _ _ _ hc, hn, x, hx, _ => by
    obtain ⟨c, rfl⟩ := exists_baseCmd_of_noCalls hn
    cases hc with
    | cmd _ _ hc =>
      cases hc <;>
        simp only [Stmt.modifiedVars, HasVarsImp.modifiedVars, CmdExt.modifiedVars,
          Cmd.modifiedVars, Expression.locVars_eq, List.mem_singleton, List.not_mem_nil] at hx
      all_goals (subst hx; exact ⟨_, by assumption⟩)
  | _, _, _, _, _, .block _ _ _ _ _ _ _ _ _ hb _, hn, x, hx, hd =>
    block_modified hb (noCalls_block hn) x hx (by simpa [Stmt.definedVars] using hd)
  | _, _, _, _, _, .ite_det _ _ _ _ _ _ _ _ _ _ _ ht he _, hn, x, hx, hd
  | _, _, _, _, _, .ite_nondet _ _ _ _ _ _ _ _ _ ht he _, hn, x, hx, hd => by
    simp only [Stmt.modifiedVars, List.mem_append] at hx
    simp only [Stmt.definedVars, Bool.false_eq_true, ↓reduceIte, List.mem_append, not_or] at hd
    exact hx.elim (block_modified ht (noCalls_ite hn).1 x · hd.1)
      (block_modified he (noCalls_ite hn).2 x · hd.2)
  | _, _, _, _, _, .loop _ _ _ _ _ _ _ _ _ _ _ _ _ hb _, hn, x, hx, hd =>
    block_modified hb (noCalls_loop hn) x hx (by simpa [Stmt.definedVars] using hd)
  | _, _, _, _, _, .exit _ _ _ _ _ _ _ _, _, x, hx, _ => by simp [Stmt.modifiedVars] at hx

/-- **A variable a typed call-free statement list assigns and does not define is declared at a
    monotype by the scopes before it.** -/
theorem block_modified {P : Program} : ∀ {C : LContext CoreLParams} {ts ts' : TypeScopes}
    {L : List String} {ss : Statements}, StatementsWellTyped P C ts L ss ts' →
    Statements.noCalls ss = Bool.true → ∀ x ∈ Block.modifiedVars ss,
    x ∉ Block.definedVars ss false → ∃ mty, ts.find? x = some (.forAll [] mty)
  | _, _, _, _, _, .nil _ _ _ _ _, _, x, hx, _ => by simp at hx
  | _, _, _, _, _, .cons _ _ _ _ _ _ _ hs hss, hn, x, hx, hd => by
    simp only [Block.modifiedVars, Block.definedVars, List.mem_append, not_or] at hx hd
    rcases hx with hx | hx
    · exact stmt_modified hs (noCalls_cons hn).1 x hx hd.1
    · obtain ⟨mty, h⟩ := block_modified hss (noCalls_cons hn).2 x hx hd.2
      exact ⟨mty, (find_of_not_defined hs hd.1).symm.trans h⟩
end

/-- Every label of `l :: L` is in `l :: L'` when every label of `L` is in `L'`. -/
private theorem cons_sub {l : String} {L L' : List String} (h : ∀ x ∈ L, x ∈ L') :
    ∀ x ∈ l :: L, x ∈ l :: L' := fun x hx =>
  (List.mem_cons.1 hx).elim (fun e => e ▸ List.mem_cons_self) fun hm =>
    List.mem_cons_of_mem _ (h x hm)

mutual
/-- **Eliminating the loops of a call-free statement keeps it typed by the type checker's
    rules**, over `univCtx`, within enclosing labels `L'` that hold those of the source, when the
    output labels no block like an enclosing one and the context has the facts the inserted
    negation needs (`CheckCtx`). -/
private theorem stmtRel_wt {P : Program} : ∀ {C : LContext CoreLParams} {ts ts' : TypeScopes}
    {L : List String} {s : Statement}, StatementWellTyped P C ts L s ts' →
    ∀ {s' : Statement} {L' : List String}, Imperative.LoopElim.StmtRel lp s s' →
      StmtLabelsOK (fun _ => True) L' s' → (∀ l ∈ L, l ∈ L') → Statement.noCalls s = Bool.true →
      CheckCtx C → StatementWellTyped P (univCtx C) ts L' s' ts'
  | _, _, _, _, _, .cmd _ _ _ _ _ hc, _, _, .cmd _, _, _, hn, hC => by
    obtain ⟨c, rfl⟩ := exists_baseCmd_of_noCalls hn
    cases hc with
    | cmd _ _ hc => exact .cmd _ _ _ _ _ (.cmd _ _ _ (cmd_univ hc hC.2))
  | _, _, _, _, _, .block _ _ _ _ _ _ _ _ _ hb hE, _, _, .block hr, .block _ hl hb', hL, hn, hC =>
    .block _ _ _ _ _ _ _ _ hl (blockRel_wt hb hr hb' (cons_sub hL) (noCalls_block hn) hC) hE
  | _, _, _, _, _, .ite_det _ _ _ _ _ _ _ _ _ _ hc ht he hE, _, _, .ite htr her, .ite hts hes,
      hL, hn, hC =>
    .ite_det _ _ _ _ _ _ _ _ _ _ (exprWellTyped_univ hc (fun _ _ _ => rfl) hC.2)
      (blockRel_wt ht htr hts hL (noCalls_ite hn).1 hC)
      (blockRel_wt he her hes hL (noCalls_ite hn).2 hC) hE
  | _, _, _, _, _, .ite_nondet _ _ _ _ _ _ _ _ _ ht he hE, _, _, .ite htr her, .ite hts hes,
      hL, hn, hC =>
    .ite_nondet _ _ _ _ _ _ _ _ _ (blockRel_wt ht htr hts hL (noCalls_ite hn).1 hC)
      (blockRel_wt he her hes hL (noCalls_ite hn).2 hC) hE
  | _, ts, _, _, _, .loop _ _ _ _ g _ _ body md _ hg _ _ hb hE, _, L', .loop n hr _, hlab, hL,
      hn, hC => by
    obtain ⟨hh, ha, hb'⟩ := loopPassive_labels_inv hlab
    have hnb := noCalls_loop hn
    have hcar : ∀ x ∈ Block.carriedVars body, ∃ mty, ts.find? x = some (.forAll [] mty) :=
      fun x hx => by
        simp only [Block.carriedVars, List.mem_filter, decide_eq_true_eq] at hx
        exact block_modified hb hnb x hx.1 hx.2
    have hhA : havocLabel lp n ∉ arbLabel lp n :: L' := fun h =>
      (List.mem_cons.1 h).elim (havocLabel_ne_arbLabel n n) hh
    have hbody := blockRel_wt hb hr hb' (fun l h => List.mem_cons_of_mem _ (hL l h)) hnb hC
    have hu := fun e (he : g = .det e) => exprWellTyped_univ (hg e he) (fun _ _ _ => rfl) hC.2
    cases g
    case' det e => refine .ite_det _ _ ts _ _ _ _ _ _ _ (hu e rfl) ?_ (.nil _ _ _ _ (.refl _)) hE
    case' nondet => refine .ite_nondet _ _ ts _ _ _ _ _ _ ?_ (.nil _ _ _ _ (.refl _)) hE
    all_goals refine (.cons _ _ _ _ _ _ _ (.block _ _ _ _ _ _ _ _ ha
      (.cons _ _ _ _ _ _ _
        (.block _ _ _ _ _ _ _ _ hhA (Core.LoopElim.havocs_wellTyped _ _ hcar) (.refl _))
        (.cons _ _ _ _ _ _ _ (.cmd _ _ _ _ _ (.cmd _ _ _ (.assume _ _ _ _ _ ?_ (.refl _))))
          hbody)) (.refl _))
      (.cons _ _ _ _ _ _ _
        (.block _ _ _ _ _ _ _ _ hh (Core.LoopElim.havocs_wellTyped _ _ hcar) (.refl _))
        (.cons _ _ _ _ _ _ _ (.cmd _ _ _ _ _ (.cmd _ _ _ (.assume _ _ _ _ _ ?_ (.refl _))))
          (.nil _ _ _ _ (.refl _)))))
    all_goals first | exact .tt _ _ | exact hu _ rfl | exact ewt_not hC (hu _ rfl)
  | _, _, _, _, _, .exit _ _ _ _ _ _ hl hE, _, _, .exit _ _, _, hL, _, _ =>
    .exit _ _ _ _ _ _ (hL _ hl) hE

/-- **Eliminating the loops of a call-free statement list keeps it typed by the type checker's
    rules**, over `univCtx`, within enclosing labels `L'` that hold those of the source, when the
    output labels no block like an enclosing one and the context has the facts the inserted
    negation needs (`CheckCtx`). -/
theorem blockRel_wt {P : Program} : ∀ {C : LContext CoreLParams} {ts ts' : TypeScopes}
    {L : List String} {ss : Statements}, StatementsWellTyped P C ts L ss ts' →
    ∀ {ss' : Statements} {L' : List String}, Imperative.LoopElim.BlockRel lp ss ss' →
      BlockLabelsOK (fun _ => True) L' ss' → (∀ l ∈ L, l ∈ L') →
      Statements.noCalls ss = Bool.true → CheckCtx C →
      StatementsWellTyped P (univCtx C) ts L' ss' ts'
  | _, _, _, _, _, .nil _ _ _ _ hE, _, _, .nil, _, _, _, _ => .nil _ _ _ _ hE
  | _, _, _, _, _, .cons _ _ _ _ _ _ _ hs hss, _, _, .cons hr hrr, .cons h₁ h₂, hL, hn, hC =>
    .cons _ _ _ _ _ _ _ (stmtRel_wt hs hr h₁ hL (noCalls_cons hn).1 hC)
      (blockRel_wt hss hrr h₂ hL (noCalls_cons hn).2 hC)
end

/-! ## The polymorphic bodies stay typed -/

/-- The body of a procedure of a call-free program has no calls. -/
private theorem noCalls_body {p : Program} (hnc : ProgramFact.noCalls.holds p) {q md ss o}
    (hd : Decl.proc q md ∈ p.decls) (hb : q.body = .structured ss o) :
    Statements.noCalls ss = Bool.true := by
  have hq := List.all_eq_true.1 hnc _ hd
  simp only [Decl.allStatements, Body.allStatements, Body.statements, hb] at hq
  exact hq

/-- **The loop-elimination phase keeps the polymorphic bodies typed by the type checker's rules**
    (`PolyBodiesTypeSpec`), on a call-free program, from a well-formed generator state. -/
theorem loopElimPhase_polyBodiesTypeSpec {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p') (hwf : s.genState.WF)
    (hnc : ProgramFact.noCalls.holds p)
    (hp : PolyBodiesTypeSpec p) : PolyBodiesTypeSpec p' := by
  refine ⟨fun q' md hq' hta ss' o hb' => ?_, fun q' md hq' hta ss' o hb' => ?_,
    fun q' md hq' hta => ?_⟩
  · obtain ⟨q, ss, hd, hb, hr, rfl, hl⟩ := loopElimPhase_labelsOK h hwf hq' hb'
    have hn := noCalls_body hnc hd hb
    obtain ⟨⟨P, C, ts, ts', hwt, hts, hK, htw, hlc⟩, hok, hfv⟩ := hp.typed q md hd hta ss o hb
    refine ⟨⟨P, univCtx C, ts, ts', blockRel_wt hwt hr
      (hl fun _ hA => blockLabelsOK_of_wt hwt hA) (fun _ h => h) hn ⟨hK, hlc⟩, hts, hK,
      univCtx_names htw⟩, ?_,
      hr.fvarTypesWellAnnotated Core.not_getTypedFvars
        Core.true_getTypedFvars hfv⟩
    simp only [hr.mem_definedVars false]
    refine stmtsOk_of_blockRel hr hok fun x hx => ?_
    by_cases hd' : x ∈ Block.definedVars ss false
    · exact .inr hd'
    · obtain ⟨mty, hf⟩ := block_modified hwt hn x hx hd'
      exact .inl (show (WP.Tys.get? q.paramTys x).isSome by rw [← hts x, hf]; rfl)
  · obtain ⟨q, ss, hd, hb, hr, rfl, -⟩ := loopElimPhase_labelsOK h hwf hq' hb'
    exact blockRel_declTys' hr (hp.declTys q md hd hta ss o hb)
  · obtain ⟨d, hd, ⟨q, md₀, ss, ss', o, rfl, hb, hr, ⟨⟩⟩ | ⟨-, rfl⟩⟩ := loopElimPhase_decl h hq'
    · refine ⟨(initTypesMono_of_blockRel hb hr).trans (hp.mono q _ hd hta).1,
        fun ss₁ o₁ hb₁ => ?_⟩
      cases hb₁
      exact blockRel_declTys' hr ((hp.mono q _ hd hta).2 ss o hb)
    · exact hp.mono q' md hd hta

/-! ## Simplify's typing of the encoding -/

/-- A variable a statement does not define is not among the variables it declares with types. -/
private theorem typedDefinedVars_not_mem {s : Statement} {x : Expression.Ident}
    (h : x ∉ Stmt.definedVars s false) : x ∉ (Stmt.typedDefinedVars s).map Prod.fst := by
  rcases s with ((_ | _ | _ | _ | _) | _) | _ | _ | _ | _ | _ <;>
    simp_all [Stmt.typedDefinedVars, HasTypedVarsImp.typedDefinedVars, CmdExt.typedDefinedVars,
      Cmd.typedDefinedVars, Stmt.definedVars, HasVarsImp.definedVars, CmdExt.definedVars,
      Cmd.definedVars]

mutual
/-- **A variable a call-free statement Simplify accepts assigns and does not define is typed
    under the typing before it.** -/
private theorem stmt_carried_isSome {F : Lambda.Factory CoreLParams} : ∀ (s : Statement)
    {Γ : VarTyping Expression}, Simplify.Stmt.exprsOKIn F Γ s → Statement.noCalls s = Bool.true →
    ∀ x ∈ Stmt.modifiedVars s, x ∉ Stmt.definedVars s false → (Γ x).isSome
  | .cmd (.cmd (.set y (.det _) md)), Γ, h, _, x, hx, _
  | .cmd (.cmd (.set y .nondet md)), Γ, h, _, x, hx, _ => by
    simp only [Stmt.modifiedVars, HasVarsImp.modifiedVars, CmdExt.modifiedVars, Cmd.modifiedVars,
      Expression.locVars_eq, List.mem_singleton] at hx
    subst hx
    first | exact h | exact Option.isSome_iff_exists.2 (h.imp fun _ hy => hy.1)
  | .cmd (.cmd (.init ..)), _, _, _, x, hx, _ | .cmd (.cmd (.assert ..)), _, _, _, x, hx, _
  | .cmd (.cmd (.check ..)), _, _, _, x, hx, _ | .cmd (.cmd (.assume ..)), _, _, _, x, hx, _
  | .cmd (.cmd (.cover ..)), _, _, _, x, hx, _ => by
    simp [Stmt.modifiedVars, HasVarsImp.modifiedVars, CmdExt.modifiedVars, Cmd.modifiedVars] at hx
  | .cmd (.call ..), _, _, hn, _, _, _ => (exists_baseCmd_of_noCalls hn).elim fun _ h => nomatch h
  | .block _ ss _, _, h, hn, x, hx, hd =>
    block_carried_isSome ss h (noCalls_block hn) x hx (by simpa [Stmt.definedVars] using hd)
  | .ite (.det _) ts es _, _, h, hn, x, hx, hd => by
    simp only [Stmt.modifiedVars, List.mem_append] at hx
    simp only [Stmt.definedVars, Bool.false_eq_true, ↓reduceIte, List.mem_append, not_or] at hd
    exact hx.elim (block_carried_isSome ts h.2.1 (noCalls_ite hn).1 x · hd.1)
      (block_carried_isSome es h.2.2 (noCalls_ite hn).2 x · hd.2)
  | .ite .nondet ts es _, _, h, hn, x, hx, hd => by
    simp only [Stmt.modifiedVars, List.mem_append] at hx
    simp only [Stmt.definedVars, Bool.false_eq_true, ↓reduceIte, List.mem_append, not_or] at hd
    exact hx.elim (block_carried_isSome ts h.1 (noCalls_ite hn).1 x · hd.1)
      (block_carried_isSome es h.2 (noCalls_ite hn).2 x · hd.2)
  | .loop _ _ _ body _, _, h, hn, x, hx, hd =>
    block_carried_isSome body h (noCalls_loop hn) x hx (by simpa [Stmt.definedVars] using hd)
  | .exit .., _, _, _, x, hx, _ => by simp [Stmt.modifiedVars] at hx

/-- **A variable a call-free statement list Simplify accepts assigns and does not define is typed
    under the typing before it.** -/
private theorem block_carried_isSome {F : Lambda.Factory CoreLParams} : ∀ (ss : Statements)
    {Γ : VarTyping Expression}, Simplify.Block.exprsOKIn F Γ ss →
    Statements.noCalls ss = Bool.true → ∀ x ∈ Block.modifiedVars ss,
    x ∉ Block.definedVars ss false → (Γ x).isSome
  | [], _, _, _, x, hx, _ => by simp at hx
  | s :: ss, _, h, hn, x, hx, hd => by
    simp only [Block.modifiedVars, Block.definedVars, List.mem_append, not_or] at hx hd
    rcases hx with hx | hx
    · exact stmt_carried_isSome s h.1 (noCalls_cons hn).1 x hx hd.1
    · have h' := block_carried_isSome ss h.2 (noCalls_cons hn).2 x hx hd.2
      rwa [VarTyping.extend_of_not_mem (typedDefinedVars_not_mem hd.1)] at h'
end

/-- The literal `true` is a Boolean expression Simplify accepts. -/
private theorem exprOK_tt {F : Lambda.Factory CoreLParams} {Γ : VarTyping Expression} :
    Simplify.ExprOK F Γ (HasBool.tt (P := Expression)) HasBool.boolTy :=
  ⟨⟨.bool, rfl, rfl, fun _ hx => by
    simp [HasBool.tt, Core.true, LExpr.boolConst] at hx, by
    simp only [HasBool.tt, Core.true, LExpr.boolConst, LExpr.annotateFvars_const]
    exact .const rfl⟩,
    OpsConsistent.const rfl, by simp [HasBool.tt, Core.true, LExpr.boolConst]⟩

/-- Havocs of variables the typing declares are accepted by Simplify. -/
private theorem havocs_exprsOK {F : Lambda.Factory CoreLParams} {Γ : VarTyping Expression}
    {md : MetaData Expression} : ∀ {M : List Expression.Ident}, (∀ x ∈ M, (Γ x).isSome) →
    Simplify.Block.exprsOKIn F Γ (M.map fun x => Stmt.cmd (HasHavoc.havoc x md))
  | [], _ => trivial
  | x :: _, h =>
    ⟨h x List.mem_cons_self, havocs_exprsOK fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

mutual
/-- **Eliminating the loops of a call-free statement keeps it accepted by Simplify**
    (`Simplify.Stmt.exprsOKIn`), when its loops' conditions are accepted under the typing at the
    loop (`Stmt.loopExprsOKIn`) and the factory annotates `Bool.Not` consistently. -/
private theorem stmtRel_simpOK {F : Lambda.Factory CoreLParams}
    (hn : OpsConsistent F (boolNotFunc (T := CoreLParams)).opExpr) :
    ∀ {s s' : Statement}, Imperative.LoopElim.StmtRel lp s s' → ∀ Γ : VarTyping Expression,
      InsertLoopPhase.Stmt.loopExprsOKIn F Γ s → Simplify.Stmt.exprsOKIn F Γ s →
      Statement.noCalls s = Bool.true → Simplify.Stmt.exprsOKIn F Γ s'
  | _, _, .cmd _, _, _, h, _ => h
  | _, _, .exit _ _, _, _, _, _ => trivial
  | _, _, .block hb, Γ, hL, h, hc => blockRel_simpOK hn hb Γ hL h (noCalls_block hc)
  | _, _, .ite (c := .det _) ht he, Γ, hL, h, hc =>
    ⟨h.1, blockRel_simpOK hn ht Γ hL.1 h.2.1 (noCalls_ite hc).1,
      blockRel_simpOK hn he Γ hL.2 h.2.2 (noCalls_ite hc).2⟩
  | _, _, .ite (c := .nondet) ht he, Γ, hL, h, hc =>
    ⟨blockRel_simpOK hn ht Γ hL.1 h.1 (noCalls_ite hc).1,
      blockRel_simpOK hn he Γ hL.2 h.2 (noCalls_ite hc).2⟩
  | _, _, .loop (g := g) (body := body) _ hb _, Γ, hL, h, hc => by
    obtain ⟨hg, -, -, hLb⟩ := hL
    have hnb := noCalls_loop hc
    have hcar : ∀ x ∈ Block.carriedVars body, (Γ x).isSome := fun x hx => by
      simp only [Block.carriedVars, List.mem_filter, decide_eq_true_eq] at hx
      exact block_carried_isSome body h hnb x hx.1 hx.2
    have hbody := blockRel_simpOK hn hb Γ hLb h hnb
    cases g with
    | det e =>
      exact ⟨hg e rfl, ⟨⟨havocs_exprsOK hcar, hg e rfl, hbody⟩, havocs_exprsOK hcar,
        exprOK_not hn (hg e rfl), trivial⟩, trivial⟩
    | nondet =>
      exact ⟨⟨⟨havocs_exprsOK hcar, exprOK_tt, hbody⟩, havocs_exprsOK hcar, exprOK_tt, trivial⟩,
        trivial⟩

/-- **Eliminating the loops of a call-free statement list keeps it accepted by Simplify**
    (`Simplify.Block.exprsOKIn`), when its loops' conditions are accepted under the typing at each
    loop (`Block.loopExprsOKIn`) and the factory annotates `Bool.Not` consistently. -/
theorem blockRel_simpOK {F : Lambda.Factory CoreLParams}
    (hn : OpsConsistent F (boolNotFunc (T := CoreLParams)).opExpr) :
    ∀ {ss ss' : Statements}, Imperative.LoopElim.BlockRel lp ss ss' → ∀ Γ : VarTyping Expression,
      InsertLoopPhase.Block.loopExprsOKIn F Γ ss → Simplify.Block.exprsOKIn F Γ ss →
      Statements.noCalls ss = Bool.true → Simplify.Block.exprsOKIn F Γ ss'
  | _, _, .nil, _, _, _, _ => trivial
  | _, _, .cons hs hr, Γ, hL, h, hc =>
    ⟨stmtRel_simpOK hn hs Γ hL.1 h.1 (noCalls_cons hc).1,
      typedDefinedVars_of_stmtRel hs ▸ blockRel_simpOK hn hr _ hL.2 h.2 (noCalls_cons hc).2⟩
end

/-- **The loop-elimination phase keeps what Simplify needs at every instance**
    (`SimplifyReadyAtInstances`), on a call-free program of the invariant of `.totalized` whose
    loop conditions Simplify accepts at every ground instance (`LoopExprsOKAtInstances`). -/
theorem loopElimPhase_simplifyReady {moreFns : Lambda.Factory CoreLParams}
    {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p') (hI : Inv moreFns .totalized s p)
    (hnc : ProgramFact.noCalls.holds p) (hS : SimplifyReadyAtInstances s p)
    (hLC : LoopExprsOKAtInstances s p) : SimplifyReadyAtInstances s' p' := by
  have hpf : Simplify.programFactory p' = Simplify.programFactory p :=
    (programFactory_eraseBody (p := p') (p' := { p with decls := p.decls.map eraseBody })
      (loopElimPhase_eraseBody h)).symm.trans (programFactory_eraseBody rfl)
  intro t ht F t₁ hr
  rw [hpf] at hr
  have ht' := ht.trans (loopElimPhase_factory h)
  obtain ⟨hE, hmono, hpoly⟩ := hS t ht' F t₁ hr
  obtain ⟨hn, -⟩ := programFactory_checkOps hI ht' hr
  refine ⟨hE, fun q' md' ss' opq hq' hta hb' => ?_, fun q' md' hq' hta tys qi' hi hg ss' opq hb' =>
    ?_⟩
  · obtain ⟨d, hd, ⟨q, md, ss, ss'', o, rfl, hbq, hbr, ⟨⟩⟩ | ⟨-, rfl⟩⟩ := loopElimPhase_decl h hq'
    · cases hb'
      have hta₀ : q.header.typeArgs = [] := hta
      have hnil : q.instantiateTypes [] = some q := by simp [Core.Procedure.instantiateTypes, hta₀]
      exact blockRel_simpOK hn hbr _ (hLC t ht' F t₁ hr q _ hd [] q hnil nofun ss _ hbq)
        (hmono q _ ss _ hd hta₀ hbq) (noCalls_body hnc hd hbq)
    · exact hmono q' md' ss' opq hd hta hb'
  · obtain ⟨d, hd, ⟨q, md, ss, ss'', o, rfl, hbq, hbr, ⟨⟩⟩ | ⟨-, rfl⟩⟩ := loopElimPhase_decl h hq'
    · obtain ⟨S, qi, hqi, hqib, rfl⟩ := instantiateTypes_of_blockRel' hbq hbr hi
      cases hb'
      exact blockRel_simpOK hn (hbr.mapStmtsTys_subst S) _
        (hLC t ht' F t₁ hr q _ hd tys qi hqi hg _ _ hqib) (hpoly q _ hd hta tys qi hqi hg _ _ hqib)
        ((noCalls_mapStmtsTys _ ss).trans (noCalls_body hnc hd hbq))
    · exact hpoly q' md' hd hta tys qi' hi hg ss' opq hb'

/-! ## The phase keeps `PolyReady` and ends loop-free -/

/-- **The loop-elimination phase keeps the polymorphic procedures' bodies typed and ready for
    Simplify at every instance** (`PolyReady`) from the invariant of the totalized segment:
    its generator state is well formed, its program is call-free, and type checking accepts its
    loop conditions at every ground instance (`CheckedToTotalized.loopCondsTyped`). -/
theorem loopElimPhase_polyReady {moreFns : Lambda.Factory CoreLParams}
    {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p') (hI : Inv moreFns .totalized s p) :
    PolyReady s' p' :=
  have ⟨hb, _, _, _, _, _, hnc, _, hpr, hct, _⟩ := hI
  ⟨loopElimPhase_polyBodiesTypeSpec h hb.genWF hnc hpr.typeSpec,
    loopElimPhase_simplifyReady h hI hnc hpr.simplifyReady
      (loopExprsOKAtInstances_of_condsTyped hct.loopCondsTyped)⟩

/-- **A run of the loop-elimination phase from a totalized state and program ends in a loop-free
    one** (`Inv .loopFree`): the phase rewrites procedure bodies only, keeps the state's factory,
    removes every loop, and keeps the facts of type checking the totalized segment carries. -/
theorem loopElimPhase_inv {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p') (hI : Inv Lambda.FactoryG.default .totalized s p) :
    Inv Lambda.FactoryG.default .loopFree s' p' := by
  have hP := loopElimPhase_polyReady h hI
  obtain ⟨hoi, hgi⟩ := loopElim_checkedBodiesKeptInv h hI
  have hT := loopElim_typedOverState hI h
  obtain ⟨hb, hsk, hsa, hmb, ⟨hfw, hops, hsig, hfa, hall⟩,
    hcfg, hnc, hpb, -, hct, hpo, -⟩ := hI
  have hF := loopElimPhase_factory h
  have hd := loopElimPhase_eraseBody h
  have hnot := boolNotInFactory_of_startFactoryKept hsk.1
  have hrec := loopElim_prefixesRecorded h hb.prefixesRecorded
  have hfd := @forall_decl_of_eraseBody _ _ hd
  have hdata : ∀ {Q : _ → Prop}, (∀ block md, Decl.type (.data block) md ∈ p.decls → Q block) →
      ∀ block md, Decl.type (.data block) md ∈ p'.decls → Q block := fun {Q} hQ block md hm =>
    hfd (P := fun d => ∀ block md, d = .type (.data block) md → Q block)
      (fun _ _ _ _ _ _ he => nomatch he) (fun _ hm block md he => hQ block md (he ▸ hm)) _ hm
      block md rfl
  exact ⟨{ declsTyped := loopElimPhase_declsTyped h hb.declsTyped
           contractsTyped := loopElimPhase_contractsTyped h hb.contractsTyped
           funcsTyped := loopElimPhase_funcsTyped h hb.funcsTyped
           lemmaNamesNodup := loopElimPhase_lemmaNamesNodup h hb.lemmaNamesNodup
           lemmaNamesNotProcs := loopElimPhase_lemmaNamesNotProcs h hb.lemmaNamesNotProcs
           funcOpsDeclared := loopElimPhase_funcOpsDeclared h hb.funcOpsDeclared
           funcPrecondsScoped := hfd (fun _ _ _ hq => hq) hb.funcPrecondsScoped
           stateFuncPrecondsScoped := hF ▸ hb.stateFuncPrecondsScoped
           stateFvarsAnnotatedOnce := hF ▸ hb.stateFvarsAnnotatedOnce
           stateConstrsShaped := hF ▸ hb.stateConstrsShaped
           funcNamesFresh := loopElimPhase_funcNamesFresh h hb.funcNamesFresh
           framesOK := loopElimPhase_framesOK h hb.framesOK
           factorySound := hF ▸ hb.factorySound
           postScoped := loopElimPhase_postScoped h hb.postScoped
           distinctsTyped := loopElimPhase_distinctsTyped h hb.distinctsTyped
           constrSortsKept := loopElimPhase_constrSortsKept h hb.constrSortsKept
           callerTrusted := hb.callerTrusted
           funcNamesNotInState := hF ▸ hfd (fun _ _ _ hq => hq) hb.funcNamesNotInState
           funcNamesNotDatatype := fun d hd f hf g hg =>
             hfd (fun _ _ _ hq => hq) hb.funcNamesNotDatatype d hd f hf g
               (flatMap_of_eraseBody (loopElimPhase_eraseBody h) dtFns
                 (fun d => by cases d <;> rfl) ▸ hg)
           stateOpsClosed := hF ▸ hb.stateOpsClosed
           procNamesNodup := by
             rw [filterMap_of_eraseBody hd _ fun d => by cases d <;> rfl]
             exact hb.procNamesNodup
           oldNamesFresh := forall_proc_of_eraseBody hd (fun _ _ hq => hq) hb.oldNamesFresh
           genWF := loopElimPhase_genWF h hb.genWF
           contractsDeclTyped := forall_proc_of_eraseBody hd (fun _ _ hq => hq)
             hb.contractsDeclTyped
           stateFuncPrecondsTyped := hF ▸ hb.stateFuncPrecondsTyped
           funcPrecondsAnnotated := hfd (fun _ _ _ hq => hq) hb.funcPrecondsAnnotated
           bodiesDefUse := loopElimPhase_bodiesDefUse h hnot hb.bodiesDefUse
           axiomsTyVarFree := loopElimPhase_axiomsTyVarFree h hb.axiomsTyVarFree
           blockTypeArgsNodup := hdata hb.blockTypeArgsNodup
           datatypesApartKnown := hdata hb.datatypesApartKnown
           funcNamesNodup := flatMap_of_eraseBody hd Decl.funcs funcs_eraseBody ▸ hb.funcNamesNodup
           prefixesRecorded := hrec
           prefixesCovered := fun _ => hrec.covered
           modelsExpand := hF ▸
             ProcModelsExpand.of_aligned (procsAligned_of_eraseBody hd) hb.modelsExpand
           funcFormalsNodup := hfd (fun _ _ _ hq => hq) hb.funcFormalsNodup
           stateFnsLocal := hb.stateFnsLocal.of_factory_eq hF
           lemmaOpsAnnotated := lemmaOpsAnnotated_of_eraseBody hd hF hb.lemmaOpsAnnotated
           funcsFvarsOnce := hfd (fun _ _ _ hq => hq) hb.funcsFvarsOnce
           blockFieldsScoped := hdata hb.blockFieldsScoped },
    startFactoryFacts_of_factory_eq hF hsk,
    ⟨loopElimPhase_typeAnnotated h hsa.1, loopElimPhase_opsDeclared h hnot hsa.2⟩,
    loopElimPhase_bodiesTyped h hnc hmb,
    ⟨loopElimPhase_programFuncsWF h hfw, (loopElim_opsOverAll h hops).own,
      hfd (fun _ _ _ _ _ hf => by simp [Decl.funcs] at hf) hsig,
      hfd (fun _ _ _ _ _ hf => by simp [Decl.funcs] at hf) hfa,
      loopElim_opsOverAll h hall.1, loopElim_procAnnotsOver h hall.2⟩,
    loopElimPhase_noCFGBodies h hcfg, loopElimPhase_noCalls h hnc, loopElimPhase_noLoops h hnc,
    loopElimPhase_polyBodiesTyped h hnc hpb, hP,
    { contractOpsBefore := contractOpsBefore_of_eraseBody hd hF hct.contractOpsBefore
      contractOpsAnnotated := contractOpsAnnotated_of_eraseBody hd hF hct.contractOpsAnnotated
      sigsClosed := progSigsClosed_of_eraseBody hd hct.sigsClosed
      funcsNotSelfNamed := funcsNotSelfNamed_of_eraseBody hd hct.funcsNotSelfNamed
      instancesStable := progInstancesStable_of_eraseBody hd hct.instancesStable
      opsInstantiable := hoi
      dtFnsApart := dtFnsApart_of_eraseBody hd hF hct.dtFnsApart
      precondsTypeCheck := precondsTypeCheck_of_eraseBody hd hct.precondsTypeCheck
      groundInstancesScoped := hgi
      typeNamesNotOpaque := typeNamesNotOpaque_of_eraseBody hd hct.typeNamesNotOpaque
      constsNoData := loopElimPhase_constsNoData h hct.constsNoData
      stateKeepsCtors := fun n g hg => hct.stateKeepsCtors n g (hF ▸ hg)
      measureOpsDeclared := loopElimPhase_measureOpsDeclared h hct.measureOpsDeclared },
    loopElim_propOpsDeclared h hpo, hT⟩

/-- **`loopElim` meets its obligation** (`LoopElimSound`): it carries specifications back to
    the entry with each name (`loopElim_routesSpecs`) and ends every run from a totalized state
    and program without `assert` in a loop-free one (`loopElimPhase_inv`). -/
theorem loopElim_holds : LoopElimSound :=
  ⟨loopElim_routesSpecs _, fun _ _ _ _ hI h => loopElimPhase_inv h hI.1⟩

end Core.Specification.Analysis.WPPipeline.LoopElim

end -- public section
