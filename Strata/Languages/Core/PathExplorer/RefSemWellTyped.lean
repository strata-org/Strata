/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.RefSemTyping
public import Strata.Transform.PassiveVCOverapproxSpec
import all Strata.Languages.Core.PathExplorer.RefSemTyping
import all Strata.Languages.Core.PathExplorer.RefSimCmd
import all Strata.Languages.Core.PathExplorer.RefSimStructured
import all Strata.Languages.Core.PathExplorer.RefSimStart
import all Strata.Languages.Core.InterpreterEvalSound
import Strata.Languages.Core.StatementSemanticsProps
import Strata.Languages.Core.InstExprTyping
import Strata.DL.Imperative.StmtSemanticsProps
import Strata.Transform.DefInlineRewriteCorrect
import Strata.Util.ListUtilsProps
public import Strata.Languages.Core.WF
import Strata.Languages.Core.PathExplorerProps
import Strata.DL.Imperative.StmtProps

/-! # The explorer's needs of the program text, from the passive VC generator's typing

Along a reference run of statements whose expressions are typed under their own annotations,
with those annotations agreeing with the types of the variables in scope (`Block.ExprsTyped`
for `Core.Expression.Typed`, the typing part of `Statements.WellTyped`), from a store
that conforms to the typing at the start, every configuration meets what the path explorer's
step simulation needs of the text it runs next (`NextOK`), given that the statements pass the
explorer's text check (`stmtTextOK`). The invariant (`RunTy`) records, for every configuration,
a typing the next statements are typed under and its store conforms to, and, for every block,
that the names of the store before it stay bound at their types.

The invariant is over `Statements.WellTyped`, the typing the passive VC generator's theorems
take of the checked statements (`PassiveVC.StructuredPre`).

Key definitions: `TyLe`, `RunTy`, `verifyEntryTyping`.

Key results: `RunTy.step`, `RunTy.star`, `nextOK_of_runTy`, `nextOK_along_runTy`,
`structuredEntry_runTy`, and the public link of a structured procedure's run,
`structured_proc_failure_matched`.
-/

namespace Core.SymExec

open Imperative Lambda

public section

/-- The typing `Γ'` gives every name `Γ` types the type `Γ` gives it. -/
@[expose] def TyLe (Γ Γ' : VarTyping Expression) : Prop :=
  ∀ x ty, Γ x = some ty → Γ' x = some ty

/-- **What a reference configuration keeps of the typing of its statements**, for the typing
    `Γo` its store conforms to when it terminates:
    * a statement or a statement list is well typed (`Statements.WellTyped`) under a typing its
      store conforms to
      (`StoreHasTyping`), which, extended by its definitions, types `Γo`;
    * a terminal configuration's store conforms to `Γo`;
    * a block's body meets `RunTy` for some typing, every name its saved parent store binds stays
      bound, and the names `Γo` types are bound in the parent store and bound at their types in
      the body's current store;
    * a sequence's first part meets `RunTy` for a typing under which the rest is typed, and that
      typing extended by the rest's definitions types `Γo`. -/
@[expose] def RunTy : Config Expression Command → VarTyping Expression → Prop
  | .stmt s ρ, Γo => ∃ Γ, StoreHasTyping ρ.factory ρ.store Γ ∧
      Statements.WellTyped Γ [s] ∧ TyLe Γo (Γ.extend (Stmt.typedDefinedVars s))
  | .stmts ss ρ, Γo => ∃ Γ, StoreHasTyping ρ.factory ρ.store Γ ∧
      Statements.WellTyped Γ ss ∧ TyLe Γo (Block.extendTyping Γ ss)
  | .terminal ρ, Γo => StoreHasTyping ρ.factory ρ.store Γo
  | .exiting _ _, _ => True
  | .block _ σp inner, Γo => (∃ Γi, RunTy inner Γi) ∧
      (∀ x, σp x ≠ none → Config.varDefined x inner) ∧
      ∀ x ty, Γo x = some ty → σp x ≠ none ∧
        ∃ v, inner.getEnv.store x = some v ∧ HasVal.valueOfTy inner.getEnv.factory v ty
  | .seq inner ss, Γo => ∃ Γm, RunTy inner Γm ∧ Statements.WellTyped Γm ss ∧
      TyLe Γo (Block.extendTyping Γm ss)

/-- Every typing extends itself: it gives each name it types the type it already gives. -/
private theorem TyLe.refl (Γ : VarTyping Expression) : TyLe Γ Γ := fun _ _ h => h

/-- A store conforming to a typing conforms to every typing it types. -/
private theorem storeHasTyping_of_tyLe {F : Expression.Factory} {σ : SemanticStore Expression}
    {Γ Γ' : VarTyping Expression} (h : StoreHasTyping F σ Γ) (hle : TyLe Γ' Γ) :
    StoreHasTyping F σ Γ' := fun x ty hx => h x ty (hle x ty hx)

/-- A well-typed nonempty list has a well-typed head alone and a well-typed tail, under the
    typing extended by the head's definitions. -/
private theorem wellTyped_cons {Γ : VarTyping Expression} {s : Statement} {ss : List Statement}
    (h : Statements.WellTyped Γ (s :: ss)) :
    Statements.WellTyped Γ [s] ∧ Statements.WellTyped (Γ.extend (Stmt.typedDefinedVars s)) ss := by
  simp only [Statements.WellTyped, Block.WellTyped, Block.ExprsTyped, Block.rhsTyped,
    Block.condsTyped, Block.fvarTypesWellAnnotated, Block.nondetGround, and_true] at h ⊢
  obtain ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩, N, h7, h8⟩ := h
  exact ⟨⟨⟨h1, h3, h5⟩, N, h7⟩, ⟨h2, h4, h6⟩, N, h8⟩

/-- A well-typed block statement has a well-typed body. -/
private theorem wellTyped_block {Γ : VarTyping Expression} {l : String} {ss : List Statement}
    {md : MetaData Expression} (h : Statements.WellTyped Γ [Stmt.block l ss md]) :
    Statements.WellTyped Γ ss := by
  simp only [Statements.WellTyped, Block.WellTyped, Block.ExprsTyped, Block.rhsTyped,
    Block.condsTyped, Block.fvarTypesWellAnnotated, Block.nondetGround, Stmt.rhsTyped,
    Stmt.condsTyped, Stmt.fvarTypesWellAnnotated, Stmt.nondetGround, and_true] at h
  exact ⟨⟨h.1.1, h.1.2.1, h.1.2.2⟩, h.2⟩

/-- A well-typed conditional has well-typed branches. -/
private theorem wellTyped_ite {Γ : VarTyping Expression} {g : ExprOrNondet Expression}
    {tss ess : List Statement} {md : MetaData Expression}
    (h : Statements.WellTyped Γ [Stmt.ite g tss ess md]) :
    Statements.WellTyped Γ tss ∧ Statements.WellTyped Γ ess := by
  simp only [Statements.WellTyped, Block.WellTyped, Block.ExprsTyped, Block.rhsTyped,
    Block.condsTyped, Block.fvarTypesWellAnnotated, Block.nondetGround, Stmt.rhsTyped,
    Stmt.condsTyped, Stmt.fvarTypesWellAnnotated, Stmt.nondetGround, and_true] at h
  obtain ⟨hE, N, hN⟩ := h
  exact ⟨⟨⟨hE.1.2.1, hE.2.1.1, hE.2.2.2.1⟩, N, hN.1⟩,
    ⟨⟨hE.1.2.2, hE.2.1.2, hE.2.2.2.2⟩, N, hN.2⟩⟩

/-- A well-typed loop has a well-typed body. -/
private theorem wellTyped_loop {Γ : VarTyping Expression} {g : ExprOrNondet Expression}
    {m : Option Expression.Expr} {inv : List (String × Expression.Expr)}
    {body : List Statement} {md : MetaData Expression}
    (h : Statements.WellTyped Γ [Stmt.loop g m inv body md]) : Statements.WellTyped Γ body := by
  simp only [Statements.WellTyped, Block.WellTyped, Block.ExprsTyped, Block.rhsTyped,
    Block.condsTyped, Block.fvarTypesWellAnnotated, Block.nondetGround, Stmt.rhsTyped,
    Stmt.condsTyped, Stmt.fvarTypesWellAnnotated, Stmt.nondetGround, and_true] at h
  exact ⟨⟨h.1.1, h.1.2.1.2.2, h.1.2.2.2.2.2⟩, h.2⟩

/-- A statement other than a command defines nothing in its scope. -/
private theorem typedDefinedVars_of_not_cmd {s : Statement} (h : ∀ c, s ≠ .cmd c) :
    Stmt.typedDefinedVars s = [] := by
  cases s with
  | cmd c => exact absurd rfl (h c)
  | _ => rfl

/-! ## One step keeps the invariant -/

variable {π : String → Option Procedure}

/-- A block frame entered at a store conforming to `Γ`, for a `Γo` that `Γ` types, over a body
    run from that store, meets the frame part of `RunTy`. -/
private theorem frame_entry {ρ : Imperative.Env Expression} {Γ Γo : VarTyping Expression}
    (hσ : StoreHasTyping ρ.factory ρ.store Γ) (hle : TyLe Γo Γ) (inner : Config Expression Command)
    (hinner : inner.getEnv = ρ) (hdef : ∀ x, ρ.store x ≠ none → Config.varDefined x inner) :
    (∀ x, ρ.store x ≠ none → Config.varDefined x inner) ∧
      ∀ x ty, Γo x = some ty → ρ.store x ≠ none ∧
        ∃ v, inner.getEnv.store x = some v ∧ HasVal.valueOfTy inner.getEnv.factory v ty := by
  refine ⟨hdef, fun x ty hx => ?_⟩
  obtain ⟨v, hv, hvt⟩ := hσ x ty (hle x ty hx)
  exact ⟨by simp [hv], v, by rw [hinner]; exact hv, by rw [hinner]; exact hvt⟩

/-- A store binds what it binds, as the definedness of a statement list's configuration. -/
private theorem varDefined_stmts {ρ : Imperative.Env Expression} (ss : List Statement)
    (x : CoreIdent)
    (h : ρ.store x ≠ none) : Config.varDefined x (Config.stmts ss ρ : Config Expression Command) :=
  fun y hy => by subst hy; exact Option.isSome_iff_ne_none.2 h

/-- **One reference step keeps `RunTy`**: a configuration whose statements are well typed under
    a typing its store conforms to, extended by their definitions to type `Γo`, steps to one
    that is too. -/
private theorem RunTy.step {c c' : Config Expression Command}
    {evs : Trace Expression}
    (h : StepStmtE Expression (EvalCommandE π) c evs c') :
    ∀ {Γo : VarTyping Expression}, RunTy c Γo → RunTy c' Γo := by
  induction h with
  | step_cmd hev =>
    intro Γo hty
    obtain ⟨Γ, hσ, -, hle⟩ := hty
    have hrun := ReflTransTrace.step _ _ _ _ _ (StepStmtE.step_cmd hev) (ReflTransTrace.refl _)
    exact storeHasTyping_of_tyLe (core_stmt_run_storeHasTyping_extendE π hrun hσ) hle
  | step_block =>
    intro Γo hty
    obtain ⟨Γ, hσ, hT, hle⟩ := hty
    rw [typedDefinedVars_of_not_cmd (by intro c h; cases h), VarTyping.extend_nil] at hle
    exact ⟨⟨_, Γ, hσ, wellTyped_block hT, TyLe.refl _⟩,
      frame_entry hσ hle _ rfl (fun x hx => varDefined_stmts _ x hx)⟩
  | step_ite_true | step_ite_false | step_ite_nondet_true | step_ite_nondet_false =>
    intro Γo hty
    obtain ⟨Γ, hσ, hT, hle⟩ := hty
    rw [typedDefinedVars_of_not_cmd (by intro c h; cases h), VarTyping.extend_nil] at hle
    first
      | exact ⟨⟨_, Γ, hσ, (wellTyped_ite hT).1, TyLe.refl _⟩,
          frame_entry hσ hle _ rfl (fun x hx => varDefined_stmts _ x hx)⟩
      | exact ⟨⟨_, Γ, hσ, (wellTyped_ite hT).2, TyLe.refl _⟩,
          frame_entry hσ hle _ rfl (fun x hx => varDefined_stmts _ x hx)⟩
  | step_loop_enter | step_loop_nondet_enter =>
    intro Γo hty
    obtain ⟨Γ, hσ, hT, hle⟩ := hty
    rw [typedDefinedVars_of_not_cmd (by intro c h; cases h), VarTyping.extend_nil] at hle
    refine ⟨Γ, ⟨⟨_, Γ, hσ, wellTyped_loop hT, TyLe.refl _⟩,
      frame_entry hσ (TyLe.refl _) _ rfl (fun x hx => varDefined_stmts _ x hx)⟩, hT, ?_⟩
    simp only [Block.extendTyping]
    rw [typedDefinedVars_of_not_cmd (by intro c h; cases h), VarTyping.extend_nil]
    exact hle
  | step_loop_exit | step_loop_nondet_exit =>
    intro Γo hty
    obtain ⟨Γ, hσ, -, hle⟩ := hty
    rw [typedDefinedVars_of_not_cmd (by intro c h; cases h), VarTyping.extend_nil] at hle
    exact storeHasTyping_of_tyLe hσ hle
  | step_exit => intro _ _; trivial
  | step_stmts_nil =>
    intro Γo hty
    obtain ⟨Γ, hσ, -, hle⟩ := hty
    exact storeHasTyping_of_tyLe hσ hle
  | step_stmts_cons =>
    intro Γo hty
    obtain ⟨Γ, hσ, hT, hle⟩ := hty
    obtain ⟨hs, hss⟩ := wellTyped_cons hT
    exact ⟨_, ⟨Γ, hσ, hs, TyLe.refl _⟩, hss, hle⟩
  | step_seq_inner _ ih =>
    intro Γo hty
    obtain ⟨Γm, hi, hT, hle⟩ := hty
    exact ⟨Γm, ih hi, hT, hle⟩
  | step_seq_done =>
    intro Γo hty
    obtain ⟨Γm, hi, hT, hle⟩ := hty
    exact ⟨Γm, hi, hT, hle⟩
  | step_seq_exit => intro _ _; trivial
  | step_block_body hinner ih =>
    intro Γo hty
    obtain ⟨⟨Γi, hi⟩, hdef, hty⟩ := hty
    have hrun := ReflTransTrace.step _ _ _ _ _ hinner (ReflTransTrace.refl _)
    have hdef' : ∀ x, Config.varDefined x _ → Config.varDefined x _ := fun x hx =>
      Config.varsDefined_star_ofE (fun he hs => evalCommandE_preserves_isSome π he hs) hrun hx
    refine ⟨⟨Γi, ih hi⟩, fun x hx => hdef' x (hdef x hx), fun x ty hx => ?_⟩
    obtain ⟨hp, hv⟩ := hty x ty hx
    exact ⟨hp, Config.typedAt_star_ofE (fun he hs => evalCommandE_preserves_isSome π he hs)
      (fun he hs => evalCommandE_preserves_typedAt π he hs) hrun (hdef x hp) hv⟩
  | step_block_done | step_block_exit_match =>
    intro Γo hty
    obtain ⟨-, -, hty⟩ := hty
    intro x ty hx
    obtain ⟨hp, v, hv, hvt⟩ := hty x ty hx
    refine ⟨v, ?_, hvt⟩
    simp only [projectStore, Option.isSome_iff_ne_none.2 hp, ite_true]
    exact hv
  | step_block_exit_mismatch => intro _ _; trivial

/-- **`RunTy` holds along every reference run from a configuration that has it.** -/
theorem RunTy.star {c c' : Config Expression Command} {evs : Trace Expression}
    (h : StepStmtStarE Expression (EvalCommandE π) c evs c')
    {Γo : VarTyping Expression} (hc : RunTy c Γo) :
    ∃ Γ', RunTy c' Γ' := by
  induction h generalizing Γo with
  | refl => exact ⟨Γo, hc⟩
  | step _ _ _ _ _ hs _ ih => exact ih (RunTy.step hs hc)

/-! ## The next statement -/

/-- An expression typed under its own annotations (`Expression.Typed`), whose annotations agree
    with a typing `Γ` that the store `σ` conforms to under `M`, with ground annotations and
    operators annotated at instances of `M`'s functions, meets what evaluation agreement needs
    (`ExprOK`). -/
private theorem exprOK_of_typed {M : ModeledFactory CoreLParams} {Γ : VarTyping Expression}
    {σ : SemanticStore Expression} {e : Expression.Expr} {ty : Expression.Ty}
    (he : Expression.Typed e ty)
    (hann : Γ.annotates (HasFvars.getTypedFvars (P := Expression) e))
    (hσ : StoreHasTyping M σ Γ) (hag : DefInline.annGround e = true)
    (hops : opsInstantiated M.factory e = true) : ExprOK M σ e := by
  obtain ⟨τ, -, hg, hfa, hT⟩ := he
  have hval : ∀ x t?, (x, t?) ∈ e.freeVars → ∃ s v, t? = some s ∧ σ x = some v ∧
      v.tc = M.model.tcInterp ∧ v.sort.toMonoTy = s := by
    intro x t? hx
    obtain ⟨s, rfl, -⟩ := hfa x t? hx
    obtain ⟨v, hv, hvt⟩ := hσ x _ (hann x _ (List.mem_filterMap.2 ⟨(x, some s), hx, rfl⟩))
    have hs := ty_eq_of_valueOfTy hvt
    simp only [Lambda.LTy.forAll.injEq, true_and] at hs
    exact ⟨s, v, rfl, hv, hvt.1, hs.symm⟩
  refine ⟨DefInline.annGround_ground hag, opsConsistent_of_opsInstantiated hops,
    fun x ty hx => ?_, fun x hx => ?_, τ, hT, hg⟩
  · obtain ⟨s, v, rfl, hv, -, hs⟩ := hval x ty hx
    exact ⟨s, rfl, by simp [ValStore.ann, hv, hs]⟩
  · obtain ⟨⟨x', ty⟩, hx', rfl⟩ := List.mem_map.1 (getVars_eq_freeVars_idents e ▸ hx)
    obtain ⟨s, v, -, hv, htc, -⟩ := hval x' ty hx'
    exact ⟨v, hv, htc⟩

/-- **A reference configuration meeting `RunTy` meets the explorer's needs of its text.** A
    configuration meeting `RunTy` under `M`'s factory, whose statements still to run pass
    `stmtTextOK pre M.factory`, meets what the explorer's step simulation needs of the statement
    it runs next (`NextOK`). -/
private theorem nextOK_of_runTy {pre : String} {M : ModeledFactory CoreLParams} :
    ∀ (c : Config Expression Command) {Γo : VarTyping Expression}, RunTy c Γo →
      c.getEnv.factory = M → Config.AllSubstmts (stmtTextOK pre M.factory) c → NextOK pre M c
  | .stmt s ρ, _, hty, hfac, htext => by
    obtain ⟨Γ, hσ, ⟨hT, -⟩, -⟩ := hty
    simp only [Config.getEnv] at hfac
    subst hfac
    have ht := Stmt.allSubstmts_self (f := stmtTextOK pre ρ.factory.factory) htext
    simp only [Block.ExprsTyped, Block.rhsTyped, Block.condsTyped, Block.fvarTypesWellAnnotated,
      and_true] at hT
    obtain ⟨hr, hc, hf⟩ := hT
    match s, hr, hc, hf, ht with
    | .cmd (.cmd (.init x ty (.det e) md)), hr, _, hf, ht =>
      simp only [stmtTextOK, stmtNoSym, cmdNoSym, guardNoSym, stmtOwnCollect, cmdCollect,
        Statement.cmdExprs, Cmd.readExprs, ExprOrNondet.toList, Bool.and_eq_true,
        Bool.not_eq_true', List.all_eq_true] at ht
      exact ⟨ht.1.1, ht.1.2, exprOK_of_typed hr hf hσ (by simp_all) (by simp_all)⟩
    | .cmd (.cmd (.init x ty .nondet md)), _, _, _, ht =>
      simp only [stmtTextOK, stmtNoSym, cmdNoSym, guardNoSym, Bool.and_eq_true,
        Bool.not_eq_true'] at ht
      exact ht.1.1
    | .cmd (.cmd (.set x (.det e) md)), hr, _, hf, ht =>
      simp only [stmtTextOK, stmtNoSym, cmdNoSym, guardNoSym, stmtOwnCollect, cmdCollect,
        Statement.cmdExprs, Cmd.readExprs, ExprOrNondet.toList, Bool.and_eq_true,
        List.all_eq_true] at ht
      obtain ⟨T, -, he⟩ := hr x (by simp)
      exact ⟨ht.1, exprOK_of_typed he hf hσ (by simp_all) (by simp_all)⟩
    | .cmd (.cmd (.set x .nondet md)), _, _, _, _ => trivial
    | .cmd (.cmd (.assert l e md)), _, hc, hf, ht
    | .cmd (.cmd (.check l e md)), _, hc, hf, ht
    | .cmd (.cmd (.assume l e md)), _, hc, hf, ht
    | .cmd (.cmd (.cover l e md)), _, hc, hf, ht =>
      simp only [stmtTextOK, stmtNoSym, cmdNoSym, stmtOwnCollect, cmdCollect,
        Statement.cmdExprs, Cmd.readExprs, Bool.and_eq_true, List.all_eq_true] at ht
      exact ⟨ht.1, exprOK_of_typed hc hf hσ (by simp_all) (by simp_all)⟩
    | .cmd (.call ..), _, _, _, _ => trivial
    | .ite (.det g) tss ess md, hr, _, hf, ht =>
      simp only [stmtTextOK, stmtNoSym, guardNoSym, stmtOwnCollect, ExprOrNondet.toList,
        Bool.and_eq_true, List.all_eq_true] at ht
      exact ⟨ht.1, exprOK_of_typed hr.1 hf.1 hσ (by simp_all) (by simp_all)⟩
    | .ite .nondet _ _ _, _, _, _, _ => trivial
    | .loop (.det g) m inv body md, _, hc, hf, ht =>
      simp only [stmtTextOK, stmtNoSym, guardNoSym, stmtOwnCollect, Statement.loopExprs,
        ExprOrNondet.toList, Bool.and_eq_true, List.all_eq_true] at ht
      exact ⟨ht.1, exprOK_of_typed hc.1 hf.1 hσ (by simp_all) (by simp_all)⟩
    | .loop .nondet _ _ _ _, _, _, _, _ => trivial
    | .block _ _ _, _, _, _, _ => trivial
    | .exit _ _, _, _, _, _ => trivial
  | .stmts _ _, _, _, _, _ => trivial
  | .terminal _, _, _, _, _ => trivial
  | .exiting _ _, _, _, _, _ => trivial
  | .block _ _ inner, _, hty, hfac, htext =>
    nextOK_of_runTy inner hty.1.choose_spec hfac htext
  | .seq inner _, _, hty, hfac, htext =>
    nextOK_of_runTy inner hty.choose_spec.1 hfac htext.1

/-- **The explorer's needs of the text hold along every run from a configuration meeting
    `RunTy`.** From a reference configuration `c₀` meeting `RunTy` under `M`'s factory, whose
    statements still to run pass `stmtTextOK pre M.factory`, every configuration a reference run
    reaches meets `NextOK`. -/
private theorem nextOK_along_runTy {pre : String} {M : ModeledFactory CoreLParams}
    {c₀ : Config Expression Command} {Γo : VarTyping Expression}
    (hty : RunTy c₀ Γo)
    (hfac : c₀.getEnv.factory = M)
    (htext : Config.AllSubstmts (stmtTextOK pre M.factory) c₀) :
    ∀ evs x, StepStmtStarE Expression (EvalCommandE π) c₀ evs x →
      NextOK pre M x := fun _ x h => by
  obtain ⟨Γ', hty'⟩ := RunTy.star h hty
  exact nextOK_of_runTy x hty' ((starE_preserves_factory h).symm.trans hfac) (htext.star h)

/-! ## The entry of a run, from `StructuredPre` -/

/-- A well-typed concatenation has a well-typed second part, under the typing extended by the
    definitions of the first. -/
private theorem wellTyped_append_right {Γ : VarTyping Expression} :
    ∀ {a b : List Statement}, Statements.WellTyped Γ (a ++ b) →
      Statements.WellTyped (Block.extendTyping Γ a) b
  | [], _, h => h
  | s :: a, b, h => by
    rw [List.cons_append] at h
    exact wellTyped_append_right (Γ := Γ.extend (Stmt.typedDefinedVars s)) (wellTyped_cons h).2

/-- `PassiveVC.typeOldSnapshots` of a concatenation is that of its parts. -/
private theorem typeOldSnapshots_append (a b : List Statement) :
    PassiveVC.typeOldSnapshots (a ++ b) =
      PassiveVC.typeOldSnapshots a ++ PassiveVC.typeOldSnapshots b := by
  simp [PassiveVC.typeOldSnapshots]

/-- `PassiveVC.typeOldSnapshots` keeps a list of `assume`s and `assert`s. -/
private theorem typeOldSnapshots_checks (cs : List (Imperative.Cmd Expression))
    (h : ∀ c ∈ cs, ∀ x ty e md, c ≠ .init x ty e md) :
    PassiveVC.typeOldSnapshots (cs.map fun c => Stmt.cmd (CmdExt.cmd c)) =
      cs.map fun c => Stmt.cmd (CmdExt.cmd c) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have ih' := ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    simp only [PassiveVC.typeOldSnapshots, List.map_cons, List.map_map] at ih' ⊢
    rw [ih']
    congr 1
    cases c with
    | init x ty e md => exact absurd rfl (h _ List.mem_cons_self x ty e md)
    | _ => rfl

/-- The precondition assumes declare nothing. -/
private theorem procPres_not_init (p : Procedure) :
    ∀ c ∈ procPres p, ∀ x ty e md, c ≠ .init x ty e md := by
  intro c hc x ty e md hce
  simp only [procPres, Check.assumes, List.mem_map] at hc
  obtain ⟨_, -, rfl⟩ := hc
  cases hce

/-- The postcondition checks declare nothing. -/
private theorem procPosts_not_init (p : Procedure) :
    ∀ c ∈ procPosts p, ∀ x ty e md, c ≠ .init x ty e md := by
  intro c hc x ty e md hce
  simp only [procPosts, Check.asserts, List.mem_map] at hc
  obtain ⟨_, -, rfl⟩ := hc
  split at hce <;> cases hce

/-- The statements a run of `p` executes, the precondition assumes, the body and the
    postcondition checks, are kept by `PassiveVC.typeOldSnapshots` when the body is. -/
private theorem typeOldSnapshots_wrapped {p : Procedure} {body : List Statement}
    (hsnap : PassiveVC.typeOldSnapshots body = body) :
    PassiveVC.typeOldSnapshots ((procPres p).map (fun c => Stmt.cmd (CmdExt.cmd c)) ++ body ++
      (procPosts p).map (fun c => Stmt.cmd (CmdExt.cmd c))) =
    (procPres p).map (fun c => Stmt.cmd (CmdExt.cmd c)) ++ body ++
      (procPosts p).map (fun c => Stmt.cmd (CmdExt.cmd c)) := by
  rw [typeOldSnapshots_append, typeOldSnapshots_append, hsnap,
    typeOldSnapshots_checks _ (procPres_not_init p),
    typeOldSnapshots_checks _ (procPosts_not_init p)]

/-- The typing after the parameter declarations and the `old` snapshots that start
    `PassiveVC.verifyStmts p body`, each snapshot read typed (`PassiveVC.typeOldSnapshots`), from
    nothing in scope. -/
@[expose] def verifyEntryTyping (p : Procedure) : VarTyping Expression :=
  Block.extendTyping (fun _ => none)
    (PassiveVC.typeOldSnapshots (ProcBodyVerify.paramInits p.header ++
      ProcBodyVerify.oldInits p.header))

/-- **The statements a run of `p` executes are typed under `verifyEntryTyping p`**, when
    `PassiveVC.verifyStmts p body` is well typed with nothing in scope at its entry once its
    snapshot reads are typed (the typing part of `PassiveVC.StructuredPre`), and the body is kept
    by `PassiveVC.typeOldSnapshots`. -/
private theorem wrapped_exprsTyped {p : Procedure} {body : List Statement}
    (hwt : Statements.WellTyped (fun _ => none)
      (PassiveVC.typeOldSnapshots (PassiveVC.verifyStmts p body)))
    (hsnap : PassiveVC.typeOldSnapshots body = body) :
    Statements.WellTyped (verifyEntryTyping p)
      ((procPres p).map (fun c => Stmt.cmd (CmdExt.cmd c)) ++ body ++
        (procPosts p).map (fun c => Stmt.cmd (CmdExt.cmd c))) := by
  have h := hwt
  unfold PassiveVC.verifyStmts at h
  rw [contractWrapped_eq, typeOldSnapshots_append
    (ProcBodyVerify.paramInits p.header ++ ProcBodyVerify.oldInits p.header),
    typeOldSnapshots_wrapped hsnap] at h
  exact wellTyped_append_right h

/-- A name the typing after some statements types is typed before them, or declared by one of
    them at that type. -/
private theorem extendTyping_some {y : CoreIdent} {ty : Expression.Ty} :
    ∀ {Γ : VarTyping Expression} {L : List Statement}, Block.extendTyping Γ L y = some ty →
      Γ y = some ty ∨ (y, ty) ∈ L.flatMap Stmt.typedDefinedVars
  | Γ, [], h => .inl h
  | Γ, s :: L, h => by
    rcases extendTyping_some (Γ := Γ.extend (Stmt.typedDefinedVars s)) (L := L) h with h | h
    · unfold VarTyping.extend at h
      split at h
      · rename_i d hd
        cases h
        have hm := List.mem_of_find?_eq_some hd
        have hy := List.find?_some hd
        simp only [beq_iff_eq] at hy
        subst hy
        exact .inr (List.mem_flatMap.2 ⟨s, List.mem_cons_self, hm⟩)
      · exact .inl h
    · obtain ⟨s', hs', hm⟩ := List.mem_flatMap.1 h
      exact .inr (List.mem_flatMap.2 ⟨s', List.mem_cons_of_mem _ hs', hm⟩)

/-- `PassiveVC.typeOldSnapshots` keeps the typed definitions of a list. -/
private theorem typeOldSnapshots_typedDefinedVars (L : List Statement) :
    (PassiveVC.typeOldSnapshots L).flatMap Stmt.typedDefinedVars =
      L.flatMap Stmt.typedDefinedVars := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    simp only [PassiveVC.typeOldSnapshots, List.map_cons, List.flatMap_cons] at ih ⊢
    rw [ih]
    congr 1
    cases s with
    | cmd c =>
      simp only [PassiveVC.Command.typeOldSnapshot]
      split
      · split <;> rfl
      · rfl
    | _ => rfl

/-- A declaration of the parameters or the snapshots that start `PassiveVC.verifyStmts p body`
    declares a formal of `p` (`procFormals`) at its type, or the `old` name of an in-out
    parameter at the parameter's type. -/
private theorem entryDecl_mem {p : Procedure} {y : CoreIdent} {ty : Expression.Ty}
    (h : (y, ty) ∈ (ProcBodyVerify.paramInits p.header ++
      ProcBodyVerify.oldInits p.header).flatMap Stmt.typedDefinedVars) :
    ∃ t, ty = .forAll [] t ∧ ((y, t) ∈ procFormals p ∨
      ∃ g, y = CoreIdent.mkOld g.name ∧ (g, t) ∈ p.header.getInoutParams.toList) := by
  simp only [ProcBodyVerify.paramInits, List.map_append, ProcBodyVerify.oldInits,
    List.append_assoc, List.flatMap_append, List.flatMap_map, Stmt.typedDefinedVars,
    HasTypedVarsImp.typedDefinedVars, CmdExt.typedDefinedVars, Cmd.typedDefinedVars,
    List.mem_append, List.mem_flatMap, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
    Prod.exists] at h
  rcases h with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩
  · exact ⟨b, rfl, .inl (by unfold procFormals; exact List.mem_append_left _ hab)⟩
  · refine ⟨b, rfl, .inl ?_⟩
    unfold procFormals
    exact List.mem_append_right _ hab
  · exact ⟨b, rfl, .inr ⟨a, rfl, hab⟩⟩

/-- A formal's value of `M` of the formal's type has, under `M`, the trivial scheme over that
    type. -/
private theorem valueOfTy_of_hent {M : ModeledFactory CoreLParams} {ent : CoreIdent → SemValue}
    {x : CoreIdent} {t : LMonoTy} (h : (ent x).tc = M.model.tcInterp ∧ (ent x).sort.toMonoTy = t) :
    HasVal.valueOfTy (P := Expression) M (ent x) (Lambda.LTy.forAll [] t) :=
  ⟨h.1, by simp [Lambda.LTy.toMonoType?, h.2]⟩

/-- **The entry store binds a formal to its entry value, of the formal's type**: for entry
    values of `M` of the formals' types (`EntryValuesOK`) and formals meeting `ProcFormalsOK`,
    `procEntryStore p ent` binds a formal `x` of type `t` to `ent x`, a value of `M` of the
    trivial scheme over `t`. -/
theorem procEntryStore_formal_hasTy {p : Procedure} {M : ModeledFactory CoreLParams}
    {ent : CoreIdent → SemValue} (hwf : ProcFormalsOK p) (hent : EntryValuesOK M p ent)
    {x : CoreIdent} {t : LMonoTy} (hf : (x, t) ∈ procFormals p) :
    procEntryStore p ent x = some (ent x) ∧
      HasVal.valueOfTy (P := Expression) M (ent x) (Lambda.LTy.forAll [] t) :=
  ⟨procEntryStore_formal hwf (List.mem_map_of_mem (f := (·.1)) hf), valueOfTy_of_hent (hent _ hf)⟩

/-- **The entry store binds the `old` name of an in-out parameter to its entry value, of its
    type**: for entry values of `M` of the formals' types (`EntryValuesOK`) and formals meeting
    `ProcFormalsOK`, `procEntryStore p ent` binds `old g`, for an input `g` of type `t` that is
    also an output, to `ent g`, a value of `M` of the trivial scheme over `t`. -/
theorem procEntryStore_old_hasTy {p : Procedure} {M : ModeledFactory CoreLParams}
    {ent : CoreIdent → SemValue} (hwf : ProcFormalsOK p) (hent : EntryValuesOK M p ent)
    {g : CoreIdent} {t : LMonoTy} (hg : (g, t) ∈ p.header.inputs.toList)
    (hgo : p.header.outputs.keys.contains g = true) :
    procEntryStore p ent (CoreIdent.mkOld g.name) = some (ent g) ∧
      HasVal.valueOfTy (P := Expression) M (ent g) (Lambda.LTy.forAll [] t) := by
  have hgi : g ∈ p.header.inputs.keys := by
    rw [ListMap.keys_eq_map_fst]; exact List.mem_map_of_mem (f := Prod.fst) hg
  have hf : (g, t) ∈ procFormals p := by unfold procFormals; exact List.mem_append_left _ hg
  exact ⟨procEntryStore_old hwf hgi hgo, valueOfTy_of_hent (hent _ hf)⟩

/-- **The entry store conforms to the typing after the declarations that start
    `PassiveVC.verifyStmts`** (`verifyEntryTyping`), for entry values of `M` of the formals'
    types (`EntryValuesOK`), for formals meeting `ProcFormalsOK`. -/
private theorem procEntryStore_verifyTyped {p : Procedure} {M : ModeledFactory CoreLParams}
    {ent : CoreIdent → SemValue} (hwf : ProcFormalsOK p) (hent : EntryValuesOK M p ent) :
    StoreHasTyping M (procEntryStore p ent) (verifyEntryTyping p) := by
  intro y ty hy
  rcases extendTyping_some hy with h | h
  · cases h
  rw [typeOldSnapshots_typedDefinedVars] at h
  obtain ⟨t, rfl, hf | ⟨g, rfl, hg⟩⟩ := entryDecl_mem h
  · exact ⟨_, procEntryStore_formal_hasTy hwf hent hf⟩
  · have hgt := List.mem_filter.1 hg
    exact ⟨_, procEntryStore_old_hasTy hwf hent hgt.1 hgt.2⟩

/-- **The entry of a run of a structured procedure meets `RunTy`**, when
    `PassiveVC.verifyStmts p body` is well typed with nothing in scope once its snapshot reads are
    typed (the typing part of `PassiveVC.StructuredPre`) and the body is kept by
    `PassiveVC.typeOldSnapshots`: the procedure's entry configuration (`structuredEntryConfig`),
    for entry values of `M` of the formals' types (`EntryValuesOK`), meets `RunTy`, for formals
    meeting `ProcFormalsOK`. -/
theorem structuredEntry_runTy {p : Procedure} {body : List Statement}
    {M : ModeledFactory CoreLParams} {ent : CoreIdent → SemValue}
    (hwt : Statements.WellTyped (fun _ => none)
      (PassiveVC.typeOldSnapshots (PassiveVC.verifyStmts p body)))
    (hsnap : PassiveVC.typeOldSnapshots body = body) (hwf : ProcFormalsOK p)
    (hent : EntryValuesOK M p ent) :
    ∃ Γo, RunTy (structuredEntryConfig M p body ent) Γo :=
  ⟨_, verifyEntryTyping p, procEntryStore_verifyTyped hwf hent,
    contractWrapped_eq p body ▸ wrapped_exprsTyped hwt hsnap,
    TyLe.refl _⟩

/-! ## Linking a run of a structured procedure -/

/-- **A failing check of a run of a structured procedure has a matching obligation**: under a
    factory meeting `ExplorerFactoryOK`, for a per-path run of the path explorer over `p` that is
    complete, every reference run of `p`'s contract-wrapped body from its entry configuration
    (`structuredEntryConfig`) whose last event is an `assert` or `cover` after assumptions that
    hold has an obligation in the run's tree (`chainObls`) that matches the event under some
    values of its symbols (`ObMatches`). The statements are typed as the passive VC generator
    types them (`Statements.WellTyped` of the checked statements with their snapshot reads
    typed, the typing part of `PassiveVC.StructuredPre`) and pass the explorer's text check
    (`stmtTextOK`). For the merge policy `never` only, it is the link of a structured procedure
    that allows shadowing: it takes the passive VC generator's typing without `NoShadow`.
    `structured_proc_failure_matched_anyPolicy` (`PathExplorer/RefSimMergeCover`) covers every
    merge policy, for statements that redeclare no name in scope. -/
theorem structured_proc_failure_matched {σ : Type}
    (cfg : ExploreCfg)
    (maxSteps runFuel : Nat) (M : ModeledFactory CoreLParams) (p : Procedure)
    (cl : ExplorerClient σ) (start? : Option σ) (extraNames : List String) (tag : String)
    {body : List Statement} {isOpaque : Bool} (hb : p.body = .structured body isOpaque)
    {π : String → Option Procedure}
    (hwt : Statements.WellTyped (fun _ => none)
      (PassiveVC.typeOldSnapshots (PassiveVC.verifyStmts p body)))
    (hsnap : PassiveVC.typeOldSnapshots body = body)
    (hwf : ProcFormalsOK p)
    (hF : ExplorerFactoryOK M.factory) {free : Bool} (hfree : ProcNamesFree free p)
    {ent : CoreIdent → SemValue} (hent : EntryValuesOK M p ent)
    (htext : Block.allSubstmts (stmtTextOK (procCfg cfg p extraNames tag free).pre M.factory)
      (p.contractWrapped body) = true)
    {evsT : Trace Expression} {cEnd : Config Expression Command}
    (hrun : StepStmtStarE Expression (EvalCommandE π)
      (structuredEntryConfig M p body ent) evsT cEnd)
    (hc : (exploreProcWith cfg maxSteps runFuel M.factory p cl start? extraNames tag
      (pol := .never) (procNamesFree := free)).result.completeness = .complete)
    {evs0 : Trace Expression} {ev : Event Expression} (htr : evsT = evs0 ++ [ev])
    (hA : Trace.AssumptionsHold Expression (BigStep.evalInterp (P := Expression)) () evs0)
    (hev : ∀ a, ev ≠ .assume a) :
    ∃ i, ∃ o ∈ chainObls (exploreProcWith cfg maxSteps runFuel M.factory p cl start?
      extraNames tag (pol := .never) (procNamesFree := free)).result.nodes i,
      ∃ V, ObMatches M V o ev := by
  obtain ⟨Γo, hty⟩ := structuredEntry_runTy (M := M) hwt hsnap hwf hent
  exact structured_proc_linkW cfg maxSteps runFuel M p cl start? extraNames tag hb hF hfree
    hwf hent hrun
    (nextOK_along_runTy (pre := (procCfg cfg p extraNames tag free).pre) hty rfl htext) hc htr
    hA hev

end -- public section

end Core.SymExec
