/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.Typing.Loop
public import Strata.Languages.Core.PathExplorer.TreeRun.Structured
import all Strata.Languages.Core.PathExplorer.Typing.Core
import all Strata.Languages.Core.PathExplorer.Typing.Loop
import all Strata.Languages.Core.PathExplorer.TreeRun.Step
import all Strata.Languages.Core.PathExplorer.TreeRun.Names
import all Strata.Languages.Core.PathExplorer.TreeRun.Tree
import all Strata.Languages.Core.PathExplorer.TreeRun.Scope
import all Strata.Languages.Core.PathExplorer.TreeRun.Structured
import all Strata.DL.Lambda.Denote.Assumptions
import all Strata.DL.Imperative.InterpreterConfig
import all Strata.DL.Imperative.Interpreter
import all Strata.Languages.Core.PathExplorer.RefSimCmd
import all Strata.Languages.Core.PathExplorer.RefSimStructured
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.SymExec
import all Strata.Languages.Core.SymExecProps
import Strata.Languages.Core.PathExplorerProps
import Strata.Languages.Core.PathExplorer.Triple

/-! # The path explorer keeps the definitions of a structured procedure's run typed

For program statements typed at the variables' declared types (`StmtsTyped`), a structured
configuration stays typed (`CfgTyped`) along the explorer's steps, so every definition at a
point of the tree of a structured procedure's run is `DefTy` (`NodesT`, by
`structured_stepTyped` and `Typing.LoopAny`). This is what makes every definition of the
obligation procedure evaluate, so that the procedure's body runs to its end.
-/

namespace Core.SymExec

open Imperative Lambda
open ForkM (Triple)

public section

/-! ## Typed configurations -/

/-- The types after the step input's declaration: the declared types `T0`, with the variable
    the configuration declares next, if any, at its type. -/
private def typesAfter (c : ExploreCfg) (T0 : Std.TreeMap CoreIdent LMonoTy identCmp)
    (k : StmtConfig c) : Std.TreeMap CoreIdent LMonoTy identCmp :=
  match (structuredShape c).declares k with
  | some (x, ty) => T0.insert x ty
  | none => T0

section Typed

variable {c : ExploreCfg} {F : Lambda.Factory CoreLParams}

/-- The types after a command's step input are `cmdTypes`. -/
private theorem typesAfter_cmd (T0 : Std.TreeMap CoreIdent LMonoTy identCmp)
    (env : @IEnv Expression (symLang c)) (cmd : Command) :
    typesAfter c T0 (@IConfig.stmt _ (symLang c) _ (.cmd cmd) env) = cmdTypes T0 cmd := by
  simp only [typesAfter, structuredShape, deepest]
  cases cmd with
  | cmd base =>
    cases base with
    | init x ty e md =>
      simp only [initDecl?, cmdTypes]
      cases ty.toMonoType? <;> rfl
    | _ => rfl
  | call => rfl

/-- A typed command step (`ft_cmdLeaf`), at the types after the step input of the command's
    statement (`typesAfter`). -/
private theorem ft_cmdStmt {n : NameSet} {T0 : Std.TreeMap CoreIdent LMonoTy identCmp} (fuel : Nat)
    (env : @IEnv Expression (symLang c)) (cmd : Command) {Γ : VarTyping Expression}
    {D : List Expression.Ident} (hc : TypingCompat T0 Γ) (hl : StmtsTyped Γ D [.cmd cmd])
    (hσ : StoreT T0 (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)))
    (hE : EnvIn c F n env) (hTK : TKeys c.pre T0) (hb : cmdOKA c.pre F cmd = true) :
    Ft c (typesAfter c T0 (@IConfig.stmt _ (symLang c) _ (.cmd cmd) env))
      (symStepCmd c fuel env cmd)
      (fun k => ∃ σ', k = @IConfig.terminal Expression (symLang c) Command
          (@IEnv.mk _ (symLang c) σ' (@IEnv.factory _ (symLang c) env)) ∧
        StoreT (typesAfter c T0 (@IConfig.stmt _ (symLang c) _ (.cmd cmd) env))
          (@IStore.get Expression (symLang c) _ σ') ∧
        TypingCompat (typesAfter c T0 (@IConfig.stmt _ (symLang c) _ (.cmd cmd) env)) Γ ∧
        TypingCompat (typesAfter c T0 (@IConfig.stmt _ (symLang c) _ (.cmd cmd) env))
          (Γ.extend (Stmt.typedDefinedVars (.cmd cmd)))) := by
  rw [typesAfter_cmd]
  exact ft_cmdLeaf fuel env cmd hc hl hσ hE hTK hb

end Typed

/-- The names a statement declares with their types are those it puts in scope. -/
private theorem typedDefinedVars_scope (s : Statement) :
    ∀ p ∈ Stmt.typedDefinedVars (P := Expression) (C := Command) s,
      p.1 ∈ PassiveVC.Stmt.scopeDefs s := by
  intro p hp
  cases s with
  | cmd cmd =>
    cases cmd with
    | cmd base =>
      cases base with
      | init x ty e md =>
        have hd : Stmt.typedDefinedVars (P := Expression) (C := Command)
            (.cmd (.cmd (.init x ty e md))) = [(x, ty)] := rfl
        rw [hd, List.mem_singleton] at hp
        subst hp
        simp [PassiveVC.Stmt.scopeDefs, Command.definedVars, CmdExt.definedVars,
          Cmd.definedVars]
      | _ => cases hp
    | call => cases hp
  | _ => cases hp

/-- Leaving a block keeps a store typed. -/
private theorem storeT_exit {c : ExploreCfg} {T : Std.TreeMap CoreIdent LMonoTy identCmp}
    (fr : @ScopeFrame Expression (symLang c)) (σ : @IStore Expression (symLang c))
    (h : StoreT T (@IStore.get _ (symLang c) _ σ)) :
    StoreT T (@IStore.get _ (symLang c) _ (@ScopeFrame.exit _ (symLang c) _ fr σ)) := by
  letI := symLang c
  unfold ScopeFrame.exit
  split
  · rw [IStore.get_drop]
    intro x v hv
    unfold RStore.dropVars at hv
    split at hv
    · cases hv
    · exact h x v hv
  · rw [IStore.get_ofStore]
    intro x v hv
    unfold RStore.project at hv
    split at hv
    · exact h x v hv
    · cases hv

/-- What a sequence context's statement leaves for the statements after it, declared `Dx`
    (`[]` for none): before it runs, its declarations, if it is a statement; once it has
    finished, `T` gives `Γ` with them added compatible types; in between, nothing. -/
@[expose] def SeqPending (c : ExploreCfg) (T : Std.TreeMap CoreIdent LMonoTy identCmp)
    (Γ : VarTyping Expression) (Dx : List (Expression.Ident × Expression.Ty)) :
    StmtConfig c → Prop
  | @IConfig.stmt _ (symLang c) _ s _ => Dx = [] ∨ Dx = Stmt.typedDefinedVars s
  | @IConfig.terminal _ (symLang c) _ _ => TypingCompat T (Γ.extend Dx)
  | _ => Dx = []

/-- **A typed configuration**, with the declared types `T`, for the typing `Γo` of the context
    it returns to: the statements still to run are `StmtsTyped` under typings that extend `Γo` and
    that `T` is compatible with, every environment's store is typed by `T`, and a sequence
    context's statements are typed with the declarations of the statement before them. -/
@[expose] def CfgTyped (c : ExploreCfg) (T : Std.TreeMap CoreIdent LMonoTy identCmp) :
    VarTyping Expression → StmtConfig c → Prop
  | Γo, @IConfig.stmt _ (symLang c) _ s ρ =>
      ∃ Γ D, TypingSub Γo Γ ∧ TypingCompat T Γ ∧ StmtsTyped Γ D [s] ∧
      StoreT T (@IStore.get _ (symLang c) _ (@IEnv.store _ (symLang c) ρ))
  | Γo, @IConfig.stmts _ (symLang c) _ ss ρ =>
      ∃ Γ D, TypingSub Γo Γ ∧ TypingCompat T Γ ∧ StmtsTyped Γ D ss ∧
      StoreT T (@IStore.get _ (symLang c) _ (@IEnv.store _ (symLang c) ρ))
  | Γo, @IConfig.terminal _ (symLang c) _ ρ => TypingCompat T Γo ∧
      StoreT T (@IStore.get _ (symLang c) _ (@IEnv.store _ (symLang c) ρ)) ∧
      ∃ D : List Expression.Ident, ∀ x ty, Γo x = some ty → x ∈ D
  | Γo, @IConfig.exiting _ (symLang c) _ _ ρ => TypingCompat T Γo ∧
      StoreT T (@IStore.get _ (symLang c) _ (@IEnv.store _ (symLang c) ρ)) ∧
      ∃ D : List Expression.Ident, ∀ x ty, Γo x = some ty → x ∈ D
  | Γo, @IConfig.block _ (symLang c) _ _ _ inner => CfgTyped c T Γo inner
  | Γo, @IConfig.seq _ (symLang c) _ inner rest => ∃ Γ D Dx, TypingSub Γo Γ ∧
      (∀ p ∈ Dx, Γ p.1 = none) ∧ StmtsTyped (Γ.extend Dx) D rest ∧ CfgTyped c T Γ inner ∧
      SeqPending c T Γ Dx inner
  | Γo, @IConfig.seqs _ (symLang c) _ inner _ => CfgTyped c T Γo inner

/-- With nothing declared, the statement before a sequence context's statements leaves them
    typed as they are. -/
private theorem pend_nil {c : ExploreCfg} {T : Std.TreeMap CoreIdent LMonoTy identCmp}
    {Γ : VarTyping Expression} {k : StmtConfig c} (h : CfgTyped c T Γ k) : SeqPending c T Γ [] k
        := by
  letI := symLang c
  cases k with
  | stmt => exact Or.inl rfl
  | terminal => exact (extend_nil Γ).symm ▸ h.1
  | _ => rfl

section Typed

variable {c : ExploreCfg} {F : Lambda.Factory CoreLParams}

/-- The parts of `StmtsTyped` of a one-statement list. -/
private theorem listTy_single {Γ : VarTyping Expression} {D : List Expression.Ident}
    {s : Statement} (h : StmtsTyped Γ D [s]) :
    Stmt.rhsTyped Expression.Typed Γ s ∧ Stmt.fvarTypesWellAnnotated Γ s ∧
      PassiveVC.Stmt.NoShadow D s ∧ (∀ x ty, Γ x = some ty → x ∈ D) ∧
      Stmt.condsTyped Expression.Typed s := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only [Block.rhsTyped, Block.fvarTypesWellAnnotated, PassiveVC.Block.NoShadow,
    Block.condsTyped, and_true] at h1 h2 h3 h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-- A one-statement list is `StmtsTyped` when its statement's parts are. -/
private theorem listTy_of_single {Γ : VarTyping Expression} {D : List Expression.Ident}
    {s : Statement} (h1 : Stmt.rhsTyped Expression.Typed Γ s)
    (h2 : Stmt.fvarTypesWellAnnotated Γ s) (h3 : PassiveVC.Stmt.NoShadow D s)
    (h4 : ∀ x ty, Γ x = some ty → x ∈ D) (h5 : Stmt.condsTyped Expression.Typed s) :
    StmtsTyped Γ D [s] := by
  refine ⟨?_, ?_, ?_, h4, ?_⟩ <;>
    simp only [Block.rhsTyped, Block.fvarTypesWellAnnotated, PassiveVC.Block.NoShadow,
      Block.condsTyped, and_true] <;> assumption

/-- An evaluated guard of a typed `if` or loop is Boolean: a condition `Expression.Typed` at
    `bool`, with free variables `Γ` annotates, evaluated on a store typed by `T0` that `Γ` is
    compatible with, in an environment that meets `EnvIn`, gives a Boolean term. -/
private theorem guard_typed {T0 : Std.TreeMap CoreIdent LMonoTy identCmp} {n : NameSet}
    (hTK : TKeys c.pre T0) {Γ : VarTyping Expression} (hc : TypingCompat T0 Γ)
    {env : @IEnv Expression (symLang c)} (hE : EnvIn c F n env)
    (hσ : StoreT T0 (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)))
    {e0 : Expression.Expr} (hok : exprOKA c.pre F e0 = true)
    (ht : Expression.Typed e0 HasBool.boolTy)
    (ha : Γ.annotates (HasFvars.getTypedFvars (P := Expression) e0)) :
    ∀ v, symEval c (@IEnv.factory _ (symLang c) env)
      (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)) e0 = some v →
      LExpr.HasTypeA [] v .bool := by
  intro v hv
  obtain ⟨τ, hτ, -, hann, h1⟩ := ht
  have hτb : τ = .bool := by
    have h0 : (HasBool.boolTy : Expression.Ty).toMonoType? = some .bool := rfl
    exact (Option.some.inj (h0.symm.trans hτ)).symm
  subst hτb
  exact symEval_typed hE hTK hσ hok h1 (annT_of_annotates hc ha fun y τ? hy => by
    obtain ⟨τy, h, -⟩ := hann y τ? hy; exact ⟨τy, h⟩) hv

/-- **A typed step**: one `stepInterp` step from a configuration typed by `T0` that meets `CfgIn`
    keeps the declared types after its declaration and `PathT`, and gives configurations typed by
    those types for the same context typing. -/
private theorem ft_stepInterp {T0 : Std.TreeMap CoreIdent LMonoTy identCmp} {n : NameSet}
    (hTK : TKeys c.pre T0) (fuel : Nat) (k : StmtConfig c) :
    ∀ {Γo : VarTyping Expression}, CfgTyped c T0 Γo k → CfgIn c F n k →
      Ft c (typesAfter c T0 k)
        (@stepInterp Expression Command ForkM _ _ _ (symLang c) _ _ (forkEffects c) _ _
          (symStepCmd c) fuel k)
        (fun k' => CfgTyped c (typesAfter c T0 k) Γo k') := by
  letI := symLang c
  induction k with
  | stmt stmt env =>
    intro Γo hk hin
    obtain ⟨Γ, D, hsub, hc, hl, hσ⟩ := hk
    obtain ⟨h1, h2, h3, h4, h5⟩ := listTy_single hl
    cases stmt with
    | cmd cmd =>
      have hin' : Stmt.allSubstmts (stmtOKA c.pre F) (.cmd cmd) = true ∧ EnvIn c F n env := hin
      rw [Stmt.allSubstmts_cmd] at hin'
      exact (ft_cmdStmt fuel env cmd hc hl hσ hin'.2 hTK hin'.1).post
        fun k _ ⟨σ', hk, hst, hcT, _⟩ => by
          subst hk
          exact ⟨compat_mono hsub hcT, hst, D, fun x ty hx => h4 x ty (hsub x ty hx)⟩
    | block l body md =>
      exact Triple.pure _ fun _ _ => ⟨Γ, D, hsub, hc, ⟨h1, h2, h3, h4, h5⟩, hσ⟩
    | ite g t e md =>
      have hg : ∀ e0, g = .det e0 → ∀ v, symEval c (@IEnv.factory _ (symLang c) env)
          (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)) e0 = some v →
          LExpr.HasTypeA [] v .bool := by
        intro e0 he0
        subst he0
        have hin' : Stmt.allSubstmts (stmtOKA c.pre F) (.ite (.det e0) t e md) = true ∧
            EnvIn c F n env := hin
        rw [Stmt.allSubstmts_ite] at hin'
        simp only [stmtOKA, guardOKA, Bool.and_eq_true] at hin'
        exact guard_typed hTK hc hin'.2 hσ hin'.1.1 h1.1 h2.1
      refine Triple.bindV (ft_resolveGuard fuel env g hg) fun b _ => Triple.pure _ fun _ _ => ?_
      obtain ⟨-, ht1, he1⟩ := h1
      obtain ⟨-, ht2, he2⟩ := h2
      obtain ⟨ht3, he3⟩ := h3
      have h5' : Block.condsTyped Expression.Typed t ∧ Block.condsTyped Expression.Typed e := by
        simpa [Stmt.condsTyped] using h5
      split
      · exact ⟨Γ, D, hsub, hc, ⟨ht1, ht2, ht3, h4, h5'.1⟩, hσ⟩
      · exact ⟨Γ, D, hsub, hc, ⟨he1, he2, he3, h4, h5'.2⟩, hσ⟩
    | loop g m i body md =>
      have hg : ∀ e0, g = .det e0 → ∀ v, symEval c (@IEnv.factory _ (symLang c) env)
          (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)) e0 = some v →
          LExpr.HasTypeA [] v .bool := by
        intro e0 he0
        subst he0
        have hin' : Stmt.allSubstmts (stmtOKA c.pre F) (.loop (.det e0) m i body md) = true ∧
            EnvIn c F n env := hin
        rw [Stmt.allSubstmts_loop] at hin'
        simp only [stmtOKA, guardOKA, Bool.and_eq_true] at hin'
        simp only [Stmt.condsTyped] at h5
        exact guard_typed hTK hc hin'.2 hσ hin'.1.1 h5.1 h2.1
      refine Triple.bindV (ft_resolveGuard fuel env g hg) fun b _ => Triple.pure _ fun _ _ => ?_
      have h5' : Block.condsTyped Expression.Typed body := by
        simp only [Stmt.condsTyped] at h5
        exact h5.2.2
      split
      · refine ⟨Γ, D, [], hsub, (fun p hp => by cases hp), ?_, ⟨Γ, D, fun _ _ h => h, hc,
          ⟨h1, h2.2.2.2, h3, h4, h5'⟩, hσ⟩, rfl⟩
        rw [extend_nil]
        exact listTy_of_single h1 h2 h3 h4 h5
      · exact ⟨compat_mono hsub hc, hσ, D, fun x ty hx => h4 x ty (hsub x ty hx)⟩
    | exit l md =>
      exact Triple.pure _ fun _ _ => ⟨compat_mono hsub hc, hσ, D, fun x ty hx => h4 x ty
          (hsub x ty hx)⟩
  | stmts ss env =>
    intro Γo hk _
    obtain ⟨Γ, D, hsub, hc, hl, hσ⟩ := hk
    match ss with
    | [] =>
      exact Triple.pure _ fun _ _ => ⟨compat_mono hsub hc, hσ, D, fun x ty hx => hl.2.2.2.1 x ty
          (hsub x ty hx)⟩
    | [s] => exact Triple.pure _ fun _ _ => ⟨Γ, D, hsub, hc, hl, hσ⟩
    | s :: s' :: rest =>
      refine Triple.pure _ fun _ _ => ⟨Γ, PassiveVC.Stmt.scopeDefs s ++ D, Stmt.typedDefinedVars s,
          hsub,
        ?_, ?_, ⟨Γ, D, fun _ _ h => h, hc, ?_, hσ⟩, Or.inr rfl⟩
      · obtain ⟨-, -, h3, h4, -⟩ := hl
        intro p hp
        cases hΓ : Γ p.1 with
        | none => rfl
        | some ty =>
          refine absurd (h4 _ _ hΓ) ?_
          simp only [PassiveVC.Block.NoShadow] at h3
          cases s with
          | cmd cmd => exact h3.1 _ (typedDefinedVars_scope _ p hp)
          | _ => cases hp
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hl
        simp only [Block.rhsTyped, Block.fvarTypesWellAnnotated, PassiveVC.Block.NoShadow,
          Block.condsTyped] at h1 h2 h3 h5
        refine ⟨h1.2, h2.2, h3.2, fun x ty hx => ?_, h5.2⟩
        rcases extend_cases hx with ⟨p, hp, rfl⟩ | hx
        · exact List.mem_append_left _ (typedDefinedVars_scope s p hp)
        · exact List.mem_append_right _ (h4 x ty hx)
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hl
        simp only [Block.rhsTyped, Block.fvarTypesWellAnnotated, PassiveVC.Block.NoShadow,
          Block.condsTyped] at h1 h2 h3 h5
        exact listTy_of_single h1.1 h2.1 h3.1 h4 h5.1
  | terminal => intro Γo hk _; exact Triple.pure _ fun _ _ => hk
  | exiting => intro Γo hk _; exact Triple.pure _ fun _ _ => hk
  | seq inner rest ih =>
    intro Γo hk hin
    obtain ⟨Γ, D, Dx, hsub, hfr, hl, hik, hp⟩ := hk
    cases inner with
    | terminal env =>
      obtain ⟨-, hσ, -⟩ := hik
      exact Triple.pure _ fun _ _ => ⟨Γ.extend Dx, D, fun x ty hx => extend_sub hfr x ty
          (hsub x ty hx), hp,
        hl, hσ⟩
    | exiting l env =>
      obtain ⟨hc, hσ, D', hD'⟩ := hik
      exact Triple.pure _ fun _ _ => ⟨compat_mono hsub hc, hσ, D', fun x ty hx => hD' x ty
          (hsub x ty hx)⟩
    | stmt s env =>
      rcases hp with rfl | rfl
      · exact Triple.bindV (ih hik hin.1) fun k' hk' => Triple.pure _ fun _ _ =>
          ⟨Γ, D, [], hsub, (fun p hp => by cases hp), hl, hk', pend_nil hk'⟩
      · cases s with
        | cmd cmd =>
          obtain ⟨Γ', D', hsub', hc', hl', hσ'⟩ := hik
          have hin' : Stmt.allSubstmts (stmtOKA c.pre F) (.cmd cmd) = true ∧ EnvIn c F n env :=
            hin.1
          rw [Stmt.allSubstmts_cmd] at hin'
          show Ft c _ (symStepCmd c fuel env cmd >>= fun k' => pure _) _
          refine Triple.bindV (ft_cmdStmt fuel env cmd hc' hl' hσ' hin'.2 hTK hin'.1)
            fun k' ⟨σ', hk', hst, hcT, hcx⟩ => Triple.pure _ fun _ _ => ?_
          subst hk'
          refine ⟨Γ, D, _, hsub, hfr, hl, ⟨compat_mono hsub' hcT, hst, D', fun x ty hx =>
            (listTy_single hl').2.2.2.1 x ty (hsub' x ty hx)⟩, ?_⟩
          exact compat_mono (extend_mono hsub') hcx
        | _ =>
          exact Triple.bindV (ih hik hin.1) fun k' hk' => Triple.pure _ fun _ _ =>
            ⟨Γ, D, [], hsub, (fun p hp => by cases hp), hl, hk', pend_nil hk'⟩
    | _ =>
      cases hp
      exact Triple.bindV (ih hik hin.1) fun k' hk' => Triple.pure _ fun _ _ =>
        ⟨Γ, D, [], hsub, (fun p hp => by cases hp), hl, hk', pend_nil hk'⟩
  | seqs inner k ih =>
    intro Γo hk hin
    cases inner with
    | terminal env =>
      obtain ⟨hc, hσ, D', hD'⟩ := hk
      cases k with
      | zero => exact Triple.pure _ fun _ _ => ⟨Γo, D', fun _ _ h => h, hc, ⟨trivial, trivial,
          trivial, hD', trivial⟩, hσ⟩
      | succ k => exact Triple.pure _ fun _ _ => ⟨Γo, D', fun _ _ h => h, hc, ⟨trivial, trivial,
          trivial, hD', trivial⟩, hσ⟩
    | exiting l env =>
      cases k <;> exact Triple.pure _ fun _ _ => hk
    | _ =>
      refine Triple.bindV (ih hk hin) fun i hi => ?_
      cases i <;> exact Triple.pure _ fun _ _ => hi
  | block label frame inner ih =>
    intro Γo hk hin
    cases inner with
    | terminal env =>
      obtain ⟨hc, hσ, hD⟩ := hk
      exact Triple.pure _ fun _ _ => ⟨hc, storeT_exit frame _ hσ, hD⟩
    | exiting l env =>
      obtain ⟨hc, hσ, hD⟩ := hk
      show Ft c _ (if label = some l then pure _ else pure _) _
      split
      · exact Triple.pure _ fun _ _ => ⟨hc, storeT_exit frame _ hσ, hD⟩
      · exact Triple.pure _ fun _ _ => ⟨hc, storeT_exit frame _ hσ, hD⟩
    | _ =>
      exact Triple.bindV (ih hk hin.2) fun k' hk' => Triple.pure _ fun _ _ => hk'

end Typed

/-! ## A structured body's steps keep a path typed -/

section Loop

variable {scfg : ExploreCfg}

/-- The declared types after a step input are `typesAfter`. -/
private theorem stepInput_types_eq (k : StmtConfig scfg) (st : PathState) (seed : Nat) :
    (stepInput (structuredShape scfg) k st seed).types = typesAfter scfg st.types k := by
  cases h : (structuredShape scfg).declares k with
  | none => simp only [stepInput, typesAfter, h]
  | some p => obtain ⟨x, ty⟩ := p; simp only [stepInput, typesAfter, h]

/-- The declared types after a configuration that meets `CfgIn` declares its variable name no
    symbol. -/
private theorem tKeys_typesAfter {F : Lambda.Factory CoreLParams} {n : NameSet} {k : StmtConfig
    scfg}
    {T0 : Std.TreeMap CoreIdent LMonoTy identCmp} (h : CfgIn scfg F n k)
    (hT : TKeys scfg.pre T0) : TKeys scfg.pre (typesAfter scfg T0 k) := by
  intro y τ hy
  simp only [typesAfter] at hy
  split at hy
  · rename_i x mty hdec
    by_cases hyx : x = y
    · subst hyx
      obtain ⟨ty0, e, md, env, hd, -⟩ := declares_spec hdec
      have h1 := cfgIn_deepest h hd
      rw [Stmt.allSubstmts_cmd] at h1
      simp only [stmtOKA, cmdOKA, Bool.and_eq_true, Bool.not_eq_true'] at h1
      exact h1.1.1
    · rw [Std.TreeMap.getElem?_insert, ite_eq_right (mt Std.LawfulEqCmp.eq_of_compare hyx)] at hy
      exact hT y τ hy
  · exact hT y τ hy

/-- **A structured body's steps meet `StepTyped`** for `CfgTyped` at a typing `Γ0` of the
    procedure's entry and `CfgIn`: every outcome of a structured step from a `LiveT` path that
    meets `CfgIn` is `PathT`, and a continuing one, without its obligations, is `LiveT`. -/
private theorem structured_stepTyped {Γ0 : VarTyping Expression} :
    StepTyped (structuredShape scfg) (fun T k => CfgTyped scfg T Γ0 k) (CfgIn scfg) := by
  intro F n fuel k st seed hk hin
  obtain ⟨hc, hp, hT⟩ := hk
  intro o ho
  have hst : PathT (stepInput (structuredShape scfg) k st seed) :=
    ⟨hp.defs, (fun _ h => by cases h), hp.memo, hp.memoSound, hp.pc⟩
  obtain ⟨⟨h1, h2⟩, -, h3⟩ :=
    ft_stepInterp hT fuel k hc hin _ trivial ⟨stepInput_types_eq k st seed, hst⟩ o ho
  refine ⟨h2, fun k' hk' =>
    ⟨?_, ⟨h2.defs, (fun _ h => by cases h), h2.memo, h2.memoSound, h2.pc⟩, ?_⟩⟩
  · show CfgTyped scfg o.2.types Γ0 k'
    rw [h1]; exact h3 k' hk'
  · show TKeys scfg.pre o.2.types
    rw [h1]; exact tKeys_typesAfter hin hT

end Loop

end -- public section

end Core.SymExec
