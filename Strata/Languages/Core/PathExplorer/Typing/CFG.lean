/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.Typing.Loop
public import Strata.Languages.Core.PathExplorer.TreeRun.CFG
public import Strata.Languages.Core.Typing.Spec.TypingSpec
import all Strata.Languages.Core.PathExplorer.Typing.Core
import all Strata.Languages.Core.PathExplorer.Typing.Loop
import all Strata.Languages.Core.PathExplorer.TreeRun.Step
import all Strata.Languages.Core.PathExplorer.TreeRun.Names
import all Strata.Languages.Core.PathExplorer.TreeRun.Tree
import all Strata.Languages.Core.PathExplorer.TreeRun.Scope
import all Strata.Languages.Core.PathExplorer.TreeRun.CFG
import all Strata.DL.Imperative.InterpreterConfig
import all Strata.DL.Imperative.Interpreter
import all Strata.DL.Imperative.InterpreterCFG
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.SymExec
import Strata.Languages.Core.PathExplorerProps
import Strata.DL.Imperative.BasicBlockProps
import Strata.Languages.Core.PathExplorer.Triple
import Strata.DL.Lambda.Denote.LExprAnnotatedProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps

/-! # The path explorer keeps the definitions of a CFG procedure's run typed

The commands of a CFG typed by the type checker's scopes (`CmdExtWellTyped`, one set of scopes
per block, `CFGScoped`), or checks that need no typing, keep a CFG configuration typed
(`BlockCfgTyped`) along the explorer's steps when the path's declared types give every variable
in scope its scope's type (`ScopeT`). So every definition at a point of the tree of a CFG
procedure's run is `DefTy` (`NodesT`, `exploreProcWith_cfg_nodesT`).
-/

namespace Core.SymExec

open Imperative Lambda
open ForkM (Triple)
open Strata.Util (HMaps)

public section

/-! ## Typed CFG configurations -/

/-- Every variable the scopes `ts` declare at a monotype has that type in `T`. -/
@[expose] def ScopeT (ts : TypeSpec.TypeScopes) (T : Std.TreeMap CoreIdent LMonoTy identCmp) :
    Prop :=
  ∀ x τ, ts.find? x = some (.forAll [] τ) → T[x]? = some τ

/-- A command that keeps the scopes and the store: an `assert`, a `check`, an `assume` or a
    `cover`. -/
@[expose] def CmdKeepsScopes : Command → Prop
  | .cmd (.assert ..) | .cmd (.check ..) | .cmd (.assume ..) | .cmd (.cover ..) => True
  | _ => False

/-- The commands `cs` run from the scopes `ts` to scopes whose every declaration `ts'` has: each
    is typed by the type checker (`CmdExtWellTyped`) or is a check that keeps the scopes. -/
inductive CmdsScoped (C : LContext CoreLParams) (P : Program) :
    TypeSpec.TypeScopes → List Command → TypeSpec.TypeScopes → Prop where
  /-- No commands keep the scopes. -/
  | nil : ∀ {ts ts'}, TypeSpec.ScopeExtends ts' ts → CmdsScoped C P ts [] ts'
  /-- A typed command, then the rest from the scopes it ends in. -/
  | typed : ∀ {ts ts1 ts' c cs}, TypeSpec.CmdExtWellTyped C P ts c ts1 →
      CmdsScoped C P ts1 cs ts' → CmdsScoped C P ts (c :: cs) ts'
  /-- A check, then the rest from the same scopes. -/
  | check : ∀ {ts ts' c cs}, CmdKeepsScopes c → CmdsScoped C P ts cs ts' →
      CmdsScoped C P ts (c :: cs) ts'

/-- Commands the type checker types are `CmdsScoped`. -/
theorem CmdsScoped.of_wellTyped {C : LContext CoreLParams} {P : Program}
    {ts ts' : TypeSpec.TypeScopes} {cs : List Command}
    (h : TypeSpec.CmdExtsWellTyped C P ts cs ts') : CmdsScoped C P ts cs ts' := by
  induction h with
  | nil _ _ he => exact .nil fun x ty hx => by rw [← HMaps.Equiv.find? he]; exact hx
  | cons _ _ _ _ _ hc _ ih => exact .typed hc ih

/-- Checks are `CmdsScoped`, keeping the scopes. -/
theorem CmdsScoped.of_checks {C : LContext CoreLParams} {P : Program}
    {ts : TypeSpec.TypeScopes} : ∀ {cs : List Command}, (∀ c ∈ cs, CmdKeepsScopes c) →
      CmdsScoped C P ts cs ts
  | [], _ => .nil fun _ _ h => h
  | c :: _, h => .check (h c List.mem_cons_self)
      (of_checks fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))

/-- The commands `cs` and the transfer `tr` a block has still to run are typed: from scopes `ts`
    with `ScopeT ts T`, `cs` are `CmdsScoped` to scopes that have every declaration of the scopes
    `Sc t` of each target `t`, which is `Ok`. -/
@[expose] def RemTyped (C : LContext CoreLParams) (P : Program) (Ok : String → Prop)
    (Sc : String → TypeSpec.TypeScopes) (T : Std.TreeMap CoreIdent LMonoTy identCmp)
    (cs : List Command) (tr : TransferCmd String Expression) : Prop :=
  ∃ ts ts', ScopeT ts T ∧ CmdsScoped C P ts cs ts' ∧
    ∀ t ∈ tr.targets, Ok t ∧ TypeSpec.ScopeExtends (Sc t) ts'

/-- Every block of `W` at an `Ok` label `l` runs from the scopes `Sc l`: its commands and
    transfer are `RemTyped` from them. -/
@[expose] def CFGScoped (C : LContext CoreLParams) (P : Program) (W : Core.DetCFG)
    (Ok : String → Prop) (Sc : String → TypeSpec.TypeScopes) : Prop :=
  ∀ l b, Ok l → W.blocks.lookup l = some b → ∃ ts', CmdsScoped C P (Sc l) b.cmds ts' ∧
    ∀ t ∈ b.transfer.targets, Ok t ∧ TypeSpec.ScopeExtends (Sc t) ts'

/-- **A typed CFG configuration** of the CFG `W`, with the declared types `T`: at an `Ok` label
    `l` with `ScopeT (Sc l) T`, in a block whose rest is `RemTyped`, or finished; and its store
    is typed by `T`. -/
@[expose] def BlockCfgTyped (c : ExploreCfg) (C : LContext CoreLParams) (P : Program)
    (W : Core.DetCFG) (Ok : String → Prop) (Sc : String → TypeSpec.TypeScopes)
    (T : Std.TreeMap CoreIdent LMonoTy identCmp) : BlockConfig c → Prop
  | @ICFGConfig.atBlock _ _ _ (symLang c) W' l ρ => W' = W ∧ Ok l ∧ ScopeT (Sc l) T ∧
      StoreT T (@IStore.get _ (symLang c) _ (@IEnv.store _ (symLang c) ρ))
  | @ICFGConfig.inBlock _ _ _ (symLang c) W' _ cs tr ρ => W' = W ∧ RemTyped C P Ok Sc T cs tr ∧
      StoreT T (@IStore.get _ (symLang c) _ (@IEnv.store _ (symLang c) ρ))
  | @ICFGConfig.terminal _ _ _ (symLang c) ρ =>
      StoreT T (@IStore.get _ (symLang c) _ (@IEnv.store _ (symLang c) ρ))

/-- `ScopeT` carries over to equivalent scopes. -/
private theorem ScopeT.equiv {ts ts1 : TypeSpec.TypeScopes}
    {T : Std.TreeMap CoreIdent LMonoTy identCmp} (h : ScopeT ts T) (he : HMaps.Equiv ts1 ts) :
    ScopeT ts1 T :=
  fun x τ hx => h x τ (by rw [← HMaps.Equiv.find? he]; exact hx)

/-- At the end of a `RemTyped` block, each target `t` is `Ok`, with `ScopeT (Sc t) T`. -/
private theorem RemTyped.target {C : LContext CoreLParams} {P : Program} {Ok : String → Prop}
    {Sc : String → TypeSpec.TypeScopes} {T : Std.TreeMap CoreIdent LMonoTy identCmp}
    {tr : TransferCmd String Expression} (h : RemTyped C P Ok Sc T [] tr) {t : String}
    (ht : t ∈ tr.targets) : Ok t ∧ ScopeT (Sc t) T := by
  obtain ⟨ts, ts', hsc, hcs, htg⟩ := h
  cases hcs with
  | nil hext => exact ⟨(htg t ht).1, fun x τ hx => hsc x τ (hext x _ ((htg t ht).2 x _ hx))⟩

/-- The types after a command's declaration keep every other variable's type. -/
private theorem cmdTypes_keep {T0 : Std.TreeMap CoreIdent LMonoTy identCmp} {cmd : Command}
    {y : CoreIdent} (hy : ∀ base, cmd = .cmd base → initVar? base ≠ some y) :
    (cmdTypes T0 cmd)[y]? = T0[y]? := by
  unfold cmdTypes
  cases cmd with
  | cmd base =>
    cases base with
    | init x ty e md =>
      dsimp only
      split
      · have hxy : x ≠ y := fun h => hy _ rfl (by simp [initVar?, h])
        rw [Std.TreeMap.getElem?_insert, ite_eq_right (mt Std.LawfulEqCmp.eq_of_compare hxy)]
      · rfl
    | _ => rfl
  | call => rfl

/-- The types after a `cmdOKA` command's declaration name no symbol when the types before
    name none. -/
private theorem tKeys_cmdTypes {pre : String} {F : Lambda.Factory CoreLParams}
    {T0 : Std.TreeMap CoreIdent LMonoTy identCmp} {cmd : Command} (hTK : TKeys pre T0)
    (hb : cmdOKA pre F cmd = true) : TKeys pre (cmdTypes T0 cmd) := by
  intro y τ hy
  by_cases hy' : ∀ base, cmd = .cmd base → initVar? base ≠ some y
  · rw [cmdTypes_keep hy'] at hy; exact hTK y τ hy
  · simp only [Classical.not_forall] at hy'
    obtain ⟨base, rfl, hb'⟩ := hy'
    cases base with
    | init x ty e md =>
      simp only [initVar?, ne_eq, Option.some.injEq, Decidable.not_not] at hb'
      subst hb'
      simp only [cmdOKA, Bool.and_eq_true, Bool.not_eq_true'] at hb
      exact hb.1.1
    | _ => simp [initVar?] at hb'

/-- An expression typed by the type checker in scopes `ts` with `ScopeT ts T` is
    `ExprAnnTyped` by `T` with a variable `x` it does not mention declared anew. -/
private theorem annT_of_scoped {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {T : Std.TreeMap CoreIdent LMonoTy identCmp} {e : Expression.Expr} {mty : LMonoTy}
    (hsc : ScopeT ts T) (he : TypeSpec.ExprWellTyped C ts e mty) {T' : Std.TreeMap CoreIdent LMonoTy
      identCmp} (hT' : ∀ y, y ∈ LExpr.LExpr.getVars e → T'[y]? = T[y]?) : ExprAnnTyped T' e := by
  intro y τ? hy
  obtain ⟨τy, rfl⟩ := Option.isSome_iff_exists.1 (he.1.freeVars_annotated y τ? hy)
  refine ⟨τy, rfl, fun τ' hτ' => ?_⟩
  rw [hT' y (LExpr.mem_getVars_of_mem_freeVars hy), hsc y τy (he.2.2.fvarsDeclared y τy hy)]
    at hτ'
  exact Option.some.inj hτ'

/-- Scopes equivalent to `ts` with `x` declared at `mty` are `ScopeT` of the declared types
    with `x` at `mty`, when `ts` is `ScopeT` of the declared types. -/
private theorem scopeT_insert {ts ts1 : TypeSpec.TypeScopes}
    {T0 : Std.TreeMap CoreIdent LMonoTy identCmp} {x : CoreIdent} {mty : LMonoTy}
    (hsc : ScopeT ts T0) (heq : HMaps.Equiv ts1 (ts.insert x (.forAll [] mty))) :
    ScopeT ts1 (T0.insert x mty) := by
  intro y τ hy
  rw [HMaps.Equiv.find? heq] at hy
  by_cases hxy : x = y
  · subst hxy
    rw [HMaps.find?_insert_self] at hy
    cases hy
    exact Std.TreeMap.getElem?_insert_self
  · rw [HMaps.find?_insert_ne _ y x _ (fun h => hxy h.symm)] at hy
    rw [Std.TreeMap.getElem?_insert, ite_eq_right (mt Std.LawfulEqCmp.eq_of_compare hxy)]
    exact hsc y τ hy

/-- The head command of `CmdsScoped` commands from scopes `ts` with `ScopeT ts T0` keeps the
    store typed at the types after its declaration (`CmdStoreTyped`), and `ScopeT` holds of the
    scopes `ts1` the rest runs from and those types. -/
private theorem cmdsScoped_head {C : LContext CoreLParams} {P : Program}
    {ts ts' : TypeSpec.TypeScopes} {cmd : Command} {cs : List Command}
    {T0 : Std.TreeMap CoreIdent LMonoTy identCmp} (h : CmdsScoped C P ts (cmd :: cs) ts')
    (hsc : ScopeT ts T0) :
    ∃ ts1, (∀ base, cmd = .cmd base → CmdStoreTyped (cmdTypes T0 cmd) base) ∧
      ScopeT ts1 (cmdTypes T0 cmd) ∧ CmdsScoped C P ts1 cs ts' := by
  cases h with
  | check hchk hr =>
    refine ⟨ts, fun base hbase => ?_, ?_, hr⟩
    · subst hbase
      cases base <;> first | trivial | exact hchk.elim
    · cases cmd with
      | cmd base => cases base <;> first | exact hsc | exact hchk.elim
      | call => exact hchk.elim
  | typed hc hr =>
    cases hc with
    | call =>
      refine ⟨_, ?_, hsc.equiv (by assumption), hr⟩
      intro _ h
      cases h
    | cmd _ _ hcw =>
      cases hcw with
      | init_det x xty e mty md _ _ hnf hxty _ hewt heq =>
        subst hxty
        have hT : cmdTypes T0 (.cmd (.init x (.forAll [] mty) (.det e) md)) = T0.insert x mty :=
          rfl
        refine ⟨_, fun base hbase => ?_, ?_, hr⟩
        · cases hbase
          rw [hT]
          refine ⟨mty, rfl, Std.TreeMap.getElem?_insert_self, hewt.1,
            annT_of_scoped hsc hewt fun y hy => ?_⟩
          have hxy : x ≠ y := fun h => hnf (h ▸ hy)
          rw [Std.TreeMap.getElem?_insert, ite_eq_right (mt Std.LawfulEqCmp.eq_of_compare hxy)]
        · rw [hT]
          exact scopeT_insert hsc heq
      | init_nondet x xty mty md _ _ hxty _ heq =>
        subst hxty
        have hT : cmdTypes T0 (.cmd (.init x (.forAll [] mty) .nondet md)) = T0.insert x mty :=
          rfl
        refine ⟨_, fun base hbase => ?_, ?_, hr⟩
        · cases hbase
          intro τ hτ
          cases hτ
          rw [hT, Std.TreeMap.getElem?_insert_self]
        · rw [hT]
          exact scopeT_insert hsc heq
      | set_det x mty e md _ hfind hewt heq =>
        refine ⟨_, fun base hbase => ?_, hsc.equiv heq, hr⟩
        cases hbase
        exact ⟨mty, hsc x mty hfind, hewt.1, annT_of_scoped hsc hewt fun _ _ => rfl⟩
      | set_nondet _ _ _ _ _ heq => exact ⟨_, fun _ h => by cases h; trivial, hsc.equiv heq, hr⟩
      | assert _ _ _ _ _ heq => exact ⟨_, fun _ h => by cases h; trivial, hsc.equiv heq, hr⟩
      | check _ _ _ _ _ heq => exact ⟨_, fun _ h => by cases h; trivial, hsc.equiv heq, hr⟩
      | assume _ _ _ _ _ heq => exact ⟨_, fun _ h => by cases h; trivial, hsc.equiv heq, hr⟩
      | cover _ _ _ _ _ heq => exact ⟨_, fun _ h => by cases h; trivial, hsc.equiv heq, hr⟩

/-- The declared types after the step input of a CFG configuration: `cmdTypes` of the head
    command of a block in progress, the declared types otherwise. -/
private def cfgTypesAfter (c : ExploreCfg) (T0 : Std.TreeMap CoreIdent LMonoTy identCmp) :
    BlockConfig c → Std.TreeMap CoreIdent LMonoTy identCmp
  | @ICFGConfig.inBlock _ _ _ (symLang c) _ _ (cmd :: _) _ _ => cmdTypes T0 cmd
  | _ => T0

/-- The declared types after a step input are `cfgTypesAfter`. -/
private theorem cfg_stepInput_types_eq {scfg : ExploreCfg} (g : Core.DetCFG)
    (k : BlockConfig scfg) (st : PathState) (seed : Nat) :
    (stepInput (cfgShape scfg g) k st seed).types = cfgTypesAfter scfg st.types k := by
  cases k with
  | inBlock g' l cs tr ρ =>
    cases cs with
    | cons cmd cs =>
      show (match initDecl? cmd with
        | some (x, ty) => st.types.insert x ty
        | none => st.types) = cmdTypes st.types cmd
      cases cmd with
      | cmd base =>
        cases base with
        | init x ty e md =>
          simp only [initDecl?, cmdTypes]
          cases ty.toMonoType? <;> rfl
        | _ => rfl
      | call => rfl
    | nil => rfl
  | _ => rfl

/-- The declared types after a `BlockCfgIn` configuration's step input name no symbol when the
    types before name none. -/
private theorem cfg_tKeys_typesAfter {c : ExploreCfg} {F : Lambda.Factory CoreLParams}
    {n : NameSet} {k : BlockConfig c} {T0 : Std.TreeMap CoreIdent LMonoTy identCmp}
    (h : BlockCfgIn c F n k) (hT : TKeys c.pre T0) : TKeys c.pre (cfgTypesAfter c T0 k) := by
  cases k with
  | inBlock g l cs tr ρ =>
    cases cs with
    | cons cmd cs =>
      have h1 := h.2.1
      simp only [List.all_cons, Bool.and_eq_true] at h1
      exact tKeys_cmdTypes hT h1.1
    | nil => exact hT
  | _ => exact hT

section Typed

variable {c : ExploreCfg} {F : Lambda.Factory CoreLParams} {C : LContext CoreLParams}
  {P : Program} {W : Core.DetCFG} {Ok : String → Prop} {Sc : String → TypeSpec.TypeScopes}

/-- **A typed CFG step**: one `stepInterpCFG` step from a configuration typed by `T0` that meets
    `BlockCfgIn` keeps the declared types after its declaration and `PathT`, and gives
    configurations typed by those types. -/
private theorem ft_stepInterpCFG (hW : CFGScoped C P W Ok Sc)
    {T0 : Std.TreeMap CoreIdent LMonoTy identCmp} {n : NameSet} (hTK : TKeys c.pre T0)
    (fuel : Nat) (k : BlockConfig c) (hk : BlockCfgTyped c C P W Ok Sc T0 k)
    (hin : BlockCfgIn c F n k) :
    Ft c (cfgTypesAfter c T0 k)
      (@stepInterpCFG Expression String Command ForkM _ _ (symLang c) _ (forkEffects c) _ _ _
        (@StepCmdM.toStore Expression (symLang c) Command ForkM _ (symStepCmd c)) fuel k)
      (fun k' => BlockCfgTyped c C P W Ok Sc (cfgTypesAfter c T0 k) k') := by
  cases k with
  | atBlock W' l ρ =>
    obtain ⟨rfl, hok, hsc, hσ⟩ := hk
    dsimp only [cfgTypesAfter]
    simp only [stepInterpCFG]
    split
    · rename_i b hb
      obtain ⟨ts', hcs, htg⟩ := hW l b hok hb
      exact Triple.pure _ fun _ _ => ⟨rfl, ⟨Sc l, ts', hsc, hcs, htg⟩, hσ⟩
    · exact Triple.throw _
  | inBlock W' l cs tr ρ =>
    obtain ⟨rfl, hrem, hσ⟩ := hk
    cases cs with
    | cons cmd cs =>
      obtain ⟨ts, ts', hsc, hcs, htg⟩ := hrem
      obtain ⟨ts1, hcmd, hsc1, hcs1⟩ := cmdsScoped_head hcs hsc
      have hin1 := hin.2.1
      simp only [List.all_cons, Bool.and_eq_true] at hin1
      dsimp only [cfgTypesAfter]
      refine Triple.bindV (Triple.bindV (ft_symStepCmd fuel
          (@IEnv.mk _ (symLang c) (@IEnv.store _ (symLang c) ρ) (@IEnv.factory _ (symLang c) ρ))
          cmd hin.2.2.2 (fun y t hy hne => by rw [cmdTypes_keep hne]; exact hσ y t hy)
          (tKeys_cmdTypes hTK hin1.1) hcmd hin1.1) fun r ⟨σ', hr, hst, _⟩ =>
          Triple.pure (Q := fun σ (_ : PathState) =>
            StoreT (cmdTypes T0 cmd) (@IStore.get _ (symLang c) _ σ)) _ fun _ _ => by
            subst hr; exact hst)
        fun σ' hst => Triple.pure _ fun _ _ => ⟨rfl, ⟨ts1, ts', hsc1, hcs1, htg⟩, hst⟩
    | nil =>
      dsimp only [cfgTypesAfter]
      cases tr with
      | condGoto p lt lf md =>
        have hlt := hrem.target (TransferCmd.mem_targets_goto (c := .det p)).1
        have hlf := hrem.target (TransferCmd.mem_targets_goto (c := .det p)).2
        simp only [stepInterpCFG, InterpMeter.evalE_unmetered]
        split
        · split
          · exact Triple.pure _ fun _ _ => ⟨rfl, hlt.1, hlt.2, hσ⟩
          · exact Triple.pure _ fun _ _ => ⟨rfl, hlf.1, hlf.2, hσ⟩
          · refine Triple.bindV (ft_branch _ _ _) fun b _ => Triple.pure _ fun _ _ => ?_
            cases b
            · exact ⟨rfl, hlf.1, hlf.2, hσ⟩
            · exact ⟨rfl, hlt.1, hlt.2, hσ⟩
        · exact Triple.throw _
      | finish md => exact Triple.pure _ fun _ _ => hσ
      | nondetGoto lt lf md =>
        have hlt := hrem.target (TransferCmd.mem_targets_goto (c := .nondet)).1
        have hlf := hrem.target (TransferCmd.mem_targets_goto (c := .nondet)).2
        simp only [stepInterpCFG]
        refine Triple.bindV (ft_choose _ _ _ _) fun v _ => ?_
        split
        · exact Triple.pure _ fun _ _ => ⟨rfl, hlt.1, hlt.2, hσ⟩
        · exact Triple.pure _ fun _ _ => ⟨rfl, hlf.1, hlf.2, hσ⟩
        · refine Triple.bindV (ft_branch _ _ _) fun b _ => Triple.pure _ fun _ _ => ?_
          cases b
          · exact ⟨rfl, hlf.1, hlf.2, hσ⟩
          · exact ⟨rfl, hlt.1, hlt.2, hσ⟩
  | terminal ρ => exact Triple.pure _ fun _ _ => hk

end Typed

/-! ## The explorer's runs over a CFG body keep the tree's definitions typed -/

section Loop

variable {scfg : ExploreCfg} {C : LContext CoreLParams} {P : Program} {W : Core.DetCFG}
  {Ok : String → Prop} {Sc : String → TypeSpec.TypeScopes}

/-- **The steps of a CFG body `W` meet `StepTyped`** for `BlockCfgTyped` and `BlockCfgIn`, when
    `W` is `CFGScoped`. -/
private theorem cfg_stepTyped (hW : CFGScoped C P W Ok Sc) :
    StepTyped (cfgShape scfg W) (fun T k => BlockCfgTyped scfg C P W Ok Sc T k)
      (BlockCfgIn scfg) := by
  intro F n fuel k st seed hk hin
  obtain ⟨hc, hp, hT⟩ := hk
  intro o ho
  have hst : PathT (stepInput (cfgShape scfg W) k st seed) :=
    ⟨hp.defs, (fun _ h => by cases h), hp.memo⟩
  obtain ⟨⟨h1, h2⟩, -, h3⟩ :=
    ft_stepInterpCFG hW hT fuel k hc hin _ trivial ⟨cfg_stepInput_types_eq W k st seed, hst⟩ o ho
  refine ⟨h2, fun k' hk' => ⟨?_, ⟨h2.defs, (fun _ h => by cases h), h2.memo⟩, ?_⟩⟩
  · show BlockCfgTyped scfg C P W Ok Sc o.2.types k'
    rw [h1]; exact h3 k' hk'
  · show TKeys scfg.pre o.2.types
    rw [h1]; exact cfg_tKeys_typesAfter hin hT

/-- **The tree of a CFG procedure's run has typed definitions** (`NodesT`): under the policy
    that never merges, under the conditions of `exploreProcWith_cfg_typed`, for a wrapped CFG
    (`wrapCFG`) that is `CFGScoped` with an `Ok` entry `e` with `ScopeT (Sc e) (procTypes p)`
    (the procedure's declared types), from a start store typed by them, and with no declared
    type a symbol's. -/
theorem exploreProcWith_cfg_nodesT {σ : Type} (cfg : ExploreCfg)
    (maxSteps runFuel : Nat) (F : Lambda.Factory CoreLParams) (p : Procedure)
    (cl : ExplorerClient σ) (start? : Option σ) (extraNames : List String) (tag : String)
    (free : Bool) {g : Core.DetCFG} {opq : Bool} (hb : p.body = .cfg g opq)
    (hF : ExplorerFactoryOK F) (hfree : ProcNamesFree free p)
    (hsig : ∀ xt ∈ procFormals p, xt.2.IsGround)
    (htext : CfgTextOKA (procCfg cfg p extraNames tag free).pre F
      (wrapCFG g ((procPres p).map CmdExt.cmd) ((procPosts p).map CmdExt.cmd)))
    (hW : CFGScoped C P
      (wrapCFG g ((procPres p).map CmdExt.cmd) ((procPosts p).map CmdExt.cmd)) Ok Sc)
    (hok : Ok (wrapCFG g ((procPres p).map CmdExt.cmd) ((procPosts p).map CmdExt.cmd)).entry)
    (hsc : ScopeT
      (Sc (wrapCFG g ((procPres p).map CmdExt.cmd) ((procPosts p).map CmdExt.cmd)).entry)
      (procTypes p))
    (hst : StoreT (procTypes p) (@IStore.get _ (symLang (procCfg cfg p extraNames tag free)) _
      (procStartStore (procCfg cfg p extraNames tag free) p).1))
    (hTK : TKeys (procCfg cfg p extraNames tag free).pre (procTypes p)) :
    NodesT (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
        (pol := .never) (procNamesFree := free)).result.nodes := by
  obtain ⟨B, hB, hBb, hE⟩ := procStart_known cfg p extraNames tag hfree hsig hF
  unfold exploreProcWith
  simp only [hb]
  rw [addUnreached_nodes]
  exact exploreWith_nodesT (cfg_stepRels _) (cfg_stepKnown _)
    (fun _ _ _ h => absurd h List.not_mem_nil) (cfg_stepTyped hW) (B := B) rfl rfl rfl rfl rfl
    (MemoSound.empty _) hB hBb ⟨htext, hE⟩ (procTypes_ground p hsig)
    ⟨⟨rfl, hok, hsc, hst⟩, ⟨(fun _ h => by cases h), (fun _ h => by cases h),
      (fun _ _ _ _ h => by simp [Std.TreeMap.getD_emptyc] at h)⟩, hTK⟩

end Loop

end -- public section

end Core.SymExec
