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
per block, `CFGScoped`, which also asks each conditional jump's guard to be `CondTypedAt`), or
checks whose `assume` conditions are Boolean and annotated as the scopes declare
(`CondTypedAt`), keep a CFG configuration typed (`BlockCfgTyped`) along the explorer's steps
when the path's declared types give every variable in scope its scope's type (`ScopeT`). So
every definition at a point of the tree of a CFG procedure's run is `DefTy` (`NodesT`, by
`cfg_stepTyped` and `Typing.LoopAny`).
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

/-- A Boolean term whose every free variable is annotated with the type the scopes `ts` declare
    it at. -/
@[expose] def CondTypedAt (ts : TypeSpec.TypeScopes) (e : Expression.Expr) : Prop :=
  LExpr.HasTypeA [] e .bool ∧ ∀ y τ?, (y, τ?) ∈ LExpr.freeVars e →
    ∃ τy, τ? = some τy ∧ ts.find? y = some (.forAll [] τy)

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
  /-- A check whose `assume` or `assert` condition is `CondTypedAt` the scopes, then the rest
      from the same scopes. -/
  | check : ∀ {ts ts' c cs}, CmdKeepsScopes c →
      (∀ l e md, c = .cmd (.assume l e md) ∨ c = .cmd (.assert l e md) → CondTypedAt ts e) →
      CmdsScoped C P ts cs ts' →
      CmdsScoped C P ts (c :: cs) ts'

/-- Commands the type checker types are `CmdsScoped`. -/
theorem CmdsScoped.of_wellTyped {C : LContext CoreLParams} {P : Program}
    {ts ts' : TypeSpec.TypeScopes} {cs : List Command}
    (h : TypeSpec.CmdExtsWellTyped C P ts cs ts') : CmdsScoped C P ts cs ts' := by
  induction h with
  | nil _ _ he => exact .nil fun x ty hx => by rw [← HMaps.Equiv.find? he]; exact hx
  | cons _ _ _ _ _ hc _ ih => exact .typed hc ih

/-- Checks whose `assume` and `assert` conditions are `CondTypedAt` the scopes are `CmdsScoped`,
    keeping the scopes. -/
theorem CmdsScoped.of_checks {C : LContext CoreLParams} {P : Program}
    {ts : TypeSpec.TypeScopes} : ∀ {cs : List Command}, (∀ c ∈ cs, CmdKeepsScopes c) →
      (∀ c ∈ cs, ∀ l e md, c = .cmd (.assume l e md) ∨ c = .cmd (.assert l e md) →
        CondTypedAt ts e) →
      CmdsScoped C P ts cs ts
  | [], _, _ => .nil fun _ _ h => h
  | c :: _, h, ht => .check (h c List.mem_cons_self) (ht c List.mem_cons_self)
      (of_checks (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
        fun c' hc' => ht c' (List.mem_cons_of_mem _ hc'))

/-- The commands `cs` and the transfer `tr` a block has still to run are typed: from scopes `ts`
    with `ScopeT ts T`, `cs` are `CmdsScoped` to scopes that have every declaration of the scopes
    `Sc t` of each target `t`, which is `Ok`. -/
@[expose] def RemTyped (C : LContext CoreLParams) (P : Program) (Ok : String → Prop)
    (Sc : String → TypeSpec.TypeScopes) (T : Std.TreeMap CoreIdent LMonoTy identCmp)
    (cs : List Command) (tr : TransferCmd String Expression) : Prop :=
  ∃ ts ts', ScopeT ts T ∧ CmdsScoped C P ts cs ts' ∧
    (∀ t ∈ tr.targets, Ok t ∧ TypeSpec.ScopeExtends (Sc t) ts') ∧
    ∀ p lt lf md, tr = .condGoto p lt lf md → CondTypedAt ts' p

/-- Every block of `W` at an `Ok` label `l` runs from the scopes `Sc l`: its commands and
    transfer are `RemTyped` from them. -/
@[expose] def CFGScoped (C : LContext CoreLParams) (P : Program) (W : Core.DetCFG)
    (Ok : String → Prop) (Sc : String → TypeSpec.TypeScopes) : Prop :=
  ∀ l b, Ok l → W.blocks.lookup l = some b → ∃ ts', CmdsScoped C P (Sc l) b.cmds ts' ∧
    (∀ t ∈ b.transfer.targets, Ok t ∧ TypeSpec.ScopeExtends (Sc t) ts') ∧
    ∀ p lt lf md, b.transfer = .condGoto p lt lf md → CondTypedAt ts' p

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
  obtain ⟨ts, ts', hsc, hcs, htg, -⟩ := h
  cases hcs with
  | nil hext => exact ⟨(htg t ht).1, fun x τ hx => hsc x τ (hext x _ ((htg t ht).2 x _ hx))⟩

/-- A `CondTypedAt` term over scopes that `ScopeT` relates to `T` has `ExprAnnTyped T`
    annotations. -/
private theorem CondTypedAt.annT {ts : TypeSpec.TypeScopes}
    {T : Std.TreeMap CoreIdent LMonoTy identCmp} {e : Expression.Expr} (hsc : ScopeT ts T)
    (h : CondTypedAt ts e) : ExprAnnTyped T e := by
  intro y τ? hy
  obtain ⟨τy, rfl, hfind⟩ := h.2 y τ? hy
  refine ⟨τy, rfl, fun τ' hτ' => ?_⟩
  rw [hsc y τy hfind] at hτ'
  exact Option.some.inj hτ'

/-- A Boolean term the type checker types in the scopes `ts` is `CondTypedAt` them. -/
theorem CondTypedAt.of_wellTyped {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes}
    {e : Expression.Expr} (he : TypeSpec.ExprWellTyped C ts e .bool) : CondTypedAt ts e := by
  refine ⟨he.1, fun y τ? hy => ?_⟩
  obtain ⟨τy, rfl⟩ := Option.isSome_iff_exists.1 (he.1.freeVars_annotated y τ? hy)
  exact ⟨τy, rfl, he.2.2.fvarsDeclared y τy hy⟩

/-- A term `CondTypedAt` the scopes `ts'` is `CondTypedAt` scopes `ts` that hold every
    declaration of `ts'` (`ScopeExtends`). -/
private theorem CondTypedAt.extend {ts ts' : TypeSpec.TypeScopes} {e : Expression.Expr}
    (hext : TypeSpec.ScopeExtends ts' ts) (h : CondTypedAt ts' e) : CondTypedAt ts e :=
  ⟨h.1, fun y τ? hy => by
    obtain ⟨τy, h1, h2⟩ := h.2 y τ? hy
    exact ⟨τy, h1, hext y _ h2⟩⟩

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
    store typed at the types after its declaration (`CmdStoreTyped`), has an `assume` or `assert`
    condition that is Boolean with typed annotations at those types (`CmdCondTyped`), and `ScopeT` holds of
    the scopes `ts1` the rest runs from and those types. -/
private theorem cmdsScoped_head {C : LContext CoreLParams} {P : Program}
    {ts ts' : TypeSpec.TypeScopes} {cmd : Command} {cs : List Command}
    {T0 : Std.TreeMap CoreIdent LMonoTy identCmp} (h : CmdsScoped C P ts (cmd :: cs) ts')
    (hsc : ScopeT ts T0) :
    ∃ ts1, (∀ base, cmd = .cmd base → CmdStoreTyped (cmdTypes T0 cmd) base) ∧
      (∀ base, cmd = .cmd base → CmdCondTyped (cmdTypes T0 cmd) base) ∧
      ScopeT ts1 (cmdTypes T0 cmd) ∧ CmdsScoped C P ts1 cs ts' := by
  cases h with
  | check hchk hty hr =>
    refine ⟨ts, fun base hbase => ?_, fun base hbase => ?_, ?_, hr⟩
    · subst hbase
      cases base <;> first | trivial | exact hchk.elim
    · subst hbase
      cases base with
      | assume l e md =>
        have ht := hty l e md (.inl rfl)
        exact ⟨ht.1, ht.annT hsc⟩
      | assert l e md =>
        have ht := hty l e md (.inr rfl)
        exact ⟨ht.1, ht.annT hsc⟩
      | _ => trivial
    · cases cmd with
      | cmd base => cases base <;> first | exact hsc | exact hchk.elim
      | call => exact hchk.elim
  | typed hc hr =>
    cases hc with
    | call =>
      refine ⟨_, ?_, (by intro _ h; cases h), hsc.equiv (by assumption), hr⟩
      intro _ h
      cases h
    | cmd _ _ hcw =>
      cases hcw with
      | init_det x xty e mty md _ _ hnf hxty _ hewt heq =>
        subst hxty
        have hT : cmdTypes T0 (.cmd (.init x (.forAll [] mty) (.det e) md)) = T0.insert x mty :=
          rfl
        refine ⟨_, fun base hbase => ?_, fun _ h => by cases h; trivial, ?_, hr⟩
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
        refine ⟨_, fun base hbase => ?_, fun _ h => by cases h; trivial, ?_, hr⟩
        · cases hbase
          intro τ hτ
          cases hτ
          rw [hT, Std.TreeMap.getElem?_insert_self]
        · rw [hT]
          exact scopeT_insert hsc heq
      | set_det x mty e md _ hfind hewt heq =>
        refine ⟨_, fun base hbase => ?_, fun _ h => by cases h; trivial, hsc.equiv heq, hr⟩
        cases hbase
        exact ⟨mty, hsc x mty hfind, hewt.1, annT_of_scoped hsc hewt fun _ _ => rfl⟩
      | set_nondet _ _ _ _ _ heq =>
        exact ⟨_, fun _ h => by cases h; trivial, fun _ h => by cases h; trivial, hsc.equiv heq, hr⟩
      | assert _ _ _ _ hewt heq =>
        exact ⟨_, fun _ h => by cases h; trivial, fun _ h => by
          cases h; exact ⟨hewt.1, annT_of_scoped hsc hewt fun _ _ => rfl⟩, hsc.equiv heq, hr⟩
      | check _ _ _ _ _ heq =>
        exact ⟨_, fun _ h => by cases h; trivial, fun _ h => by cases h; trivial, hsc.equiv heq, hr⟩
      | assume _ _ _ _ hewt heq =>
        exact ⟨_, fun _ h => by cases h; trivial, fun _ h => by
          cases h; exact ⟨hewt.1, annT_of_scoped hsc hewt fun _ _ => rfl⟩, hsc.equiv heq, hr⟩
      | cover _ _ _ _ _ heq =>
        exact ⟨_, fun _ h => by cases h; trivial, fun _ h => by cases h; trivial, hsc.equiv heq, hr⟩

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
      obtain ⟨ts', hcs, htg, hgd⟩ := hW l b hok hb
      exact Triple.pure _ fun _ _ => ⟨rfl, ⟨Sc l, ts', hsc, hcs, htg, hgd⟩, hσ⟩
    · exact Triple.throw _
  | inBlock W' l cs tr ρ =>
    obtain ⟨rfl, hrem, hσ⟩ := hk
    cases cs with
    | cons cmd cs =>
      obtain ⟨ts, ts', hsc, hcs, htg, hgd⟩ := hrem
      obtain ⟨ts1, hcmd, hcond, hsc1, hcs1⟩ := cmdsScoped_head hcs hsc
      have hin1 := hin.2.1
      simp only [List.all_cons, Bool.and_eq_true] at hin1
      dsimp only [cfgTypesAfter]
      refine Triple.bindV (Triple.bindV (ft_symStepCmd fuel
          (@IEnv.mk _ (symLang c) (@IEnv.store _ (symLang c) ρ) (@IEnv.factory _ (symLang c) ρ))
          cmd hin.2.2.2 (fun y t hy hne => by rw [cmdTypes_keep hne]; exact hσ y t hy)
          (tKeys_cmdTypes hTK hin1.1) hcmd hcond hin1.1) fun r ⟨σ', hr, hst, _⟩ =>
          Triple.pure (Q := fun σ (_ : PathState) =>
            StoreT (cmdTypes T0 cmd) (@IStore.get _ (symLang c) _ σ)) _ fun _ _ => by
            subst hr; exact hst)
        fun σ' hst => Triple.pure _ fun _ _ => ⟨rfl, ⟨ts1, ts', hsc1, hcs1, htg, hgd⟩, hst⟩
    | nil =>
      dsimp only [cfgTypesAfter]
      cases tr with
      | condGoto p lt lf md =>
        have hlt := hrem.target (TransferCmd.mem_targets_goto (c := .det p)).1
        have hlf := hrem.target (TransferCmd.mem_targets_goto (c := .det p)).2
        simp only [stepInterpCFG, InterpMeter.evalE_unmetered]
        split
        · rename_i v hv
          split
          · exact Triple.pure _ fun _ _ => ⟨rfl, hlt.1, hlt.2, hσ⟩
          · exact Triple.pure _ fun _ _ => ⟨rfl, hlf.1, hlf.2, hσ⟩
          · refine Triple.bindV (ft_branch _ _ _ ?_) fun b _ => Triple.pure _ fun _ _ => ?_
            · obtain ⟨ts, ts', hsc, hcs, -, hgd⟩ := hrem
              have hp := hgd p lt lf md rfl
              cases hcs with
              | nil hext =>
                have hok : exprOKA c.pre F p = true := hin.2.2.1
                exact symEval_typed hin.2.2.2 hTK hσ hok hp.1
                  ((hp.extend hext).annT hsc) hv
            cases b
            · exact ⟨rfl, hlf.1, hlf.2, hσ⟩
            · exact ⟨rfl, hlt.1, hlt.2, hσ⟩
        · exact Triple.throw _
      | finish md => exact Triple.pure _ fun _ _ => hσ
      | nondetGoto lt lf md =>
        have hlt := hrem.target (TransferCmd.mem_targets_goto (c := .nondet)).1
        have hlf := hrem.target (TransferCmd.mem_targets_goto (c := .nondet)).2
        simp only [stepInterpCFG]
        refine Triple.bindV (ft_choose _ _ _ _) fun v ⟨mty, hmty, hvt⟩ => ?_
        have hvb : LExpr.HasTypeA [] v .bool := by
          have h0 : (HasBool.boolTy : Expression.Ty).toMonoType? = some .bool := rfl
          rw [show mty = .bool from (Option.some.inj (hmty.symm.trans h0))] at hvt
          exact hvt
        split
        · exact Triple.pure _ fun _ _ => ⟨rfl, hlt.1, hlt.2, hσ⟩
        · exact Triple.pure _ fun _ _ => ⟨rfl, hlf.1, hlf.2, hσ⟩
        · refine Triple.bindV (ft_branch _ _ _ hvb) fun b _ => Triple.pure _ fun _ _ => ?_
          cases b
          · exact ⟨rfl, hlf.1, hlf.2, hσ⟩
          · exact ⟨rfl, hlt.1, hlt.2, hσ⟩
  | terminal ρ => exact Triple.pure _ fun _ _ => hk

end Typed

/-! ## A CFG body's steps keep a path typed -/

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
    ⟨hp.defs, (fun _ h => by cases h), hp.memo, hp.memoSound, hp.pc⟩
  obtain ⟨⟨h1, h2⟩, -, h3⟩ :=
    ft_stepInterpCFG hW hT fuel k hc hin _ trivial ⟨cfg_stepInput_types_eq W k st seed, hst⟩ o ho
  refine ⟨h2, fun k' hk' =>
    ⟨?_, ⟨h2.defs, (fun _ h => by cases h), h2.memo, h2.memoSound, h2.pc⟩, ?_⟩⟩
  · show BlockCfgTyped scfg C P W Ok Sc o.2.types k'
    rw [h1]; exact h3 k' hk'
  · show TKeys scfg.pre o.2.types
    rw [h1]; exact cfg_tKeys_typesAfter hin hT

end Loop

end -- public section

end Core.SymExec
