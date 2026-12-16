/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Logic.LangDef
public import Strata.Languages.Core.StatementSemanticsProps
public import Strata.DL.Imperative.BigStep.Sem
import all Strata.Languages.Core.Logic.LangDef
import all Strata.Languages.Core.StatementSemanticsProps
import all Strata.DL.Imperative.StmtProps
import all Strata.DL.Imperative.Stmt
import all Strata.DL.Imperative.StmtSemanticsProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
public import Strata.DL.Lambda.LExprRenameOps
import Strata.Languages.Core.StatementProps
import Strata.Languages.Core.Typing.Soundness.StatementInitTys
import all Strata.Languages.Core.ProcedureTypeProps
import all Strata.Languages.Core.Procedure
import all Strata.Languages.Core.Statement

/-! # Lowering and preservation of the Core initial-environment conditions

`Core.Logic.InitEnvWF` and `BlockInitEnvWF` are the initial-environment
well-formedness conditions of `EventLang.core` and
`EventLang.coreBlock`.  A *compositional* program logic over those languages needs to
move a condition around a derivation, in two directions:

* **lowering** — from an enclosing statement (or statement list) to a
  sub-derivation: `blockInitEnvWF_cons_head`, `blockInitEnvWF_singleton`,
  `blockInitEnvWF_append_head`, `blockInitEnvWF_of_block` (and back, `blockInitEnvWF_block`),
  `blockInitEnvWF_of_ite_then` / `_else`, `blockInitEnvWF_of_loop_body`;
* **preservation** — re-establishing a condition at the environment an
  event-trace sub-derivation terminates in: `blockInitEnvWF_cons_tailE`,
  `blockInitEnvWF_append_tailE`, and `initEnvWF_loop_iterateE`.

Together these are exactly the side conditions the structural rules of
`Imperative.Logic.Hoare` ask for, so `Strata.Languages.Core.Logic.Hoare` can
state its rules directly over `EventLang.core` / `EventLang.coreBlock`.

The file also shows that a run of `EventLang.coreBlock` from a configuration without calls
(`CallFree`) is a run over `EvalE` and back (`star_evalE`, `star_core`), which never looks up a
procedure; `Core.Logic.Hoare.Triple.of_noCalls` is built on it. Wrapping a statement list in a
block keeps the block condition (`blockInitEnvWF_wrap`) and the absence of calls
(`callFree_wrap`).

Renaming the operators of a statement list or of a CFG keeps its entry condition, at parameters
that declare the names the operators are renamed to (`blockInitEnvWF_renameOpNodes`,
`cfgInitEnvWF_renameOpNodes`).

Reserving more prefixes admits fewer entries (`BlockInitEnvWF.of_extend`,
`CFGInitEnvWF.of_extend`), and reserving a prefix `q` keeps an entry whose store binds no name
starting with `q` and whose block defines none (`blockInitEnvWF_extend_of_fresh`).

## Two facts do the work

1. **`defUseOk` subsumes `readWritesDefined`.**  `Stmt.defUseWellFormed` is
   flow-sensitive and decomposes structurally, so it is available at every level
   of a derivation; and by `Imperative.Stmt.defined_of_mem_touchedVars` it
   *implies* the flat `readWritesDefined` condition.  So `readWritesDefined` is
   never transferred — it is re-derived wherever it is needed.  That is what
   makes lowering possible at all: the flat condition on a statement list exempts
   names its *siblings* define, which the flat condition on one member does not.

2. **`projectStore` restores the parent's store domain.**  Leaving a block puts back
   exactly the definedness the parent had, so a condition stated in terms of the store's
   domain survives the exit unchanged.
-/

public section

namespace Core.Logic

open Core Imperative Strata.Logic Imperative.Logic

/-- The reserved prefixes of `base.extend prefixes` are `prefixes` followed by
the base's reserved prefixes. -/
@[simp] theorem InitEnvWFParams.extend_prefixIdents
    (base : InitEnvWFParams) (prefixes : List String) :
    (base.extend prefixes).prefixIdents = prefixes ++ base.prefixIdents := rfl

/-- Extending the reserved prefixes keeps the declared functions. -/
@[simp] theorem InitEnvWFParams.extend_declaredFuncs
    (base : InitEnvWFParams) (prefixes : List String) :
    (base.extend prefixes).declaredFuncs = base.declaredFuncs := rfl

variable (π : String → Option Procedure)

/-! ## Builders that discharge `readWritesDefined` from `defUseOk` -/

/-- Core commands have no nested scope, so `Command.definedVars` ignores the
    `excludeScoped` flag.  This is the side condition of the def-use bridge
    `Imperative.Stmt.defined_of_mem_touchedVars`. -/
private theorem cmdDefinedVarsFlagIrrelevant :
    Imperative.CmdDefinedVarsFlagIrrelevant Expression Command := fun _ _ h => h

/-- Every Core identifier is represented by its string name. -/
private theorem ident_eq_ident_name (ident : Expression.Ident) :
    ident = HasIdent.ident (P := Expression) ident.name := by
  cases ident with
  | mk name metadata => cases metadata; rfl

/-- Core-shaped view of the generic reserved-prefix condition on block
definitions. -/
theorem BlockInitEnvWF.definedVarsNotReservedCore
    {params : InitEnvWFParams} {bss : Statements}
    {ρ : Imperative.Env Expression} (h : BlockInitEnvWF params bss ρ)
    (ident : Expression.Ident) (hident : ident ∈ Block.definedVars bss false)
    (pfx : String) (hpfx : pfx ∈ params.prefixIdents) :
    ¬ pfx.toList.isPrefixOf ident.name.toList :=
  h.definedVarsNotReserved ident hident ident.name
    (ident_eq_ident_name ident) pfx hpfx

/-- Core-shaped view of the generic reserved-prefix condition on existing
bindings. -/
theorem BlockInitEnvWF.reservedFreshCore
    {params : InitEnvWFParams} {bss : Statements}
    {ρ : Imperative.Env Expression} (h : BlockInitEnvWF params bss ρ)
    (ident : Expression.Ident) (hdefined : (ρ.store ident).isSome)
    (pfx : String) (hpfx : pfx ∈ params.prefixIdents) :
    ¬ pfx.toList.isPrefixOf ident.name.toList :=
  h.reservedFresh ident hdefined ident.name
    (ident_eq_ident_name ident) pfx hpfx

/-- Core-shaped view of the generic reserved-prefix condition on CFG
definitions. -/
theorem CFGInitEnvWF.definedVarsNotReservedCore
    {params : InitEnvWFParams} {cfg : Core.DetCFG}
    {ρ : Imperative.Env Expression} (h : CFGInitEnvWF params cfg ρ)
    (ident : Expression.Ident)
    (hident : ident ∈ HasVarsImp.definedVars (P := Expression) cfg false)
    (pfx : String) (hpfx : pfx ∈ params.prefixIdents) :
    ¬ pfx.toList.isPrefixOf ident.name.toList :=
  h.definedVarsNotReserved ident hident ident.name
    (ident_eq_ident_name ident) pfx hpfx

/-- Core-shaped view of the generic reserved-prefix condition on existing CFG
bindings. -/
theorem CFGInitEnvWF.reservedFreshCore
    {params : InitEnvWFParams} {cfg : Core.DetCFG}
    {ρ : Imperative.Env Expression} (h : CFGInitEnvWF params cfg ρ)
    (ident : Expression.Ident) (hdefined : (ρ.store ident).isSome)
    (pfx : String) (hpfx : pfx ∈ params.prefixIdents) :
    ¬ pfx.toList.isPrefixOf ident.name.toList :=
  h.reservedFresh ident hdefined ident.name
    (ident_eq_ident_name ident) pfx hpfx

/-- Build an `InitEnvWF` without supplying `readWritesDefined`: it follows from
    `defUseOk` via `Imperative.Stmt.defined_of_mem_touchedVars`. -/
theorem InitEnvWF.of_defUseOk {params : InitEnvWFParams} {s : Statement}
    {ρ : Imperative.Env Expression}
    (hwf : WellFormedSemanticEval (P := Expression) ρ.factory)
    (hsv : Imperative.WellFormedStore ρ.store ρ.factory)
    (hdefs : ∀ n ∈ Stmt.definedVars s false, (ρ.store n).isNone)
    (hdnr : ∀ n ∈ Stmt.definedVars s false, ∀ p ∈ params.prefixIdents,
      ¬ p.toList.isPrefixOf n.name.toList)
    (hres : ∀ n, (ρ.store n).isSome → ∀ p ∈ params.prefixIdents,
      ¬ p.toList.isPrefixOf n.name.toList)
    (hlab : ∀ l ∈ Stmt.labels s, ∀ p ∈ params.prefixBlockLabels, ¬ p.toList.isPrefixOf l.toList)
    (hdu : Stmt.defUseWellFormed (fun n => (ρ.store n).isSome) params.declaredFuncs s = Bool.true)
    (hfd : ∀ nm, Core.isNameInFactory nm = Bool.true → params.declaredFuncs ⟨nm, ()⟩ = Bool.true)
    (hrfd : ∀ f : Expression.Ident, f.name ∈ ρ.factory.factory →
      params.declaredFuncs f = Bool.true)
    (hinit : Stmt.InitTypesInhabited (P := Expression) (C := Command) ρ.factory s)
    (hty : ∃ Γ, StoreHasTyping ρ.factory ρ.store Γ ∧ Stmt.fvarTypesWellAnnotated Γ s)
    (hmt : ∀ m ∈ Stmt.measures s,
      Expression.HasType (Expression.annotationTyping m) m (HasInt.intTy (P := Expression))) :
    InitEnvWF params s ρ where
  toWellFormedSemanticEval := hwf
  storeWellDefined := hsv
  readWritesDefined := fun _ hn hnd =>
    Imperative.Stmt.defined_of_mem_touchedVars cmdDefinedVarsFlagIrrelevant hdu hn hnd
  defsUndefined := hdefs
  definedVarsNotReserved := hdnr
  reservedFresh := hres
  exitsNotReserved := hlab
  defUseOk := hdu
  factoryDeclared := hfd
  runtimeFactoryDeclared := hrfd
  initTypesInhabited := hinit
  fvarTypesOk := hty
  measuresTyped := hmt

/-- Every variable read by a well-formed block avoids every reserved prefix. -/
theorem BlockInitEnvWF.getVarsNotReserved {params : InitEnvWFParams}
    {bss : Statements} {ρ : Imperative.Env Expression}
    (h : BlockInitEnvWF params bss ρ) {n : Expression.Ident}
    (hn : n ∈ Block.getVars bss) {p : String} (hp : p ∈ params.prefixIdents) :
    ¬ p.toList.isPrefixOf n.name.toList := by
  by_cases hd : n ∈ Block.definedVars bss false
  · exact h.definedVarsNotReservedCore n hd p hp
  · exact h.reservedFreshCore n
      (h.readWritesDefined n (by simp [Block.touchedVars, hn]) hd) p hp

/-- Build a `BlockInitEnvWF` without supplying `readWritesDefined`: it follows from
    `defUseOk`. -/
theorem BlockInitEnvWF.of_defUseOk {params : InitEnvWFParams} {bss : Statements}
    {ρ : Imperative.Env Expression}
    (hwf : WellFormedSemanticEval (P := Expression) ρ.factory)
    (hsv : Imperative.WellFormedStore ρ.store ρ.factory)
    (hdefs : ∀ n ∈ Block.definedVars bss false, (ρ.store n).isNone)
    (hdnr : ∀ n ∈ Block.definedVars bss false, ∀ p ∈ params.prefixIdents,
      ¬ p.toList.isPrefixOf n.name.toList)
    (hres : ∀ n, (ρ.store n).isSome → ∀ p ∈ params.prefixIdents,
      ¬ p.toList.isPrefixOf n.name.toList)
    (hlab : ∀ l ∈ Block.labels bss, ∀ p ∈ params.prefixBlockLabels,
      ¬ p.toList.isPrefixOf l.toList)
    (hdu : Block.defUseWellFormed (fun n => (ρ.store n).isSome) params.declaredFuncs bss = Bool.true)
    (hfd : ∀ nm, Core.isNameInFactory nm = Bool.true → params.declaredFuncs ⟨nm, ()⟩ = Bool.true)
    (hrfd : ∀ f : Expression.Ident, f.name ∈ ρ.factory.factory →
      params.declaredFuncs f = Bool.true)
    (hinit : Block.InitTypesInhabited (P := Expression) (C := Command) ρ.factory bss)
    (hty : ∃ Γ, StoreHasTyping ρ.factory ρ.store Γ ∧ Block.fvarTypesWellAnnotated Γ bss)
    (hmt : ∀ m ∈ Block.measures bss,
      Expression.HasType (Expression.annotationTyping m) m (HasInt.intTy (P := Expression))) :
    BlockInitEnvWF params bss ρ where
  toWellFormedSemanticEval := hwf
  storeWellDefined := hsv
  readWritesDefined := fun _ hn hnd =>
    Imperative.Block.defined_of_mem_touchedVars
      cmdDefinedVarsFlagIrrelevant hdu hn hnd
  defsUndefined := hdefs
  defUseOk := hdu
  exitsNotReserved := hlab
  definedVarsNotReserved := by
    intro ident hident name heq pfx hpfx
    have hname : ident.name = name := congrArg (fun i : Expression.Ident => i.name) heq
    rw [← hname]
    exact hdnr ident hident pfx hpfx
  reservedFresh := by
    intro ident hdefined name heq pfx hpfx
    have hname : ident.name = name := congrArg (fun i : Expression.Ident => i.name) heq
    rw [← hname]
    exact hres ident hdefined pfx hpfx
  factoryDeclared := hfd
  runtimeFactoryDeclared := hrfd
  initTypesInhabited := hinit
  fvarTypesOk := hty
  measuresTyped := hmt

/-! ## Lowering: enclosing condition → sub-derivation condition

Each of these drops `readWritesDefined` on the floor (it is re-derived by
`of_defUseOk`) and otherwise just restricts the remaining fields along the
corresponding `Stmt.*`/`Block.*` accessor equation. -/

/-- Head of a statement list: the block condition on `s :: ss` lowers to the
    statement condition on `s`.  Note this is *not* pure subsetting — the block's
    `readWritesDefined` exempts names `ss` defines, which `s`'s does not; it is
    the head conjunct of `defUseOk` that closes the gap. -/
theorem blockInitEnvWF_cons_head {params : InitEnvWFParams} {s : Statement} {ss : Statements}
    {ρ : Imperative.Env Expression} (h : BlockInitEnvWF params (s :: ss) ρ) :
    InitEnvWF params s ρ := by
  have hdu := h.defUseOk
  simp only [Block.defUseWellFormed, Bool.and_eq_true] at hdu
  refine InitEnvWF.of_defUseOk h.toWellFormedSemanticEval h.storeWellDefined
    (fun n hn => h.defsUndefined n (by rw [Block.definedVars]; exact List.mem_append.mpr (Or.inl hn)))
    (fun n hn => h.definedVarsNotReservedCore n
      (by rw [Block.definedVars]; exact List.mem_append.mpr (Or.inl hn)))
    h.reservedFreshCore
    (fun l hl => h.exitsNotReserved l (by rw [Block.labels]; exact List.mem_append.mpr (Or.inl hl)))
    hdu.1 h.factoryDeclared h.runtimeFactoryDeclared
    (fun ty hty => h.initTypesInhabited ty
      (by rw [Block.initTypes]; exact List.mem_append.mpr (Or.inl hty)))
    (by
      obtain ⟨Γ, hσ, hw⟩ := h.fvarTypesOk
      simp only [Block.fvarTypesWellAnnotated] at hw
      exact ⟨Γ, hσ, hw.1⟩)
    (fun m hm => h.measuresTyped m
      (by rw [Block.measures]; exact List.mem_append.mpr (Or.inl hm)))

/-- Singleton statement list: the block condition on `[s]` lowers to the statement
    condition on `s`. -/
theorem blockInitEnvWF_singleton {params : InitEnvWFParams} {s : Statement}
    {ρ : Imperative.Env Expression} (h : BlockInitEnvWF params [s] ρ) :
    InitEnvWF params s ρ :=
  blockInitEnvWF_cons_head h

/-- Names a statement list scopes are undefined at its entry: `defsUndefined` covers the
    `excludeScoped := false` set, which contains the `true` one.  This is what makes
    leaving a block a *drop* of exactly those names, as `PostWF` reads it. -/
theorem blockInitEnvWF_bodyDefsUndefined {params : InitEnvWFParams} {ss : Statements}
    {ρ : Imperative.Env Expression} (h : BlockInitEnvWF params ss ρ) :
    ∀ x ∈ Block.definedVars (P := Expression) (C := Command) ss true, ρ.store x = none :=
  fun x hx => by
    have hn := h.defsUndefined x (Imperative.Block.definedVars_true_subset_false
      cmdDefinedVarsFlagIrrelevant hx)
    simpa using hn

/-- Prefix of a statement list: the block condition on `ss₁ ++ ss₂` lowers to the
    block condition on `ss₁`.  There is no suffix counterpart at the same
    environment — `ss₂` was checked against the predicates `ss₁` extends, so it needs
    the environment `ss₁` terminates in; that is `blockInitEnvWF_append_tailE`. -/
theorem blockInitEnvWF_append_head {params : InitEnvWFParams} {ss₁ ss₂ : Statements}
    {ρ : Imperative.Env Expression} (h : BlockInitEnvWF params (ss₁ ++ ss₂) ρ) :
    BlockInitEnvWF params ss₁ ρ := by
  have hdefs := h.defsUndefined
  rw [Imperative.Block.definedVars_append] at hdefs
  exact BlockInitEnvWF.of_defUseOk h.toWellFormedSemanticEval h.storeWellDefined
    (fun n hn => hdefs n (List.mem_append.mpr (Or.inl hn)))
    (fun n hn => h.definedVarsNotReservedCore n
      (by rw [Imperative.Block.definedVars_append]
          exact List.mem_append.mpr (Or.inl hn)))
    h.reservedFreshCore
    (fun l hl => h.exitsNotReserved l
      (by rw [Imperative.Block.labels_append]; exact List.mem_append.mpr (Or.inl hl)))
    (Imperative.Block.defUseWellFormed_of_append_left h.defUseOk)
    h.factoryDeclared h.runtimeFactoryDeclared
    (fun ty hty => h.initTypesInhabited ty
      (by rw [Block.initTypes_append]; exact List.mem_append.mpr (Or.inl hty)))
    (by
      obtain ⟨Γ, hσ, hw⟩ := h.fvarTypesOk
      exact ⟨Γ, hσ, Imperative.Block.fvarTypesWellAnnotated_of_append_left hw⟩)
    (fun m hm => h.measuresTyped m
      (by rw [Imperative.Block.measures_append]; exact List.mem_append.mpr (Or.inl hm)))

/-- Block statement: the statement condition on `.block l ss md` lowers to the
    block condition on the body `ss`. -/
theorem blockInitEnvWF_of_block {params : InitEnvWFParams} {ss : Statements}
    {l : String} {md : Imperative.MetaData Expression} {ρ : Imperative.Env Expression}
    (h : InitEnvWF params (.block l ss md) ρ) :
    BlockInitEnvWF params ss ρ := by
  have hdu := h.defUseOk
  have hdefs := h.defsUndefined
  have hdnr := h.definedVarsNotReserved
  simp only [Stmt.defUseWellFormed] at hdu
  simp only [Stmt.definedVars, Bool.false_eq_true, ite_false] at hdefs hdnr
  exact BlockInitEnvWF.of_defUseOk h.toWellFormedSemanticEval h.storeWellDefined hdefs hdnr
    h.reservedFresh (fun l hl => h.exitsNotReserved l (by rw [Stmt.labels]; exact hl))
    hdu h.factoryDeclared h.runtimeFactoryDeclared
    (fun ty hty => h.initTypesInhabited ty (by simp only [Stmt.initTypes]; exact hty))
    (by
      obtain ⟨Γ, hσ, hw⟩ := h.fvarTypesOk
      simp only [Stmt.fvarTypesWellAnnotated] at hw
      exact ⟨Γ, hσ, hw⟩)
    (fun m hm => h.measuresTyped m (by simp only [Stmt.measures]; exact hm))

/-- Block statement, the converse of `blockInitEnvWF_of_block`: the block condition on `ss`
    gives the block condition on `[.block l ss md]`. -/
theorem blockInitEnvWF_block {params : InitEnvWFParams} {ss : Statements}
    {l : String} {md : Imperative.MetaData Expression} {ρ : Imperative.Env Expression}
    (h : BlockInitEnvWF params ss ρ) :
    BlockInitEnvWF params [.block l ss md] ρ := by
  have hd : Block.definedVars [Stmt.block l ss md] false = Block.definedVars ss false := by
    simp [Block.definedVars, Stmt.definedVars]
  refine BlockInitEnvWF.of_defUseOk h.toWellFormedSemanticEval h.storeWellDefined
    (fun n hn => h.defsUndefined n (hd ▸ hn))
    (fun n hn p hp => h.definedVarsNotReservedCore n (hd ▸ hn) p hp)
    (fun n hn p hp => h.reservedFreshCore n hn p hp)
    (fun l' hl' => h.exitsNotReserved l' (by simpa [Block.labels, Stmt.labels] using hl'))
    (by simpa [Block.defUseWellFormed, Stmt.defUseWellFormed] using h.defUseOk)
    h.factoryDeclared h.runtimeFactoryDeclared
    (fun ty hty => h.initTypesInhabited ty (by simpa [Block.initTypes, Stmt.initTypes] using hty))
    (by
      obtain ⟨Γ, hσ, hw⟩ := h.fvarTypesOk
      exact ⟨Γ, hσ, by simpa [Block.fvarTypesWellAnnotated, Stmt.fvarTypesWellAnnotated] using hw⟩)
    (fun m hm => h.measuresTyped m (by simpa [Block.measures, Stmt.measures] using hm))

/-- `ite`: the statement condition lowers to the block condition on the *then*
    branch. -/
theorem blockInitEnvWF_of_ite_then {params : InitEnvWFParams} {c : Expression.Expr}
    {tss ess : Statements} {md : Imperative.MetaData Expression} {ρ : Imperative.Env Expression}
    (h : InitEnvWF params (.ite (.det c) tss ess md) ρ) :
    BlockInitEnvWF params tss ρ := by
  have hdu := h.defUseOk
  have hdefs := h.defsUndefined
  have hdnr := h.definedVarsNotReserved
  simp only [Stmt.defUseWellFormed, Bool.and_eq_true] at hdu
  simp only [Stmt.definedVars, Bool.false_eq_true, ite_false] at hdefs hdnr
  exact BlockInitEnvWF.of_defUseOk h.toWellFormedSemanticEval h.storeWellDefined
    (fun n hn => hdefs n (List.mem_append.mpr (Or.inl hn)))
    (fun n hn => hdnr n (List.mem_append.mpr (Or.inl hn)))
    h.reservedFresh
    (fun l hl => h.exitsNotReserved l (by rw [Stmt.labels]; exact List.mem_append.mpr (Or.inl hl)))
    hdu.1.2 h.factoryDeclared h.runtimeFactoryDeclared
    (fun ty hty => h.initTypesInhabited ty
      (by simp only [Stmt.initTypes]; exact List.mem_append.mpr (Or.inl hty)))
    (by
      obtain ⟨Γ, hσ, hw⟩ := h.fvarTypesOk
      simp only [Stmt.fvarTypesWellAnnotated] at hw
      exact ⟨Γ, hσ, hw.2.1⟩)
    (fun m hm => h.measuresTyped m
      (by simp only [Stmt.measures]; exact List.mem_append.mpr (Or.inl hm)))

/-- `ite`: the statement condition lowers to the block condition on the *else*
    branch. -/
theorem blockInitEnvWF_of_ite_else {params : InitEnvWFParams} {c : Expression.Expr}
    {tss ess : Statements} {md : Imperative.MetaData Expression} {ρ : Imperative.Env Expression}
    (h : InitEnvWF params (.ite (.det c) tss ess md) ρ) :
    BlockInitEnvWF params ess ρ := by
  have hdu := h.defUseOk
  have hdefs := h.defsUndefined
  have hdnr := h.definedVarsNotReserved
  simp only [Stmt.defUseWellFormed, Bool.and_eq_true] at hdu
  simp only [Stmt.definedVars, Bool.false_eq_true, ite_false] at hdefs hdnr
  exact BlockInitEnvWF.of_defUseOk h.toWellFormedSemanticEval h.storeWellDefined
    (fun n hn => hdefs n (List.mem_append.mpr (Or.inr hn)))
    (fun n hn => hdnr n (List.mem_append.mpr (Or.inr hn)))
    h.reservedFresh
    (fun l hl => h.exitsNotReserved l (by rw [Stmt.labels]; exact List.mem_append.mpr (Or.inr hl)))
    hdu.2 h.factoryDeclared h.runtimeFactoryDeclared
    (fun ty hty => h.initTypesInhabited ty
      (by simp only [Stmt.initTypes]; exact List.mem_append.mpr (Or.inr hty)))
    (by
      obtain ⟨Γ, hσ, hw⟩ := h.fvarTypesOk
      simp only [Stmt.fvarTypesWellAnnotated] at hw
      exact ⟨Γ, hσ, hw.2.2⟩)
    (fun m hm => h.measuresTyped m
      (by simp only [Stmt.measures]; exact List.mem_append.mpr (Or.inr hm)))

/-- `loop`: the statement condition lowers to the block condition on the body. -/
theorem blockInitEnvWF_of_loop_body {params : InitEnvWFParams} {g : Expression.Expr}
    {m : Option Expression.Expr} {inv : List (String × Expression.Expr)}
    {body : Statements} {md : Imperative.MetaData Expression} {ρ : Imperative.Env Expression}
    (h : InitEnvWF params (.loop (.det g) m inv body md) ρ) :
    BlockInitEnvWF params body ρ := by
  have hdu := h.defUseOk
  have hdefs := h.defsUndefined
  have hdnr := h.definedVarsNotReserved
  simp only [Stmt.defUseWellFormed, Bool.and_eq_true] at hdu
  simp only [Stmt.definedVars, Bool.false_eq_true, ite_false] at hdefs hdnr
  exact BlockInitEnvWF.of_defUseOk h.toWellFormedSemanticEval h.storeWellDefined hdefs hdnr
    h.reservedFresh (fun l hl => h.exitsNotReserved l (by rw [Stmt.labels]; exact hl))
    hdu.2 h.factoryDeclared h.runtimeFactoryDeclared
    (fun ty hty => h.initTypesInhabited ty (by simp only [Stmt.initTypes]; exact hty))
    (by
      obtain ⟨Γ, hσ, hw⟩ := h.fvarTypesOk
      simp only [Stmt.fvarTypesWellAnnotated] at hw
      exact ⟨Γ, hσ, hw.2.2.2⟩)
    (fun m' hm => h.measuresTyped m'
      (by simp only [Stmt.measures]; exact List.mem_append.mpr (Or.inr hm)))

/-! ## Preservation: re-establishing a condition after a sub-derivation runs

Every field of the conditions transfers structurally except `storeWellDefined`, which
is a statement about *values* rather than about the store's domain, and so is the one
field a run has to be shown to preserve. Factory preservation keeps value-hood
measured against the same evaluator throughout the run.

The call needs no recursion into the callee: every rule that writes to the store,
`call` included, supplies a value of the factory in force.

The lemmas below are stated for the event semantics (`StepStmtStarE` /
`EvalCommandE`), so the event Hoare rule `Core.Logic.Hoare.seq` can re-establish
`BlockInitEnvWF` on the suffix after a prefix run. -/

/-- After the head `s` runs to `ρ'`
along the event semantics, the block condition holds on the tail `ss` at `ρ'`. -/
theorem blockInitEnvWF_cons_tailE {params : InitEnvWFParams} {s : Statement} {ss : Statements}
    {ρ ρ' : Imperative.Env Expression} {tr : Imperative.Trace Expression}
    (h : BlockInitEnvWF params (s :: ss) ρ)
    (hrun : Imperative.StepStmtStarE Expression (EvalCommandE π)
      (.stmt s ρ) tr (.terminal ρ')) :
    BlockInitEnvWF params ss ρ' := by
  have hdu := h.defUseOk
  simp only [Block.defUseWellFormed, Bool.and_eq_true] at hdu
  -- The tail's definedness predicate is exactly `ρ'`'s.
  have hstore : (fun n => (ρ'.store n).isSome)
      = (fun n => (ρ.store n).isSome ||
          decide (n ∈ Stmt.definedVars (P := Expression) (C := Command) s true)) := by
    funext n; exact core_stmt_run_terminal_store_isSome_eqE π hrun n
  have hfresh : ∀ n ∈ Block.definedVars (P := Expression) (C := Command) ss false,
      ρ.store n = none ∧ n ∉ Stmt.definedVars (P := Expression) (C := Command) s true := by
    intro n hn
    have hb := Imperative.Block.not_defined_of_mem_definedVars hdu.2 hn
    obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hb
    refine ⟨?_, by simpa using h2⟩
    cases hq : ρ.store n with
    | none => rfl
    | some v => rw [hq] at h1; simp at h1
  have hpres : ∀ {f : Expression.Factory} {σ σ' : CoreStore} {c : Command} {emitted : Imperative.Trace Expression},
      EvalCommandE π f σ c σ' emitted →
      Imperative.WellFormedStore σ f → Imperative.WellFormedStore σ' f :=
    fun hc hs => Core.evalCommandE_storeWellDefined π hc hs
  -- The run preserves the factory.
  have hfac : ρ.factory = ρ'.factory := Imperative.starE_preserves_factory hrun
  refine BlockInitEnvWF.of_defUseOk
    (hfac ▸ h.toWellFormedSemanticEval)
    (Imperative.Config.storeWellDefined_star_ofE
      (EvalCmd := EvalCommandE π) hpres
      hrun
      h.storeWellDefined)
    (fun n hn => ?_) (fun n hn => h.definedVarsNotReservedCore n ?_)
    (fun n hn => ?_)
    (fun l hl => h.exitsNotReserved l (by rw [Block.labels]; exact List.mem_append.mpr (Or.inr hl)))
    ?_ h.factoryDeclared (hfac ▸ h.runtimeFactoryDeclared)
    (fun ty hty => hfac ▸ h.initTypesInhabited ty
      (by rw [Block.initTypes]; exact List.mem_append.mpr (Or.inr hty)))
    ?_ ?_
  · obtain ⟨hnone, hnotdef⟩ := hfresh n hn
    rw [core_stmt_run_terminal_preserves_none_of_not_definedVars_trueE π hnotdef hnone hrun]
    rfl
  · rw [Block.definedVars]; exact List.mem_append.mpr (Or.inr hn)
  · have hn' : ((ρ.store n).isSome ||
        decide (n ∈ Stmt.definedVars (P := Expression) (C := Command) s true)) = Bool.true := by
      rw [← congrFun hstore n]; exact hn
    rcases Bool.or_eq_true_iff.mp hn' with hold | hnew
    · exact h.reservedFreshCore n hold
    · refine h.definedVarsNotReservedCore n ?_
      rw [Block.definedVars]
      exact List.mem_append.mpr (Or.inl
        (Imperative.Stmt.definedVars_true_subset_false cmdDefinedVarsFlagIrrelevant
          (by simpa using hnew)))
  · rw [hstore]; exact hdu.2
  · obtain ⟨Γ, hσ, hw⟩ := h.fvarTypesOk
    simp only [Block.fvarTypesWellAnnotated] at hw
    exact ⟨_, core_stmt_run_storeHasTyping_extendE π hrun hσ, hw.2⟩
  · exact fun m hm => h.measuresTyped m
      (by rw [Block.measures]; exact List.mem_append.mpr (Or.inr hm))

/-- After the prefix `ss₁` runs to
    `ρ'` along the event semantics, the block condition holds on `ss₂` at `ρ'`.
    One statement at a time, splitting the event run with `stmts_cons_headE` /
    `seq_reaches_terminalE`. -/
theorem blockInitEnvWF_append_tailE {params : InitEnvWFParams} {ss₁ ss₂ : Statements}
    {ρ ρ' : Imperative.Env Expression} {tr : Imperative.Trace Expression}
    (h : BlockInitEnvWF params (ss₁ ++ ss₂) ρ)
    (hrun : Imperative.StepStmtStarE Expression (EvalCommandE π)
      (.stmts ss₁ ρ) tr (.terminal ρ')) :
    BlockInitEnvWF params ss₂ ρ' := by
  suffices hgen : ∀ (pfx : Statements) (ρ₀ : Imperative.Env Expression)
      (tr₀ : Imperative.Trace Expression),
      BlockInitEnvWF params (pfx ++ ss₂) ρ₀ →
      Imperative.StepStmtStarE Expression (EvalCommandE π)
        (.stmts pfx ρ₀) tr₀ (.terminal ρ') →
      BlockInitEnvWF params ss₂ ρ' from hgen ss₁ ρ tr h hrun
  intro pfx
  induction pfx with
  | nil =>
    intro ρ₀ tr₀ hb hr
    obtain ⟨_, hcfg⟩ := Imperative.stmts_nil_runE (EvalCommandE π) hr
    rcases hcfg with hcfg | hcfg
    · exact absurd hcfg (by simp)
    · injection hcfg with hρ; subst hρ; simpa using hb
  | cons s rest ih =>
    intro ρ₀ tr₀ hb hr
    rcases Imperative.stmts_cons_headE (EvalCommandE π) hr with
      ⟨hcfg, _⟩ | hseq
    · exact absurd hcfg (by simp)
    · obtain ⟨ρ_mid, _, _, _, hs, hrest⟩ :=
        Imperative.seq_reaches_terminalE (EvalCommandE π) hseq
      exact ih ρ_mid _
        (blockInitEnvWF_cons_tailE π hb hs) hrest


/-- After one event-native loop-body
iteration the loop's own condition is re-established at the environment the
body's block leaves behind. Leaving the block projects the inner store through
the parent's and restores the parent factory, preserving the definedness
predicate and factory observed by `InitEnvWF`. -/
theorem initEnvWF_loop_iterateE {params : InitEnvWFParams} {g : Expression.Expr}
    {m : Option Expression.Expr} {inv : List (String × Expression.Expr)}
    {body : Statements} {md : Imperative.MetaData Expression}
    {ρ ρ_inner : Imperative.Env Expression} {tr : Imperative.Trace Expression}
    (h : InitEnvWF params (.loop (.det g) m inv body md) ρ)
    (hrun : Imperative.StepStmtStarE Expression (EvalCommandE π)
      (.stmts body ρ) tr (.terminal ρ_inner)) :
    InitEnvWF params (.loop (.det g) m inv body md)
      { ρ_inner with store := projectStore ρ.store ρ_inner.store } := by
  have hstore : ∀ n, ((projectStore ρ.store ρ_inner.store) n).isSome = (ρ.store n).isSome := by
    intro n
    by_cases hn : (ρ.store n).isSome = Bool.true
    · simp only [projectStore, hn, ite_true]
      exact core_stmts_preserves_isSomeE π hrun hn
    · have hnone : ρ.store n = none := by
        cases hq : ρ.store n with
        | none => rfl
        | some v => rw [hq] at hn; simp at hn
      simp [projectStore, hnone]
  have hfun : (fun n => ((projectStore ρ.store ρ_inner.store) n).isSome)
      = (fun n => (ρ.store n).isSome) := funext hstore
  have hfac : ρ.factory = ρ_inner.factory := Imperative.starE_preserves_factory hrun
  have hproj : Imperative.WellFormedStore (projectStore ρ.store ρ_inner.store) ρ_inner.factory := by
    have hpres : ∀ {f : Expression.Factory} {σ σ' : CoreStore} {c : Command} {emitted : Imperative.Trace Expression},
        EvalCommandE π f σ c σ' emitted →
        Imperative.WellFormedStore σ f → Imperative.WellFormedStore σ' f :=
      fun hc hs => Core.evalCommandE_storeWellDefined π hc hs
    have hinner : Imperative.WellFormedStore ρ_inner.store ρ_inner.factory :=
      Imperative.Config.storeWellDefined_star_ofE
        (EvalCmd := EvalCommandE π) hpres
        hrun
        h.storeWellDefined
    intro x w hx
    simp only [projectStore] at hx
    split at hx
    · exact hinner x w hx
    · exact absurd hx (by simp)
  refine InitEnvWF.of_defUseOk (hfac ▸ h.toWellFormedSemanticEval) hproj (fun n hn => ?_)
    h.definedVarsNotReserved (fun n hn => ?_) h.exitsNotReserved ?_ h.factoryDeclared
    (hfac ▸ h.runtimeFactoryDeclared)
    (hfac ▸ h.initTypesInhabited) ?_ ?_
  · have hdef := h.defsUndefined n hn
    show (projectStore ρ.store ρ_inner.store n).isNone
    rw [Option.isNone_iff_eq_none] at hdef ⊢
    simp [projectStore, hdef]
  · exact h.reservedFresh n (by rw [← hstore n]; exact hn)
  · show Stmt.defUseWellFormed
      (fun n => ((projectStore ρ.store ρ_inner.store) n).isSome) params.declaredFuncs _ = Bool.true
    rw [hfun]; exact h.defUseOk
  · obtain ⟨Γ, hσ, hw⟩ := h.fvarTypesOk
    refine ⟨Γ, fun y ty hy => ?_, hw⟩
    have hsome : (ρ.store y).isSome = Bool.true := by
      obtain ⟨w, hw', _⟩ := hσ y ty hy
      simp [hw']
    obtain ⟨v, hv, hvt⟩ := core_stmts_preserves_typedAtE π hrun (hσ y ty hy)
    exact ⟨v, by simp [projectStore, hsome, hv], hvt⟩
  · exact h.measuresTyped


/-! ## A trivially-satisfiable condition

For an *empty* body every field of `BlockInitEnvWF` that mentions the statements is
vacuous, so the condition reduces to the generic evaluator well-formedness,
`storeWellDefined`, and the conditions that mention only `params` and the factory.  This is what
lets a test exhibit a concrete initial environment (to *refute* a contract) without
discharging the def-use and freshness machinery. -/

/-- The block condition on an *empty* body, from evaluator well-formedness, store
    well-definedness, and the conditions that mention only `params` and the factory.  Every
    remaining field quantifies over the body's statements and so is vacuous. -/
theorem blockInitEnvWF_nil {params : InitEnvWFParams} {ρ : Imperative.Env Expression}
    (hwf : WellFormedSemanticEval (P := Expression) ρ.factory)
    (hsv : Imperative.WellFormedStore ρ.store ρ.factory)
    (hpref : params.prefixIdents = [])
    (hfd : ∀ nm, Core.isNameInFactory nm = Bool.true →
      params.declaredFuncs ⟨nm, ()⟩ = Bool.true)
    (hrfd : ∀ f : Expression.Ident, f.name ∈ ρ.factory.factory →
      params.declaredFuncs f = Bool.true) :
    BlockInitEnvWF params [] ρ := by
  refine BlockInitEnvWF.of_defUseOk hwf hsv (fun n hn => ?_) (fun n hn => ?_)
    (fun n _ p hp => ?_) (fun l hl => by simp [Block.labels] at hl) rfl hfd hrfd
    (by intro ty hty; simp [Block.initTypes] at hty)
    ⟨fun _ => none, fun _ _ h => by simp at h, trivial⟩
    (by simp [Block.measures])
  · simp [Block.definedVars] at hn
  · simp [Block.definedVars] at hn
  · rw [hpref] at hp; simp at hp

/-- The block condition for an empty procedure body wrapped as its procedure block:
    every clause that mentions the statements is vacuous. -/
theorem blockInitEnvWF_procBlock_nil {params : InitEnvWFParams} {ρ : Imperative.Env Expression}
    {l : String} {md : Imperative.MetaData Expression}
    (hwf : WellFormedSemanticEval (P := Expression) ρ.factory)
    (hsv : Imperative.WellFormedStore ρ.store ρ.factory)
    (hpref : params.prefixIdents = [])
    (hfd : ∀ nm, Core.isNameInFactory nm = Bool.true →
      params.declaredFuncs ⟨nm, ()⟩ = Bool.true)
    (hrfd : ∀ f : Expression.Ident, f.name ∈ ρ.factory.factory →
      params.declaredFuncs f = Bool.true) :
    BlockInitEnvWF params [Imperative.Stmt.block l [] md] ρ := by
  refine BlockInitEnvWF.of_defUseOk hwf hsv (fun n hn => ?_) (fun n hn => ?_)
    (fun n _ p hp => ?_) (fun l hl => by simp [Block.labels, Stmt.labels] at hl) ?_ hfd hrfd
    (by intro ty hty; simp [Block.initTypes, Stmt.initTypes] at hty)
    ⟨fun _ => none, fun _ _ h => by simp at h,
      by simp [Block.fvarTypesWellAnnotated, Stmt.fvarTypesWellAnnotated]⟩
    (by simp [Block.measures, Stmt.measures])
  · simp [Block.definedVars, Stmt.definedVars] at hn
  · simp [Block.definedVars, Stmt.definedVars] at hn
  · rw [hpref] at hp; simp at hp
  · simp [Block.defUseWellFormed, Stmt.defUseWellFormed]

/-- A Core block condition projects to its generic Imperative parent. -/
theorem BlockInitEnvWF.toImperative {params : InitEnvWFParams}
    {bss : Statements} {ρ : Imperative.Env Expression}
    (h : BlockInitEnvWF params bss ρ) :
    Imperative.Logic.BlockInitEnvWF (P := Expression) (CmdT := Command)
      params bss ρ :=
  h.toBlockInitEnvWF

/-- A runtime factory restricted to a factory `Fn` (`Lambda.ModeledFactory.restrictTo`) meets
    the factory laws when the original does: it evaluates as the original does. -/
theorem wellFormedSemanticEval_restrictTo (Fn : Lambda.Factory CoreLParams)
    {fac : Expression.Factory} (hwf : WellFormedSemanticEval (P := Expression) fac) :
    WellFormedSemanticEval (P := Expression) (fac.restrictTo Fn) := by
  by_cases h : Fn.Extends fac.factory
  · rw [Lambda.ModeledFactory.restrictTo_of_extends h]
    exact { hwf with val := ⟨hwf.val.1, hwf.val.2, hwf.val.3⟩, int := ⟨hwf.int.1⟩ }
  · unfold Lambda.ModeledFactory.restrictTo
    rw [dite_eq_right h]
    exact hwf

/-- The block condition holds at the restriction of the entry's runtime factory to a factory
    `Fn` it extends (`Lambda.ModeledFactory.restrictTo`): the restriction evaluates, types and
    inhabits as the original does, and has fewer functions. -/
theorem BlockInitEnvWF.restrictTo {params : InitEnvWFParams} {bss : Statements}
    {σ : CoreStore} {fac : Expression.Factory} {Fn : Lambda.Factory CoreLParams}
    (h : Fn.Extends fac.factory) (hwf : BlockInitEnvWF params bss ⟨σ, fac⟩) :
    BlockInitEnvWF params bss ⟨σ, fac.restrictTo Fn⟩ := by
  rw [Lambda.ModeledFactory.restrictTo_of_extends h]
  exact { hwf with
    val := ⟨hwf.val.1, hwf.val.2, hwf.val.3⟩
    int := ⟨hwf.int.1⟩
    runtimeFactoryDeclared := fun f hf => hwf.runtimeFactoryDeclared f (h.mem_name hf) }

/-- The CFG condition holds at the restriction of the entry's runtime factory to a factory `Fn`
    it extends, as `BlockInitEnvWF.restrictTo`. -/
theorem CFGInitEnvWF.restrictTo {params : InitEnvWFParams} {cfg : Core.DetCFG}
    {σ : CoreStore} {fac : Expression.Factory} {Fn : Lambda.Factory CoreLParams}
    (h : Fn.Extends fac.factory) (hwf : CFGInitEnvWF params cfg ⟨σ, fac⟩) :
    CFGInitEnvWF params cfg ⟨σ, fac.restrictTo Fn⟩ := by
  rw [Lambda.ModeledFactory.restrictTo_of_extends h]
  exact { hwf with
    val := ⟨hwf.val.1, hwf.val.2, hwf.val.3⟩
    int := ⟨hwf.int.1⟩
    runtimeFactoryDeclared := fun f hf => hwf.runtimeFactoryDeclared f (h.mem_name hf) }

/-! ## Call-free Core runs are runs over `EvalE` -/

/-- The block condition on a statement list gives the one on the list wrapped in a block. -/
theorem blockInitEnvWF_wrap {params : InitEnvWFParams} {ss : Statements} {l : String}
    {md : Imperative.MetaData Expression} {ρ : Imperative.Env Expression}
    (h : BlockInitEnvWF params ss ρ) : BlockInitEnvWF params [.block l ss md] ρ := by
  refine BlockInitEnvWF.of_defUseOk h.toWellFormedSemanticEval h.storeWellDefined ?_ ?_
    h.reservedFreshCore ?_ ?_ h.factoryDeclared h.runtimeFactoryDeclared ?_ ?_ ?_
  · simpa [Block.definedVars, Stmt.definedVars] using h.defsUndefined
  · simpa [Block.definedVars, Stmt.definedVars] using h.definedVarsNotReservedCore
  · simpa [Block.labels, Stmt.labels] using h.exitsNotReserved
  · simpa [Block.defUseWellFormed, Stmt.defUseWellFormed] using h.defUseOk
  · simpa [Block.InitTypesInhabited, Block.initTypes, Stmt.initTypes] using h.initTypesInhabited
  · simpa [Block.fvarTypesWellAnnotated, Stmt.fvarTypesWellAnnotated] using h.fvarTypesOk
  · simpa [Block.measures, Stmt.measures] using h.measuresTyped

section CallFree

open Imperative.BigStep

/-- Every statement still to run in the configuration makes no procedure call. -/
@[expose] def CallFree : Config Expression Command → Prop
  | .stmt s _ => Statements.noCalls [s] = Bool.true
  | .stmts ss _ => Statements.noCalls ss = Bool.true
  | .terminal _ | .exiting _ _ => True
  | .block _ _ c => CallFree c
  | .seq c ss => CallFree c ∧ Statements.noCalls ss = Bool.true

/-- A Core step of a call-free configuration is a step over `EvalE` to a call-free
    configuration. -/
private theorem step_evalE {π : String → Option Procedure} {c c' : Config Expression Command}
    {e : List (Event Expression)} (hs : StepStmtE Expression (EvalCommandE π) c e c')
    (hI : CallFree c) : StepStmtE Expression EvalE c e c' ∧ CallFree c' := by
  induction hs with
  | step_cmd h =>
    rename_i cmd _ _ _
    cases h with
    | cmd_sem h => exact ⟨.step_cmd h, trivial⟩
    | call_sem | call_abstract_sem => simp [CallFree, Statements.noCalls, Block.allSubstmts,
        Stmt.allSubstmts, Statement.isNotCall] at hI
  | step_seq_inner _ ih =>
    obtain ⟨h1, h2⟩ := ih hI.1
    exact ⟨.step_seq_inner h1, h2, hI.2⟩
  | step_block_body _ ih =>
    obtain ⟨h1, h2⟩ := ih hI
    exact ⟨.step_block_body h1, h2⟩
  | _ =>
    refine ⟨by constructor <;> assumption, ?_⟩
    simp_all [CallFree, Statements.noCalls, Block.allSubstmts, Stmt.allSubstmts]

/-- A Core run of a call-free configuration is a run over `EvalE`. -/
theorem star_evalE {π : String → Option Procedure} {c c' : Config Expression Command}
    {tr : List (Event Expression)} (hs : (EventLang.coreBlock π).traceStar c tr c')
    (hI : CallFree c) : StepStmtStarE Expression EvalE c tr c' := by
  induction hs with
  | refl => exact .refl _
  | step _ _ _ _ _ h1 _ ih =>
    obtain ⟨h1', hI'⟩ := step_evalE h1 hI
    exact .step _ _ _ _ _ h1' (ih hI')

/-- A run over `EvalE` is a Core run. -/
theorem star_core (π : String → Option Procedure) {c c' : Config Expression Command}
    {tr : List (Event Expression)} (hs : StepStmtStarE Expression EvalE c tr c') :
    (EventLang.coreBlock π).traceStar c tr c' := by
  refine ReflTransTrace.imp (fun _ _ _ h => ?_) hs
  induction h with
  | step_cmd h =>
    rename_i cmd _ _ _
    cases cmd with
    | cmd => exact .step_cmd (EvalCmdExtE.cmd_sem h)
    | call => exact h.elim
  | step_seq_inner _ ih => exact .step_seq_inner ih
  | step_block_body _ ih => exact .step_block_body ih
  | _ => constructor <;> assumption

/-- A statement list without calls, wrapped in a block, still has no call. -/
theorem callFree_wrap {ss : Statements} {l : String} {md : Imperative.MetaData Expression}
    {ρ : Imperative.Env Expression} (h : Statements.noCalls ss = Bool.true) :
    CallFree (.stmts [.block l ss md] ρ) := by
  simpa [CallFree, Statements.noCalls, Block.allSubstmts, Stmt.allSubstmts,
    Statement.isNotCall] using h

end CallFree

/-- The gate gives the gate with a prefix `q` reserved when no name the entry store binds and no
    variable the block defines starts with `q`. -/
theorem blockInitEnvWF_extend_of_fresh {base : InitEnvWFParams} {q : String} {ss : Statements}
    {ρ : Imperative.Env Expression} (h : BlockInitEnvWF base ss ρ)
    (hstore : ∀ x, (ρ.store x).isSome → ¬ q.toList.isPrefixOf x.name.toList)
    (hdefs : ∀ x ∈ Imperative.Block.definedVars ss false, ¬ q.toList.isPrefixOf x.name.toList) :
    BlockInitEnvWF (base.extend [q]) ss ρ := by
  have hres : ∀ name : String, ¬ q.toList.isPrefixOf name.toList →
      (∀ p ∈ base.prefixIdents, ¬ p.toList.isPrefixOf name.toList) →
      ∀ p ∈ (base.extend [q]).prefixIdents, ¬ p.toList.isPrefixOf name.toList := by
    intro name hq hb p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hq
    · exact hb p hp
  exact { h with
    definedVarsNotReserved := fun x hx name he =>
      hres name (by subst he; exact hdefs _ hx) (h.definedVarsNotReserved x hx name he)
    reservedFresh := fun x hx name he =>
      hres name (by subst he; exact hstore _ hx) (h.reservedFresh x hx name he) }

/-- The gate with more prefixes reserved gives the gate. -/
theorem BlockInitEnvWF.of_extend {base : InitEnvWFParams} {R : List String} {ss : Statements}
    {ρ : Imperative.Env Expression} (h : BlockInitEnvWF (base.extend R) ss ρ) :
    BlockInitEnvWF base ss ρ :=
  { h with
    definedVarsNotReserved := fun x hx name he p hp =>
      h.definedVarsNotReserved x hx name he p (List.mem_append_right _ hp)
    reservedFresh := fun x hx name he p hp =>
      h.reservedFresh x hx name he p (List.mem_append_right _ hp) }

/-- The gate of a control-flow graph with more prefixes reserved gives the gate. -/
theorem CFGInitEnvWF.of_extend {base : InitEnvWFParams} {R : List String} {cfg : Core.DetCFG}
    {ρ : Imperative.Env Expression} (h : CFGInitEnvWF (base.extend R) cfg ρ) :
    CFGInitEnvWF base cfg ρ :=
  { h with
    definedVarsNotReserved := fun x hx name he p hp =>
      h.definedVarsNotReserved x hx name he p (List.mem_append_right _ hp)
    reservedFresh := fun x hx name he p hp =>
      h.reservedFresh x hx name he p (List.mem_append_right _ hp) }

/-- No prefix of `base` is comparable with a prefix `mp` that starts with `q` when none is
    comparable with `q`. -/
theorem prefixes_apart_of_prefix {base : InitEnvWFParams} {q mp : String}
    (hq : q.toList <+: mp.toList)
    (hprefixes : ∀ p ∈ base.prefixIdents,
      ¬ p.toList.isPrefixOf q.toList ∧ ¬ q.toList.isPrefixOf p.toList) :
    ∀ p ∈ base.prefixIdents,
      ¬ p.toList.isPrefixOf mp.toList ∧ ¬ mp.toList.isPrefixOf p.toList := by
  intro p hp
  obtain ⟨h1, h2⟩ := hprefixes p hp
  simp only [List.isPrefixOf_iff_prefix] at h1 h2 ⊢
  refine ⟨fun h => ?_, fun h => h2 (hq.trans h)⟩
  rcases List.prefix_or_prefix_of_prefix h hq with h' | h'
  · exact h1 h'
  · exact h2 h'

/-! ## Renaming operators keeps the entry gate -/

section GateRename

open Lambda Imperative

/-- Renaming the operator nodes keeps the free variables. -/
private theorem getFvars_ren (g : CoreIdent → Option LMonoTy → CoreIdent) (e : Expression.Expr) :
    HasFvars.getFvars (P := Expression) (e.renameOpNodes g) =
      HasFvars.getFvars (P := Expression) e :=
  LExpr.getVars_renameOpNodes g e

/-- Renaming the operator nodes keeps the annotated free variables. -/
private theorem getTypedFvars_ren (g : CoreIdent → Option LMonoTy → CoreIdent)
    (e : Expression.Expr) :
    HasFvars.getTypedFvars (P := Expression) (e.renameOpNodes g) =
      HasFvars.getTypedFvars (P := Expression) e := by
  show Expression.typedFvars _ = Expression.typedFvars _
  simp only [Expression.typedFvars, LExpr.freeVars_renameOpNodes]

/-- Every operator of a renamed expression is declared when every operator of the expression
    is declared, for declarations related by the renaming. -/
private theorem getOps_ren {g : CoreIdent → Option LMonoTy → CoreIdent} {d d' : CoreIdent → Bool}
    (hd : ∀ o ty, d o = Bool.true → d' (g o ty) = Bool.true) {e : Expression.Expr}
    (h : ∀ o ∈ HasOps.getOps (P := Expression) e, d o = Bool.true) :
    ∀ o ∈ HasOps.getOps (P := Expression) (e.renameOpNodes g), d' o = Bool.true := by
  intro o' ho'
  obtain ⟨o, ho, oty, -, rfl⟩ := LExpr.mem_getOps_renameOpNodes (T := CoreLParams) g ho'
  exact hd o oty (h o ho)

/-- Annotating the free variables commutes with renaming the operator nodes. -/
private theorem annotateFvars_ren (g : CoreIdent → Option LMonoTy → CoreIdent)
    (ann : CoreIdent → Option LMonoTy) (e : Expression.Expr) :
    (e.renameOpNodes g).annotateFvars ann = (e.annotateFvars ann).renameOpNodes g := by
  induction e <;> simp_all [LExpr.renameOpNodes, LExpr.annotateFvars]

/-- Renaming the operator nodes keeps the typing of the annotations. -/
private theorem annotationTyping_ren (g : CoreIdent → Option LMonoTy → CoreIdent)
    (e : Expression.Expr) :
    Expression.annotationTyping (e.renameOpNodes g) = Expression.annotationTyping e := by
  unfold Expression.annotationTyping
  rw [LExpr.freeVars_renameOpNodes]

/-- Renaming the operator nodes keeps a Core typing. -/
private theorem hasType_ren (g : CoreIdent → Option LMonoTy → CoreIdent)
    {Γ : VarTyping Expression} {e : Expression.Expr} {ty : Expression.Ty}
    (h : Expression.HasType Γ e ty) : Expression.HasType Γ (e.renameOpNodes g) ty := by
  obtain ⟨τ, h1, h2, h3, h4⟩ := h
  refine ⟨τ, h1, h2, by rwa [LExpr.getVars_renameOpNodes], ?_⟩
  rw [annotateFvars_ren]
  exact LExpr.HasTypeA_renameOpNodes g h4

/-- Renaming the operator nodes of a command keeps the variables it reads, modifies and
    defines. -/
private theorem cmd_vars_ren (g : CoreIdent → Option LMonoTy → CoreIdent) (c : Command) :
    HasVarsImp.readVars (P := Expression) (Command.mapExpr (·.renameOpNodes g) c) =
        HasVarsImp.readVars (P := Expression) c ∧
      HasVarsImp.modifiedVars (P := Expression) (Command.mapExpr (·.renameOpNodes g) c) =
        HasVarsImp.modifiedVars (P := Expression) c ∧
      ∀ b, HasVarsImp.definedVars (P := Expression) (Command.mapExpr (·.renameOpNodes g) c) b =
        HasVarsImp.definedVars (P := Expression) c b := by
  rw [Command.mapExpr_eq_mapCmdWith]
  exact ⟨Command.readVars_mapCmdWith id (getFvars_ren g) c,
    Command.modifiedVars_mapCmdWith _ id c, fun _ => Command.definedVars_mapCmdWith _ id c⟩

/-- Renaming the operator nodes of a command keeps its annotated reads and typed
    definitions. -/
private theorem cmd_typed_ren (g : CoreIdent → Option LMonoTy → CoreIdent) (c : Command) :
    HasTypedVarsImp.typedReadVars (P := Expression) (Command.mapExpr (·.renameOpNodes g) c) =
        HasTypedVarsImp.typedReadVars (P := Expression) c ∧
      HasTypedVarsImp.typedDefinedVars (P := Expression)
          (Command.mapExpr (·.renameOpNodes g) c) =
        HasTypedVarsImp.typedDefinedVars (P := Expression) c := by
  cases c with
  | cmd cc =>
    cases cc <;> (try cases ‹ExprOrNondet Expression›) <;>
      simp [Command.mapExpr, HasTypedVarsImp.typedReadVars, HasTypedVarsImp.typedDefinedVars,
        CmdExt.typedReadVars, CmdExt.typedDefinedVars, Cmd.getTypedVars, Cmd.typedDefinedVars,
        ExprOrNondet.getTypedVars, getTypedFvars_ren]
  | call pname tyArgs args md =>
    refine ⟨?_, rfl⟩
    simp only [Command.mapExpr, HasTypedVarsImp.typedReadVars, CmdExt.typedReadVars]
    induction args with
    | nil => rfl
    | cons a as ih =>
      cases a <;> simp_all [Calls.getInputExprs, CallArg.mapInput, getTypedFvars_ren]

/-- The input expressions of a call with its operators renamed are the renamed input
    expressions. -/
private theorem getInputExprs_ren (g : CoreIdent → Option LMonoTy → CoreIdent)
    (args : List (CallArg Expression)) :
    Calls.getInputExprs
        (args.map (CallArg.mapInput fun e : Expression.Expr => e.renameOpNodes g)) =
      (Calls.getInputExprs args).map fun e : Expression.Expr => e.renameOpNodes g := by
  simp only [Calls.getInputExprs, List.filterMap_map, List.map_filterMap]
  congr 1
  funext a
  cases a <;> rfl

/-- Renaming the operator nodes of a command keeps its operators declared. -/
private theorem cmd_ops_ren {g : CoreIdent → Option LMonoTy → CoreIdent} {d d' : CoreIdent → Bool}
    (hd : ∀ o ty, d o = Bool.true → d' (g o ty) = Bool.true) (c : Command)
    (h : (HasOpsImp.getOps (P := Expression) c).all d = Bool.true) :
    (HasOpsImp.getOps (P := Expression) (Command.mapExpr (·.renameOpNodes g) c)).all d' =
      Bool.true := by
  cases c with
  | cmd cc =>
    cases cc <;> (try cases ‹ExprOrNondet Expression›) <;>
      simp only [Command.mapExpr, HasOpsImp.getOps, CmdExt.getOps, Cmd.getOps, List.all_eq_true]
        at h ⊢ <;>
      first | exact getOps_ren hd h | simp
  | call pname tyArgs args md =>
    simp only [Command.mapExpr, HasOpsImp.getOps, CmdExt.getOps, List.all_eq_true,
      getInputExprs_ren, List.mem_flatMap, List.mem_map] at h ⊢
    rintro o ⟨_, ⟨e, he, rfl⟩, ho⟩
    exact getOps_ren hd (fun o ho => h o ⟨e, he, ho⟩) o ho

/-- Every operator of a renamed expression passes the Boolean check `d'` when every operator of
    the expression passes `d`, for checks related by the renaming. -/
private theorem getOps_all_ren {g : CoreIdent → Option LMonoTy → CoreIdent}
    {d d' : CoreIdent → Bool} (hd : ∀ o ty, d o = Bool.true → d' (g o ty) = Bool.true)
    {e : Expression.Expr} (h : (HasOps.getOps (P := Expression) e).all d = Bool.true) :
    (HasOps.getOps (P := Expression) (e.renameOpNodes g)).all d' = Bool.true := by
  rw [List.all_eq_true] at h ⊢
  exact getOps_ren hd h

/-- Renaming the operator nodes of loop invariants keeps their free variables. -/
private theorem invVars_ren (g : CoreIdent → Option LMonoTy → CoreIdent)
    (inv : List (String × Expression.Expr)) :
    ((inv.map fun x => (x.1, x.2.renameOpNodes g)).flatMap
        fun lp => HasFvars.getFvars (P := Expression) lp.2) =
      inv.flatMap fun lp => HasFvars.getFvars (P := Expression) lp.2 := by
  induction inv with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.flatMap_cons, getFvars_ren, ih]

/-- Renaming the operator nodes of loop invariants keeps their operators declared. -/
private theorem invOps_ren {g : CoreIdent → Option LMonoTy → CoreIdent}
    {d d' : CoreIdent → Bool} (hd : ∀ o ty, d o = Bool.true → d' (g o ty) = Bool.true)
    (inv : List (String × Expression.Expr))
    (h : (inv.flatMap fun lp => HasOps.getOps (P := Expression) lp.2).all d = Bool.true) :
    ((inv.map fun x => (x.1, x.2.renameOpNodes g)).flatMap
        fun lp => HasOps.getOps (P := Expression) lp.2).all d' = Bool.true := by
  induction inv with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.flatMap_cons, List.all_append, Bool.and_eq_true] at h ⊢
    exact ⟨getOps_all_ren hd h.1, ih h.2⟩

/-- Renaming the operator nodes of a statement keeps the variables it defines. -/
private theorem stmt_definedVars_ren (g : CoreIdent → Option LMonoTy → CoreIdent) (s : Statement)
    (b : Bool) :
    Stmt.definedVars (Stmt.mapExpr (fun e : Expression.Expr => e.renameOpNodes g)
        (Command.mapExpr fun e : Expression.Expr => e.renameOpNodes g) s) b =
      Stmt.definedVars s b := by
  have h := Block.definedVars_mapExpr_mapCmdWith (fun e : Expression.Expr => e.renameOpNodes g)
    id [s] b
  rw [← funext (Command.mapExpr_eq_mapCmdWith _)] at h
  simpa [Block.mapExpr, Block.definedVars] using h

/-- Renaming the operator nodes of a list maps its loop measures. -/
private theorem measures_ren (g : CoreIdent → Option LMonoTy → CoreIdent) (ss : List Statement) :
    Block.measures (Block.mapExpr (fun e : Expression.Expr => e.renameOpNodes g)
        (Command.mapExpr fun e : Expression.Expr => e.renameOpNodes g) ss) =
      (Block.measures ss).map fun e : Expression.Expr => e.renameOpNodes g := by
  induction ss using Block.mapExpr.induct (motive1 := fun s =>
      Stmt.measures (Stmt.mapExpr (fun e : Expression.Expr => e.renameOpNodes g)
        (Command.mapExpr fun e : Expression.Expr => e.renameOpNodes g) s) =
      (Stmt.measures s).map fun e : Expression.Expr => e.renameOpNodes g) <;>
    (try cases ‹Option Expression.Expr›) <;>
    simp_all [Stmt.mapExpr, Block.mapExpr, Stmt.measures, Block.measures]

/-- Renaming the operator nodes of a list keeps its annotations well typed. -/
private theorem fvarTypes_ren (g : CoreIdent → Option LMonoTy → CoreIdent) (ss : List Statement) :
    ∀ Γ : VarTyping Expression, Block.fvarTypesWellAnnotated Γ ss →
      Block.fvarTypesWellAnnotated Γ (Block.mapExpr (fun e : Expression.Expr => e.renameOpNodes g)
        (Command.mapExpr fun e : Expression.Expr => e.renameOpNodes g) ss) := by
  induction ss using Block.mapExpr.induct (motive1 := fun s =>
      ∀ Γ : VarTyping Expression, Stmt.fvarTypesWellAnnotated Γ s →
      Stmt.fvarTypesWellAnnotated Γ (Stmt.mapExpr (fun e : Expression.Expr => e.renameOpNodes g)
        (Command.mapExpr fun e : Expression.Expr => e.renameOpNodes g) s)) with
  | case1 c Γ h =>
    simp only [Stmt.mapExpr, Stmt.fvarTypesWellAnnotated, (cmd_typed_ren g c).1] at h ⊢
    exact h
  | case9 s rest ih1 ih2 =>
    intro Γ h
    simp only [Block.mapExpr, Block.fvarTypesWellAnnotated] at h ⊢
    refine ⟨ih1 Γ h.1, ?_⟩
    have ht : Stmt.typedDefinedVars (Stmt.mapExpr (fun e : Expression.Expr => e.renameOpNodes g)
        (Command.mapExpr fun e : Expression.Expr => e.renameOpNodes g) s) =
        Stmt.typedDefinedVars s := by
      cases s <;> (try cases ‹ExprOrNondet Expression›) <;>
        simp [Stmt.mapExpr, Stmt.typedDefinedVars, (cmd_typed_ren g _).2]
    rw [ht]
    exact ih2 _ h.2
  | _ =>
    (try cases ‹Option Expression.Expr›) <;>
    simp_all [Stmt.mapExpr, Block.mapExpr, Stmt.fvarTypesWellAnnotated,
      Block.fvarTypesWellAnnotated, ExprOrNondet.getTypedVars, getTypedFvars_ren, List.flatMap_map]

/-- Renaming the operator nodes of a list keeps it def-use well formed, at declarations related
    by the renaming. -/
private theorem defUse_ren {g : CoreIdent → Option LMonoTy → CoreIdent} {d d' : CoreIdent → Bool}
    (hd : ∀ o ty, d o = Bool.true → d' (g o ty) = Bool.true) (ss : List Statement) :
    ∀ D : CoreIdent → Bool, Block.defUseWellFormed D d ss = Bool.true →
      Block.defUseWellFormed D d' (Block.mapExpr (fun e : Expression.Expr => e.renameOpNodes g)
        (Command.mapExpr fun e : Expression.Expr => e.renameOpNodes g) ss) = Bool.true := by
  induction ss using Block.mapExpr.induct (motive1 := fun s =>
      ∀ D : CoreIdent → Bool, Stmt.defUseWellFormed D d s = Bool.true →
      Stmt.defUseWellFormed D d' (Stmt.mapExpr (fun e : Expression.Expr => e.renameOpNodes g)
        (Command.mapExpr fun e : Expression.Expr => e.renameOpNodes g) s) = Bool.true) with
  | case1 c D h =>
    obtain ⟨hr, hm, hdv⟩ := cmd_vars_ren g c
    simp only [Stmt.mapExpr, Stmt.defUseWellFormed, Bool.and_eq_true, hr, hm, hdv] at h ⊢
    exact ⟨h.1, cmd_ops_ren hd c h.2⟩
  | case9 s rest ih1 ih2 =>
    intro D h
    simp only [Block.mapExpr, Block.defUseWellFormed, Bool.and_eq_true,
      stmt_definedVars_ren] at h ⊢
    exact ⟨ih1 D h.1, ih2 _ h.2⟩
  | case2 l bss md ih D h =>
    simp only [Stmt.mapExpr, Stmt.defUseWellFormed] at h ⊢
    exact ih D h
  | case3 c tss ess md ih1 ih2 D h =>
    simp only [Stmt.mapExpr, Stmt.defUseWellFormed, Bool.and_eq_true, ExprOrNondet.getVars,
      ExprOrNondet.getOps, getFvars_ren] at h ⊢
    exact ⟨⟨⟨h.1.1.1, getOps_all_ren hd h.1.1.2⟩, ih1 D h.1.2⟩, ih2 D h.2⟩
  | case4 tss ess md ih1 ih2 D h =>
    simp only [Stmt.mapExpr, Stmt.defUseWellFormed, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, ih1 D h.1.2⟩, ih2 D h.2⟩
  | case5 c m inv body md ih D h =>
    simp only [Stmt.mapExpr, Stmt.defUseWellFormed, Bool.and_eq_true, ExprOrNondet.getVars,
      ExprOrNondet.getOps, getFvars_ren] at h ⊢
    refine ⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1, getOps_all_ren hd h.1.1.1.1.1.2⟩, ?_⟩, ?_⟩,
      by rw [invVars_ren]; exact h.1.1.2⟩,
      invOps_ren hd inv h.1.2⟩, ih D h.2⟩
    · cases m <;> simp_all [getFvars_ren]
    · cases m <;> simp_all [getOps_all_ren hd]
  | case6 m inv body md ih D h =>
    simp only [Stmt.mapExpr, Stmt.defUseWellFormed, Bool.and_eq_true] at h ⊢
    refine ⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2⟩, ?_⟩, ?_⟩, by rw [invVars_ren]; exact h.1.1.2⟩,
      invOps_ren hd inv h.1.2⟩, ih D h.2⟩
    · cases m <;> simp_all [getFvars_ren]
    · cases m <;> simp_all [getOps_all_ren hd]
  | case7 => simp [Stmt.mapExpr, Stmt.defUseWellFormed]
  | case8 => intro _ _; simp [Block.mapExpr, Block.defUseWellFormed]

/-- Renaming the operator nodes of a command keeps its declared types. -/
private theorem cmd_initTypes_ren (g : CoreIdent → Option LMonoTy → CoreIdent) (c : Command) :
    CmdExt.initTypes (Command.mapExpr (fun e : Expression.Expr => e.renameOpNodes g) c) =
      (CmdExt.initTypes c).map id := by
  cases c with
  | cmd cc =>
    cases cc <;> (try cases ‹ExprOrNondet Expression›) <;>
      simp [Command.mapExpr, CmdExt.initTypes, Cmd.initTypes]
  | call => simp [Command.mapExpr, CmdExt.initTypes]

/-- **The gate of statements with their operators renamed**: renaming the operator nodes of
    every expression of `ss` keeps `BlockInitEnvWF`, from an environment with the same store and
    the same interpretation of type constructors, at parameters declaring the renamed operators
    and the functions of the new runtime factory. -/
theorem blockInitEnvWF_renameOpNodes
    {params params' : Core.Logic.InitEnvWFParams} {g : CoreIdent → Option LMonoTy → CoreIdent}
    {ss : List Statement} {ρ ρ' : Imperative.Env Expression}
    (h : Core.Logic.BlockInitEnvWF params ss ρ)
    (hstore : ρ'.store = ρ.store)
    (htc : ρ'.factory.model.tcInterp = ρ.factory.model.tcInterp)
    (hsem : WellFormedSemanticEval (P := Expression) ρ'.factory)
    (hpfx : params'.prefixIdents = params.prefixIdents)
    (hpbl : params'.prefixBlockLabels = params.prefixBlockLabels)
    (hdecl : ∀ (o : CoreIdent) (ty : Option LMonoTy), params.declaredFuncs o = Bool.true →
      params'.declaredFuncs (g o ty) = Bool.true)
    (hfd : ∀ s, Core.isNameInFactory s = Bool.true → params'.declaredFuncs ⟨s, ()⟩ = Bool.true)
    (hrf : ∀ f : Expression.Ident, f.name ∈ ρ'.factory.factory →
      params'.declaredFuncs f = Bool.true) :
    Core.Logic.BlockInitEnvWF params' (Statements.mapExprs (·.renameOpNodes g) ss) ρ' := by
  rw [Statements.mapExprs_eq_block]
  obtain ⟨Γ, hσ, hw⟩ := h.fvarTypesOk
  have hdu := defUse_ren hdecl ss _ h.defUseOk
  rw [← hstore] at hdu
  have hdv : ∀ b, Block.definedVars (Block.mapExpr (fun e : Expression.Expr => e.renameOpNodes g)
      (Command.mapExpr fun e : Expression.Expr => e.renameOpNodes g) ss) b =
      Block.definedVars ss b := by
    rw [funext (Command.mapExpr_eq_mapCmdWith _)]
    exact Block.definedVars_mapExpr_mapCmdWith _ _ ss
  have hit := Block.initTypes_mapExpr (fun e : Expression.Expr => e.renameOpNodes g) _ id
    (cmd_initTypes_ren g) ss
  rw [List.map_id] at hit
  exact {
    toWellFormedSemanticEval := hsem
    storeWellDefined := fun x v hx => by
      have hwd := h.storeWellDefined x v (hstore ▸ hx)
      show v.tc = _
      rw [htc]
      exact hwd
    readWritesDefined := fun n hn hnd =>
      Block.defined_of_mem_touchedVars (fun _ _ h => h) hdu hn hnd
    defsUndefined := fun n hn => hstore ▸ h.defsUndefined n (hdv Bool.false ▸ hn)
    definedVarsNotReserved := fun n hn => hpfx ▸ h.definedVarsNotReserved n (hdv Bool.false ▸ hn)
    reservedFresh := fun n hn => hpfx ▸ h.reservedFresh n (hstore ▸ hn)
    exitsNotReserved := fun l hl => hpbl ▸ h.exitsNotReserved l (Block.labels_mapExpr _ _ ss ▸ hl)
    defUseOk := hdu
    initTypesInhabited := fun ty hty => by
      obtain ⟨v, hv1, hv2⟩ := h.initTypesInhabited ty (hit ▸ hty)
      exact ⟨v, htc ▸ hv1, hv2⟩
    fvarTypesOk := ⟨Γ, fun x ty hx => by
      obtain ⟨v, hv, hv1, hv2⟩ := hσ x ty hx
      exact ⟨v, hstore ▸ hv, htc ▸ hv1, hv2⟩, fvarTypes_ren g ss Γ hw⟩
    factoryDeclared := hfd
    runtimeFactoryDeclared := hrf
    measuresTyped := fun m hm => by
      rw [measures_ren, List.mem_map] at hm
      obtain ⟨m0, hm0, rfl⟩ := hm
      rw [annotationTyping_ren]
      exact hasType_ren g (h.measuresTyped m0 hm0) }

/-- Renaming the operator nodes of a graph keeps the types it declares. -/
private theorem initTypes_mapCmdsGuards_ren (g : CoreIdent → Option LMonoTy → CoreIdent)
    (cfg : DetCFG) :
    DetCFG.initTypes (DetCFG.mapCmdsGuards cfg (Command.mapExpr (·.renameOpNodes g))
        (·.renameOpNodes g)) = DetCFG.initTypes cfg := by
  have hc : ∀ c : Command, HasInitTypesImp.initTypes (P := Expression)
      (Command.mapExpr (fun e : Expression.Expr => e.renameOpNodes g) c) =
        HasInitTypesImp.initTypes (P := Expression) c :=
    fun c => (cmd_initTypes_ren g c).trans (List.map_id _)
  simp only [DetCFG.initTypes, DetCFG.mapCmdsGuards, List.flatMap_map, hc]

/-- **The CFG gate of a graph with its operators renamed**: renaming the operator nodes of
    every command, guard and block-metadata expression of `cfg` keeps `CFGInitEnvWF`, from an
    environment with the same store and the same interpretation of type constructors, at
    parameters with the same reserved prefixes declaring the builtins and the functions of the
    new runtime factory. -/
theorem cfgInitEnvWF_renameOpNodes
    {params params' : Core.Logic.InitEnvWFParams} {g : CoreIdent → Option LMonoTy → CoreIdent}
    {cfg : Core.DetCFG} {ρ ρ' : Imperative.Env Expression}
    (h : Core.Logic.CFGInitEnvWF params cfg ρ)
    (hstore : ρ'.store = ρ.store)
    (htc : ρ'.factory.model.tcInterp = ρ.factory.model.tcInterp)
    (hsem : WellFormedSemanticEval (P := Expression) ρ'.factory)
    (hpfx : params'.prefixIdents = params.prefixIdents)
    (hfd : ∀ s, Core.isNameInFactory s = Bool.true → params'.declaredFuncs ⟨s, ()⟩ = Bool.true)
    (hrf : ∀ f : Expression.Ident, f.name ∈ ρ'.factory.factory →
      params'.declaredFuncs f = Bool.true) :
    Core.Logic.CFGInitEnvWF params'
      (Core.DetCFG.mapCmdsGuards cfg (Command.mapExpr (·.renameOpNodes g))
        (·.renameOpNodes g)) ρ' := by
  have hv := DetCFG.vars_mapCmdsGuards_mapCmdWith cfg id
    (fun e : Expression.Expr => LExpr.getVars_renameOpNodes g e)
  rw [← funext (Command.mapExpr_eq_mapCmdWith _)] at hv
  obtain ⟨hr, hm, hd⟩ := hv
  exact {
    toWellFormedSemanticEval := hsem
    storeWellDefined := fun x v hx => by
      have hwd := h.storeWellDefined x v (hstore ▸ hx)
      show v.tc = _
      rw [htc]
      exact hwd
    readWritesDefined := fun n hn hnd => by
      rw [hr, hm, hd] at hn
      rw [hd] at hnd
      exact hstore ▸ h.readWritesDefined n hn hnd
    defsUndefined := fun n hn => hstore ▸ h.defsUndefined n (hd ▸ hn)
    definedVarsNotReserved := fun n hn => hpfx ▸ h.definedVarsNotReserved n (hd ▸ hn)
    reservedFresh := fun n hn => hpfx ▸ h.reservedFresh n (hstore ▸ hn)
    initTypesInhabited := fun ty hty => by
      obtain ⟨v, hv1, hv2⟩ := h.initTypesInhabited ty (initTypes_mapCmdsGuards_ren g cfg ▸ hty)
      exact ⟨v, htc ▸ hv1, hv2⟩
    factoryDeclared := hfd
    runtimeFactoryDeclared := hrf }

end GateRename

end Core.Logic

end -- public section
