/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.DL.Lambda.LExprWFProps
import all Strata.DL.Imperative.BasicBlock
import all Strata.DL.Imperative.PassiveVCGen
import all Strata.DL.Imperative.StructuredToPassiveCFG
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.LTy
import all Strata.Languages.Core.Expressions
import all Strata.Transform.PassiveVC.PathPoints
import all Strata.Util.ListMap
public import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
public import Strata.Transform.Passive.CoreTyped
public import Strata.Transform.PassiveVC.ConvertProps
public import Strata.Transform.PassiveVC.DefNames
public import Strata.Transform.PassiveVC.InlineStore
public import Strata.Transform.PassiveVCOverapproxSpec

/-! # Typing of the passive CFG (CFG path)

The obligations of the passive VC phase are evaluated in a store over incarnations; the
over-approximation proof needs every passive command's condition to evaluate to a Boolean
there. This module derives that from the typing of the source CFG:

* `CFGWellTypedN`, `CFGPreN`: the typing precondition up to annotating bare reads of
  declarations (`CmdAnn`), implied by `CFGWellTyped` and `CFGPre` (`CFGWellTyped.toN`,
  `CFGPre.toN`); `Command.typeOldSnapshot_eval`: typing an `old` snapshot read does not change
  its value;
* typed passive expressions (`PT`) and typed source expressions up to renaming (`SrcT`): the
  passification fold keeps every passive command typed (`SInv`, `pcfg_typed`), and a store
  typed at every typed incarnation (`TyEnv`) gives every condition a Boolean (`condBool_of_pt`);
* typed stores along source runs (`TyStore`; `EvalCmdE.tyStore`, `PRun.tyStore`,
  `RPath.tyStore`), a typed default valuation (`exists_typed_dv`), and the typing premises of
  the passive claim (`RPath.typing`);
* `ofSplit_blocksSrc`: the source blocks of the passification of a converted Core CFG are typed
  (`BlocksSrc`) when the CFG satisfies `CFGWellTypedN`.

Key definitions: `CmdAnn`, `CFGWellTypedN`, `CFGPreN`, `TyOf`, `PT`, `SrcT`, `TyEnv`, `CmdPT`,
`CmdSrc`, `SInv`, `BlocksSrc`, `TyStore`, `CmdTyped`. -/

namespace Core.PassiveVC
open Imperative
public section

/-- The command `c'` is `c`, or `c` is a declaration `init y : T := x` whose right-hand side is
    an unannotated variable and `c'` is that declaration with the read of `x` annotated `T`. The
    annotation does not change the value the read evaluates to. -/
@[expose] def CmdAnn (c c' : Command) : Prop :=
  c' = c ∨ ∃ y τ m x md, c = .cmd (.init y (.forAll [] τ) (.det (.read m x none)) md) ∧
    c' = .cmd (.init y (.forAll [] τ) (.det (.read m x (some τ))) md)

/-- **A well-typed Core CFG up to annotations of bare reads**: `CFGWellTyped` with the commands
    of each block well typed once some declarations `init y : T := x` reading an unannotated
    variable read it at `T` (`CmdAnn`), and each branch guard either a Boolean expression whose
    annotations agree with `Γ`, or an unannotated variable that `Γ` types `bool` (the guard
    `stmtsToCFG` generates for a nondeterministic conditional). -/
@[expose] def CFGWellTypedN (Γ : VarTyping Expression) (cfg : DetCFG) : Prop :=
  ∀ lb ∈ cfg.blocks,
    (∃ f : Command → Command, (∀ c ∈ lb.2.cmds, CmdAnn c (f c)) ∧
      Statements.WellTyped Γ ((lb.2.cmds.map f).map Stmt.cmd)) ∧
    (∀ c ∈ lb.2.cmds, ∀ x ty e md, c = .cmd (.init x ty e md) → Γ x = some ty) ∧
    ∀ g lt lf md, lb.2.transfer = .condGoto g lt lf md →
      (Expression.Typed g HasBool.boolTy ∧
        ∀ x τ, (x, some τ) ∈ Lambda.LExpr.freeVars g → Γ x = some (.forAll [] τ)) ∨
      ∃ m x, g = .read m x none ∧ Γ x = some HasBool.boolTy

/-- `CFGPre` with the typing of `CFGWellTypedN`: what the passive typing of a CFG rests on. -/
@[expose] def CFGPreN (cfg : DetCFG) : Prop :=
  (∀ x ∈ HasVarsImp.modifiedVars (P := Expression) cfg ++ HasVarsImp.readVars (P := Expression) cfg,
    x ∈ HasVarsImp.definedVars (P := Expression) cfg false) ∧
  (∃ Γ, CFGWellTypedN Γ cfg) ∧
  (∀ lb ∈ cfg.blocks, ∀ t ∈ lb.2.transfer.targets, t ∈ cfg.blocks.map (·.1)) ∧
  DeclsDominateReads cfg

/-- Typing a snapshot read annotates a bare read (`CmdAnn`). -/
theorem typeOldSnapshot_ann (c : Command) : CmdAnn c (Command.typeOldSnapshot c) := by
  unfold Command.typeOldSnapshot
  split
  · split
    · exact .inr ⟨_, _, _, _, _, rfl, rfl⟩
    · exact .inl rfl
  · exact .inl rfl

/-- A well-typed CFG is well typed up to annotations of bare reads. -/
theorem CFGWellTyped.toN {Γ : VarTyping Expression} {cfg : DetCFG} (h : CFGWellTyped Γ cfg) :
    CFGWellTypedN Γ cfg := fun lb hlb =>
  ⟨⟨_, fun c _ => typeOldSnapshot_ann c, (h lb hlb).1⟩,
    (h lb hlb).2.1, fun g lt lf md ht => .inl ((h lb hlb).2.2 g lt lf md ht)⟩

/-- `CFGPre` gives `CFGPreN`. -/
theorem CFGPre.toN {cfg : DetCFG} (h : CFGPre cfg) : CFGPreN cfg :=
  ⟨h.1, h.2.1.elim fun Γ hΓ => ⟨Γ, hΓ.toN⟩, h.2.2.1, h.2.2.2⟩

end
end Core.PassiveVC

/-! ## Typed snapshot reads

The typing preconditions of the passive VC phase read each `old x` snapshot of an in-out
parameter at the parameter's type (`Command.typeOldSnapshot`); the annotation does not change
what the snapshot's right-hand side evaluates to. -/

namespace Core.PassiveVC

open Imperative

public section

/-- A free variable evaluates alike whatever its type annotation: evaluation re-annotates every
    free variable with the sort of its stored value. -/
theorem _root_.Lambda.LExpr.denoteEval_fvar_ann {T : Lambda.LExprParams} [DecidableEq T.IDMeta]
    {M : Lambda.ModeledFactory T} {σ : Lambda.ValStore T} (m : T.Metadata)
    (x : Lambda.Identifier T.IDMeta) (ty ty' : Option Lambda.LMonoTy) :
    (Lambda.LExpr.read m x ty : Lambda.LExprM T).denoteEval M σ =
      (Lambda.LExpr.read m x ty').denoteEval M σ := by
  have key : ∀ ty₁ ty₂ v,
      (Lambda.LExpr.read m x ty₁ : Lambda.LExprM T).denoteEval M σ = some v →
      (Lambda.LExpr.read m x ty₂ : Lambda.LExprM T).denoteEval M σ = some v :=
    fun ty₁ ty₂ v h => by
      obtain ⟨w, hw, htc⟩ := Lambda.LExpr.denoteEval_defines h x
        (by simp [Lambda.LocShape.vars])
      exact (Lambda.LExpr.denoteEval_fvar hw htc).trans
        ((Lambda.LExpr.denoteEval_fvar hw htc).symm.trans h)
  exact Option.ext fun v => ⟨key ty ty' v, key ty' ty v⟩

/-- Typing a snapshot's read keeps what the command evaluates: `Command.typeOldSnapshot c` is
    `c`, or both are a deterministic `init` of one variable at one type with the same metadata,
    whose right-hand sides evaluate alike in every store. -/
theorem Command.typeOldSnapshot_eval (c : Command) :
    Command.typeOldSnapshot c = c ∨
      ∃ y ty e e' md, c = .cmd (.init y ty (.det e) md) ∧
        Command.typeOldSnapshot c = .cmd (.init y ty (.det e') md) ∧
        ∀ F σ, Expression.eval F σ e' = Expression.eval F σ e := by
  unfold Command.typeOldSnapshot
  split
  · split
    · exact .inr ⟨_, _, _, _, _, rfl, rfl, fun _ _ => Lambda.LExpr.denoteEval_fvar_ann _ _ _ _⟩
    · exact .inl rfl
  · exact .inl rfl

end -- public section

end Core.PassiveVC

/-! ## Typed passive expressions

Typed passive expressions (`PT`): renaming and substituting the
inlined definitions keep them typed, and a store holding typed values at every typed
incarnation (`TyEnv`) evaluates them. -/

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Lambda
public section

/-- `x`'s type in `tys` is the ground monomorphic type `τ`. -/
@[expose] def TyOf (tys : TyMap Expression) (x : Expression.Ident) (τ : LMonoTy) : Prop :=
  ∃ ty, tys.get? (toString x) = some ty ∧ ty.toMonoType? = some τ ∧ τ.IsGround

/-- A variable has at most one type in `tys`. -/
theorem TyOf.det {tys : TyMap Expression} {x : Expression.Ident} {τ τ' : LMonoTy}
    (h : TyOf tys x τ) (h' : TyOf tys x τ') : τ = τ' := by
  obtain ⟨ty, hty, hm, -⟩ := h
  obtain ⟨ty', hty', hm', -⟩ := h'
  cases hty.symm.trans hty'
  exact Option.some.inj (hm.symm.trans hm')

/-- **A typed passive expression**: typed at `τ`, every annotated free variable an incarnation
    of a variable whose type in `tys` is its annotation. -/
@[expose] def PT (nm : Naming) (tys : TyMap Expression) (e : Expression.Expr) (τ : LMonoTy) :
    Prop :=
  Expression.Typed e (.forAll [] τ) ∧ ∀ y τ', (y, some τ') ∈ LExpr.freeVars e →
    ∃ x n, y = incarnate (P := Expression) nm x n ∧ TyOf tys x τ'

/-- **A typed source expression**: up to renaming, a typed expression whose annotations are the
    types `tys` gives its free variables. -/
@[expose] def SrcT (tys : TyMap Expression) (e : Expression.Expr) (τ : LMonoTy) : Prop :=
  ∃ e', (∀ nm m, renameExpr nm tys m e = renameExpr nm tys m e') ∧
    Expression.Typed e' (.forAll [] τ) ∧
    ∀ y τ', (y, some τ') ∈ LExpr.freeVars e' → TyOf tys y τ'

/-- Every typed incarnation holds a value of its type. -/
@[expose] def TyEnv (F : Expression.Factory) (nm : Naming) (tys : TyMap Expression)
    (σ : SemanticStore Expression) : Prop :=
  ∀ x n τ, TyOf tys x τ →
    ∃ v, σ (incarnate (P := Expression) nm x n) = some v ∧ HasVal.valueOfTy F v (.forAll [] τ)

/-- The condition of a check or assumption is a typed passive Boolean expression. -/
@[expose] def CmdPT (nm : Naming) (tys : TyMap Expression) : Cmd Expression → Prop
  | .event _ _ e _ => PT nm tys e .bool
  | _ => True

/-- Substitution of a free variable by a list of bindings, for a read of a variable. -/
private theorem substAux_read_l (m) (x : Lambda.Identifier Unit) (ty : Option LMonoTy)
    (sm : List (Lambda.Identifier Unit × Expression.Expr)) :
    Lambda.LExpr.substFvars.substFvarsAux (I := Unit) (.read m x ty : Expression.Expr) sm =
      match Map.find? sm x with
      | some to => Lambda.LExpr.replaceMetadata1 m to
      | none => .read m x ty := by
  cases h : Map.find? sm x <;>
    simp [Lambda.LExpr.substFvarsAux_read_identifier (T := CoreLParams) (GenericTy := LMonoTy)
      (I := Unit) m x ty sm, h]

/-- Substitution by a list of bindings keeps an operator. -/
private theorem substAux_op_l (m) (o : Lambda.Identifier Unit) (ty : Option LMonoTy)
    (sm : List (Lambda.Identifier Unit × Expression.Expr)) :
    Lambda.LExpr.substFvars.substFvarsAux (I := Unit) (.op m o ty : Expression.Expr) sm =
      .op m o ty :=
  Lambda.LExpr.substFvarsAux_op m o ty sm

/-- Substitution by a list of bindings goes through an application. -/
private theorem substAux_app_l (m) (a b : Expression.Expr)
    (sm : List (Lambda.Identifier Unit × Expression.Expr)) :
    Lambda.LExpr.substFvars.substFvarsAux (I := Unit) (.app m a b : Expression.Expr) sm =
      .app m (Lambda.LExpr.substFvars.substFvarsAux (I := Unit) a sm)
        (Lambda.LExpr.substFvars.substFvarsAux (I := Unit) b sm) :=
  Lambda.LExpr.substFvarsAux_app m a b sm

/-- An incarnation of a typed variable is a typed passive expression. -/
private theorem pt_incFvar {nm : Naming} {tys : TyMap Expression} {x : Expression.Ident}
    {τ : LMonoTy} (h : TyOf tys x τ) (n : Nat) : PT nm tys (incFvar nm tys x n) τ := by
  obtain ⟨ty, hty, hm, hg⟩ := h
  have he : incFvar nm tys x n = .read coreLoc (incarnate (P := Expression) nm x n) (some τ) := by
    simp only [incFvar, hty, HasFvar.mkTypedFvar, hm]
  rw [he]
  refine ⟨⟨τ, rfl, hg, fun y τ? hy => ?_, .read (fun c hc => by simp at hc)⟩, fun y τ' hy => ?_⟩
  · simp only [Lambda.LExpr.freeVars_read_identifier, List.mem_singleton, Prod.mk.injEq] at hy
    exact ⟨τ, hy.2, hg⟩
  · simp only [Lambda.LExpr.freeVars_read_identifier, List.mem_singleton, Prod.mk.injEq, Option.some.injEq] at hy
    exact ⟨x, n, hy.1, ⟨ty, hty, hm.trans (congrArg some hy.2.symm), hy.2 ▸ hg⟩⟩

/-- `true` is a typed passive Boolean expression. -/
theorem pt_tt (nm : Naming) (tys : TyMap Expression) :
    PT nm tys (HasBool.tt (P := Expression)) .bool :=
  ⟨Expression.Typed_tt, fun _ _ h => by simp [HasBool.tt, Core.true, Lambda.LExpr.boolConst] at h⟩

/-- An equality of two typed passive expressions of one type is a typed passive Boolean. -/
private theorem pt_eq {nm : Naming} {tys : TyMap Expression} {a b : Expression.Expr} {τ : LMonoTy}
    (ha : PT nm tys a τ) (hb : PT nm tys b τ) :
    PT nm tys (HasIntOps.eq (P := Expression) a b) .bool := by
  obtain ⟨⟨τa, hτa, hga, haa, hTa⟩, hpa⟩ := ha
  obtain ⟨⟨τb, hτb, -, hab, hTb⟩, hpb⟩ := hb
  cases hτa
  cases hτb
  refine ⟨⟨.bool, rfl, by decide, fun y τ? hy => ?_, .eq hTa hTb⟩, fun y τ' hy => ?_⟩
  · simp only [HasIntOps.eq, Lambda.LExpr.freeVars_eq, List.mem_append] at hy
    exact hy.elim (haa y τ?) (hab y τ?)
  · simp only [HasIntOps.eq, Lambda.LExpr.freeVars_eq, List.mem_append] at hy
    exact hy.elim (hpa y τ') (hpb y τ')

/-- **Renaming a typed source expression gives a typed passive expression.** -/
private theorem pt_rename {nm : Naming} {tys : TyMap Expression} (m : IncMap Expression)
    {e : Expression.Expr} {τ : LMonoTy} (h : SrcT tys e τ) :
    PT nm tys (renameExpr nm tys m e) τ := by
  obtain ⟨e', hr, hT, hann⟩ := h
  rw [hr nm m]
  have hf := Map.find?_map_pair (fun x => incFvar nm tys x (incGet m x))
    (HasFvars.getFvars (P := Expression) e')
  have hre : renameExpr nm tys m e' = LExpr.substFvarsBy e'
      (Map.find? ((HasFvars.getFvars (P := Expression) e').map
        fun x => (x, incFvar nm tys x (incGet m x)))) :=
    LExpr.substFvars_eq_substFvarsBy (T := CoreLParams) _ _
  have hinc : ∀ y τy, (y, some τy) ∈ e'.freeVars → ∀ r,
      Map.find? ((HasFvars.getFvars (P := Expression) e').map
        fun x => (x, incFvar nm tys x (incGet m x))) y = some r →
      PT nm tys r τy := fun y τy hy r hr =>
    (hf y).2 r hr ▸ pt_incFvar (hann y τy hy) _
  rw [hre]
  refine ⟨typedLaws.substFn _ hT fun p hp r hr => ?_, fun y τ' hy => ?_⟩
  · obtain ⟨⟨x, τ?⟩, hx, hp⟩ := List.mem_filterMap.1 hp
    cases τ? with
    | none => cases hp
    | some τx =>
      cases hp
      exact (hinc x τx hx r hr).1
  · rcases LExpr.mem_freeVars_substFvarsBy hy with ⟨hy, hn⟩ | ⟨z, tyz, r, hz, hl, hr⟩
    · exact absurd ((hf y).1 (mem_getFvars_iff.2 ⟨_, hy⟩)) (by simp [hn])
    · obtain ⟨-, -, -, hTa, -⟩ := hT
      obtain ⟨τz, rfl, -⟩ := hTa z tyz hz
      exact (hinc z τz hz r hl).2 y τ' hr

/-- **Substituting typed definitions keeps a passive expression typed**, when the definition of
    each incarnation in `sm` is typed at its variable's type. -/
private theorem pt_substInlined {nm : Naming} {tys : TyMap Expression}
    {sm : Std.HashMap String Expression.Expr}
    (hsm : ∀ x n d τ, sm.get? (toString (incarnate (P := Expression) nm x n)) = some d →
      TyOf tys x τ → PT nm tys d τ)
    {e : Expression.Expr} {τ : LMonoTy} (h : PT nm tys e τ) :
    PT nm tys (substInlined sm e) τ := by
  unfold substInlined
  dsimp only
  split
  · exact h
  obtain ⟨hT, hann⟩ := h
  have hd : ∀ y τy, (y, some τy) ∈ e.freeVars → ∀ r,
      Map.find? ((HasFvars.getFvars (P := Expression) e).filterMap
        fun x => (sm.get? (toString x)).map (x, ·)) y = some r → PT nm tys r τy :=
    fun y τy hy r hr => by
      obtain ⟨x, n, rfl, hx⟩ := hann y τy hy
      exact hsm x n r τy (find?_inlinedPairs sm _ _ _ hr) hx
  show PT nm tys (LExpr.substFvars e _) τ
  erw [LExpr.substFvars_eq_substFvarsBy (T := CoreLParams)]
  refine ⟨typedLaws.substFn _ hT fun p hp r hr => ?_, fun y τ' hy => ?_⟩
  · obtain ⟨⟨x, τ?⟩, hx, hp⟩ := List.mem_filterMap.1 hp
    cases τ? with
    | none => cases hp
    | some τx =>
      cases hp
      exact (hd x τx hx r hr).1
  · rcases LExpr.mem_freeVars_substFvarsBy hy with ⟨hy, -⟩ | ⟨z, tyz, r, hz, hl, hr⟩
    · exact hann y τ' hy
    · obtain ⟨-, -, -, hTa, -⟩ := hT
      obtain ⟨τz, rfl, -⟩ := hTa z tyz hz
      exact (hd z τz hz r hl).2 y τ' hr

/-- **A typed passive expression evaluates** to a value of its type in a store holding typed
    values at the typed incarnations. -/
private theorem eval_pt {F : Expression.Factory} {nm : Naming} {tys : TyMap Expression}
    {σ : SemanticStore Expression} (hσ : TyEnv F nm tys σ) {e : Expression.Expr} {τ : LMonoTy}
    (h : PT nm tys e τ) :
    ∃ v, Expression.eval F σ e = some v ∧ HasVal.valueOfTy F v (.forAll [] τ) :=
  eval_of_typed F σ h.1 fun y τ' hy => by
    obtain ⟨x, n, rfl, hx⟩ := h.2 y τ' hy
    exact hσ x n τ' hx

/-- A typed passive check or assumption has a Boolean condition in a store holding typed values
    at the typed incarnations. -/
theorem condBool_of_pt {F : Expression.Factory} {nm : Naming} {tys : TyMap Expression}
    {σ : SemanticStore Expression} (hσ : TyEnv F nm tys σ) {c : Cmd Expression}
    (h : CmdPT nm tys c) : CondBool F σ c := by
  have hb : ∀ e, PT nm tys e .bool → ∃ b, EvB F σ e b := fun e he => by
    obtain ⟨v, hv, hty⟩ := eval_pt hσ he
    rcases valueOfTy_bool F v hty with rfl | rfl
    · exact ⟨true, hv⟩
    · exact ⟨false, hv⟩
  cases c with
  | assume _ e _ => exact hb e h
  | assert _ e _ => exact hb e h
  | check _ e _ => exact hb e h
  | cover _ e _ => exact hb e h
  | _ => trivial

/-! ## The passification fold keeps the passive commands typed -/

/-- A typed source command: each condition typed Boolean, each written variable typed, its
    right-hand side typed at its type, and an `init`'s type the variable's type. -/
@[expose] def CmdSrc (tys : TyMap Expression) : Cmd Expression → Prop
  | .event _ _ e _ => SrcT tys e .bool
  | .init x ty rhs _ => tys.get? (toString x) = some ty ∧
      ∃ τ, TyOf tys x τ ∧ ∀ e, rhs = .det e → SrcT tys e τ
  | .set x rhs _ => ∃ τ, TyOf tys x τ ∧ ∀ e, rhs = .det e → SrcT tys e τ

/-- Every variable an incarnation map lists has a type. -/
@[expose] def KeyOK (tys : TyMap Expression) (m : IncMap Expression) : Prop :=
  ∀ (k : String) (x : Expression.Ident) (n : Nat), m.byVar[k]? = some (x, n) →
    ∃ τ, TyOf tys x τ

/-- An inlined definition names an incarnation of a typed variable, typed at its type. -/
@[expose] def InlOK (nm : Naming) (tys : TyMap Expression)
    (p : Expression.Ident × Expression.Expr) : Prop :=
  ∃ x n τ, p.1 = incarnate (P := Expression) nm x n ∧ TyOf tys x τ ∧ PT nm tys p.2 τ

/-- Every command of every body is typed. -/
@[expose] def BodiesOK (nm : Naming) (tys : TyMap Expression)
    (B : Std.HashMap String (Array (Cmd Expression))) : Prop :=
  ∀ l, ∀ c ∈ (B.getD l #[]).toList, CmdPT nm tys c

/-- **The typing invariant of the passification fold**: exit maps list typed variables, bodies
    are typed, inlined definitions are typed. -/
@[expose] def SInv (nm : Naming) (tys : TyMap Expression) (st : PState Expression) : Prop :=
  (∀ l m, st.exits.get? l = some m → KeyOK tys m) ∧ BodiesOK nm tys st.bodies ∧
    ∀ p ∈ st.inlined.toList, InlOK nm tys p

/-- Setting `x`'s incarnation lists `x` under its key and keeps the other keys. -/
private theorem incSet_byVar (m : IncMap Expression) (x : Expression.Ident) (n : Nat) (k : String) :
    (incSet m x n).byVar[k]? = if toString x = k then some (x, n) else m.byVar[k]? := by
  simp only [incSet, Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq]

/-- Setting the incarnation of a typed variable keeps the listed variables typed. -/
theorem KeyOK.incSet {tys : TyMap Expression} {m : IncMap Expression} (h : KeyOK tys m)
    {x : Expression.Ident} {τ : LMonoTy} (hx : TyOf tys x τ) (n : Nat) :
    KeyOK tys (PassiveVCGen.incSet m x n) := by
  intro k y j hk
  rw [incSet_byVar] at hk
  split at hk
  · cases hk
    exact ⟨τ, hx⟩
  · exact h k y j hk

/-- The empty incarnation map lists no variable. -/
private theorem keyOK_empty (tys : TyMap Expression) : KeyOK tys {} := by
  intro _ _ _ h
  simp at h

/-- Setting a label's body to typed commands keeps the bodies typed. -/
theorem BodiesOK.insert {nm : Naming} {tys : TyMap Expression}
    {B : Std.HashMap String (Array (Cmd Expression))} (h : BodiesOK nm tys B) (l : String)
    {a : Array (Cmd Expression)} (ha : ∀ c ∈ a.toList, CmdPT nm tys c) :
    BodiesOK nm tys (B.insert l a) := fun l' c hc => by
  rw [Std.HashMap.getD_insert] at hc
  split at hc
  · exact ha c hc
  · exact h l' c hc

/-- The concatenation of two arrays of typed commands is typed. -/
private theorem cmdPT_append {nm : Naming} {tys : TyMap Expression} {a b : Array (Cmd Expression)}
    (ha : ∀ c ∈ a.toList, CmdPT nm tys c) (hb : ∀ c ∈ b.toList, CmdPT nm tys c) :
    ∀ c ∈ (a ++ b).toList, CmdPT nm tys c := fun c hc => by
  rw [Array.toList_append, List.mem_append] at hc
  exact hc.elim (ha c) (hb c)

section
variable (nm : Naming) (tys : TyMap Expression) (inline : Expression.Ty → Bool)

/-- **A typed write passifies to typed commands and definitions** and keeps the map's variables
    typed. -/
private theorem processWrite_typed (c : Nat) {m : IncMap Expression} (hm : KeyOK tys m)
    {x : Expression.Ident} {rhs : ExprOrNondet Expression} (md : MetaData Expression) {τ : LMonoTy}
    (hx : TyOf tys x τ) (hr : ∀ e, rhs = .det e → SrcT tys e τ) :
    let r := processWrite nm tys inline c m x rhs md
    KeyOK tys r.2.1 ∧ (∀ c' ∈ r.2.2.1, CmdPT nm tys c') ∧ ∀ p ∈ r.2.2.2.toList, InlOK nm tys p := by
  intro r
  have hk := hm.incSet hx c
  unfold r processWrite
  cases rhs with
  | nondet => exact ⟨hk, nofun, nofun⟩
  | det e =>
    dsimp only
    split
    · refine ⟨hk, nofun, fun p hp => ?_⟩
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨x, c, τ, rfl, hx, pt_rename m (hr e rfl)⟩
    · refine ⟨hk, fun c' hc' => ?_, nofun⟩
      simp only [List.mem_singleton] at hc'
      subst hc'
      exact pt_eq (pt_incFvar hx c) (pt_rename m (hr e rfl))

/-- **A typed command passifies to typed commands and definitions.** -/
private theorem processCmd_typed (c : Nat) {m : IncMap Expression} (hm : KeyOK tys m)
    {cmd : Cmd Expression} (hc : CmdSrc tys cmd) :
    let r := processCmd nm tys inline c m cmd
    KeyOK tys r.2.1 ∧ (∀ c' ∈ r.2.2.1, CmdPT nm tys c') ∧ ∀ p ∈ r.2.2.2.toList, InlOK nm tys p := by
  cases cmd with
  | init x ty rhs md =>
    obtain ⟨-, τ, hx, hr⟩ := hc
    obtain ⟨h1, h2, h3⟩ := processWrite_typed nm tys inline c hm md hx hr
    exact ⟨by intro k y j hk; exact h1 k y j hk, h2, h3⟩
  | set x rhs md =>
    obtain ⟨τ, hx, hr⟩ := hc
    exact processWrite_typed nm tys inline c hm md hx hr
  | assume l e md =>
    refine ⟨hm, fun c' hc' => ?_, nofun⟩
    simp only [processCmd, List.mem_singleton] at hc'
    subst hc'
    exact pt_rename m hc
  | assert l e md =>
    refine ⟨hm, fun c' hc' => ?_, nofun⟩
    simp only [processCmd, List.mem_singleton] at hc'
    subst hc'
    exact pt_rename m hc
  | check l e md =>
    refine ⟨hm, fun c' hc' => ?_, nofun⟩
    simp only [processCmd, List.mem_singleton] at hc'
    subst hc'
    exact pt_rename m hc
  | cover l e md =>
    refine ⟨hm, fun c' hc' => ?_, nofun⟩
    simp only [processCmd, List.mem_singleton] at hc'
    subst hc'
    exact pt_rename m hc

/-- The command fold of a typed block keeps the map, the output and the definitions typed. -/
private theorem foldl_pcStep_typed :
    ∀ (cs : List (Cmd Expression)) (acc : Nat × IncMap Expression × Array (Cmd Expression) ×
        Inlined Expression), (∀ cmd ∈ cs, CmdSrc tys cmd) → KeyOK tys acc.2.1 →
      (∀ c ∈ acc.2.2.1.toList, CmdPT nm tys c) → (∀ p ∈ acc.2.2.2.toList, InlOK nm tys p) →
      let r := cs.foldl (pcStep nm tys inline) acc
      KeyOK tys r.2.1 ∧ (∀ c ∈ r.2.2.1.toList, CmdPT nm tys c) ∧
        ∀ p ∈ r.2.2.2.toList, InlOK nm tys p
  | [], _, _, h1, h2, h3 => ⟨h1, h2, h3⟩
  | cmd :: cs, acc, hcs, h1, h2, h3 => by
    obtain ⟨k1, k2, k3⟩ := processCmd_typed nm tys inline acc.1 h1 (hcs cmd List.mem_cons_self)
    refine foldl_pcStep_typed cs _ (fun c hc => hcs c (List.mem_cons_of_mem _ hc)) k1
      (cmdPT_append h2 fun c hc => k2 c (by simpa using hc)) fun p hp => ?_
    simp only [pcStep, Array.toList_append, List.mem_append] at hp
    exact hp.elim (h3 p) (k3 p)

end

section
variable {nm : Naming} {tys : TyMap Expression}

/-- An exit map of a state whose exit maps list typed variables lists typed variables. -/
private theorem keyOK_getD {E : Std.HashMap String (IncMap Expression)}
    (h : ∀ l m, E.get? l = some m → KeyOK tys m) (l : String) : KeyOK tys ((E.get? l).getD {}) := by
  cases hl : E.get? l with
  | none => exact keyOK_empty tys
  | some m => exact h l m hl

/-- Setting the incarnations of typed variables keeps the listed variables typed. -/
private theorem foldl_incSet_keyOK :
    ∀ (L : List (String × Expression.Ident × Nat)) (m : IncMap Expression), KeyOK tys m →
      (∀ e ∈ L, ∃ τ, TyOf tys e.2.1 τ) →
      KeyOK tys (L.foldl (fun m (e : String × Expression.Ident × Nat) => incSet m e.2.1 e.2.2) m)
  | [], _, h, _ => h
  | e :: L, m, h, hL => by
    obtain ⟨τ, hτ⟩ := hL e List.mem_cons_self
    exact foldl_incSet_keyOK L _ (h.incSet hτ _) fun e' h' => hL e' (List.mem_cons_of_mem _ h')

/-- The reset fold over predecessors listing typed variables keeps the map's variables typed. -/
private theorem foldl_jResetStep_keyOK {pexits : List (String × IncMap Expression)}
    (hp : ∀ q ∈ pexits, KeyOK tys q.2) :
    ∀ (L : List String) (mc : IncMap Expression × Nat), KeyOK tys mc.1 →
      KeyOK tys (L.foldl (jResetStep pexits) mc).1
  | [], _, h => h
  | k :: L, mc, h => by
    rw [List.foldl_cons]
    refine foldl_jResetStep_keyOK hp L _ ?_
    unfold jResetStep
    split
    · rename_i x hx
      obtain ⟨q, hq, hqx⟩ := List.exists_of_findSome?_eq_some hx
      obtain ⟨⟨x', n'⟩, hx', rfl⟩ := Option.map_eq_some_iff.1 hqx
      obtain ⟨τ, hτ⟩ := hp q hq k x' n' (by rwa [← Std.TreeMap.get?_eq_getElem?])
      exact h.incSet hτ _
    · exact h

/-- The largest incarnations of keys among predecessors listing typed variables are of typed
    variables. -/
private theorem jMaxOf_typed {pexits : List (String × IncMap Expression)}
    (hp : ∀ q ∈ pexits, KeyOK tys q.2) (ks : List String) :
    ∀ e ∈ ks.filterMap (jMaxOf pexits), ∃ τ, TyOf tys e.2.1 τ := fun e he => by
  obtain ⟨k, -, hk⟩ := List.mem_filterMap.1 he
  obtain ⟨rfl, q, hq, hqk⟩ := jMaxOf_mem hk
  exact hp q hq _ _ _ hqk

/-- The equalities appended at a join for typed variables are typed. -/
private theorem jSyncs_typed {joined : List (String × Expression.Ident × Nat)}
    (hj : ∀ e ∈ joined, ∃ τ, TyOf tys e.2.1 τ) (pexit : IncMap Expression) :
    ∀ c ∈ jSyncs nm tys joined pexit, CmdPT nm tys c := fun c hc => by
  obtain ⟨⟨k, x, n⟩, he, hc⟩ := List.mem_filterMap.1 hc
  obtain ⟨τ, hτ⟩ := hj _ he
  dsimp only at hc
  split at hc
  · cases hc
    exact pt_eq (pt_incFvar hτ n) (pt_incFvar hτ _)
  · cases hc

/-- Appending the equalities of a join for typed variables keeps the bodies typed. -/
private theorem jBodies_typed {joined : List (String × Expression.Ident × Nat)}
    (hj : ∀ e ∈ joined, ∃ τ, TyOf tys e.2.1 τ) :
    ∀ (pexits : List (String × IncMap Expression))
      (B : Std.HashMap String (Array (Cmd Expression))),
      BodiesOK nm tys B → BodiesOK nm tys (jBodies nm tys joined pexits B)
  | [], _, h => h
  | q :: L, B, h => jBodies_typed hj L _ (h.insert q.1 (cmdPT_append (fun c hc => h q.1 c hc)
      fun c hc => jSyncs_typed hj q.2 c (by simpa using hc)))

/-- **A join's entry state is typed**: its map lists typed variables, the bodies with the
    equalities appended are typed, and so is its mark. -/
private theorem joinParts_typed (sameDef : Expression.Expr → Expression.Expr → Bool) (dbu : Bool)
    (idom : Std.HashMap String String) {st : PState Expression} (hst : SInv nm tys st)
    (label : String) (ps : List String) (p0 : String) :
    let J := joinParts nm tys sameDef dbu idom st label ps p0
    KeyOK tys J.1 ∧ BodiesOK nm tys J.2.1 ∧ ∀ c ∈ J.2.2.2.toList, CmdPT nm tys c := by
  intro J
  have hp : ∀ q ∈ jPexits st ps, KeyOK tys q.2 := fun q hq => by
    obtain ⟨pl, -, rfl⟩ := List.mem_map.1 hq
    exact keyOK_getD hst.1 pl
  refine ⟨?_, jBodies_typed (jMaxOf_typed hp _) _ _ hst.2.1, fun c hc => ?_⟩
  · refine foldl_jResetStep_keyOK hp _ _ ?_
    intro k x n hk
    rw [← Array.foldl_toList, (foldl_jDeclStep _ _ _).1] at hk
    refine foldl_incSet_keyOK _ _ (keyOK_getD hst.1 p0) (fun e he => ?_) k x n hk
    rcases List.mem_append.1 he with he | he
    · exact jMaxOf_typed hp _ e he
    · exact jMaxOf_typed hp _ e he
  · simp only [J, joinParts] at hc
    split at hc
    · cases hc
    · simp only [List.mem_singleton] at hc
      subst hc
      exact pt_tt nm tys

/-- **The entry state of a label is typed.** -/
private theorem entryParts_typed (sameDef : Expression.Expr → Expression.Expr → Bool) (dbu : Bool)
    (preds : Std.HashMap String (List String)) (idom : Std.HashMap String String)
    {st : PState Expression} (hst : SInv nm tys st) (label : String) :
    let J := entryParts nm tys sameDef dbu preds idom st label
    KeyOK tys J.1 ∧ BodiesOK nm tys J.2.1 ∧ ∀ c ∈ J.2.2.2.toList, CmdPT nm tys c := by
  rcases h : jPreds preds st label with _ | ⟨p0, _ | ⟨p1, r⟩⟩
  · rw [entryParts_nil nm tys sameDef dbu preds idom st label h]
    exact ⟨keyOK_empty tys, hst.2.1, nofun⟩
  · rw [entryParts_single nm tys sameDef dbu preds idom st label h]
    exact ⟨keyOK_getD hst.1 p0, hst.2.1, nofun⟩
  · rw [entryParts_join nm tys sameDef dbu preds idom st label h]
    exact joinParts_typed sameDef dbu idom hst label _ p0

/-- **One step of the passification fold keeps the typing invariant**, for a label whose block
    (if any) is typed. -/
private theorem passifyLabel_typed (inline : Expression.Ty → Bool)
    (sameDef : Expression.Expr → Expression.Expr → Bool) (dbu : Bool)
    (blocks : Std.HashMap String (PBlock Expression)) (preds : Std.HashMap String (List String))
    (idom : Std.HashMap String String) {st : PState Expression} (hst : SInv nm tys st)
    (label : String) (hb : ∀ b, blocks.get? label = some b → ∀ cmd ∈ b.cmds, CmdSrc tys cmd) :
    SInv nm tys (passifyLabel nm tys inline sameDef dbu blocks preds idom st label) := by
  rw [passifyLabel_eq nm tys inline sameDef dbu blocks preds idom st label]
  obtain ⟨j1, j2, j3⟩ := entryParts_typed sameDef dbu preds idom hst label
  unfold blockStep
  split
  · exact ⟨hst.1, j2, hst.2.2⟩
  · rename_i b hbl
    rw [processCmds_eq]
    obtain ⟨r1, r2, r3⟩ := foldl_pcStep_typed nm tys inline b.cmds
      ((entryParts nm tys sameDef dbu preds idom st label).2.2.1,
        (entryParts nm tys sameDef dbu preds idom st label).1, #[], #[]) (hb b hbl) j1
      (fun _ h => by simp at h) (fun _ h => by simp at h)
    refine ⟨fun l m hm => ?_, j2.insert _ (cmdPT_append (cmdPT_append (j2 label) j3)
      (by simpa using r2)), fun p hp => ?_⟩
    · simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hm
      split at hm
      · cases hm
        exact r1
      · exact hst.1 l m (by rwa [Std.HashMap.get?_eq_getElem?])
    · simp only [Array.toList_append, List.mem_append] at hp
      exact hp.elim (hst.2.2 p) (r3 p)

end

/-- The initial state of the passification fold is typed. -/
private theorem sInv_st0 (nm : Naming) (tys : TyMap Expression) : SInv nm tys st0 :=
  ⟨fun _ _ h => by simp [st0] at h, fun _ _ h => by simp [st0] at h, fun _ h => by simp [st0] at h⟩

/-- Typed blocks: every command of every block is a typed source command. -/
@[expose] def BlocksSrc (tys : TyMap Expression) (blocks : Std.HashMap String (PBlock Expression)) :
    Prop :=
  ∀ l b, blocks.get? l = some b → ∀ cmd ∈ b.cmds, CmdSrc tys cmd

namespace PCtx
variable (c : PCtx)

/-- **The final state of the fold of typed blocks is typed.** -/
private theorem fin_sInv (hbt : BlocksSrc c.tys c.blocks) : SInv c.nm c.tys c.fin := by
  unfold fin
  suffices H : ∀ (L : List String) (st : PState Expression), SInv c.nm c.tys st →
      SInv c.nm c.tys (L.foldl c.step st) from H _ _ (sInv_st0 _ _)
  intro L
  induction L with
  | nil => exact fun _ h => h
  | cons l L ih =>
    exact fun st h => ih _ (passifyLabel_typed c.inline c.sameDef c.dbu c.blocks c.preds c.idom h l
      (hbt l))

variable (hinj : ∀ (x : Expression.Ident) n y k,
  incarnate (P := Expression) c.nm x n = incarnate (P := Expression) c.nm y k → x = y ∧ n = k)
include hinj

/-- The closed definitions are typed at their variables' types. -/
private theorem sm_typed (hbt : BlocksSrc c.tys c.blocks) :
    ∀ x n d τ, c.sm.get? (toString (incarnate (P := Expression) c.nm x n)) = some d →
      TyOf c.tys x τ → PT c.nm c.tys d τ := by
  have hI := (c.fin_sInv hbt).2.2
  unfold sm
  rw [← Array.foldl_toList]
  generalize c.fin.inlined.toList = L at hI
  suffices H : ∀ (L : List (Expression.Ident × Expression.Expr))
      (sm : Std.HashMap String Expression.Expr), (∀ p ∈ L, InlOK c.nm c.tys p) →
      (∀ x n d τ, sm.get? (toString (incarnate (P := Expression) c.nm x n)) = some d →
        TyOf c.tys x τ → PT c.nm c.tys d τ) →
      ∀ x n d τ, (L.foldl (fun sm (p : Expression.Ident × Expression.Expr) =>
        sm.insert (toString p.1) (substInlined sm p.2)) sm).get?
          (toString (incarnate (P := Expression) c.nm x n)) = some d →
        TyOf c.tys x τ → PT c.nm c.tys d τ from
    H L {} hI fun _ _ _ _ h => by simp at h
  intro L
  induction L with
  | nil => exact fun _ _ h => h
  | cons p L ih =>
    intro sm hL hsm
    refine ih _ (fun q hq => hL q (List.mem_cons_of_mem _ hq)) fun x n d τ hd hx => ?_
    rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hd
    split at hd
    · cases hd
      rename_i heq
      obtain ⟨x', n', τ', hp1, hx', hpt⟩ := hL p List.mem_cons_self
      have he : incarnate (P := Expression) c.nm x' n' = incarnate (P := Expression) c.nm x n :=
        hp1 ▸ toString_ident_inj (by simpa using heq)
      obtain ⟨rfl, rfl⟩ := hinj _ _ _ _ he
      cases hx'.det hx
      exact pt_substInlined hsm hpt
    · exact hsm x n d τ (by rwa [Std.HashMap.get?_eq_getElem?]) hx

/-- **Every command of a passive body is typed.** -/
private theorem pbody_typed (hbt : BlocksSrc c.tys c.blocks) (l : String) :
    ∀ cmd ∈ c.pbody l, CmdPT c.nm c.tys cmd := by
  have hB := (c.fin_sInv hbt).2.1 l
  unfold pbody
  dsimp only
  split
  · exact hB
  · intro cmd hcmd
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hcmd
    have h0 := hB c0 hc0
    cases c0 with
    | assume _ e _ => exact pt_substInlined (c.sm_typed hinj hbt) h0
    | assert _ e _ => exact pt_substInlined (c.sm_typed hinj hbt) h0
    | check _ e _ => exact pt_substInlined (c.sm_typed hinj hbt) h0
    | cover _ e _ => exact pt_substInlined (c.sm_typed hinj hbt) h0
    | _ => trivial

/-- **Every command of the passive CFG is typed.** -/
theorem pcfg_typed (hbt : BlocksSrc c.tys c.blocks) :
    ∀ l, ∀ cmd ∈ cmdsOf c.pcfg.blockMap l, CmdPT c.nm c.tys cmd := by
  intro l cmd hcmd
  unfold cmdsOf at hcmd
  rcases hq : c.pcfg.blockMap.get? l with _ | qb
  · rw [hq] at hcmd
    cases hcmd
  rw [hq] at hcmd
  obtain ⟨l', -, hqb⟩ := List.mem_filterMap.1 (blockMap_get hq)
  obtain ⟨b, -, hb⟩ := Option.map_eq_some_iff.1 hqb
  cases hb
  exact c.pbody_typed hinj hbt _ cmd hcmd

end PCtx

/-! ## Typed stores -/

/-- A source store holding values of their types at the typed variables. -/
@[expose] def TyStore (F : Expression.Factory) (tys : TyMap Expression)
    (σs : SemanticStore Expression) : Prop :=
  ∀ x τ v, TyOf tys x τ → σs x = some v → HasVal.valueOfTy F v (.forAll [] τ)

/-- **The store read off typed points is typed** when the defaults are values of their types and
    incarnation names are injective. -/
private theorem ptStore_tyEnv {F : Expression.Factory} {nm : Naming} {tys : TyMap Expression}
    (hinj : ∀ (x : Expression.Ident) n y k,
      incarnate (P := Expression) nm x n = incarnate (P := Expression) nm y k → x = y ∧ n = k)
    {pts : List (IncMap Expression × SemanticStore Expression)}
    (hpts : ∀ p ∈ pts, TyStore F tys p.2) {dv : Expression.Ident → Expression.Val}
    (hdv : ∀ x τ, TyOf tys x τ → HasVal.valueOfTy F (dv x) (.forAll [] τ)) :
    TyEnv F nm tys (ptStore nm pts dv) := by
  intro x n τ hx
  have h : ∃ q : Expression.Ident × Nat, incarnate (P := Expression) nm x n =
      incarnate (P := Expression) nm q.1 q.2 := ⟨(x, n), rfl⟩
  obtain ⟨hx', hn⟩ := hinj _ _ _ _ h.choose_spec
  unfold ptStore
  rw [dite_eq_left_of_eq_true (eq_true h)]
  generalize h.choose = q at hx' hn ⊢
  obtain ⟨y, k⟩ := q
  dsimp only at hx' hn ⊢
  subst hx' hn
  split
  · rename_i h2
    obtain ⟨hqm, -, hqs⟩ := h2.choose_spec
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hqs
    exact ⟨v, hv, hpts _ hqm x τ v hx hv⟩
  · exact ⟨dv x, rfl, hdv x τ hx⟩

/-- **Evaluating typed definitions in order keeps a store typed.** -/
private theorem defStore_tyEnv {F : Expression.Factory} {nm : Naming} {tys : TyMap Expression}
    (hinj : ∀ (x : Expression.Ident) n y k,
      incarnate (P := Expression) nm x n = incarnate (P := Expression) nm y k → x = y ∧ n = k) :
    ∀ (L : List (Expression.Ident × Expression.Expr)) (σ : SemanticStore Expression),
      (∀ p ∈ L, InlOK nm tys p) → TyEnv F nm tys σ → TyEnv F nm tys (defStore F σ L)
  | [], _, _, h => h
  | (y, d) :: L, σ, hL, h => by
    refine defStore_tyEnv hinj L _ (fun p hp => hL p (List.mem_cons_of_mem _ hp)) ?_
    obtain ⟨x', n', τ', rfl, hx', hpt⟩ := hL _ List.mem_cons_self
    intro x n τ hx
    dsimp only
    split
    · rename_i he
      obtain ⟨rfl, rfl⟩ := hinj _ _ _ _ he
      cases hx'.det hx
      exact eval_pt h hpt
    · exact h x n τ hx

namespace PCtx
variable (c : PCtx) {F : Expression.Factory}
  (hinj : ∀ (x : Expression.Ident) n y k,
    incarnate (P := Expression) c.nm x n = incarnate (P := Expression) c.nm y k → x = y ∧ n = k)
  (hbt : BlocksSrc c.tys c.blocks)
  {pts : List (IncMap Expression × SemanticStore Expression)}
  (hpts : ∀ p ∈ pts, TyStore F c.tys p.2) {dv : Expression.Ident → Expression.Val}
  (hdv : ∀ x τ, TyOf c.tys x τ → HasVal.valueOfTy F (dv x) (.forAll [] τ))
include hinj hbt hpts hdv

/-- **The passive store is typed**: `c.inlStore F (ptStore c.nm pts dv)` holds a value of its
    type at every typed incarnation. -/
private theorem inlStore_tyEnv : TyEnv F c.nm c.tys (c.inlStore F (ptStore c.nm pts dv)) :=
  defStore_tyEnv hinj _ _ (c.fin_sInv hbt).2.2 (ptStore_tyEnv hinj hpts hdv)

/-- **Every inlined definition evaluates in the passive store** (the typing premise of
    `RPath.passive_claim`), to a value of its variable's type. -/
private theorem inlined_eval :
    ∀ p ∈ c.fin.inlined.toList,
      (Expression.eval F (c.inlStore F (ptStore c.nm pts dv)) p.2).isSome := fun p hp => by
  obtain ⟨-, -, τ, -, -, hpt⟩ := (c.fin_sInv hbt).2.2 p hp
  obtain ⟨v, hv, -⟩ := eval_pt (c.inlStore_tyEnv hinj hbt hpts hdv) hpt
  exact Option.isSome_iff_exists.2 ⟨v, hv⟩

/-- **Every condition of the passive CFG is Boolean in the passive store** (`CondBool` of every
    command of every block of `c.pcfg`). -/
private theorem pcfg_condBool :
    ∀ l, ∀ cmd ∈ cmdsOf c.pcfg.blockMap l,
      CondBool F (c.inlStore F (ptStore c.nm pts dv)) cmd := fun l cmd hcmd =>
  condBool_of_pt (c.inlStore_tyEnv hinj hbt hpts hdv) (c.pcfg_typed hinj hbt l cmd hcmd)

end PCtx

/-! ## Source runs keep stores typed -/

/-- A value of a type whose monomorphic type is `τ` is a value of `τ`. -/
theorem valueOfTy_mono {F : Expression.Factory} {v : Expression.Val} {ty : Expression.Ty}
    {τ : LMonoTy} (hτ : ty.toMonoType? = some τ) (h : HasVal.valueOfTy F v ty) :
    HasVal.valueOfTy F v (.forAll [] τ) :=
  ⟨h.1, (congrArg some (Option.some.inj (hτ.symm.trans h.2)) :)⟩

/-- **A typed command keeps the source store typed.** -/
theorem EvalCmdE.tyStore {F : Expression.Factory} {tys : TyMap Expression}
    {σs σs' : SemanticStore Expression} {cmd : Cmd Expression}
    {t : List (Imperative.Event Expression)} (h : EvalCmdE Expression F σs cmd σs' t)
    (hc : CmdSrc tys cmd) (hσ : TyStore F tys σs) : TyStore F tys σs' := by
  have hI : ∀ x ty v, tys.get? (toString x) = some ty → σs' x = some v →
      HasVal.valueOfTy F v ty → (∀ y, x ≠ y → σs' y = σs y) → TyStore F tys σs' := by
    intro x ty v hty hx hv hfr y τ w hy hw
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨ty', hty', hm, -⟩ := hy
      cases Option.some.inj (hty.symm.trans hty')
      exact valueOfTy_mono hm (Option.some.inj (hx.symm.trans hw) ▸ hv)
    · exact hσ y τ w hy (hfr y hxy ▸ hw)
  have hU : ∀ x v, σs' x = some v → HasVal.valueOfStoredTy (P := Expression) F σs x v →
      (∀ y, x ≠ y → σs' y = σs y) → TyStore F tys σs' := by
    intro x v hx hst hfr y τ w hy hw
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨prev, ty', hp, hpt, hvt⟩ := hst
      exact LawfulHasVal.valueOfTy_congr F prev w _ ty' (hσ x τ prev hy hp) hpt
        (Option.some.inj (hx.symm.trans hw) ▸ hvt)
    · exact hσ y τ w hy (hfr y hxy ▸ hw)
  cases cmd with
  | init x ty rhs md =>
    cases h with
    | eval_init _ hi hv _ =>
      obtain ⟨-, hx, hfr⟩ := hi
      exact hI x ty _ hc.1 hx hv hfr
    | eval_init_unconstrained hi hv _ =>
      obtain ⟨-, hx, hfr⟩ := hi
      exact hI x ty _ hc.1 hx hv hfr
  | set x rhs md =>
    cases h with
    | eval_set hev hu hst hvar =>
      rename_i x
      obtain ⟨-, hx, hfr⟩ := hu
      exact hU x _ hx hst hfr
    | eval_set_nondet hu hst hvar =>
      rename_i x _
      obtain ⟨-, hx, hfr⟩ := hu
      exact hU x _ hx hst hfr
  | assume => cases h; exact hσ
  | assert => cases h; exact hσ
  | check => cases h; exact hσ
  | cover => cases h; exact hσ

/-- **A run of typed commands keeps its points typed.** -/
theorem PRun.tyStore {F : Expression.Factory} {nm : Naming} {tys : TyMap Expression}
    {inline : Expression.Ty → Bool} {c : Nat} {m : IncMap Expression}
    {σs σs' : SemanticStore Expression} {cs : List (Cmd Expression)}
    {tr : List (Imperative.Event Expression)}
    {pts : List (IncMap Expression × SemanticStore Expression)}
    (h : PRun F nm tys inline c m σs cs σs' tr pts) (hc : ∀ cmd ∈ cs, CmdSrc tys cmd)
    (hσ : TyStore F tys σs) : TyStore F tys σs' ∧ ∀ p ∈ pts, TyStore F tys p.2 := by
  induction h with
  | nil => exact ⟨hσ, fun p hp => by simp only [List.mem_singleton] at hp; exact hp ▸ hσ⟩
  | cons he _ ih =>
    have h1 := EvalCmdE.tyStore he (hc _ List.mem_cons_self) hσ
    obtain ⟨h2, h3⟩ := ih (fun cmd hm => hc cmd (List.mem_cons_of_mem _ hm)) h1
    refine ⟨h2, fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hσ
    · exact h3 p hp

/-- **A source path through typed blocks keeps its points typed.** -/
theorem RPath.tyStore {c : PCtx} {F : Expression.Factory} {σ0 : SemanticStore Expression}
    {π : List String} {l : String} {σs : SemanticStore Expression}
    {tr : List (Imperative.Event Expression)}
    {pts : List (IncMap Expression × SemanticStore Expression)}
    (h : RPath c F σ0 π l σs tr pts) (hbt : BlocksSrc c.tys c.blocks) (hσ : TyStore F c.tys σ0) :
    TyStore F c.tys σs ∧ ∀ p ∈ pts, TyStore F c.tys p.2 := by
  induction h with
  | nil => exact ⟨hσ, nofun⟩
  | snoc _ hb hr _ ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨h3, h4⟩ := hr.tyStore (hbt _ _ hb) h1
    refine ⟨h3, fun p hp => ?_⟩
    rcases List.mem_append.1 hp with hp | hp
    · exact h2 p hp
    · exact h4 p hp

/-! ## The typing premises of the passive claim -/

/-- **Typed defaults exist**: given a value of each typed variable's type, a default for every
    variable that is a value, and a value of its type at every typed variable. -/
theorem exists_typed_dv (F : Expression.Factory) (tys : TyMap Expression)
    (hinh : ∀ x τ, TyOf tys x τ → ∃ v, HasVal.valueOfTy F v (.forAll [] τ)) :
    ∃ dv : Expression.Ident → Expression.Val, (∀ x, HasVal.value F (dv x)) ∧
      ∀ x τ, TyOf tys x τ → HasVal.valueOfTy F (dv x) (.forAll [] τ) := by
  classical
  refine ⟨fun x => if h : ∃ τ, TyOf tys x τ then (hinh x _ h.choose_spec).choose
    else HasBool.ttVal F, fun x => ?_, fun x τ hx => ?_⟩
  · dsimp only
    split
    · rename_i h
      exact LawfulHasVal.valueOfTy_isVal F _ _ (hinh x _ h.choose_spec).choose_spec
    · exact (HasBool.boolIsVal F).1
  · dsimp only
    split
    · rename_i h
      exact (h.choose_spec.det hx) ▸ (hinh x _ h.choose_spec).choose_spec
    · rename_i h
      exact absurd ⟨τ, hx⟩ h

section
variable (c : PCtx) {F : Expression.Factory}
  (hinj : ∀ (x : Expression.Ident) n y k,
    incarnate (P := Expression) c.nm x n = incarnate (P := Expression) c.nm y k → x = y ∧ n = k)
  (hbt : BlocksSrc c.tys c.blocks)
include hinj hbt

/-- **The passive store of a typed source path is typed**: for a
    source path through typed blocks from a typed store and a run of a prefix of the last block,
    the passive store `σ` read off their points (with typed defaults) holds a value of its type at
    every typed incarnation, every inlined definition evaluates in it, and every condition of
    the passive CFG is Boolean in it. -/
theorem RPath.typing {σ0 : SemanticStore Expression} {π : List String} {l : String}
    {σs : SemanticStore Expression} {tr : List (Imperative.Event Expression)}
    {pts : List (IncMap Expression × SemanticStore Expression)}
    (h : RPath c F σ0 π l σs tr pts) (hσ0 : TyStore F c.tys σ0) {bl : PBlock Expression}
    (hbl : c.blocks.get? l = some bl) {pre post : List (Cmd Expression)}
    (hsplit : bl.cmds = pre ++ post) {σs' : SemanticStore Expression}
    {evs : List (Imperative.Event Expression)}
    {pts2 : List (IncMap Expression × SemanticStore Expression)}
    (hr : PRun F c.nm c.tys c.inline (c.entryAt l).2.2.1 (c.entryAt l).1 σs pre σs' evs pts2)
    {dv : Expression.Ident → Expression.Val}
    (hdv : ∀ x τ, TyOf c.tys x τ → HasVal.valueOfTy F (dv x) (.forAll [] τ)) :
    let σ := c.inlStore F (ptStore c.nm (pts ++ pts2) dv)
    TyEnv F c.nm c.tys σ ∧ (∀ p ∈ c.fin.inlined.toList, (Expression.eval F σ p.2).isSome) ∧
      ∀ l', ∀ cmd ∈ cmdsOf c.pcfg.blockMap l', CondBool F σ cmd := by
  obtain ⟨h1, h2⟩ := h.tyStore hbt hσ0
  have hpts : ∀ p ∈ pts ++ pts2, TyStore F c.tys p.2 := fun p hp => by
    rcases List.mem_append.1 hp with hp | hp
    · exact h2 p hp
    · exact (hr.tyStore (fun cmd hm => hbt _ _ hbl cmd (hsplit ▸ List.mem_append_left _ hm))
        h1).2 p hp
  exact ⟨c.inlStore_tyEnv hinj hbt hpts hdv, c.inlined_eval hinj hbt hpts hdv,
    c.pcfg_condBool hinj hbt hpts hdv⟩

end

end
end Core.PassiveVC

/-! ## Typed source blocks

The source blocks of the passification of a converted Core CFG satisfying `CFGWellTypedN` are
typed (`CmdSrc`). -/

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Imperative.StructuredToPassiveCFG Lambda
public section

/-! ## Where the variable types come from -/

/-- A fold over commands whose step records only `init` types, at most once per name. -/
private theorem foldl_tys_gen (F : TyMap Expression → Cmd Expression → TyMap Expression)
    (h1 : ∀ acc c k ty, (F acc c).get? k = some ty →
      acc.get? k = some ty ∨ ∃ x rhs md, c = Cmd.init x ty rhs md ∧ toString x = k)
    (h2 : ∀ acc c k, (acc.get? k).isSome → ((F acc c).get? k).isSome)
    (h3 : ∀ acc x ty rhs md, ((F acc (Cmd.init x ty rhs md)).get? (toString x)).isSome) :
    ∀ (cs : List (Cmd Expression)) (acc : TyMap Expression),
      (∀ k ty, (cs.foldl F acc).get? k = some ty →
        acc.get? k = some ty ∨ ∃ x rhs md, Cmd.init x ty rhs md ∈ cs ∧ toString x = k) ∧
      (∀ k, (acc.get? k).isSome → ((cs.foldl F acc).get? k).isSome) ∧
      ∀ x ty rhs md, Cmd.init x ty rhs md ∈ cs → ((cs.foldl F acc).get? (toString x)).isSome
  | [], _ => ⟨fun _ _ h => .inl h, fun _ h => h, fun _ _ _ _ h => nomatch h⟩
  | c :: cs, acc => by
    obtain ⟨i1, i2, i3⟩ := foldl_tys_gen F h1 h2 h3 cs (F acc c)
    refine ⟨fun k ty h => ?_, fun k h => i2 k (h2 acc c k h), fun x ty rhs md h => ?_⟩
    · rcases i1 k ty h with h | ⟨x, rhs, md, hm, hk⟩
      · rcases h1 acc c k ty h with h | ⟨x, rhs, md, rfl, hk⟩
        · exact .inl h
        · exact .inr ⟨x, rhs, md, List.mem_cons_self, hk⟩
      · exact .inr ⟨x, rhs, md, List.mem_cons_of_mem _ hm, hk⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact i2 _ (h3 acc x ty rhs md)
      · exact i3 x ty rhs md h

/-- The fold over blocks of the command fold. -/
private theorem foldl_blocks_tys_gen (F : TyMap Expression → Cmd Expression → TyMap Expression)
    (O : TyMap Expression → String × PBlock Expression → TyMap Expression)
    (h1 : ∀ acc c k ty, (F acc c).get? k = some ty →
      acc.get? k = some ty ∨ ∃ x rhs md, c = Cmd.init x ty rhs md ∧ toString x = k)
    (h2 : ∀ acc c k, (acc.get? k).isSome → ((F acc c).get? k).isSome)
    (h3 : ∀ acc x ty rhs md, ((F acc (Cmd.init x ty rhs md)).get? (toString x)).isSome)
    (hO : ∀ acc lb, O acc lb = lb.2.cmds.foldl F acc) (L : List (String × PBlock Expression)) :
    (∀ k ty, (L.foldl O {}).get? k = some ty →
      ∃ lb ∈ L, ∃ x rhs md, Cmd.init x ty rhs md ∈ lb.2.cmds ∧ toString x = k) ∧
    ∀ lb ∈ L, ∀ x ty rhs md, Cmd.init x ty rhs md ∈ lb.2.cmds →
      ((L.foldl O {}).get? (toString x)).isSome := by
  suffices H : ∀ (L : List (String × PBlock Expression)) (acc : TyMap Expression),
      (∀ k ty, (L.foldl O acc).get? k = some ty → acc.get? k = some ty ∨
        ∃ lb ∈ L, ∃ x rhs md, Cmd.init x ty rhs md ∈ lb.2.cmds ∧ toString x = k) ∧
      (∀ k, (acc.get? k).isSome → ((L.foldl O acc).get? k).isSome) ∧
      ∀ lb ∈ L, ∀ x ty rhs md, Cmd.init x ty rhs md ∈ lb.2.cmds →
        ((L.foldl O acc).get? (toString x)).isSome by
    obtain ⟨g1, -, g3⟩ := H L {}
    exact ⟨fun k ty h => (g1 k ty h).resolve_left (by simp), g3⟩
  intro L
  induction L with
  | nil => exact fun acc => ⟨fun _ _ h => .inl h, fun _ h => h, fun _ h => nomatch h⟩
  | cons lb L ih =>
    intro acc
    obtain ⟨j1, j2, j3⟩ := foldl_tys_gen F h1 h2 h3 lb.2.cmds acc
    obtain ⟨i1, i2, i3⟩ := ih (O acc lb)
    rw [hO] at i1 i2 i3
    rw [List.foldl_cons, hO]
    refine ⟨fun k ty h => ?_, fun k h => i2 k (j2 k h), fun lb' hlb' x ty rhs md h => ?_⟩
    · rcases i1 k ty h with h | ⟨lb', hlb', hx⟩
      · rcases j1 k ty h with h | hx
        · exact .inl h
        · exact .inr ⟨lb, List.mem_cons_self, hx⟩
      · exact .inr ⟨lb', List.mem_cons_of_mem _ hlb', hx⟩
    · rcases List.mem_cons.1 hlb' with rfl | hlb'
      · exact i2 _ (j3 x ty rhs md h)
      · exact i3 lb' hlb' x ty rhs md h

/-- **The type `collectTypes` gives a variable is the type of one of its `init`s**, and every
    variable with an `init` gets one. -/
private theorem collectTypes_spec (q : PCFG Expression) :
    (∀ k ty, (collectTypes q).get? k = some ty →
      ∃ lb ∈ q.blocks, ∃ x rhs md, Cmd.init x ty rhs md ∈ lb.2.cmds ∧ toString x = k) ∧
    ∀ lb ∈ q.blocks, ∀ x ty rhs md, Cmd.init x ty rhs md ∈ lb.2.cmds →
      ((collectTypes q).get? (toString x)).isSome := by
  unfold collectTypes
  refine foldl_blocks_tys_gen _ _ (fun acc c k t h => ?_) (fun acc c k h => ?_)
    (fun acc x ty rhs md => ?_) (fun acc lb => rfl) q.blocks
  · cases c with
    | init x ty rhs md =>
      simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insertIfNew] at h ⊢
      split at h
      · cases h
        rename_i hc
        exact .inr ⟨x, rhs, md, rfl, by simpa using hc.1⟩
      · exact .inl h
    | _ => exact .inl h
  · cases c with
    | init x ty rhs md =>
      simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insertIfNew] at h ⊢
      split <;> simp_all
    | _ => exact h
  · simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insertIfNew]
    split
    · rfl
    · rename_i hc
      simp only [Std.HashMap.mem_iff_isSome_getElem?, not_and, Classical.not_not] at hc
      exact hc (by simp)

/-! ## Where the passive CFG's source commands come from -/

/-- **The commands of a converted CFG**: each is a command of a block of the source, or the
    `assume` of a branch guard or of its negation; and every command of the source is in some
    converted block. -/
theorem convert_cmds {g : DetCFG} {p' : PCFG Expression} (h : convert g = .ok p') :
    (∀ lb ∈ p'.blocks, ∀ c ∈ lb.2.cmds, (∃ lb0 ∈ g.blocks, CmdExt.cmd c ∈ lb0.2.cmds) ∨
      ∃ lb0 ∈ g.blocks, ∃ gd lt lf md, lb0.2.transfer = .condGoto gd lt lf md ∧
        (c = .assume "" gd .empty ∨ c = .assume "" (HasBoolOps.not (P := Expression) gd) .empty)) ∧
    ∀ lb0 ∈ g.blocks, ∀ c, CmdExt.cmd c ∈ lb0.2.cmds → ∃ lb ∈ p'.blocks, c ∈ lb.2.cmds := by
  obtain ⟨outs, hF, hpe⟩ := convert_pieces h
  refine ⟨fun lb hlb c hc => ?_, fun lb0 hlb0 c hc => ?_⟩
  · obtain ⟨i, hi, hx⟩ := mem_piece hF (hpe ▸ hlb)
    have hb0 : g.blocks[i] ∈ g.blocks := List.getElem_mem hi
    obtain ⟨cmds, hcm, ⟨tr, -, he⟩ | ⟨gd, lt, lf, md, tl, fl, ht, he⟩⟩ :=
      piece_cases (hF.2 i hi)
    · rw [he, List.mem_singleton] at hx
      subst hx
      refine .inl ⟨_, hb0, ?_⟩
      rw [cmdExtsToCmds_eq_map hcm]
      exact List.mem_map_of_mem hc
    · rw [he] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · refine .inl ⟨_, hb0, ?_⟩
        rw [cmdExtsToCmds_eq_map hcm]
        exact List.mem_map_of_mem hc
      · simp only [bridgeT, mkBlock, List.mem_singleton] at hc
        exact .inr ⟨_, hb0, gd, lt, lf, md, ht, .inl hc⟩
      · simp only [bridgeF, mkBlock, List.mem_singleton] at hc
        exact .inr ⟨_, hb0, gd, lt, lf, md, ht, .inr hc⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hlb0
    obtain ⟨cmds, hcm, ⟨tr, -, he⟩ | ⟨gd, lt, lf, md, tl, fl, -, he⟩⟩ :=
      piece_cases (hF.2 i hi)
    all_goals
      refine ⟨_, hpe ▸ piece_sub (hF.1 ▸ hi) (he ▸ List.mem_cons_self), ?_⟩
      rw [cmdExtsToCmds_eq_map hcm] at hc
      obtain ⟨c', hc', he'⟩ := List.mem_map.1 hc
      cases he'
      exact hc'

/-- **The commands of the split CFG**: each block has no commands or those of a block of the
    input, and every block of the input has its commands in a block of the split CFG. -/
theorem split_cmds {p : PCFG Expression} (hnd : (p.blocks.map (·.1)).Nodup) :
    (∀ lb ∈ (splitCriticalEdges p).blocks, ∀ c ∈ lb.2.cmds, ∃ lb0 ∈ p.blocks, c ∈ lb0.2.cmds) ∧
    ∀ lb0 ∈ p.blocks, ∀ c ∈ lb0.2.cmds, ∃ lb ∈ (splitCriticalEdges p).blocks, c ∈ lb.2.cmds := by
  obtain ⟨T, -, -, -, -, h5, h6⟩ := split_outerInv hnd
  refine ⟨fun lb hlb c hc => ?_, fun lb0 hlb0 c hc => ?_⟩
  · rcases h6 lb hlb with ⟨b, hb, hcm, -⟩ | ⟨-, -, -, t, -, he⟩
    · exact ⟨_, hb, hcm ▸ hc⟩
    · rw [he] at hc
      simp [mkBlock] at hc
  · obtain ⟨b', hb', hcm, -⟩ := h5 lb0 hlb0
    exact ⟨_, hb', hcm ▸ hc⟩

/-! ## A well-typed block, command by command -/

/-- A well-typed command of a block typed with one typing `Γ` that agrees with the block's
    declarations: its right-hand sides, conditions and annotations are typed under `Γ`, and its
    nondeterministic writes ground-typed for some name set. -/
@[expose] def CmdTyped (Γ : VarTyping Expression) (N : Expression.Ident → Prop) (c : Command) :
    Prop :=
  CmdExt.rhsTyped Expression.Typed Γ c ∧ CmdExt.condsTyped Expression.Typed c ∧
    Γ.annotates (CmdExt.typedReadVars c) ∧
    CmdExt.nondetGround (fun ty : Expression.Ty => ∃ τ, ty.toMonoType? = some τ ∧ τ.IsGround) N Γ c

/-- A typing that agrees with a command's declaration is unchanged by it. -/
private theorem extend_typedDefinedVars {Γ : VarTyping Expression} {c : Command}
    (h : ∀ x ty e md, c = .cmd (.init x ty e md) → Γ x = some ty) :
    Γ.extend (Stmt.typedDefinedVars (Stmt.cmd c)) = Γ := by
  funext y
  cases c with
  | cmd c =>
    cases c with
    | init x ty e md =>
      have hx := h x ty e md rfl
      simp only [VarTyping.extend, Stmt.typedDefinedVars, HasTypedVarsImp.typedDefinedVars,
        CmdExt.typedDefinedVars, Cmd.typedDefinedVars, List.find?_cons, List.find?_nil]
      by_cases hxy : x = y
      · subst hxy; simp [hx]
      · rw [beq_false_of_ne hxy]
    | _ => rfl
  | call => rfl

/-- Typing a snapshot read keeps the declaration, so a typing agreeing with it still agrees. -/
private theorem typeOldSnapshot_init {Γ : VarTyping Expression} {c : Command}
    (h : ∀ x ty e md, c = .cmd (.init x ty e md) → Γ x = some ty) :
    ∀ x ty e md, Command.typeOldSnapshot c = .cmd (.init x ty e md) → Γ x = some ty := by
  intro x ty e md he
  unfold Command.typeOldSnapshot at he
  split at he
  · split at he <;> (cases he; exact h _ _ _ _ rfl)
  · exact h x ty e md he

/-- A command annotating a bare read (`CmdAnn`) keeps the declaration, so a typing agreeing with
    it still agrees. -/
private theorem cmdAnn_keeps_init {Γ : VarTyping Expression} {c c' : Command} (ha : CmdAnn c c')
    (h : ∀ x ty e md, c = .cmd (.init x ty e md) → Γ x = some ty) :
    ∀ x ty e md, c' = .cmd (.init x ty e md) → Γ x = some ty := by
  intro x ty e md he
  rcases ha with rfl | ⟨y, τ, m, z, md', rfl, rfl⟩
  · exact h x ty e md he
  · cases he
    exact h _ _ _ _ rfl

/-- **A block well typed once its bare reads are annotated (`CmdAnn` by `f`), typed by one typing
    agreeing with its declarations**, has every annotated command well typed, for one name set. -/
private theorem wellTyped_cmds_ann {Γ : VarTyping Expression} {cs : List Command}
    {f : Command → Command} (hf : ∀ c ∈ cs, CmdAnn c (f c))
    (hinit : ∀ c ∈ cs, ∀ x ty e md, c = .cmd (.init x ty e md) → Γ x = some ty)
    (h : Statements.WellTyped Γ ((cs.map f).map Stmt.cmd)) :
    ∃ N, ∀ c ∈ cs, CmdTyped Γ N (f c) := by
  obtain ⟨⟨hr, hc, ha⟩, N, hn⟩ := h
  refine ⟨N, ?_⟩
  induction cs with
  | nil => exact nofun
  | cons c cs ih =>
    have hext := extend_typedDefinedVars
      (cmdAnn_keeps_init (hf c List.mem_cons_self) (hinit c List.mem_cons_self))
    simp only [List.map_cons, Block.rhsTyped, Block.condsTyped, Block.fvarTypesWellAnnotated,
      Block.nondetGround, hext] at hr hc ha hn
    intro c' hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact ⟨hr.1, hc.1, ha.1, hn.1⟩
    · exact ih (fun c h => hf c (List.mem_cons_of_mem _ h))
        (fun c h => hinit c (List.mem_cons_of_mem _ h)) hr.2 hc.2 ha.2 hn.2 c' hc'

/-- An annotation of a bare read of a command is a command of the shape `cmdSrc_of_typed`
    reads. -/
private theorem cmdAnn_cmd {c0 : Cmd Expression} {c : Command} (h : CmdAnn (.cmd c0) c) :
    ∃ c1, c = .cmd c1 ∧ (c1 = c0 ∨ ∃ y τ m x md,
      c0 = .init y (.forAll [] τ) (.det (.read m x none)) md ∧
      c1 = .init y (.forAll [] τ) (.det (.read m x (some τ))) md) := by
  rcases h with rfl | ⟨y, τ, m, x, md, he, rfl⟩
  · exact ⟨c0, rfl, .inl rfl⟩
  · cases he
    exact ⟨_, rfl, .inr ⟨y, τ, m, x, md, rfl, rfl⟩⟩


section
variable {tys : TyMap Expression} {Γ : VarTyping Expression}
  (hT1 : ∀ x ty, tys.get? (toString x) = some ty →
    Γ x = some ty ∧ ∃ τ, ty.toMonoType? = some τ ∧ τ.IsGround)
include hT1

/-- A variable with a type in `tys` that `Γ` gives the monomorphic type `τ` has type `τ` in
    `tys`. -/
private theorem tyOf_of {y : Expression.Ident} {ty : Expression.Ty} {τ : LMonoTy}
    (hy : tys.get? (toString y) = some ty) (hΓ : Γ y = some (.forAll [] τ)) : TyOf tys y τ := by
  obtain ⟨h1, τ', hτ', hg⟩ := hT1 y ty hy
  cases Option.some.inj (h1.symm.trans hΓ)
  cases Option.some.inj hτ'
  exact ⟨_, hy, rfl, hg⟩

/-- A typed expression whose annotations agree with `Γ`, reading variables with types in `tys`,
    is a typed source expression. -/
private theorem srcT_of {e : Expression.Expr} {ty : Expression.Ty} {τ : LMonoTy}
    (hT : Expression.Typed e ty) (hτ : ty.toMonoType? = some τ)
    (hann : Γ.annotates (HasFvars.getTypedFvars (P := Expression) e))
    (hr : ∀ y ∈ HasFvars.getFvars (P := Expression) e, ∃ ty, tys.get? (toString y) = some ty) :
    SrcT tys e τ := by
  obtain ⟨τ0, h0, hg, ha, hA⟩ := hT
  cases Option.some.inj (h0.symm.trans hτ)
  refine ⟨e, fun _ _ => rfl, ⟨_, rfl, hg, ha, hA⟩, fun y τ' hy => ?_⟩
  obtain ⟨ty', hty'⟩ := hr y (mem_getFvars_iff.2 ⟨_, hy⟩)
  exact tyOf_of hT1 hty' (hann _ _ (List.mem_filterMap.2 ⟨(y, some τ'), hy, rfl⟩))

/-- **A well-typed command is a typed source command**, its snapshot read typed or not, when
    the variables it reads and writes have types in `tys` and `tys` agrees with `Γ`. -/
private theorem cmdSrc_of_typed {N : Expression.Ident → Prop} {c0 c1 : Cmd Expression}
    (hc : CmdTyped Γ N (.cmd c1))
    (hrel : c1 = c0 ∨ ∃ y τ m x md, c0 = .init y (.forAll [] τ) (.det (.read m x none)) md ∧
      c1 = .init y (.forAll [] τ) (.det (.read m x (some τ))) md)
    (hinit : ∀ x ty e md, c0 = .init x ty e md → Γ x = some ty)
    (hr : ∀ y ∈ Cmd.getVars c0 ++ Cmd.modifiedVars c0 ++ Cmd.definedVars c0,
      ∃ ty, tys.get? (toString y) = some ty) :
    CmdSrc tys c0 := by
  obtain ⟨hrt, hct, hat, -⟩ := hc
  rcases hrel with rfl | ⟨y, τ, m, x, md, rfl, rfl⟩
  · have hrr : ∀ e, HasFvars.getFvars (P := Expression) e ⊆ Cmd.getVars c1 →
        ∀ y ∈ HasFvars.getFvars (P := Expression) e, ∃ ty, tys.get? (toString y) = some ty :=
      fun e he y hy => hr y (List.mem_append_left _ (List.mem_append_left _ (he hy)))
    cases c1 with
    | assume l e md =>
      exact srcT_of hT1 hct rfl hat (hrr e fun _ h => h)
    | assert l e md =>
      exact srcT_of hT1 hct rfl hat (hrr e fun _ h => h)
    | check l e md =>
      exact srcT_of hT1 hct rfl hat (hrr e fun _ h => h)
    | cover l e md =>
      exact srcT_of hT1 hct rfl hat (hrr e fun _ h => h)
    | init x ty rhs md =>
      obtain ⟨ty0, h0⟩ := hr x (by simp [Cmd.definedVars])
      obtain ⟨hΓ, τ, hτ, hg⟩ := hT1 x ty0 h0
      cases Option.some.inj (hΓ.symm.trans (hinit x ty rhs md rfl))
      refine ⟨h0, τ, ⟨_, h0, hτ, hg⟩, fun e he => ?_⟩
      subst he
      exact srcT_of hT1 hrt hτ hat (hrr e fun _ h => h)
    | set x rhs md =>
      obtain ⟨ty0, h0⟩ := hr x (by simp [Cmd.modifiedVars])
      obtain ⟨hΓ, τ, hτ, hg⟩ := hT1 x ty0 h0
      refine ⟨τ, ⟨_, h0, hτ, hg⟩, fun e he => ?_⟩
      subst he
      obtain ⟨T, hT, hTe⟩ := hrt x (by simp)
      cases Option.some.inj (hΓ.symm.trans hT)
      exact srcT_of hT1 hTe hτ hat (hrr e fun _ h => h)
  · obtain ⟨ty0, h0⟩ := hr y (by simp [Cmd.definedVars])
    obtain ⟨hΓ, τ', hτ', hg⟩ := hT1 y ty0 h0
    cases Option.some.inj (hΓ.symm.trans (hinit _ _ _ _ rfl))
    cases Option.some.inj hτ'
    refine ⟨h0, τ, ⟨_, h0, rfl, hg⟩, fun e he => ?_⟩
    cases he
    obtain ⟨tyx, hx⟩ := hr x (by simp [Cmd.getVars, ExprOrNondet.getVars, HasFvars.getFvars,
      ])
    refine ⟨.read m x (some τ), fun _ _ => ?_, hrt, fun z τz hz => ?_⟩
    · simp [renameExpr, HasSubstFvar.substFvars, LExpr.substFvars, substAux_read_l, HasFvars.getFvars, Map.find?, Map.isEmpty]
    simp only [Lambda.LExpr.freeVars_read_identifier, List.mem_singleton, Prod.mk.injEq, Option.some.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    exact tyOf_of hT1 hx (hat _ _ (by simp [CmdExt.typedReadVars, Cmd.getTypedVars,
      ExprOrNondet.getTypedVars, HasFvars.getTypedFvars, Expression.typedFvars]))

end

/-- Typing snapshot reads changes a command only by annotating the read of an `old` snapshot's
    `init`. -/
private theorem typeOldSnapshot_rel (c0 : Cmd Expression) :
    ∃ c1, Command.typeOldSnapshot (.cmd c0) = .cmd c1 ∧ (c1 = c0 ∨ ∃ y τ m x md,
      c0 = .init y (.forAll [] τ) (.det (.read m x none)) md ∧
      c1 = .init y (.forAll [] τ) (.det (.read m x (some τ))) md) := by
  unfold Command.typeOldSnapshot
  split
  · rename_i y τ m x md heq
    cases heq
    split
    · exact ⟨_, rfl, .inr ⟨y, τ, m, x, md, rfl, rfl⟩⟩
    · exact ⟨_, rfl, .inl rfl⟩
  · exact ⟨c0, rfl, .inl rfl⟩

/-- Negating a Boolean keeps it Boolean, with no new free variable. -/
private theorem typed_not {gd : Expression.Expr} (hg : Expression.Typed gd HasBool.boolTy) :
    Expression.Typed (HasBoolOps.not (P := Expression) gd) HasBool.boolTy ∧
      ∀ p ∈ LExpr.freeVars (HasBoolOps.not (P := Expression) gd), p ∈ LExpr.freeVars gd := by
  have key : (∃ m b, gd = .const m (.boolConst b) ∧
      HasBoolOps.not (P := Expression) gd = .const m (.boolConst (!b))) ∨
      HasBoolOps.not (P := Expression) gd =
        .app coreLoc (Lambda.boolNotFunc (T := CoreLParams)).opExpr gd := by
    cases gd with
    | const m c => cases c <;> first | exact .inl ⟨_, _, rfl, rfl⟩ | exact .inr rfl
    | _ => exact .inr rfl
  have hop : ∃ m, (Lambda.boolNotFunc (T := CoreLParams)).opExpr =
      .op m (Lambda.boolNotFunc (T := CoreLParams)).name (some (.arrow .bool .bool)) := ⟨_, rfl⟩
  obtain ⟨τ, hτ, hgr, ha, hA⟩ := hg
  cases hτ
  rcases key with ⟨m, b, rfl, he⟩ | he
  · rw [he]
    exact ⟨⟨_, rfl, hgr, fun _ _ h => by simp [] at h, .const rfl⟩,
      fun _ h => by simp [] at h⟩
  · obtain ⟨m, hm⟩ := hop
    rw [he, hm]
    refine ⟨⟨_, rfl, hgr, fun x τ? h => ?_, .app .op hA⟩, fun p h => ?_⟩
    · simp only [Lambda.LExpr.freeVars_op, Lambda.LExpr.freeVars_app, List.nil_append] at h
      exact ha x τ? h
    · simpa [] using h

/-- **The assumptions of a branch's bridges are typed source commands.** -/
private theorem cmdSrc_bridge {tys : TyMap Expression} {Γ : VarTyping Expression}
    (hT1 : ∀ x ty, tys.get? (toString x) = some ty →
      Γ x = some ty ∧ ∃ τ, ty.toMonoType? = some τ ∧ τ.IsGround)
    {gd : Expression.Expr} (hg : Expression.Typed gd HasBool.boolTy)
    (hann : ∀ x τ, (x, some τ) ∈ LExpr.freeVars gd → Γ x = some (.forAll [] τ))
    (hr : ∀ y ∈ HasFvars.getFvars (P := Expression) gd, ∃ ty, tys.get? (toString y) = some ty) :
    CmdSrc tys (.assume "" gd .empty) ∧
      CmdSrc tys (.assume "" (HasBoolOps.not (P := Expression) gd) .empty) := by
  have hat : ∀ e, (∀ x τ, (x, some τ) ∈ LExpr.freeVars e → Γ x = some (.forAll [] τ)) →
      Γ.annotates (HasFvars.getTypedFvars (P := Expression) e) := fun e h x ty hx => by
    obtain ⟨⟨y, τ?⟩, hy, he⟩ := List.mem_filterMap.1 hx
    cases τ? with
    | none => cases he
    | some τ =>
      cases he
      exact h _ τ hy
  obtain ⟨hn, hsub⟩ := typed_not hg
  refine ⟨srcT_of hT1 hg rfl (hat gd hann) hr, srcT_of hT1 hn rfl
    (hat _ fun x τ h => hann x τ (hsub _ h)) fun y hy => ?_⟩
  obtain ⟨ty, hy⟩ := mem_getFvars_iff.1 hy
  exact hr y (mem_getFvars_iff.2 ⟨ty, hsub _ hy⟩)

/-- **The assumptions of a branch on a bare Boolean variable are typed source commands**:
    for an unannotated variable that `Γ` types `bool` and `tys` types, the assumption of it and
    of its negation. -/
private theorem cmdSrc_bridge_var {tys : TyMap Expression} {Γ : VarTyping Expression}
    (hT1 : ∀ x ty, tys.get? (toString x) = some ty →
      Γ x = some ty ∧ ∃ τ, ty.toMonoType? = some τ ∧ τ.IsGround)
    {m : ExpressionMetadata} {x : Expression.Ident}
    (hΓ : Γ x = some HasBool.boolTy)
    (hr : ∃ ty, tys.get? (toString x) = some ty) :
    CmdSrc tys (.assume "" (.read m x none) .empty) ∧
      CmdSrc tys (.assume "" (HasBoolOps.not (P := Expression) (.read m x none)) .empty) := by
  obtain ⟨ty, hty⟩ := hr
  have hx : TyOf tys x .bool := tyOf_of hT1 hty hΓ
  obtain ⟨ty', hty', hm, hg⟩ := hx
  have hb : ty' = HasBool.boolTy := Option.some.inj (((hT1 x ty' hty').1).symm.trans hΓ)
  subst hb
  have hT : Expression.Typed (.read m x (some .bool)) HasBool.boolTy :=
    ⟨.bool, hm, hg, fun y τ? h => by
      simp only [Lambda.LExpr.freeVars_read_identifier, List.mem_singleton, Prod.mk.injEq] at h
      exact ⟨_, h.2, hg⟩, .read (fun c hc => by simp at hc)⟩
  have h1 : ∀ nm m', renameExpr nm tys m' (.read m x none) =
      renameExpr nm tys m' (.read m x (some .bool)) := fun nm m' => by
    simp [renameExpr, HasFvars.getFvars, HasSubstFvar.substFvars, LExpr.substFvars, substAux_read_l,
      Map.isEmpty, Map.find?]
  obtain ⟨hn, hsub⟩ := typed_not hT
  have h2 : ∀ nm m', renameExpr nm tys m' (HasBoolOps.not (P := Expression) (.read m x none)) =
      renameExpr nm tys m' (HasBoolOps.not (P := Expression) (.read m x (some .bool))) :=
    fun nm m' => by
      obtain ⟨mo, hmo⟩ : ∃ mo, (Lambda.boolNotFunc (T := CoreLParams)).opExpr =
          .op mo (Lambda.boolNotFunc (T := CoreLParams)).name (some (.arrow .bool .bool)) :=
        ⟨_, rfl⟩
      simp [hmo, renameExpr, HasFvars.getFvars, HasSubstFvar.substFvars, LExpr.substFvars, substAux_read_l, substAux_op_l, substAux_app_l,
        Map.isEmpty, Map.find?,
        HasBoolOps.not]
  refine ⟨⟨_, h1, hT, fun y τ' hy => ?_⟩, ⟨_, h2, hn, fun y τ' hy => ?_⟩⟩
  · simp only [Lambda.LExpr.freeVars_read_identifier, List.mem_singleton, Prod.mk.injEq, Option.some.injEq] at hy
    obtain ⟨rfl, rfl⟩ := hy
    exact ⟨_, hty', hm, hg⟩
  · have hy' := hsub _ hy
    simp only [Lambda.LExpr.freeVars_read_identifier, List.mem_singleton, Prod.mk.injEq, Option.some.injEq] at hy'
    obtain ⟨rfl, rfl⟩ := hy'
    exact ⟨_, hty', hm, hg⟩

/-- A well-typed `init` declares a ground monomorphic type. -/
private theorem cmdTyped_init_ground {Γ : VarTyping Expression} {N : Expression.Ident → Prop}
    {x : Expression.Ident} {ty : Expression.Ty} {rhs : ExprOrNondet Expression}
    {md : MetaData Expression} (h : CmdTyped Γ N (.cmd (.init x ty rhs md))) :
    ∃ τ, ty.toMonoType? = some τ ∧ τ.IsGround := by
  obtain ⟨hr, -, -, hn⟩ := h
  cases rhs with
  | det e =>
    obtain ⟨τ, hτ, hg, -⟩ := hr
    exact ⟨τ, hτ, hg⟩
  | nondet => exact hn.2 (hn.1 trivial)

/-- A variable a CFG defines has an `init` in one of its blocks. -/
private theorem mem_definedVars {g : DetCFG} {y : Expression.Ident}
    (h : y ∈ HasVarsImp.definedVars (P := Expression) g false) :
    ∃ lb0 ∈ g.blocks, ∃ ty rhs md, CmdExt.cmd (.init y ty rhs md) ∈ lb0.2.cmds := by
  simp only [HasVarsImp.definedVars, List.mem_flatMap] at h
  obtain ⟨lb0, hlb0, c, hc, hy⟩ := h
  cases c with
  | cmd c =>
    cases c with
    | init x ty rhs md =>
      simp only [CmdExt.definedVars, Cmd.definedVars, List.mem_singleton] at hy
      subst hy
      exact ⟨lb0, hlb0, ty, rhs, md, hc⟩
    | _ => simp [CmdExt.definedVars, Cmd.definedVars] at hy
  | call => simp [CmdExt.definedVars] at hy

/-- **The source blocks of the passification of a converted, well-typed CFG are typed**, and
    every typed variable is defined by the CFG at a type of its `init`s: when the CFG `g`
    converts to `p'` (labels distinct), is well typed under `Γ` with bare Boolean guards allowed
    (`CFGWellTypedN`), and every
    variable it reads or writes is one it defines (`CFGPre`'s first conjunct). -/
theorem ofSplit_blocksSrc {g : DetCFG} {p' : PCFG Expression} (hconv : convert g = .ok p')
    (hnd : (p'.blocks.map (·.1)).Nodup) {Γ : VarTyping Expression} (hty : CFGWellTypedN Γ g)
    (hrd : ∀ x ∈ HasVarsImp.modifiedVars (P := Expression) g ++
      HasVarsImp.readVars (P := Expression) g, x ∈ HasVarsImp.definedVars (P := Expression) g false)
    (inline : Expression.Ty → Bool) (sameDef : Expression.Expr → Expression.Expr → Bool)
    (dbu : Bool) (nm : Naming) :
    BlocksSrc (PCtx.ofSplit p' inline sameDef dbu nm).tys
      (PCtx.ofSplit p' inline sameDef dbu nm).blocks ∧
    ∀ x τ, TyOf (PCtx.ofSplit p' inline sameDef dbu nm).tys x τ →
      x ∈ HasVarsImp.definedVars (P := Expression) g false ∧
      ∃ ty ∈ DetCFG.initTypes g, ty.toMonoType? = some τ := by
  have htys : (PCtx.ofSplit p' inline sameDef dbu nm).tys =
    collectTypes (splitCriticalEdges p') := rfl
  have hbl : (PCtx.ofSplit p' inline sameDef dbu nm).blocks =
    (splitCriticalEdges p').blockMap := rfl
  rw [htys, hbl]
  generalize hq : splitCriticalEdges p' = q at *
  obtain ⟨cv1, cv2⟩ := convert_cmds hconv
  obtain ⟨sp1, sp2⟩ := split_cmds hnd
  rw [hq] at sp1 sp2
  obtain ⟨ct1, ct2⟩ := collectTypes_spec q
  have hI : ∀ k ty, (collectTypes q).get? k = some ty → ∃ lb0 ∈ g.blocks, ∃ x rhs md,
      CmdExt.cmd (.init x ty rhs md) ∈ lb0.2.cmds ∧ toString x = k := by
    intro k ty h
    obtain ⟨lb, hlb, x, rhs, md, hm, hk⟩ := ct1 k ty h
    obtain ⟨lb1, hlb1, hm1⟩ := sp1 lb hlb _ hm
    rcases cv1 lb1 hlb1 _ hm1 with ⟨lb0, hlb0, hm0⟩ | ⟨_, _, _, _, _, _, _, he | he⟩
    · exact ⟨lb0, hlb0, x, rhs, md, hm0, hk⟩
    · cases he
    · cases he
  have hII : ∀ lb0 ∈ g.blocks, ∀ x ty rhs md, CmdExt.cmd (.init x ty rhs md) ∈ lb0.2.cmds →
      ∃ ty', (collectTypes q).get? (toString x) = some ty' := by
    intro lb0 hlb0 x ty rhs md hm
    obtain ⟨lb1, hlb1, hm1⟩ := cv2 lb0 hlb0 _ hm
    obtain ⟨lb, hlb, hm2⟩ := sp2 lb1 hlb1 _ hm1
    exact Option.isSome_iff_exists.1 (ct2 lb hlb x ty rhs md hm2)
  have hdef : ∀ y ∈ HasVarsImp.definedVars (P := Expression) g false,
      ∃ ty', (collectTypes q).get? (toString y) = some ty' := fun y hy => by
    obtain ⟨lb0, hlb0, ty, rhs, md, hm⟩ := mem_definedVars hy
    exact hII lb0 hlb0 y ty rhs md hm
  have hwt : ∀ lb0 ∈ g.blocks, ∃ f : Command → Command, (∀ c ∈ lb0.2.cmds, CmdAnn c (f c)) ∧
      ∃ N, ∀ c ∈ lb0.2.cmds, CmdTyped Γ N (f c) := fun lb0 hlb0 => by
    obtain ⟨⟨f, hf, hw⟩, hin, -⟩ := hty lb0 hlb0
    exact ⟨f, hf, wellTyped_cmds_ann hf hin hw⟩
  have hT1 : ∀ x ty, (collectTypes q).get? (toString x) = some ty →
      Γ x = some ty ∧ ∃ τ, ty.toMonoType? = some τ ∧ τ.IsGround := by
    intro x ty h
    obtain ⟨lb0, hlb0, x', rhs, md, hm, hk⟩ := hI _ ty h
    cases toString_ident_inj hk
    refine ⟨(hty lb0 hlb0).2.1 _ hm x ty rhs md rfl, ?_⟩
    obtain ⟨f, hf, N, hN⟩ := hwt lb0 hlb0
    obtain ⟨c1, he, hrel⟩ := cmdAnn_cmd (hf _ hm)
    have h1 := hN _ hm
    rw [he] at h1
    rcases hrel with rfl | ⟨y, τ, m, z, md', hc0, rfl⟩
    · exact cmdTyped_init_ground h1
    · cases hc0
      exact cmdTyped_init_ground h1
  have hreads : ∀ lb0 ∈ g.blocks, ∀ c0, CmdExt.cmd c0 ∈ lb0.2.cmds →
      ∀ y ∈ Cmd.getVars c0 ++ Cmd.modifiedVars c0 ++ Cmd.definedVars c0,
        ∃ ty, (collectTypes q).get? (toString y) = some ty := by
    intro lb0 hlb0 c0 hc0 y hy
    rcases List.mem_append.1 hy with hy | hy
    · rcases List.mem_append.1 hy with hy | hy
      · refine hdef y (hrd y (List.mem_append_right _ ?_))
        simp only [HasVarsImp.readVars, List.mem_flatMap, List.mem_append]
        exact ⟨lb0, hlb0, .inl (.inl ⟨_, hc0, hy⟩)⟩
      · refine hdef y (hrd y (List.mem_append_left _ ?_))
        simp only [HasVarsImp.modifiedVars, List.mem_flatMap]
        exact ⟨lb0, hlb0, _, hc0, hy⟩
    · refine hdef y ?_
      simp only [HasVarsImp.definedVars, List.mem_flatMap]
      exact ⟨lb0, hlb0, _, hc0, hy⟩
  refine ⟨fun l b hb cmd hcmd => ?_, fun x τ hx => ?_⟩
  · obtain ⟨lb1, hlb1, hm1⟩ := sp1 _ (blockMap_get hb) _ hcmd
    rcases cv1 lb1 hlb1 _ hm1 with ⟨lb0, hlb0, hm0⟩ |
      ⟨lb0, hlb0, gd, lt, lf, md, ht, he | he⟩
    · obtain ⟨f, hf, N, hN⟩ := hwt lb0 hlb0
      obtain ⟨c1, he, hrel⟩ := cmdAnn_cmd (hf _ hm0)
      have h1 := hN _ hm0
      rw [he] at h1
      exact cmdSrc_of_typed hT1 h1 hrel
        (fun x ty e md h => (hty lb0 hlb0).2.1 _ hm0 x ty e md (h ▸ rfl))
        (hreads lb0 hlb0 cmd hm0)
    all_goals
      subst he
      have hgr : ∀ y ∈ HasFvars.getFvars (P := Expression) gd,
          ∃ ty, (collectTypes q).get? (toString y) = some ty := fun y hy => by
        refine hdef y (hrd y (List.mem_append_right _ ?_))
        simp only [HasVarsImp.readVars, List.mem_flatMap, List.mem_append]
        exact ⟨lb0, hlb0, .inl (.inr (by rw [ht]; exact hy))⟩
      rcases (hty lb0 hlb0).2.2 gd lt lf md ht with ⟨hg, hgann⟩ | ⟨m, x, rfl, hΓ⟩
    · exact (cmdSrc_bridge hT1 hg hgann hgr).1
    · exact (cmdSrc_bridge_var hT1 hΓ (hgr x (by simp [HasFvars.getFvars,
        ]))).1
    · exact (cmdSrc_bridge hT1 hg hgann hgr).2
    · exact (cmdSrc_bridge_var hT1 hΓ (hgr x (by simp [HasFvars.getFvars,
        ]))).2
  · obtain ⟨ty, hty', hm, -⟩ := hx
    obtain ⟨lb0, hlb0, x', rhs, md, hm0, hk⟩ := hI _ ty hty'
    cases toString_ident_inj hk
    refine ⟨?_, ty, ?_, hm⟩
    · simp only [HasVarsImp.definedVars, List.mem_flatMap]
      exact ⟨lb0, hlb0, _, hm0, by simp [CmdExt.definedVars, Cmd.definedVars]⟩
    · simp only [DetCFG.initTypes, List.mem_flatMap]
      exact ⟨lb0, hlb0, _, hm0, by simp [HasInitTypesImp.initTypes, CmdExt.initTypes,
        Cmd.initTypes]⟩

end
end Core.PassiveVC
