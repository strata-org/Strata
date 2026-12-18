/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.Location
public import Strata.Languages.Cortex.LocationSem
public import Strata.DL.Imperative.BasicBlock
public import Strata.DL.Imperative.CmdCallFormals
public import Strata.Languages.Core.DDMTransform.FormatCore

namespace Cortex

public section

open Imperative

/-- The variable a location writes in the program text: the variable itself, or the implicit
heap for a field or an element. An time binder, which is not written, has the heap too. -/
@[expose] def Location.identOf : Location → Core.CoreIdent
  | .var x => x
  | .field _ _ => heapIdent
  | .elem _ _ => heapIdent
  | .stateAt _ _ => heapIdent

/-- The variables a location assigns: its variable; a field or an element assigns no variable, the
heap being no variable of the program. -/
@[expose] def Location.assigned : Location → List Core.CoreIdent
  | .var x => [x]
  | _ => []

/-- The variable a location is, if it is one. -/
@[expose] def Location.toIdent? : Location → Option Core.CoreIdent
  | .var x => some x
  | _ => none

/-- The variables read by the receiver, the array and the index of a location, and by the
expression of a time binder. -/
@[expose] def Location.locFvars : Location → List Core.CoreIdent
  | .var _ => []
  | .field r _ => LocExpr.fvs r
  | .elem a i => LocExpr.fvs a ++ LocExpr.fvs i
  | .stateAt e _ => LocExpr.fvs e

/-- Cortex's expression language: Core's, with expressions that read locations. A command
    writes a location, and a location that is not a variable is written in the heap of the
    state (`Cortex.EvalCState`). Evaluation is the generic denotation (`Lambda.LExpr.denoteEval`)
    over the store, a field being read from the heap the store binds to the heap variable; for the
    expressions that read only variables it is Core's (`CortexExpression.eval_ofCore`). -/
abbrev CortexExpression : PureExpr :=
  { Ident := Core.CoreIdent
    EqIdent := inferInstanceAs (DecidableEq (Lambda.Identifier Unit))
    Location := Location
    ofIdent := Location.var
    toIdent? := Location.toIdent?
    renameLoc := Location.mapVars
    locFvars := Location.locFvars
    locFvars_renameLoc := by
      intro f l
      cases l with
      | var _ => rfl
      | field r _ => exact LocExpr.fvs_mapVars f r
      | elem a i =>
        simp [Location.mapVars, Location.locFvars, LocExpr.fvs_mapVars f a, LocExpr.fvs_mapVars f i]
      | stateAt e _ => exact LocExpr.fvs_mapVars f e
    ofIdent_of_toIdent? := by
      intro l x h
      cases l with
      | var y => exact congrArg Location.var (Option.some.inj h).symm ▸ rfl
      | field => cases h
      | elem => cases h
      | stateAt => cases h
    toIdent?_renameLoc := by
      intro f l
      cases l <;> rfl
    EqLocation := inferInstance
    Expr := LocExpr
    Ty := Lambda.LTy
    ExprMetadata := Core.ExpressionMetadata
    TyEnv := @Lambda.TEnv Unit inferInstance inferInstance
    TyContext := @Lambda.LContext ⟨Core.ExpressionMetadata, Unit⟩
    Factory := Lambda.ModeledFactory Core.CoreLParams
    Val := Lambda.SemValue
    eval := fun F σ e => Lambda.LExpr.denoteEval F σ e }

/-- Cortex evaluates the Cortex expression of a Core expression as Core evaluates it. -/
theorem CortexExpression.eval_ofCore (F : Lambda.ModeledFactory Core.CoreLParams)
    (σ : Lambda.Identifier Unit → Option Lambda.SemValue) (c : Core.CoreExpr) :
    CortexExpression.eval F σ (LocExpr.ofCore c) = Core.Expression.eval F σ c :=
  LocExpr.denoteEval_ofCore F σ c

/-- Cortex evaluates an expression that reads only variables as Core evaluates it. -/
theorem CortexExpression.eval_of_toCore? (F : Lambda.ModeledFactory Core.CoreLParams)
    (σ : Lambda.Identifier Unit → Option Lambda.SemValue) {e : LocExpr} {c : Core.CoreExpr}
    (h : LocExpr.toCore? e = some c) :
    CortexExpression.eval F σ e = Core.Expression.eval F σ c := by
  obtain rfl := LocExpr.ofCore_of_toCore? e c h
  exact CortexExpression.eval_ofCore F σ c

instance : Inhabited CortexExpression.Expr where
  default := .const Core.coreLoc (.intConst 0)

instance : DecidableEq CortexExpression.Expr := inferInstanceAs (DecidableEq LocExpr)

instance : DecidableEq CortexExpression.Ident := inferInstanceAs (DecidableEq Core.CoreIdent)

instance (priority := high) instToFormatLocExpr : Std.ToFormat LocExpr where
  format e := match LocExpr.toCore? e with
    | some c => Std.format c
    | none => (Lambda.LExpr.instToFormatLExpr Core.CoreLParams.mono Location).format e

instance : Std.ToFormat CortexExpression.Expr := inferInstanceAs (Std.ToFormat LocExpr)

instance : Std.ToFormat CortexExpression.Ty := inferInstanceAs (Std.ToFormat Lambda.LTy)

instance : Repr CortexExpression.Ident := inferInstanceAs (Repr Core.CoreIdent)

instance : Repr CortexExpression.Expr := inferInstanceAs (Repr LocExpr)

instance : HasOldIdent CortexExpression where
  mkOld g := Core.CoreIdent.mkOld g.name

instance : HasFvar CortexExpression where
  mkFvar x := .read Core.coreLoc (.var x) none
  mkTypedFvar x ty := .read Core.coreLoc (.var x) ty.toMonoType?
  getFvar
  | .read _ (.var x) _ => some x
  | _ => none

instance : HasFvars CortexExpression where
  getFvars := LocExpr.fvs
  getTypedFvars e := (Lambda.LExpr.freeVars (I := Unit) e).filterMap fun (x, τ?) =>
    τ?.map fun τ => (x, .forAll [] τ)

instance : HasOps CortexExpression where
  getOps := LocExpr.ops

instance : HasIdent CortexExpression where
  ident s := ⟨s, ()⟩

instance : HasSubstFvar CortexExpression where
  substFvar := Lambda.LExpr.substFvar (I := Unit)
  substFvars := Lambda.LExpr.substFvars (I := Unit)
  renameFvars e l := LocExpr.mapVars (Imperative.renameLookup (P := CortexExpression) l) e

instance : HasVal CortexExpression where
  value := fun f v => v.tc = f.model.tcInterp
  valueOfTy := fun f v ty => v.tc = f.model.tcInterp ∧ ty.toMonoType? = some v.sort.toMonoTy

instance : HasBool CortexExpression where
  tt := .const Core.valueLoc (.boolConst Bool.true)
  ff := .const Core.valueLoc (.boolConst Bool.false)
  tt_is_not_ff := by intro h; cases h
  boolTy := .forAll [] (.tcons "bool" [])
  ttVal f := Lambda.SemValue.ofBool f.model.tcInterp Bool.true
  ffVal f := Lambda.SemValue.ofBool f.model.tcInterp Bool.false
  ttVal_ne_ffVal _ h := by cases Lambda.SemValue.ofBool_injective h
  boolIsValOfTy := fun _ => ⟨⟨rfl, Core.boolTy_toMonoType⟩, ⟨rfl, Core.boolTy_toMonoType⟩⟩

/-- Negation, which keeps the location of a literal it negates. -/
@[expose] def LocExpr.not (e : LocExpr) : LocExpr :=
  match e with
  | .const m (.boolConst b) => .const m (.boolConst (!b))
  | _ => .app Core.coreLoc (LocExpr.ofCore (Lambda.boolNotFunc (T := Core.CoreLParams)).opExpr) e

instance : HasBoolOps CortexExpression where
  not := LocExpr.not
  and e1 e2 := .app Core.coreLoc (.app Core.coreLoc
    (LocExpr.ofCore (Lambda.boolAndFunc (T := Core.CoreLParams)).opExpr) e1) e2
  or e1 e2 := .app Core.coreLoc (.app Core.coreLoc
    (LocExpr.ofCore (Lambda.boolOrFunc (T := Core.CoreLParams)).opExpr) e1) e2
  imp e1 e2 := .app Core.coreLoc (.app Core.coreLoc
    (LocExpr.ofCore (Lambda.boolImpliesFunc (T := Core.CoreLParams)).opExpr) e1) e2

/-- The Core expression of a Cortex expression, or an error when it reads a field or an element. -/
@[expose] def LocExpr.toCore (e : LocExpr) : Except String Core.CoreExpr :=
  match LocExpr.toCore? e with
  | some c => .ok c
  | none => .error "a field or element read reached the translation to Core"

/-- The metadata of a Cortex command as Core metadata; an expression value that reads a field
    or an element becomes a message. -/
@[expose] def MetaData.toCore (md : MetaData CortexExpression) : MetaData Core.Expression :=
  md.map fun e =>
    { fld := match e.fld with
        | .var v => .var v
        | .label l => .label l
      value := match e.value with
        | .expr x => match LocExpr.toCore? x with
          | some c => .expr c
          | none => .msg ""
        | .msg m => .msg m
        | .switch b => .switch b
        | .provenance p => .provenance p
        | .generatedBy g => .generatedBy g }

/-- The metadata of a Core command as Cortex metadata. -/
@[expose] def MetaData.ofCore (md : MetaData Core.Expression) : MetaData CortexExpression :=
  md.map fun e =>
    { fld := match e.fld with
        | .var v => .var v
        | .label l => .label l
      value := match e.value with
        | .expr x => .expr (LocExpr.ofCore x)
        | .msg m => .msg m
        | .switch b => .switch b
        | .provenance p => .provenance p
        | .generatedBy g => .generatedBy g }

/-- The right-hand side of a Core command as Cortex's. -/
@[expose] def ExprOrNondet.ofCore : ExprOrNondet Core.Expression → ExprOrNondet CortexExpression
  | .det e => .det (LocExpr.ofCore e)
  | .nondet => .nondet

/-- The right-hand side of a Cortex command as Core's. -/
@[expose] def ExprOrNondet.toCore : ExprOrNondet CortexExpression → Except String (ExprOrNondet Core.Expression)
  | .det e => (fun c => .det c) <$> LocExpr.toCore e
  | .nondet => .ok .nondet

/-- A Core command as a Cortex command. -/
@[expose] def Cmd.ofCore : Cmd Core.Expression → Cmd CortexExpression
  | .init x ty e md => .init x ty (ExprOrNondet.ofCore e) (MetaData.ofCore md)
  | .set x e md => .set (.var x) (ExprOrNondet.ofCore e) (MetaData.ofCore md)
  | .assert l b md => .assert l (LocExpr.ofCore b) (MetaData.ofCore md)
  | .check l b md => .check l (LocExpr.ofCore b) (MetaData.ofCore md)
  | .assume l b md => .assume l (LocExpr.ofCore b) (MetaData.ofCore md)
  | .cover l b md => .cover l (LocExpr.ofCore b) (MetaData.ofCore md)

/-- A Cortex command as a Core command, or an error when it writes or reads a field or an
    element. -/
@[expose] def Cmd.toCore : Cmd CortexExpression → Except String (Cmd Core.Expression)
  | .init x ty e md => do pure (.init x ty (← ExprOrNondet.toCore e) (MetaData.toCore md))
  | .set (.var x) e md => do pure (.set x (← ExprOrNondet.toCore e) (MetaData.toCore md))
  | .set _ _ _ => .error "a field or element write reached the translation to Core"
  | .assert l b md => do pure (.assert l (← LocExpr.toCore b) (MetaData.toCore md))
  | .check l b md => do pure (.check l (← LocExpr.toCore b) (MetaData.toCore md))
  | .assume l b md => do pure (.assume l (← LocExpr.toCore b) (MetaData.toCore md))
  | .cover l b md => do pure (.cover l (← LocExpr.toCore b) (MetaData.toCore md))

/-- A Core transfer as a Cortex transfer. -/
@[expose] def DetTransferCmd.ofCore {L : Type} : DetTransferCmd L Core.Expression → DetTransferCmd L CortexExpression
  | .condGoto p lt lf md => .condGoto (LocExpr.ofCore p) lt lf (MetaData.ofCore md)
  | .finish md => .finish (MetaData.ofCore md)
  | .nondetGoto lt lf md => .nondetGoto lt lf (MetaData.ofCore md)

/-- A Cortex transfer as a Core transfer. -/
@[expose] def DetTransferCmd.toCore {L : Type} : DetTransferCmd L CortexExpression → Except String (DetTransferCmd L Core.Expression)
  | .condGoto p lt lf md => do pure (.condGoto (← LocExpr.toCore p) lt lf (MetaData.toCore md))
  | .finish md => .ok (.finish (MetaData.toCore md))
  | .nondetGoto lt lf md => .ok (.nondetGoto lt lf (MetaData.toCore md))
end

end Cortex
