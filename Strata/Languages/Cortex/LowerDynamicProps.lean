/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.LowerDynamic
public import Strata.Languages.Cortex.Semantics
import Strata.Languages.Cortex.HeapProps
public import Strata.DL.Lambda.Denote.LExprDenoteTyRename
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.LowerDynamic
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.AST
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.Languages.Cortex.LowerGlobals
import all Strata.DL.Imperative.MetaData
import all Init.Data.String.TakeDrop
import Init.Data.String.Lemmas.Pattern.TakeDrop.String

/-! # Reading the output of `LowerDynamic` back

The output of `LowerDynamic` reads back as its input: the sort `$Box` as `$Dynamic`, a box
constructor (`boxCtor`) as `$toDynamic` and a box destructor as `$fromDynamic`. This file defines
the *signature map* `sigExpr a b on`, which reads the sort `a` as `b` and each operator `n` as
`on n` in an expression, and sets its metadata to `Core.coreLoc`, and its lifts to commands,
bodies, procedures and program contexts. Reading back the output is the signature map at
`$Box`, `$Dynamic` and `boxOp`; erasing the metadata of the input is the signature map
at `$Box`, `$Box` and `id`. The relation's functions that build commands from a program context
commute with every signature map whose sorts are no type names of the context.

For an input that mentions no `$Box`, names no operator with the prefix of a box operator and
annotates its `$toDynamic`/`$fromDynamic` with `$Dynamic` (`CtxReady`), the read-back output is
the input with its metadata reset (`ctx_readBack`), and the output mentions no `$Dynamic`.

## Key definitions

- `boxOp`, `sigExpr`, `sigCmd`, `sigIRCmd`, `sigBody`, `sigProc`, `sigCtx`.
- `BoxReady`, `CmdReady`, `BodyReady`, `ProcReady`, `CtxReady`: the inputs that read back.
- `lowerBody`: the body `LowerDynamic` gives a body.

## Key theorems

- `checkedCmd_sig`: the checks the relation puts around a command commute with signature maps.
- `sigExpr_lowerExpr`, `sigBody_lowerBody`, `ctx_readBack`: the output reads back as the input.
- `hasCon_dyn_renamed`, `ltyHasCon_dyn_renamed`: the output mentions no `$Dynamic`.
-/

namespace Cortex.LowerDynamic

open Imperative Lambda Cortex.Sem

public section

/-! ## Signature maps -/

/-- The name `n` with `$Box` and `$Dynamic` exchanged. -/
@[expose] def boxSwapName (n : String) : String :=
  if n = boxTy then dynamicTy else if n = dynamicTy then boxTy else n

/-- The type `t` with the type constructors `$Box` and `$Dynamic` without arguments exchanged. An
exchange, unlike the renaming of `$Box` to `$Dynamic`, is injective. -/
@[expose] def boxSwapTy : LMonoTy → LMonoTy
  | .tcons n args => .tcons (if args = [] then boxSwapName n else n) (map args)
  | .bitvec n => .bitvec n
  | .ftvar x => .ftvar x
where
  /-- `boxSwapTy` on a list of types. -/
  map : List LMonoTy → List LMonoTy
  | [] => []
  | t :: ts => boxSwapTy t :: map ts

/-- The operator of the input that an operator of the output reads back as: a box constructor
(`boxCtor`, prefix `$Box$`) reads as `$toDynamic`, a box destructor (prefix `$Box..`) as
`$fromDynamic`, the tag of the arrays of an element type `t` (`arrayTagName`) as the tag of the
arrays of `t` with `$Box` and `$Dynamic` exchanged (`boxSwapTy`), the element field of an element
type `t` (`elemsName`) as the element field of `t` with `$Box` read as `$Dynamic`, and any other
operator as itself. -/
@[expose] noncomputable def boxOp (n : String) : String :=
  open Classical in
  if "$Box$".isPrefixOf n then toDynamicOp
  else if "$Box..".isPrefixOf n then fromDynamicOp
  else if h : ∃ t, arrayTagName t = n then arrayTagName (boxSwapTy h.choose)
  else if h : ∃ t, elemsName t = n then elemsName (h.choose.renCon boxTy dynamicTy)
  else n

variable (a b : String) (on : String → String)

/-- The signature map on types: the type `a` read as `b`. -/
@[expose] def sigTy : LMonoTy → LMonoTy := LMonoTy.renCon a b

/-- The signature map on type schemes. -/
@[expose] def sigLTy : LTy → LTy := mapLTyTys (sigTy a b)

mutual
/-- The Cortex expression `e` with the sort `a` read as `b` in its annotations and its constants,
and each operator `o` read as `on o`, in the receivers, arrays and indices of the locations it
reads too. -/
@[expose] def _root_.Cortex.Expr.renSig (a b : String) (on : String → String) :
    Expr → Expr
  | .const m c => .const m (c.renCon a b on)
  | .op m o ty => .op m ⟨on o.name, o.metadata⟩ (ty.map (LMonoTy.renCon a b))
  | .bvar m i => .bvar m i
  | .read m l ty => .read m (Location.renSig a b on l) (ty.map (LMonoTy.renCon a b))
  | .abs m n ty e => .abs m n (ty.map (LMonoTy.renCon a b)) (Expr.renSig a b on e)
  | .quant m k n ty tr e =>
    .quant m k n (ty.map (LMonoTy.renCon a b)) (Expr.renSig a b on tr) (Expr.renSig a b on e)
  | .app m f x => .app m (Expr.renSig a b on f) (Expr.renSig a b on x)
  | .ite m c t e =>
    .ite m (Expr.renSig a b on c) (Expr.renSig a b on t) (Expr.renSig a b on e)
  | .eq m x y => .eq m (Expr.renSig a b on x) (Expr.renSig a b on y)
/-- `Expr.renSig` on the receiver, the array and the index of a location. -/
@[expose] def _root_.Cortex.Location.renSig (a b : String) (on : String → String) :
    Location → Location
  | .var x => .var x
  | .field r f => .field (Expr.renSig a b on r) f
  | .elem x i => .elem (Expr.renSig a b on x) (Expr.renSig a b on i)
  | .stateAt e l => .stateAt (Expr.renSig a b on e) l
end

mutual
/-- An annotation or a constant of the Cortex expression `e`, in the locations it reads too,
mentions the sort `b`. -/
@[expose] def _root_.Cortex.Expr.hasCon (b : String) : Expr → Bool
  | .const _ c => c.hasCon b
  | .op _ _ ty => ty.any (LMonoTy.hasCon b)
  | .read _ l ty => ty.any (LMonoTy.hasCon b) || Location.hasCon b l
  | .bvar _ _ => false
  | .abs _ _ ty e => ty.any (LMonoTy.hasCon b) || Expr.hasCon b e
  | .quant _ _ _ ty tr e => ty.any (LMonoTy.hasCon b) || Expr.hasCon b tr || Expr.hasCon b e
  | .app _ f x => Expr.hasCon b f || Expr.hasCon b x
  | .eq _ f x => Expr.hasCon b f || Expr.hasCon b x
  | .ite _ c t e => Expr.hasCon b c || Expr.hasCon b t || Expr.hasCon b e
/-- `Expr.hasCon` of the receiver, the array and the index of a location. -/
@[expose] def _root_.Cortex.Location.hasCon (b : String) : Location → Bool
  | .var _ => false
  | .field r _ => Expr.hasCon b r
  | .elem x i => Expr.hasCon b x || Expr.hasCon b i
  | .stateAt e _ => Expr.hasCon b e
end

mutual
/-- The names of the operators of the Cortex expression `e`, those of the datatype values of its
constants and those in the locations it reads included. -/
@[expose] def _root_.Cortex.Expr.opNames : Expr → List String
  | .const _ c => c.dataNames
  | .op _ o _ => [o.name]
  | .bvar _ _ => []
  | .read _ l _ => Location.opNames l
  | .abs _ _ _ e => Expr.opNames e
  | .quant _ _ _ _ tr e => Expr.opNames tr ++ Expr.opNames e
  | .app _ f x => Expr.opNames f ++ Expr.opNames x
  | .eq _ f x => Expr.opNames f ++ Expr.opNames x
  | .ite _ c t e => Expr.opNames c ++ Expr.opNames t ++ Expr.opNames e
/-- `Expr.opNames` of the receiver, the array and the index of a location. -/
@[expose] def _root_.Cortex.Location.opNames : Location → List String
  | .var _ => []
  | .field r _ => Expr.opNames r
  | .elem x i => Expr.opNames x ++ Expr.opNames i
  | .stateAt e _ => Expr.opNames e
end

mutual
/-- The Cortex expression `e` with every metadata, in the locations it reads too, set to
`Core.coreLoc`. -/
@[expose] def _root_.Cortex.Expr.coreMd : Expr → Expr
  | .const _ c => .const Core.coreLoc c
  | .op _ o ty => .op Core.coreLoc o ty
  | .bvar _ i => .bvar Core.coreLoc i
  | .read _ l ty => .read Core.coreLoc (Location.coreMd l) ty
  | .abs _ n ty e => .abs Core.coreLoc n ty (Expr.coreMd e)
  | .quant _ k n ty tr e => .quant Core.coreLoc k n ty (Expr.coreMd tr) (Expr.coreMd e)
  | .app _ f x => .app Core.coreLoc (Expr.coreMd f) (Expr.coreMd x)
  | .ite _ c t e => .ite Core.coreLoc (Expr.coreMd c) (Expr.coreMd t) (Expr.coreMd e)
  | .eq _ x y => .eq Core.coreLoc (Expr.coreMd x) (Expr.coreMd y)
/-- `Expr.coreMd` on the receiver, the array and the index of a location. -/
@[expose] def _root_.Cortex.Location.coreMd : Location → Location
  | .var x => .var x
  | .field r f => .field (Expr.coreMd r) f
  | .elem x i => .elem (Expr.coreMd x) (Expr.coreMd i)
  | .stateAt e l => .stateAt (Expr.coreMd e) l
end

/-- The signature map on expressions: the sort `a` read as `b`, each operator `n` as `on n`,
and every metadata set to `Core.coreLoc`. -/
@[expose] def sigExpr (e : Expr) : Expr := Expr.coreMd (Expr.renSig a b on e)

/-- The signature map on Core expressions, the erasures of expressions. -/
@[expose] def sigCExpr (e : CExpr) : CExpr :=
  (e.renSig a b on).replaceMetadata fun _ => Core.coreLoc

/-- The signature map on base commands. -/
@[expose] def sigCmd : Cmd CortexExpression → Cmd CortexExpression :=
  mapBaseCmd (sigExpr a b on) (sigLTy a b)

/-- The signature map on Core base commands, the erasures of base commands. -/
@[expose] def sigCCmd : Cmd Core.Expression → Cmd Core.Expression
  | .init x ty e md => .init x (sigLTy a b ty) (e.map (sigCExpr a b on)) md
  | .set x e md => .set x (e.map (sigCExpr a b on)) md
  | .assert l e md => .assert l (sigCExpr a b on e) md
  | .check l e md => .check l (sigCExpr a b on e) md
  | .assume l e md => .assume l (sigCExpr a b on e) md
  | .cover l e md => .cover l (sigCExpr a b on e) md

/-- The signature map on commands. -/
@[expose] def sigIRCmd : IRCmd → IRCmd := mapCmd (sigExpr a b on) (sigLTy a b) (sigLTy a b)

/-- The signature map on bodies. -/
@[expose] def sigBody : Body → Body := mapBody (fun c => [sigIRCmd a b on c]) (sigExpr a b on)

/-- The signature map on procedures: their parameters' types, their contracts and their
bodies. -/
@[expose] def sigProc (p : Procedure) : Procedure :=
  { p with
    inputs := p.inputs.map fun (x, t) => (x, sigLTy a b t)
    outputs := p.outputs.map fun (x, t) => (x, sigLTy a b t)
    requires := p.requires.map fun pre => { pre with cond := sigExpr a b on pre.cond }
    ensures := p.ensures.map fun post => { post with cond := sigExpr a b on post.cond }
    body := p.body.map (sigBody a b on) }

/-- The signature map on the part of a program the relation reads (`Program.ctx`): the types
of the fields, the constrained types, the globals and the procedures. The state-reading functions
are kept as they are. -/
@[expose] def sigCtx (Γ : UnorderedProgram) : UnorderedProgram :=
  { composites := Γ.composites.map fun c =>
      { c with fields := c.fields.map fun fd => { fd with ty := sigLTy a b fd.ty } }
    constrained := Γ.constrained.map fun c =>
      { c with base := sigLTy a b c.base, constraint := sigExpr a b on c.constraint }
    globals := Γ.globals.map fun (x, t) => (x, sigLTy a b t)
    procedures := Γ.procedures.map (sigProc a b on)
    stateFunctions := Γ.stateFunctions }

/-- The signature map on the part of a program the relation reads keeps the state-reading
functions. -/
theorem sigCtx_stateFunctions (Γ : UnorderedProgram) :
    (sigCtx a b on Γ).stateFunctions = Γ.stateFunctions :=
  rfl

/-! ## Expressions -/

mutual
/-- Renaming keeps the variables an expression reads. -/
theorem fvs_renSig : ∀ e : Expr, LocExpr.fvs (Expr.renSig a b on e) = LocExpr.fvs e
  | .const .. | .op .. | .bvar .. => by simp [Expr.renSig]
  | .read m l ty => fvs_renSig_read m ty l
  | .abs _ _ _ e => by simp only [Expr.renSig, LExpr.getVars_abs]; exact fvs_renSig e
  | .quant _ _ _ _ x y | .app _ x y | .eq _ x y => by
    simp only [Expr.renSig, LExpr.getVars_quant, LExpr.getVars_app, LExpr.getVars_eq,
      fvs_renSig x, fvs_renSig y]
  | .ite _ c x y => by
    simp only [Expr.renSig, LExpr.getVars_ite, fvs_renSig c, fvs_renSig x, fvs_renSig y]
/-- `fvs_renSig` for a read. -/
theorem fvs_renSig_read (m : Core.ExpressionMetadata) (ty : Option LMonoTy) :
    ∀ l : Location, LocExpr.fvs (Expr.renSig a b on (.read m l ty)) =
      LocExpr.fvs (.read m l ty)
  | .var x => by simp [Expr.renSig, Location.renSig, LocExpr.fvs]
  | .field r f => by
    simp only [Expr.renSig, Location.renSig, LocExpr.fvs_read_field]; exact fvs_renSig r
  | .elem x i => by
    simp only [Expr.renSig, Location.renSig, LocExpr.fvs_read_elem, fvs_renSig x, fvs_renSig i]
  | .stateAt e l => by
    simp only [Expr.renSig, Location.renSig, LocExpr.fvs_read_stateAt]; exact fvs_renSig e
end

mutual
/-- Setting the metadata keeps the variables an expression reads. -/
theorem fvs_coreMd : ∀ e : Expr, LocExpr.fvs (Expr.coreMd e) = LocExpr.fvs e
  | .const .. | .op .. | .bvar .. => by simp [Expr.coreMd]
  | .read m l ty => fvs_coreMd_read m ty l
  | .abs _ _ _ e => by simp only [Expr.coreMd, LExpr.getVars_abs]; exact fvs_coreMd e
  | .quant _ _ _ _ x y | .app _ x y | .eq _ x y => by
    simp only [Expr.coreMd, LExpr.getVars_quant, LExpr.getVars_app, LExpr.getVars_eq,
      fvs_coreMd x, fvs_coreMd y]
  | .ite _ c x y => by
    simp only [Expr.coreMd, LExpr.getVars_ite, fvs_coreMd c, fvs_coreMd x, fvs_coreMd y]
/-- `fvs_coreMd` for a read. -/
theorem fvs_coreMd_read (m : Core.ExpressionMetadata) (ty : Option LMonoTy) :
    ∀ l : Location, LocExpr.fvs (Expr.coreMd (.read m l ty)) = LocExpr.fvs (.read m l ty)
  | .var x => by simp [Expr.coreMd, Location.coreMd, LocExpr.fvs]
  | .field r f => by
    simp only [Expr.coreMd, Location.coreMd, LocExpr.fvs_read_field]; exact fvs_coreMd r
  | .elem x i => by
    simp only [Expr.coreMd, Location.coreMd, LocExpr.fvs_read_elem, fvs_coreMd x, fvs_coreMd i]
  | .stateAt e l => by
    simp only [Expr.coreMd, Location.coreMd, LocExpr.fvs_read_stateAt]; exact fvs_coreMd e
end

/-- A signature map keeps the free variables. -/
theorem getFvars_sigExpr (e : Expr) :
    HasFvars.getFvars (P := CortexExpression) (sigExpr a b on e) =
      HasFvars.getFvars (P := CortexExpression) e :=
  (fvs_coreMd _).trans (fvs_renSig a b on e)

/-- A signature map keeps a bare variable. -/
theorem sigExpr_mkFvar (x : String) : sigExpr a b on (mkFvar x) = mkFvar x := by
  simp [sigExpr, mkFvar, Expr.renSig, Location.renSig, Expr.coreMd, Location.coreMd]

/-- A signature map of an application of an operator without annotation applies the renamed
operator to the mapped arguments. -/
theorem sigExpr_mkCall (n : String) (args : List Expr) :
    sigExpr a b on (mkCall n args) = mkCall (on n) (args.map (sigExpr a b on)) := by
  simp only [mkCall, mkApp]
  suffices h : ∀ (f : Expr) (args : List Expr), sigExpr a b on (args.foldl
      (fun acc a => .app Core.coreLoc acc a) f) =
      (args.map (sigExpr a b on)).foldl (fun acc a => .app Core.coreLoc acc a) (sigExpr a b on f) by
    rw [h]; rfl
  intro f args
  induction args generalizing f with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, List.map_cons]; exact ih _

mutual
/-- A signature map commutes with substituting expressions for free variables. -/
theorem sigExpr_substFvars (σ : List (String × Expr)) : ∀ e : Expr,
    sigExpr a b on (substFvars σ e) =
      substFvars (σ.map fun (n, r) => (n, sigExpr a b on r)) (sigExpr a b on e)
  | .const .. | .op .. | .bvar .. => rfl
  | .read m l ty => sigExpr_substFvars_read σ m ty l
  | .abs m n ty e => by
    have ih := sigExpr_substFvars σ e
    simp only [substFvars] at ih ⊢
    conv => lhs; rw [mapExpr.eq_def]
    conv => rhs; rw [mapExpr.eq_def]
    simp only [sigExpr, Expr.renSig, Expr.coreMd] at ih ⊢
    rw [ih]
  | .quant m k n ty tr e => by
    have ih1 := sigExpr_substFvars σ tr
    have ih2 := sigExpr_substFvars σ e
    simp only [substFvars] at ih1 ih2 ⊢
    conv => lhs; rw [mapExpr.eq_def]
    conv => rhs; rw [mapExpr.eq_def]
    simp only [sigExpr, Expr.renSig, Expr.coreMd] at ih1 ih2 ⊢
    rw [ih1, ih2]
  | .app m f x => by
    have ih1 := sigExpr_substFvars σ f
    have ih2 := sigExpr_substFvars σ x
    simp only [substFvars] at ih1 ih2 ⊢
    conv => lhs; rw [mapExpr.eq_def]
    conv => rhs; rw [mapExpr.eq_def]
    simp only [sigExpr, Expr.renSig, Expr.coreMd] at ih1 ih2 ⊢
    rw [ih1, ih2]
  | .eq m f x => by
    have ih1 := sigExpr_substFvars σ f
    have ih2 := sigExpr_substFvars σ x
    simp only [substFvars] at ih1 ih2 ⊢
    conv => lhs; rw [mapExpr.eq_def]
    conv => rhs; rw [mapExpr.eq_def]
    simp only [sigExpr, Expr.renSig, Expr.coreMd] at ih1 ih2 ⊢
    rw [ih1, ih2]
  | .ite m c t e => by
    have ih1 := sigExpr_substFvars σ c
    have ih2 := sigExpr_substFvars σ t
    have ih3 := sigExpr_substFvars σ e
    simp only [substFvars] at ih1 ih2 ih3 ⊢
    conv => lhs; rw [mapExpr.eq_def]
    conv => rhs; rw [mapExpr.eq_def]
    simp only [sigExpr, Expr.renSig, Expr.coreMd] at ih1 ih2 ih3 ⊢
    rw [ih1, ih2, ih3]
/-- `sigExpr_substFvars` for a read. -/
theorem sigExpr_substFvars_read (σ : List (String × Expr)) (m : Core.ExpressionMetadata)
    (ty : Option LMonoTy) : ∀ l : Location,
    sigExpr a b on (substFvars σ (.read m l ty)) =
      substFvars (σ.map fun (n, r) => (n, sigExpr a b on r)) (sigExpr a b on (.read m l ty))
  | .var x => by
    have hl : (σ.map fun (n, r) => (n, sigExpr a b on r)).lookup x.name =
        (σ.lookup x.name).map (sigExpr a b on) := by
      induction σ with
      | nil => rfl
      | cons p σ ih =>
        obtain ⟨k, r⟩ := p
        simp only [List.map_cons, List.lookup_cons]
        split <;> simp_all
    simp only [substFvars]
    conv => lhs; rw [mapExpr.eq_def]
    conv => rhs; rw [mapExpr.eq_def]
    simp only [sigExpr, Expr.renSig, Location.renSig, Expr.coreMd, Location.coreMd] at hl ⊢
    rw [hl]
    cases σ.lookup x.name <;> rfl
  | .field r f => by
    have ih := sigExpr_substFvars σ r
    simp only [substFvars] at ih ⊢
    conv => lhs; rw [mapExpr.eq_def]
    conv => rhs; rw [mapExpr.eq_def]
    simp only [sigExpr, Expr.renSig, Location.renSig, Expr.coreMd, Location.coreMd,
      mapLocExprsIn] at ih ⊢
    rw [ih]
  | .elem x i => by
    have ih1 := sigExpr_substFvars σ x
    have ih2 := sigExpr_substFvars σ i
    simp only [substFvars] at ih1 ih2 ⊢
    conv => lhs; rw [mapExpr.eq_def]
    conv => rhs; rw [mapExpr.eq_def]
    simp only [sigExpr, Expr.renSig, Location.renSig, Expr.coreMd, Location.coreMd,
      mapLocExprsIn] at ih1 ih2 ⊢
    rw [ih1, ih2]
  | .stateAt e l => by
    simp only [substFvars]
    conv => lhs; rw [mapExpr.eq_def]
    conv => rhs; rw [mapExpr.eq_def]
    simp only [sigExpr, Expr.renSig, Location.renSig, Expr.coreMd, Location.coreMd,
      mapLocExprsIn]
end

/-! ### Renaming Cortex expressions -/

mutual
/-- Renaming the sort `a` to itself and keeping the operators keeps an expression. -/
theorem _root_.Cortex.Expr.renSig_self (a : String) : ∀ e : Expr, Expr.renSig a a id e = e
  | .const _ c => by simp [Expr.renSig, LConst.renCon_self]
  | .op _ _ ty => by cases ty <;> simp [Expr.renSig, LMonoTy.renCon_self']
  | .bvar _ _ => rfl
  | .read m l ty => by
    simp [Expr.renSig, LMonoTy.renCon_self', Location.renSig_self a l]
  | .abs _ _ _ e => by
    simp [Expr.renSig, LMonoTy.renCon_self', Expr.renSig_self a e]
  | .quant _ _ _ _ x y => by
    simp [Expr.renSig, LMonoTy.renCon_self', Expr.renSig_self a x,
      Expr.renSig_self a y]
  | .app _ x y | .eq _ x y => by simp only [Expr.renSig, Expr.renSig_self a x, Expr.renSig_self a y]
  | .ite _ c x y => by
    simp only [Expr.renSig, Expr.renSig_self a c, Expr.renSig_self a x, Expr.renSig_self a y]
/-- `Expr.renSig_self` for a location. -/
theorem _root_.Cortex.Location.renSig_self (a : String) : ∀ l : Location, Location.renSig a a id l = l
  | .var _ => rfl
  | .field r _ => by simp only [Location.renSig, Expr.renSig_self a r]
  | .elem x i => by simp only [Location.renSig, Expr.renSig_self a x, Expr.renSig_self a i]
  | .stateAt e _ => by simp only [Location.renSig, Expr.renSig_self a e]
end

mutual
/-- Setting the metadata twice is setting it once. -/
theorem _root_.Cortex.Expr.coreMd_coreMd : ∀ e : Expr, Expr.coreMd (Expr.coreMd e) = Expr.coreMd e
  | .const .. | .op .. | .bvar .. => rfl
  | .read _ l _ => by simp only [Expr.coreMd, Location.coreMd_coreMd l]
  | .abs _ _ _ e => by simp only [Expr.coreMd, Expr.coreMd_coreMd e]
  | .quant _ _ _ _ x y | .app _ x y | .eq _ x y => by
    simp only [Expr.coreMd, Expr.coreMd_coreMd x, Expr.coreMd_coreMd y]
  | .ite _ c x y => by
    simp only [Expr.coreMd, Expr.coreMd_coreMd c, Expr.coreMd_coreMd x, Expr.coreMd_coreMd y]
/-- `Expr.coreMd_coreMd` for a location. -/
theorem _root_.Cortex.Location.coreMd_coreMd : ∀ l : Location,
    Location.coreMd (Location.coreMd l) = Location.coreMd l
  | .var _ => rfl
  | .field r _ => by simp only [Location.coreMd, Expr.coreMd_coreMd r]
  | .elem x i => by simp only [Location.coreMd, Expr.coreMd_coreMd x, Expr.coreMd_coreMd i]
  | .stateAt e _ => by simp only [Location.coreMd, Expr.coreMd_coreMd e]
end

mutual
/-- Renaming `a` to `b`, keeping the operators, and back gives the expression back, when it
mentions no `b` and `on` keeps the names of its operators. -/
theorem _root_.Cortex.Expr.renSig_renSig {a b : String} (on : String → String) :
    ∀ e : Expr, e.hasCon b = false → (∀ n ∈ e.opNames, on n = n) →
      (e.renSig a b id).renSig b a on = e
  | .const m c, he, hn => by
    simp only [Expr.hasCon] at he
    simp only [Expr.opNames] at hn
    simp only [Expr.renSig, LConst.renCon_renCon on c he hn]
  | .op m o ty, he, hn => by
    simp only [Expr.opNames, List.mem_singleton, forall_eq] at hn
    simp only [Expr.hasCon] at he
    cases ty with
    | none => simp [Expr.renSig, hn]
    | some t =>
      simp only [Option.any_some] at he
      simp [Expr.renSig, hn, LMonoTy.renCon_renCon t he]
  | .bvar _ _, _, _ => rfl
  | .read m l ty, he, hn => by
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at he
    simp only [Expr.opNames] at hn
    have hl := Location.renSig_renSig (a := a) on l he.2 hn
    cases ty with
    | none => simp [Expr.renSig, hl]
    | some t =>
      have := he.1
      simp only [Option.any_some] at this
      simp [Expr.renSig, hl, LMonoTy.renCon_renCon t this]
  | .abs m n ty e, he, hn => by
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at he
    simp only [Expr.opNames] at hn
    have ih := Expr.renSig_renSig (a := a) on e he.2 hn
    cases ty with
    | none => simp [Expr.renSig, ih]
    | some t =>
      have := he.1
      simp only [Option.any_some] at this
      simp [Expr.renSig, ih, LMonoTy.renCon_renCon t this]
  | .quant m k n ty tr e, he, hn => by
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at he
    simp only [Expr.opNames, List.mem_append] at hn
    have h1 := Expr.renSig_renSig (a := a) on tr he.1.2 fun n h => hn n (.inl h)
    have h2 := Expr.renSig_renSig (a := a) on e he.2 fun n h => hn n (.inr h)
    cases ty with
    | none => simp [Expr.renSig, h1, h2]
    | some t =>
      have := he.1.1
      simp only [Option.any_some] at this
      simp [Expr.renSig, h1, h2, LMonoTy.renCon_renCon t this]
  | .app m f x, he, hn | .eq m f x, he, hn => by
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at he
    simp only [Expr.opNames, List.mem_append] at hn
    simp [Expr.renSig, Expr.renSig_renSig (a := a) on f he.1 fun n h => hn n (.inl h),
      Expr.renSig_renSig (a := a) on x he.2 fun n h => hn n (.inr h)]
  | .ite m c t e, he, hn => by
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at he
    simp only [Expr.opNames, List.mem_append] at hn
    simp [Expr.renSig, Expr.renSig_renSig (a := a) on c he.1.1 fun n h => hn n (.inl (.inl h)),
      Expr.renSig_renSig (a := a) on t he.1.2 fun n h => hn n (.inl (.inr h)),
      Expr.renSig_renSig (a := a) on e he.2 fun n h => hn n (.inr h)]
/-- `Expr.renSig_renSig` for a location. -/
theorem _root_.Cortex.Location.renSig_renSig {a b : String} (on : String → String) :
    ∀ l : Location, l.hasCon b = false → (∀ n ∈ l.opNames, on n = n) →
      (l.renSig a b id).renSig b a on = l
  | .var _, _, _ => rfl
  | .field r _, he, hn => by
    simp only [Location.hasCon] at he
    simp only [Location.opNames] at hn
    simp only [Location.renSig, Expr.renSig_renSig (a := a) on r he hn]
  | .elem x i, he, hn => by
    simp only [Location.hasCon, Bool.or_eq_false_iff] at he
    simp only [Location.opNames, List.mem_append] at hn
    simp only [Location.renSig, Expr.renSig_renSig (a := a) on x he.1 fun n h => hn n (.inl h),
      Expr.renSig_renSig (a := a) on i he.2 fun n h => hn n (.inr h)]
  | .stateAt e _, he, hn => by
    simp only [Location.hasCon] at he
    simp only [Location.opNames] at hn
    simp only [Location.renSig, Expr.renSig_renSig (a := a) on e he hn]
end

mutual
/-- Renaming `a` to a different `b` gives an expression that mentions no `a`. -/
theorem _root_.Cortex.Expr.hasCon_renSig {a b : String} (hab : a ≠ b) (on : String → String) :
    ∀ e : Expr, (e.renSig a b on).hasCon a = false
  | .const _ c => LConst.hasCon_renCon hab on c
  | .op _ _ ty => by cases ty <;> simp [Expr.renSig, Expr.hasCon, LMonoTy.hasCon_renCon hab]
  | .bvar _ _ => rfl
  | .read _ l ty => by
    cases ty <;> simp [Expr.renSig, Expr.hasCon, LMonoTy.hasCon_renCon hab,
      Location.hasCon_renSig hab on l]
  | .abs _ _ ty e => by
    cases ty <;> simp [Expr.renSig, Expr.hasCon, LMonoTy.hasCon_renCon hab,
      Expr.hasCon_renSig hab on e]
  | .quant _ _ _ ty x y => by
    cases ty <;> simp [Expr.renSig, Expr.hasCon, LMonoTy.hasCon_renCon hab,
      Expr.hasCon_renSig hab on x, Expr.hasCon_renSig hab on y]
  | .app _ x y | .eq _ x y => by
    simp [Expr.renSig, Expr.hasCon, Expr.hasCon_renSig hab on x, Expr.hasCon_renSig hab on y]
  | .ite _ c x y => by
    simp [Expr.renSig, Expr.hasCon, Expr.hasCon_renSig hab on c, Expr.hasCon_renSig hab on x,
      Expr.hasCon_renSig hab on y]
/-- `Expr.hasCon_renSig` for a location. -/
theorem _root_.Cortex.Location.hasCon_renSig {a b : String} (hab : a ≠ b) (on : String → String) :
    ∀ l : Location, (l.renSig a b on).hasCon a = false
  | .var _ => rfl
  | .field r _ => by simp only [Location.renSig, Location.hasCon, Expr.hasCon_renSig hab on r]
  | .elem x i => by
    simp only [Location.renSig, Location.hasCon, Expr.hasCon_renSig hab on x,
      Expr.hasCon_renSig hab on i, Bool.or_false]
  | .stateAt e _ => by simp only [Location.renSig, Location.hasCon, Expr.hasCon_renSig hab on e]
end

/-! ## Types -/

/-- The sorts `a` and `b` are no type names of the context `Γ`: no composite, no parent of a
composite and no constrained type has them, neither starts with `$Any`, and neither is a reserved
sort name nor a type name of the heap API. -/
structure NamesFree (Γ : UnorderedProgram) : Prop where
  /-- No composite is named `a` or `b`. -/
  composites : ∀ c ∈ Γ.composites, c.name ≠ a ∧ c.name ≠ b
  /-- No composite extends a type named `a` or `b`. -/
  parents : ∀ c ∈ Γ.composites, ∀ p ∈ c.extending, p ≠ a ∧ p ≠ b
  /-- No constrained type is named `a` or `b`. -/
  constrained : ∀ c ∈ Γ.constrained, c.name ≠ a ∧ c.name ≠ b
  /-- Neither name is a `$Any…` name. -/
  any : a.startsWith "$Any" = false ∧ b.startsWith "$Any" = false
  /-- Neither name is a reserved sort name. -/
  reserved : a ∉ reservedSortNames ∧ b ∉ reservedSortNames
  /-- Neither name is a type name of the heap API. -/
  api : a ∉ heapApiTypeNames ∧ b ∉ heapApiTypeNames
  /-- Neither name is the sort of the references of the class constraints (`compositeAllocT`). -/
  refSort : a ≠ "$Composite" ∧ b ≠ "$Composite"

/-- A signature map keeps a type constructor whose name is not `a`. -/
theorem sigTy_tcons_ne {n : String} (hn : n ≠ a) (args : List LMonoTy) :
    sigTy a b (.tcons n args) = .tcons n (args.map (sigTy a b)) := by
  simp [sigTy, LMonoTy.renCon_tcons, hn]

/-- The name of a type constructor without arguments after a signature map. -/
@[expose] def sigName (n : String) : String := if n = a then b else n

/-- A signature map on a type constructor without arguments. -/
theorem sigTy_tcon (n : String) : sigTy a b (.tcons n []) = .tcons (sigName a b n) [] := by
  simp [sigTy, LMonoTy.renCon_tcons, sigName]

/-- A signature map on a type constructor with arguments. -/
theorem sigTy_tcons_cons (n : String) {args : List LMonoTy} (h : args ≠ []) :
    sigTy a b (.tcons n args) = .tcons n (args.map (sigTy a b)) := by
  simp [sigTy, LMonoTy.renCon_tcons, h]

/-- The type scheme `t` mentions the type `b`. -/
@[expose] def ltyHasCon (b : String) : LTy → Bool
  | .forAll _ m => m.hasCon b

/-- The name of the type `t` as a constrained type is stable under the signature map, or
neither the name of `t` nor that of its map is a constrained type of `Γ`. -/
@[expose] def MangleStableAt (Γ : UnorderedProgram) (t : LMonoTy) : Prop :=
  mangle (sigTy a b t) ≠ mangle t →
    ∀ k ∈ Γ.constrained, k.name ≠ mangle t ∧ k.name ≠ mangle (sigTy a b t)

/-- The names of the types of `Γ` as constrained types, which the checks after field and
element reads and the constrained types of array types name, are stable under the signature
map: for every type that mentions no `b`, when the signature map changes its name, neither name
is a constrained type. -/
@[expose] def MangleStable (Γ : UnorderedProgram) : Prop :=
  ∀ t : LMonoTy, t.hasCon b = false → MangleStableAt a b Γ t

/-- A signature map of `b` to itself keeps the name of every type. -/
theorem mangleStableAt_refl (Γ : UnorderedProgram) (t : LMonoTy) : MangleStableAt b b Γ t :=
  fun h => absurd (by rw [show sigTy b b t = t from LMonoTy.renCon_self t]) h

/-- The name of the type scheme `t` as a constrained type is stable under the signature map, or
names no constrained type before or after it (`MangleStableAt`). -/
@[expose] def TyStable (Γ : UnorderedProgram) (t : LTy) : Prop :=
  ∀ s, t = .forAll [] s → MangleStableAt a b Γ s

/-- A signature map of `b` to itself keeps the name of every type scheme. -/
theorem tyStable_refl (Γ : UnorderedProgram) (t : LTy) : TyStable b b Γ t :=
  fun _ _ => mangleStableAt_refl b Γ _

/-- The names, as constrained types, of the types of `Γ` that the relation's checks read are
stable under the signature map (`MangleStableAt`): the bases of the constrained types, so that a
constrained type over an array type reads the constrained type of the array type at the same
name before and after the map, and the types of the parameters of the procedures. -/
structure SigStable (Γ : UnorderedProgram) : Prop where
  /-- The bases of the constrained types have stable names. -/
  bases : ∀ k ∈ Γ.constrained, ∀ vs s, k.base = .forAll vs s → MangleStableAt a b Γ s
  /-- The types of the parameters of the procedures have stable names. -/
  procs : ∀ p ∈ Γ.procedures, ∀ xt ∈ p.inputs ++ p.outputs, TyStable a b Γ xt.2

/-- A signature map of `b` to itself keeps the names of all types. -/
theorem sigStable_refl (Γ : UnorderedProgram) : SigStable b b Γ :=
  ⟨fun _ _ _ _ _ => mangleStableAt_refl b Γ _, fun _ _ _ _ => tyStable_refl b Γ _⟩

/-- The intercalation of a nonempty list of names. -/
private theorem intercalate_cons_eq (x : String) (xs : List String) :
    String.intercalate "$" (x :: xs) = x ++ String.join (xs.map ("$" ++ ·)) := by
  induction xs generalizing x with
  | nil => simp [String.intercalate_singleton]
  | cons y ys ih => rw [String.intercalate_cons_cons, ih]; simp [String.append_assoc]

mutual
/-- `mangledName` is `mangle`. -/
theorem mangledName_eq_mangle : ∀ t : LMonoTy, mangledName t = mangle t
  | .ftvar _ | .bitvec _ => rfl
  | .tcons n [] => by simp [mangledName, mangle]
  | .tcons n (x :: xs) => by
    rw [mangledName, mangle.eq_2 _ _ (List.cons_ne_nil _ _), mangleList, intercalate_cons_eq,
      mangledName_eq_mangle x, mangledNames_eq xs]
    simp [String.append_assoc]

/-- `mangledNames` puts a `$` before each name `mangle` gives. -/
theorem mangledNames_eq :
    ∀ ts : List LMonoTy, mangledNames ts = String.join ((mangleList ts).map ("$" ++ ·))
  | [] => by simp [mangledNames, mangleList]
  | t :: ts => by
    rw [mangledNames, mangleList, mangledName_eq_mangle t, mangledNames_eq ts]
    simp [String.append_assoc]
end

/-- The constrained base of a name that no constrained type has is none. -/
theorem constrainedBase_none {cs : List ConstrainedDecl} {n : String}
    (h : ∀ k ∈ cs, k.name ≠ n) : ∀ fuel, constrainedBase cs n fuel = none
  | 0 => rfl
  | _ + 1 => by
    have : cs.find? (·.name == n) = none := List.find?_eq_none.2 fun k hk => by simpa using h k hk
    simp [constrainedBase, this]

variable {a b} in
/-- The constrained base of a name, after a signature map. -/
theorem constrainedBase_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) :
    ∀ (fuel : Nat) (n : String),
      constrainedBase (sigCtx a b on Γ).constrained (sigName a b n) fuel =
        (constrainedBase Γ.constrained n fuel).map (sigTy a b) := by
  intro fuel
  induction fuel with
  | zero => intro n; rfl
  | succ fuel ih =>
    intro n
    have hfind : ∀ m, (sigCtx a b on Γ).constrained.find? (·.name == m) =
        (Γ.constrained.find? (·.name == m)).map fun c =>
          { c with base := sigLTy a b c.base, constraint := sigExpr a b on c.constraint } := by
      intro m; simp only [sigCtx, List.find?_map]; rfl
    by_cases hna : n = a
    · subst hna
      have h1 : Γ.constrained.find? (·.name == n) = none := by
        rw [List.find?_eq_none]
        intro c hc; simpa using (hΓ.constrained c hc).1
      have h2 : Γ.constrained.find? (·.name == b) = none := by
        rw [List.find?_eq_none]
        intro c hc; simpa using (hΓ.constrained c hc).2
      simp only [sigName, ↓reduceIte, constrainedBase, hfind, h1, h2, Option.map_none]
    · simp only [sigName, hna, ↓reduceIte, constrainedBase, hfind]
      cases Γ.constrained.find? (·.name == n) with
      | none => rfl
      | some c =>
        simp only [Option.map_some, sigLTy]
        rcases c with ⟨cn, ⟨vs, t⟩, cb, cc, cf, cw⟩
        simp only [mapLTyTys]
        cases t with
        | ftvar | bitvec => rfl
        | tcons m args =>
          cases args with
          | nil =>
            rw [sigTy_tcon]
            simp only
            rw [ih m]
            cases constrainedBase Γ.constrained m fuel <;> simp [sigTy_tcon]
          | cons x xs =>
            simp only [Option.map_some, sigTy_tcons_cons _ _ _ (List.cons_ne_nil x xs),
              List.map_cons]

/-- `constrainedValueTyList` maps `constrainedValueTy`. -/
theorem constrainedValueTyList_eq (cs : List ConstrainedDecl) (ts : List LMonoTy) :
    constrainedValueTyList cs ts = ts.map (constrainedValueTy cs) := by
  induction ts <;> simp_all [constrainedValueTyList]

/-- `eraseRefsList` maps `eraseRefs`. -/
theorem eraseRefsList_eq (Γ : UnorderedProgram) (ts : List LMonoTy) :
    eraseRefsList Γ ts = ts.map (eraseRefs Γ) := by
  induction ts <;> simp_all [eraseRefsList]

/-- A signature map keeps array types. -/
theorem arrayElem_sigTy (t : LMonoTy) : arrayElem? (sigTy a b t) = (arrayElem? t).map (sigTy a b) := by
  cases t with
  | ftvar | bitvec => rfl
  | tcons n args =>
    rcases args with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · simp [sigTy_tcon, arrayElem?]
    · rw [sigTy_tcons_cons _ _ _ (List.cons_ne_nil _ _)]
      by_cases h : n = "Array" <;> simp [arrayElem?, h]
    · rw [sigTy_tcons_cons _ _ _ (List.cons_ne_nil _ _)]
      simp [arrayElem?]

/-- A signature map keeps the array types of type schemes. -/
theorem toMonoType_arrayElem_sig (t : LTy) :
    (LTy.toMonoType? (sigLTy a b t) >>= arrayElem?) =
      (LTy.toMonoType? t >>= arrayElem?).map (sigTy a b) := by
  rcases t with ⟨_ | ⟨v, vs⟩, m⟩
  · exact arrayElem_sigTy a b m
  · rfl

/-- An array type a constrained base of `cs` gives is the base of a constrained type of `cs`. -/
theorem constrainedBase_array {cs : List ConstrainedDecl} :
    ∀ (fuel : Nat) (n : String) (t : LMonoTy), constrainedBase cs n fuel = some t →
      (arrayElem? t).isSome → ∃ k ∈ cs, ∃ vs, k.base = .forAll vs t := by
  intro fuel
  induction fuel with
  | zero => intro n t h; cases h
  | succ fuel ih =>
    intro n t h ha
    simp only [constrainedBase] at h
    split at h
    · cases h
    · rename_i k hk
      split at h
      · rename_i vs m hbase
        cases hr : constrainedBase cs m fuel with
        | none =>
          simp only [hr, Option.orElse_none, Option.some.injEq] at h
          subst h; simp [arrayElem?] at ha
        | some t' =>
          simp only [hr, Option.orElse_some, Option.some.injEq] at h
          subst h; exact ih m t' hr ha
      · rename_i vs m _ hbase
        cases h
        exact ⟨k, List.mem_of_find?_eq_some hk, vs, hbase⟩

variable {a b} in
/-- The signature map keeps `Composite`. -/
theorem sigTy_compositeTy {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) :
    sigTy a b compositeTy = compositeTy := by
  have := hΓ.api.1
  simp only [heapApiTypeNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at this
  rw [compositeTy, sigTy_tcon]; simp [sigName, Ne.symm this.2.1]

variable {a b} in
/-- **The value type of an array type commutes with signature maps**, when the name of the array
type is stable under the map or names no constrained type before or after it. -/
theorem arrayValueTy_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) {t : LMonoTy}
    (hst : MangleStableAt a b Γ t) :
    arrayValueTy (sigCtx a b on Γ).constrained (sigTy a b t) =
      sigTy a b (arrayValueTy Γ.constrained t) := by
  have hmem : ∀ n, (∀ k ∈ Γ.constrained, k.name ≠ n) →
      ∀ k ∈ (sigCtx a b on Γ).constrained, k.name ≠ n := by
    intro n h k hk
    simp only [sigCtx, List.mem_map] at hk
    obtain ⟨k, hk, rfl⟩ := hk
    exact h k hk
  simp only [arrayValueTy, mangledName_eq_mangle]
  by_cases h : mangle (sigTy a b t) = mangle t
  · rw [h]
    by_cases hna : mangle t = a
    · have h0 : ∀ k ∈ Γ.constrained, k.name ≠ mangle t := fun k hk => hna ▸ (hΓ.constrained k hk).1
      rw [constrainedBase_none h0, constrainedBase_none (hmem _ h0)]
      exact (sigTy_compositeTy hΓ).symm
    · have := constrainedBase_sig on hΓ 32 (mangle t)
      simp only [sigName, hna, ↓reduceIte] at this
      rw [this]
      cases constrainedBase Γ.constrained (mangle t) 32 <;> simp [sigTy_compositeTy hΓ]
  · have h1 : ∀ k ∈ Γ.constrained, k.name ≠ mangle t := fun k hk => (hst h k hk).1
    have h2 : ∀ k ∈ Γ.constrained, k.name ≠ mangle (sigTy a b t) := fun k hk => (hst h k hk).2
    rw [constrainedBase_none h1, constrainedBase_none (hmem _ h2)]
    exact (sigTy_compositeTy hΓ).symm

/-- The value type of a type constructor with arguments. -/
theorem constrainedValueTy_cons (cs : List ConstrainedDecl) (n : String) (x : LMonoTy)
    (xs : List LMonoTy) : constrainedValueTy cs (.tcons n (x :: xs)) =
      if (arrayElem? (.tcons n (x :: xs))).isSome then arrayValueTy cs (.tcons n (x :: xs))
      else .tcons n ((x :: xs).map (constrainedValueTy cs)) := by
  rw [constrainedValueTy] <;> simp [constrainedValueTyList_eq]

/-- A type constructor that mentions no `c` has arguments that mention none. -/
theorem hasCon_args {c n : String} {args : List LMonoTy}
    (h : (LMonoTy.tcons n args).hasCon c = false) :
    ∀ y ∈ args, y.hasCon c = false := by
  simp only [LMonoTy.hasCon, LMonoTy.hasCon.list_eq, Bool.or_eq_false_iff, List.any_eq_false,
    Bool.not_eq_true] at h
  exact h.2

variable {a b} in
/-- **The value type of a type that mentions no `b` commutes with signature maps**, when the
names of array types are stable (`MangleStable`) and the constrained bases mention no `b`. -/
theorem constrainedValueTy_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ)
    (hm : MangleStable a b Γ) (hbs : SigStable a b Γ) :
    ∀ t : LMonoTy, t.hasCon b = false → constrainedValueTy (sigCtx a b on Γ).constrained
      (sigTy a b t) = sigTy a b (constrainedValueTy Γ.constrained t) := by
  intro t
  induction t with
  | ftvar | bitvec => intro _; rfl
  | tcons n args ih =>
    intro ht
    cases args with
    | nil =>
      rw [sigTy_tcon]
      simp only [constrainedValueTy, constrainedBase_sig on hΓ]
      cases hc : constrainedBase Γ.constrained n 32 with
      | none => simp [sigTy_tcon]
      | some t₀ =>
        simp only [Option.map_some, Option.getD_some, arrayElem_sigTy, Option.isSome_map]
        split
        · rename_i hs
          obtain ⟨k, hk, vs, hkb⟩ := constrainedBase_array 32 n t₀ hc hs
          exact arrayValueTy_sig on hΓ (hbs.bases k hk vs t₀ hkb)
        · rfl
    | cons x xs =>
      have hargs := hasCon_args ht
      have hst := arrayValueTy_sig on hΓ (hm _ ht)
      have harr := arrayElem_sigTy a b (.tcons n (x :: xs))
      rw [sigTy_tcons_cons _ _ _ (List.cons_ne_nil x xs)] at harr hst ⊢
      rw [List.map_cons, constrainedValueTy_cons, constrainedValueTy_cons, ← List.map_cons, harr,
        Option.isSome_map]
      split
      · exact hst
      · rw [sigTy_tcons_cons _ _ _ (by simp), List.map_map, List.map_map]
        simp only [List.map_cons, List.cons.injEq, LMonoTy.tcons.injEq, true_and,
          Function.comp_apply]
        exact ⟨ih x (.head _) (hargs x (.head _)),
          List.map_congr_left fun t ht => ih t (.tail _ ht) (hargs t (.tail _ ht))⟩

variable {a b} in
/-- The composites of a context after a signature map have the same names. -/
theorem isRefName_sig {Γ : UnorderedProgram} (n : String) :
    isRefName (sigCtx a b on Γ) n = isRefName Γ n := by
  simp only [isRefName, UnorderedProgram.findComposite?, sigCtx, List.find?_map, Option.isSome_map]
  rfl

variable {a b} in
/-- **Erasing references commutes with signature maps.** -/
theorem eraseRefs_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) :
    ∀ t : LMonoTy, eraseRefs (sigCtx a b on Γ) (sigTy a b t) = sigTy a b (eraseRefs Γ t) := by
  have hA : ∀ n, n = a ∨ n = b → isRefName Γ n = false := by
    intro n hn
    simp only [isRefName, Bool.or_eq_false_iff, Option.isSome_eq_false_iff]
    refine ⟨?_, ?_⟩
    · rcases hn with rfl | rfl
      · exact hΓ.any.1
      · exact hΓ.any.2
    simp only [UnorderedProgram.findComposite?, Option.isNone_iff_eq_none, List.find?_eq_none,
      beq_iff_eq]
    intro c hc he
    rcases hn with rfl | rfl
    · exact (hΓ.composites c hc).1 he
    · exact (hΓ.composites c hc).2 he
  intro t
  induction t with
  | ftvar | bitvec => rfl
  | tcons n args ih =>
    cases args with
    | nil =>
      rw [sigTy_tcon]
      simp only [eraseRefs, List.isEmpty_nil, Bool.true_and, isRefName_sig on]
      by_cases hna : n = a
      · subst hna
        simp [sigName, hA _ (.inl rfl), hA _ (.inr rfl), eraseRefsList, sigTy_tcon]
      · simp only [sigName, hna, ↓reduceIte]
        split
        · exact (sigTy_compositeTy hΓ).symm
        · simp [eraseRefsList, sigTy_tcon, sigName, hna]
    | cons x xs =>
      rw [sigTy_tcons_cons _ _ _ (List.cons_ne_nil x xs)]
      simp only [eraseRefs, List.isEmpty_cons, Bool.false_and, eraseRefsList_eq, List.isEmpty_map,
        Bool.false_eq_true, ↓reduceIte]
      rw [sigTy_tcons_cons _ _ _ (by simp), List.map_map, List.map_map]
      simp only [List.map_cons, List.cons.injEq, LMonoTy.tcons.injEq, true_and,
        Function.comp_apply]
      exact ⟨ih x (.head _), List.map_congr_left fun t ht => ih t (.tail _ ht)⟩

variable {a b} in
/-- **Erasing a type that mentions no `b` commutes with signature maps.** -/
theorem eraseMono_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (hm : MangleStable a b Γ)
    (hbs : SigStable a b Γ) (t : LMonoTy)
    (ht : t.hasCon b = false) :
    eraseMono (sigCtx a b on Γ) (sigTy a b t) = sigTy a b (eraseMono Γ t) := by
  simp only [eraseMono, constrainedValueTy_sig on hΓ hm hbs t ht, eraseRefs_sig on hΓ]

variable {a b} in
/-- Erasing a type scheme that mentions no `b` commutes with signature maps. -/
theorem eraseTy_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (hm : MangleStable a b Γ)
    (hbs : SigStable a b Γ) (t : LTy)
    (ht : ltyHasCon b t = false) :
    eraseTy (sigCtx a b on Γ) (sigLTy a b t) = sigLTy a b (eraseTy Γ t) := by
  obtain ⟨vs, m⟩ := t
  simp only [ltyHasCon] at ht
  simp [eraseTy, sigLTy, mapLTyTys, eraseMono_sig on hΓ hm hbs m ht]

/-- The field declarations of a context after a signature map. -/
@[expose] def sigField (d : FieldDecl) : FieldDecl := { d with ty := sigLTy a b d.ty }

/-- The fields of a context after a signature map. -/
theorem findField_sig (Γ : UnorderedProgram) (r : FieldRef) :
    (sigCtx a b on Γ).findField? r = (Γ.findField? r).map (sigField a b) := by
  simp only [UnorderedProgram.findField?, UnorderedProgram.findComposite?, sigCtx, List.find?_map,
    Function.comp_def]
  cases Γ.composites.find? (·.name == r.owner) with
  | none => rfl
  | some c =>
    simp only [Option.map_some, Option.bind_some, List.find?_map, Function.comp_def]
    rfl

/-- The declared type of a field after a signature map. -/
theorem fieldDeclTy_sig (d : FieldDecl) : fieldDeclTy (sigField a b d) = sigTy a b (fieldDeclTy d) := by
  rcases d with ⟨n, ⟨vs, t⟩⟩; rfl

/-- A field of a context is a field of one of its composites. -/
theorem findField_owner {Γ : UnorderedProgram} {r : FieldRef} {d : FieldDecl}
    (h : Γ.findField? r = some d) : ∃ c ∈ Γ.composites, c.name = r.owner := by
  simp only [UnorderedProgram.findField?, UnorderedProgram.findComposite?,
    Option.bind_eq_some_iff] at h
  obtain ⟨c, hc, -⟩ := h
  exact ⟨c, List.mem_of_find?_eq_some hc, by simpa using List.find?_some hc⟩

/-- The operators of the guard of a quantifier over objects (`guardObj`), kept by `on`: the
Boolean operators, `Heap.allocated` and `Composite.tag`, the tag of each composite of `Γ`, and the
tag of arrays of each element type `t` that mentions no `b` (or of any `t` when `a = b`), which `on`
maps to the tag of arrays of `t` mapped. -/
@[expose] def GuardOpsKept (Γ : UnorderedProgram) : Prop :=
  on "Bool.And" = "Bool.And" ∧ on "Bool.Or" = "Bool.Or" ∧ on "Bool.Implies" = "Bool.Implies" ∧
    on "Heap.allocated" = "Heap.allocated" ∧ on "Composite.tag" = "Composite.tag" ∧
    (∀ t, (t.hasCon b = false ∨ a = b) → on (arrayTagName t) = arrayTagName (sigTy a b t)) ∧
    ∀ c ∈ Γ.composites, on s!"{c.name}$Tag" = s!"{c.name}$Tag"

/-- The operators the erasure of a read of a location names, kept by `on`: `Heap.read`,
the unsupported term, the field constant of each field of `Γ` and `select`; and the element
field of each element type `t`, which `on` maps to the element field of `t` mapped; and the
operators of the guards of quantifiers over objects (`GuardOpsKept`). -/
@[expose] def ReadOpsKept (Γ : UnorderedProgram) : Prop :=
  on "Heap.read" = "Heap.read" ∧ on "$unsupported" = "$unsupported" ∧
    (∀ r d, Γ.findField? r = some d → on (fieldConstName r) = fieldConstName r) ∧
    on "select" = "select" ∧ (∀ t, on (elemsName t) = elemsName (sigTy a b t)) ∧
    GuardOpsKept a b on Γ

/-- The identity keeps the operators of the erasure of reads. -/
theorem readOpsKept_id (Γ : UnorderedProgram) : ReadOpsKept b b id Γ :=
  ⟨rfl, rfl, fun _ _ _ => rfl, rfl, fun t => by simp [sigTy, LMonoTy.renCon_self],
    rfl, rfl, rfl, rfl, rfl, fun t _ => by simp [sigTy, LMonoTy.renCon_self], fun _ _ => rfl⟩

/-- A signature map of a function type is the function type of the mapped types. -/
theorem sigTy_foldr_arrow (args : List LMonoTy) (res : LMonoTy) :
    sigTy a b (args.foldr LMonoTy.arrow res) = (args.map (sigTy a b)).foldr LMonoTy.arrow
      (sigTy a b res) := by
  induction args with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons, List.map_cons, LMonoTy.arrow]
    rw [sigTy_tcons_cons _ _ _ (List.cons_ne_nil _ _)]
    simp [ih]

/-- A signature map of an application is the application of the mapped terms. -/
theorem sigCExpr_mkApp (f : CExpr) (es : List CExpr) :
    sigCExpr a b on (LExpr.mkApp Core.coreLoc f es) =
      LExpr.mkApp Core.coreLoc (sigCExpr a b on f) (es.map (sigCExpr a b on)) := by
  induction es generalizing f with
  | nil => rfl
  | cons x xs ih => simp only [LExpr.mkApp, List.map_cons]; exact ih _

/-- A signature map of an application of an operator of the heap API. -/
theorem sigCExpr_apiCall (n : String) (args : List LMonoTy) (res : LMonoTy) (es : List CExpr) :
    sigCExpr a b on (apiCall n args res es) =
      apiCall (on n) (args.map (sigTy a b)) (sigTy a b res) (es.map (sigCExpr a b on)) := by
  simp only [apiCall, sigCExpr_mkApp]
  simp only [sigCExpr, LExpr.renSig, LExpr.replaceMetadata, Option.map_some]
  rw [← sigTy, sigTy_foldr_arrow]

/-- A signature map of a curried function type is the curried type of the mapped types. -/
theorem sigTy_mkArrow' (res : LMonoTy) (args : List LMonoTy) :
    sigTy a b (res.mkArrow' args) = (sigTy a b res).mkArrow' (args.map (sigTy a b)) := by
  induction args with
  | nil => rfl
  | cons x xs ih =>
    simp only [LMonoTy.mkArrow'_cons, List.map_cons, ← ih]
    exact LMonoTy.renCon_arrow a b x _

/-- The operator map `on` keeps the state-reading functions of `Γ`: an operator and its image
under `on` name the same state-reading function, or none, and `on` keeps the name of the Core
function of each state-reading function (`StateFunc.heapName`). -/
@[expose] def SfOpsKept (Γ : UnorderedProgram) : Prop :=
  (∀ n, Γ.findStateFunc? (on n) = Γ.findStateFunc? n) ∧
    ∀ f ∈ Γ.stateFunctions, on f.heapName = f.heapName

/-- The signature map keeps the types of the state-reading functions of `Γ` (`sfTys`), and none
of them mentions `b`. -/
@[expose] def SfTysKept (Γ : UnorderedProgram) : Prop :=
  ∀ f ∈ Γ.stateFunctions, ∀ t ∈ sfTys f, sigTy a b t = t ∧ t.hasCon b = false

/-- The identity keeps the state-reading functions. -/
theorem sfOpsKept_id (Γ : UnorderedProgram) : SfOpsKept id Γ :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

/-- A signature map of the Core term of the function of a call of the state-reading function `f`
is that term in the mapped context, when `on` keeps the name of the Core function of `f`, the
map keeps the heap type, and erasing each type of `f` in the mapped context maps its erasure. -/
theorem sigCExpr_callT {Γ : UnorderedProgram} {f : StateFunc} (hon : on f.heapName = f.heapName)
    (hh : sigTy a b heapTy = heapTy)
    (he : ∀ t ∈ sfTys f, eraseMono (sigCtx a b on Γ) t = sigTy a b (eraseMono Γ t))
    (s : StateLabel) : sigCExpr a b on (f.callT Γ s) = f.callT (sigCtx a b on Γ) s := by
  have hl : ((f.globals ++ f.inputs).map fun (x, t) => (x, eraseMono Γ t)).map
      (sigTy a b ∘ (·.2)) = ((f.globals ++ f.inputs).map fun (x, t) =>
        (x, eraseMono (sigCtx a b on Γ) t)).map (·.2) := by
    simp only [List.map_map]
    exact List.map_congr_left fun xt hx =>
      (he xt.2 (List.mem_cons_of_mem _ (List.mem_map_of_mem hx))).symm
  simp only [StateFunc.callT, sigCExpr_mkApp, List.map_map]
  congr 1
  simp only [sigCExpr, LExpr.renSig, LExpr.replaceMetadata, Option.map_some, hon,
    StateFunc.heapFnTy, StateFunc.formals]
  rw [← sigTy, sigTy_mkArrow', he _ (List.mem_cons_self ..), List.map_cons, List.map_cons,
    List.map_map, hh, hl]
  rfl

/-- A signature map of the term of an unsupported read. -/
theorem sigCExpr_unsupportedRead (hon : on "$unsupported" = "$unsupported")
    (m : Core.ExpressionMetadata) (e : CExpr) (h : Core.CoreIdent := heapIdent) :
    sigCExpr a b on (unsupportedRead m e h) =
      unsupportedRead Core.coreLoc (sigCExpr a b on e) h := by
  simp [sigCExpr, unsupportedRead, unsupportedTerm, LExpr.renSig, LExpr.replaceMetadata, hon]

variable {a b} in
/-- A signature map keeps the types of the heap API. -/
theorem sigTy_api {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) :
    sigTy a b heapTy = heapTy ∧ sigTy a b refTy = refTy ∧ ∀ t, sigTy a b (fieldTy t) =
      fieldTy (sigTy a b t) := by
  have := hΓ.api.1
  simp only [heapApiTypeNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at this
  refine ⟨?_, ?_, fun t => ?_⟩
  · rw [heapTy, sigTy_tcon]; simp [sigName, Ne.symm this.2.2.2.1]
  · rw [refTy, sigTy_tcon]; simp [sigName, Ne.symm this.1]
  · rw [fieldTy, sigTy_tcons_cons _ _ _ (List.cons_ne_nil _ _)]; rfl

variable {a b} in
/-- A signature map of the read of an element, whose sorts are no sorts of the heap API and whose
operator map keeps the operators of the erasure of reads, is the read at the mapped type. -/
theorem sigCExpr_elemAtT {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ)
    (hon : ReadOpsKept a b on Γ) (t : LMonoTy) (h o i : CExpr) :
    sigCExpr a b on (elemAtT t h o i) =
      elemAtT (sigTy a b t) (sigCExpr a b on h) (sigCExpr a b on o) (sigCExpr a b on i) := by
  have hint : ¬ "int" = a := fun h => hΓ.reserved.1 (h ▸ (by decide : "int" ∈ reservedSortNames))
  have hI : sigTy a b .int = .int := by simp [sigTy, LMonoTy.renCon_tcons, LMonoTy.int, hint]
  have hmap : ∀ t, sigTy a b (elemMapTy t) = elemMapTy (sigTy a b t) := fun t => by
    simp [elemMapTy, sigTy, LMonoTy.renCon_tcons, LMonoTy.int, hint]
  have hf : LMonoTy.renCon a b (fieldTy (elemMapTy t)) = fieldTy (elemMapTy (sigTy a b t)) :=
    ((sigTy_api hΓ).2.2 _).trans (by rw [hmap])
  simp only [elemAtT, selectT, readT, sigCExpr_apiCall, List.map_cons, List.map_nil, hon.1,
    hon.2.2.2.1, (sigTy_api hΓ).1, sigTy_compositeTy hΓ, (sigTy_api hΓ).2.2, hmap, hI]
  simp [sigCExpr, elemsField, LExpr.renSig, LExpr.replaceMetadata, hon.2.2.2.2.1, hf]

variable {a b} in
/-- A type is `Composite` after a signature map exactly when it is `Composite`. -/
theorem sigTy_eq_compositeTy {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (t : LMonoTy) :
    sigTy a b t = compositeTy ↔ t = compositeTy := by
  obtain ⟨ha, hb⟩ := hΓ.api
  simp only [heapApiTypeNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at ha hb
  cases t with
  | tcons n args =>
    cases args with
    | nil =>
      rw [sigTy_tcon]
      simp only [compositeTy, sigName, LMonoTy.tcons.injEq, and_true]
      split <;> simp_all
    | cons x xs =>
      rw [sigTy_tcons_cons _ _ _ (List.cons_ne_nil x xs)]
      simp [compositeTy]
  | _ => simp [sigTy, LMonoTy.renCon, compositeTy]

variable {a b} in
/-- The erased type of a field, after a signature map. -/
theorem fieldMonoTy_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (hm : MangleStable a b Γ)
    (hbs : SigStable a b Γ) {d : FieldDecl} (hd : (fieldDeclTy d).hasCon b = false) :
    fieldMonoTy (sigCtx a b on Γ) (sigField a b d) = sigTy a b (fieldMonoTy Γ d) := by
  rcases d with ⟨n, ⟨vs, t⟩⟩
  exact eraseMono_sig on hΓ hm hbs t hd

/-! ### The guards of quantifiers over objects -/

/-- A signature map keeps the parents of the composites. -/
theorem parents_sig (Γ : UnorderedProgram) : (sigCtx a b on Γ).parents = Γ.parents := by
  funext n
  simp only [UnorderedProgram.parents, UnorderedProgram.findComposite?, sigCtx, List.find?_map,
    Function.comp_def]
  cases Γ.composites.find? (·.name == n) <;> rfl

/-- A signature map keeps the subtype relation of the composites. -/
theorem isSubtype_sig (Γ : UnorderedProgram) : (sigCtx a b on Γ).isSubtype = Γ.isSubtype := by
  have hgo : ∀ sup n l, UnorderedProgram.isSubtype.go (sigCtx a b on Γ) sup n l =
      UnorderedProgram.isSubtype.go Γ sup n l := by
    intro sup n
    induction n with
    | zero => intro l; rfl
    | succ n ih => intro l; cases l <;> simp only [UnorderedProgram.isSubtype.go, ih, parents_sig]
  funext x y
  simp only [UnorderedProgram.isSubtype, hgo]
  simp [sigCtx]

variable {a b} in
/-- A signature map keeps `bool`, which is a reserved sort name. -/
theorem sigTy_bool {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) : sigTy a b .bool = .bool := by
  have hbool : ¬ "bool" = a := fun h => hΓ.reserved.1 (h ▸ (by decide : "bool" ∈ reservedSortNames))
  simp [sigTy, LMonoTy.renCon_tcons, LMonoTy.bool, hbool]

variable {a b} in
/-- A signature map keeps `Tag`, which is a sort of the heap API. -/
theorem sigTy_tagTy {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) : sigTy a b tagTy = tagTy := by
  have := hΓ.api.1
  simp only [heapApiTypeNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at this
  rw [tagTy, sigTy_tcon]; simp [sigName, Ne.symm this.2.2.1]

variable {a b} in
/-- A signature map of a Boolean operator applied. -/
theorem sigCExpr_boolOpT {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (n : String) (x y : CExpr) :
    sigCExpr a b on (boolOpT n x y) = boolOpT (on n) (sigCExpr a b on x) (sigCExpr a b on y) := by
  have h := sigTy_bool (a := a) (b := b) hΓ
  simp only [sigTy, LMonoTy.bool] at h
  simp [boolOpT, sigCExpr, LExpr.renSig, LExpr.replaceMetadata, LMonoTy.arrow, LMonoTy.bool,
    LMonoTy.renCon_tcons, h]

variable {a b} in
/-- A signature map of a tag test maps its tag names. -/
theorem sigCExpr_tagInT {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (hg : GuardOpsKept a b on Γ)
    (o : CExpr) (ns : List String) :
    sigCExpr a b on (tagInT o ns) = tagInT (sigCExpr a b on o) (ns.map on) := by
  have heq : ∀ n, sigCExpr a b on (.eq Core.coreLoc (tagOfT o) (tagNameT n)) =
      .eq Core.coreLoc (tagOfT (sigCExpr a b on o)) (tagNameT (on n)) := fun n => by
    have h1 := sigCExpr_apiCall a b on "Composite.tag" [compositeTy] tagTy [o]
    rw [hg.2.2.2.2.1, List.map_cons, List.map_nil, sigTy_compositeTy hΓ, sigTy_tagTy hΓ] at h1
    have h2 := sigTy_tagTy (a := a) (b := b) hΓ
    simp only [sigTy] at h2
    simp only [tagOfT] at h1 ⊢
    simp only [sigCExpr, LExpr.renSig, LExpr.replaceMetadata] at h1 ⊢
    simp [h1, tagNameT, h2, sigCExpr, LExpr.renSig, LExpr.replaceMetadata]
  have hor : ∀ (es : List CExpr) (e : CExpr), sigCExpr a b on (es.foldl (boolOpT "Bool.Or") e) =
      (es.map (sigCExpr a b on)).foldl (boolOpT "Bool.Or") (sigCExpr a b on e) := by
    intro es; induction es with
    | nil => intro e; rfl
    | cons x es ih =>
      intro e
      simp only [List.foldl_cons, List.map_cons, ih, sigCExpr_boolOpT on hΓ, hg.2.1]
  cases ns with
  | nil => simp [tagInT, sigCExpr, LExpr.renSig, LExpr.replaceMetadata, LConst.renCon]
  | cons n ns =>
    simp only [tagInT, List.map_cons, List.map_map, hor, heq]
    congr 1
    apply List.map_congr_left; intro n _; simp [heq]

variable {a b} in
/-- A signature map of the guard of a quantifier body is the guard of the mapped parts, for
contexts whose tags of the binder types correspond under `on`. -/
theorem sigCExpr_guardObj {Γ Γ' : UnorderedProgram} (hΓ : NamesFree a b Γ)
    (hg : GuardOpsKept a b on Γ) {ty ty' : Option LMonoTy}
    (ht : binderTags Γ' ty' = (binderTags Γ ty).map (List.map on)) (k : QuantifierKind)
    (h o body : CExpr) :
    sigCExpr a b on (guardObj Γ ty k h o body) =
      guardObj Γ' ty' k (sigCExpr a b on h) (sigCExpr a b on o) (sigCExpr a b on body) := by
  have hal := sigCExpr_apiCall a b on "Heap.allocated" [heapTy, compositeTy] .bool [h, o]
  rw [hg.2.2.2.1, List.map_cons, List.map_cons, List.map_nil, (sigTy_api hΓ).1,
    sigTy_compositeTy hΓ, sigTy_bool hΓ, List.map_cons, List.map_cons, List.map_nil] at hal
  rcases hb : binderTags Γ ty with _ | ns <;> simp only [guardObj, hb, ht, Option.map_none,
    Option.map_some]
  cases k <;> simp only [guardQ, sigCExpr_boolOpT on hΓ, hg.1, hg.2.2.1, allocatedT, hal,
    sigCExpr_tagInT on hΓ hg]

variable {a b} in
/-- A signature map keeps the tags of a binder type, up to `on`, when it keeps the erasure of the
type and the tag of arrays of its element type. -/
theorem binderTags_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (hg : GuardOpsKept a b on Γ)
    {ty : Option LMonoTy}
    (hE : ∀ t, ty = some t → eraseMono (sigCtx a b on Γ) (sigTy a b t) = sigTy a b (eraseMono Γ t))
    (hA : ∀ e, ty = some (.tcons "Array" [e]) → e.hasCon b = false ∨ a = b) :
    binderTags (sigCtx a b on Γ) (ty.map (sigTy a b)) = (binderTags Γ ty).map (List.map on) := by
  cases ty with
  | none => rfl
  | some t =>
    have hobj : isObjBinder (sigCtx a b on Γ) (some (sigTy a b t)) = isObjBinder Γ (some t) := by
      simp only [isObjBinder, hE t rfl, sigTy_eq_compositeTy hΓ]
    simp only [Option.map_some, binderTags, hobj]
    split
    · cases t with
      | ftvar x => simp [sigTy, LMonoTy.renCon]
      | bitvec n => simp [sigTy, LMonoTy.renCon]
      | tcons n args =>
        cases args with
        | nil =>
          rw [sigTy_tcon]
          by_cases hna : n = a
          · subst hna
            have hfa : Γ.composites.any (·.name == n) = false := by
              simp only [List.any_eq_false, beq_iff_eq]; exact fun c hc => (hΓ.composites c hc).1
            have hfb : (sigCtx n b on Γ).composites.any (·.name == b) = false := by
              simp only [sigCtx, List.any_map, List.any_eq_false, Function.comp_def, beq_iff_eq]
              exact fun c hc => (hΓ.composites c hc).2
            simp [sigName, hfa, hfb]
          · have hany : (sigCtx a b on Γ).composites.any (·.name == n) =
                Γ.composites.any (·.name == n) := by
              simp [sigCtx, List.any_map, Function.comp_def]
            simp only [sigName, hna, ite_false, hany, isSubtype_sig]
            split
            · simp only [Option.map_some, Option.some.injEq, sigCtx, List.filter_map,
                List.map_map]
              simp only [Function.comp_def]
              apply List.map_congr_left
              intro c hc
              exact (hg.2.2.2.2.2.2 c ((List.mem_filter.1 hc).1)).symm
            · rfl
        | cons e rest =>
          rw [sigTy_tcons_cons _ _ _ (List.cons_ne_nil e rest)]
          cases rest with
          | nil =>
            by_cases hn : n = "Array"
            · subst hn
              simp [hg.2.2.2.2.2.1 e (hA e rfl)]
            · simp [hn]
          | cons _ _ => simp
    · rfl

/-! ### Constraint predicates under signature maps -/

/-- The name a type scheme that is no array type gives a type, after a signature map. -/
theorem conTyName_sig (t : LTy) (ht : (LTy.toMonoType? t >>= arrayElem?) = none) :
    conTyName? (sigLTy a b t) = (conTyName? t).map (sigName a b) := by
  rcases t with ⟨vs, t⟩
  cases vs with
  | cons => cases t <;> simp [conTyName?, sigLTy, mapLTyTys, sigTy, LMonoTy.renCon]
  | nil =>
    cases t with
    | ftvar | bitvec => rfl
    | tcons n args =>
      cases args with
      | nil => simp [conTyName?, sigLTy, mapLTyTys, sigTy_tcon]
      | cons x xs =>
        rw [sigLTy, mapLTyTys, sigTy_tcons_cons _ _ _ (List.cons_ne_nil x xs)]
        by_cases hn : n = "Array"
        · subst hn
          cases xs with
          | nil => simp [LTy.toMonoType?, arrayElem?] at ht
          | cons => simp [conTyName?]
        · simp [conTyName?, hn]

/-- The name a type scheme that is an array type gives a type, before and after a signature
map: the names `mangle` gives the array type and its map. -/
theorem conTyName_sig_array {t : LTy} {m : LMonoTy}
    (ht : (LTy.toMonoType? t >>= arrayElem?) = some m) :
    ∃ s, t = .forAll [] s ∧ conTyName? t = some (mangle s) ∧
      conTyName? (sigLTy a b t) = some (mangle (sigTy a b s)) := by
  rcases t with ⟨_ | ⟨v, vs⟩, s⟩
  · refine ⟨s, rfl, ?_⟩
    have ht : arrayElem? s = some m := ht
    unfold arrayElem? at ht
    split at ht
    · rename_i e
      rw [sigLTy, mapLTyTys, sigTy_tcons_cons _ _ _ (List.cons_ne_nil _ _)]
      simp [conTyName?, mangledName_eq_mangle]
    · cases ht
  · cases ht

variable {a b} in
/-- **The name a type scheme gives a type, read through `f` after a signature map and through
`g` before**, agree when `f` reads the renamed name as `g` reads the name, both give the default
`d` at every name that is no constrained type of `Γ`, and the name of the type is stable under
the map or names no constrained type before or after it (`MangleStableAt`). -/
theorem conTyName_sig_elim {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) {t : LTy}
    (hst : ∀ s, t = .forAll [] s → MangleStableAt a b Γ s) {β : Type} (d : β)
    (f g : String → β) (hf : ∀ n, (∀ k ∈ Γ.constrained, k.name ≠ n) → f n = d)
    (hg : ∀ n, (∀ k ∈ Γ.constrained, k.name ≠ n) → g n = d)
    (hfg : ∀ n, f (sigName a b n) = g n) :
    ((conTyName? (sigLTy a b t)).map f).getD d = ((conTyName? t).map g).getD d := by
  cases harr : (LTy.toMonoType? t >>= arrayElem?) with
  | none =>
    rw [conTyName_sig a b t harr]
    cases conTyName? t <;> simp [hfg]
  | some m =>
    obtain ⟨s, rfl, h1, h2⟩ := conTyName_sig_array a b harr
    rw [h1, h2]
    simp only [Option.map_some, Option.getD_some]
    by_cases h : mangle (sigTy a b s) = mangle s
    · rw [h]
      by_cases hna : mangle s = a
      · rw [hf _ fun k hk => hna ▸ (hΓ.constrained k hk).1, ← hfg, hna]
        simp only [sigName, ↓reduceIte]
        exact (hf _ fun k hk => (hΓ.constrained k hk).2).symm
      · rw [← hfg]; simp [sigName, hna]
    · have := hst s rfl h
      rw [hf _ fun k hk => (this k hk).2, hg _ fun k hk => (this k hk).1]

/-- An option read with default `none` is its bind. -/
theorem getD_map_none {α β : Type} (o : Option α) (f : α → Option β) :
    (o.map f).getD none = o.bind f := by
  cases o <;> rfl

/-- The constrained types of a context after a signature map. -/
theorem find_sigCtx_constrained (Γ : UnorderedProgram) (n : String) :
    (sigCtx a b on Γ).constrained.find? (·.name == n) =
      (Γ.constrained.find? (·.name == n)).map fun c =>
        { c with base := sigLTy a b c.base, constraint := sigExpr a b on c.constraint } := by
  simp only [sigCtx, List.find?_map]; rfl

variable {a b} in
/-- A name that is not a constrained type has no constrained type of that name. -/
theorem find_constrained_none {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) {n : String}
    (hn : n = a ∨ n = b) : Γ.constrained.find? (·.name == n) = none := by
  rw [List.find?_eq_none]
  intro c hc
  rcases hn with rfl | rfl
  · simpa using (hΓ.constrained c hc).1
  · simpa using (hΓ.constrained c hc).2

/-- A list read through an option with default `[]`, then mapped. -/
theorem map_getD_map {α β γ : Type} (o : Option α) (g : α → List β) (F : β → γ) :
    ((o.map g).getD []).map F = (o.map fun x => (g x).map F).getD [] := by
  cases o <;> rfl

/-- The atoms of a name that no constrained type has are none. -/
theorem atomsFuel_none {cs : List ConstrainedDecl} {n : String} (h : ∀ k ∈ cs, k.name ≠ n)
    (e : Expr) : ∀ fuel, atomsFuel cs n e fuel = []
  | 0 => rfl
  | _ + 1 => by
    have : cs.find? (·.name == n) = none := List.find?_eq_none.2 fun k hk => by simpa using h k hk
    simp [atomsFuel, this]

/-- A name that no constrained type of a context has, none of the context after a signature map
has. -/
theorem sigCtx_constrained_ne {Γ : UnorderedProgram} {n : String}
    (h : ∀ k ∈ Γ.constrained, k.name ≠ n) : ∀ k ∈ (sigCtx a b on Γ).constrained, k.name ≠ n := by
  intro k hk
  simp only [sigCtx, List.mem_map] at hk
  obtain ⟨k, hk, rfl⟩ := hk
  exact h k hk

variable {a b} in
/-- The atoms of the constraint of a constrained type, after a signature map, read at the
renamed name, when the names of the bases of the constrained types are stable
(`SigStable`). -/
theorem atomsFuel_sigName {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (hbs : SigStable a b Γ)
    (e : Expr) :
    ∀ (fuel : Nat) (n : String),
      atomsFuel (sigCtx a b on Γ).constrained (sigName a b n) (sigExpr a b on e) fuel =
        (atomsFuel Γ.constrained n e fuel).map fun (f, x) => (f, sigExpr a b on x) := by
  intro fuel
  induction fuel with
  | zero => intro n; rfl
  | succ fuel ih =>
    intro n
    by_cases hna : n = a
    · subst hna
      simp only [sigName, ↓reduceIte, atomsFuel, find_sigCtx_constrained,
        find_constrained_none hΓ (.inr rfl), find_constrained_none hΓ (.inl rfl), Option.map_none,
        List.map_nil]
    · simp only [sigName, hna, ↓reduceIte, atomsFuel, find_sigCtx_constrained]
      cases hc : Γ.constrained.find? (·.name == n) with
      | none => rfl
      | some c =>
        simp only [Option.map_some, List.map_append, List.map_cons, List.map_nil,
          sigExpr_substFvars]
        congr 1
        rw [map_getD_map]
        refine conTyName_sig_elim hΓ
          (fun s hs => hbs.bases c (List.mem_of_find?_eq_some hc) [] s hs)
          [] _ _
          (fun n h => atomsFuel_none (sigCtx_constrained_ne a b on h) _ _)
          (fun n h => by rw [atomsFuel_none h]; rfl) (fun n => ?_)
        exact ih n

variable {a b} in
/-- The atoms of the constraint of a constrained type, after a signature map. -/
theorem atomsFuel_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (hbs : SigStable a b Γ)
    (e : Expr) (fuel : Nat)
    (n : String) :
    atomsFuel (sigCtx a b on Γ).constrained n (sigExpr a b on e) fuel =
      (atomsFuel Γ.constrained n e fuel).map fun (f, x) => (f, sigExpr a b on x) := by
  by_cases hna : n = a
  · subst hna
    cases fuel with
    | zero => rfl
    | succ fuel =>
      simp only [atomsFuel, find_sigCtx_constrained, find_constrained_none hΓ (.inl rfl),
        Option.map_none, List.map_nil]
  · have := atomsFuel_sigName on hΓ hbs e fuel n
    simp only [sigName, hna, ↓reduceIte] at this
    exact this

/-- The conjunction of mapped conditions is the mapped conjunction. -/
theorem conjoin_sig (ha : a ≠ "bool") (hon : on "Bool.And" = "Bool.And") (l : List Expr) :
    conjoin (l.map (sigExpr a b on)) = (conjoin l).map (sigExpr a b on) := by
  cases l with
  | nil => rfl
  | cons e es =>
    simp only [List.map_cons, conjoin, Option.map_some, Option.some.injEq]
    induction es generalizing e with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.foldl_cons, ← ih]
      congr 1
      simp [sigExpr, mkAnd, boolOpTy, mkApp, Expr.renSig, Expr.coreMd, LMonoTy.arrow,
        LMonoTy.bool, LMonoTy.renCon_tcons, Ne.symm ha, hon]

variable {a b} in
/-- **The constraint of a constrained type commutes with signature maps.** -/
theorem pred_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (hbs : SigStable a b Γ)
    (hon : on "Bool.And" = "Bool.And")
    (n : String) (e : Expr) (co : Bool) :
    pred (sigCtx a b on Γ).constrained n (sigExpr a b on e) co =
      (pred Γ.constrained n e co).map (sigExpr a b on) := by
  simp only [pred, atomsFuel_sig on hΓ hbs,
    ← conjoin_sig a b on (fun h => hΓ.reserved.1 (h ▸ by decide)) hon]
  congr 1
  have hlen : (sigCtx a b on Γ).constrained.length = Γ.constrained.length := by simp [sigCtx]
  rw [hlen]
  generalize atomsFuel Γ.constrained n e (Γ.constrained.length + 1) = l
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, List.filter_cons]
    split <;> simp_all

/-! ### The ranges of quantifier binders -/

/-- The Core term of an expression after a signature map is the signature map of its Core
term. -/
theorem toCore?_sig : ∀ e : Expr,
    LocExpr.toCore? (sigExpr a b on e) = (LocExpr.toCore? e).map (sigCExpr a b on)
  | .const .. | .op .. | .bvar .. => rfl
  | .read _ (.var _) _ => rfl
  | .read _ (.field ..) _ | .read _ (.elem ..) _ | .read _ (.stateAt ..) _ => rfl
  | .abs _ _ _ e => by
    have ih := toCore?_sig e
    simp only [sigExpr] at ih
    simp only [sigExpr, Expr.renSig, Expr.coreMd, LocExpr.toCore?, ih, Option.map_map]
    cases LocExpr.toCore? e <;> rfl
  | .quant _ _ _ _ tr e => by
    have ih1 := toCore?_sig tr
    have ih2 := toCore?_sig e
    simp only [sigExpr] at ih1 ih2
    simp only [sigExpr, Expr.renSig, Expr.coreMd, LocExpr.toCore?, ih1, ih2]
    cases LocExpr.toCore? tr <;> cases LocExpr.toCore? e <;> rfl
  | .app _ f x => by
    have ih1 := toCore?_sig f
    have ih2 := toCore?_sig x
    simp only [sigExpr] at ih1 ih2
    simp only [sigExpr, Expr.renSig, Expr.coreMd, LocExpr.toCore?, ih1, ih2]
    cases LocExpr.toCore? f <;> cases LocExpr.toCore? x <;> rfl
  | .eq _ f x => by
    have ih1 := toCore?_sig f
    have ih2 := toCore?_sig x
    simp only [sigExpr] at ih1 ih2
    simp only [sigExpr, Expr.renSig, Expr.coreMd, LocExpr.toCore?, ih1, ih2]
    cases LocExpr.toCore? f <;> cases LocExpr.toCore? x <;> rfl
  | .ite _ c t e => by
    have ih1 := toCore?_sig c
    have ih2 := toCore?_sig t
    have ih3 := toCore?_sig e
    simp only [sigExpr] at ih1 ih2 ih3
    simp only [sigExpr, Expr.renSig, Expr.coreMd, LocExpr.toCore?, ih1, ih2, ih3]
    cases LocExpr.toCore? c <;> cases LocExpr.toCore? t <;> cases LocExpr.toCore? e <;> rfl

/-- A signature map commutes with closing a variable without annotation. -/
theorem sigCExpr_varClose (k : Nat) (x : Core.CoreIdent) (g : CExpr) :
    sigCExpr a b on (LExpr.varClose k (x, none) g) =
      LExpr.varClose k (x, none) (sigCExpr a b on g) := by
  induction g generalizing k with
  | read m y ty =>
    by_cases hy : x = y
    · subst hy
      cases ty <;> simp [LExpr.varClose, sigCExpr, LExpr.renSig, LExpr.replaceMetadata]
    · have h1 : (x == y) = false := by simpa using hy
      simp [LExpr.varClose, sigCExpr, LExpr.renSig, LExpr.replaceMetadata, h1]
  | _ => simp_all [LExpr.varClose, sigCExpr, LExpr.renSig, LExpr.replaceMetadata]

/-! ### Constraints that mention no type -/

section DynFree

variable {d : String}

/-- An application of operands that mention no `d` mentions no `d`. -/
theorem hasCon_mkApp {g : Expr} (hg : g.hasCon d = false) :
    ∀ {es : List Expr}, (∀ e ∈ es, e.hasCon d = false) → (mkApp g es).hasCon d = false
  | [], _ => hg
  | e :: es, h => by
    simp only [mkApp, List.foldl_cons]
    exact hasCon_mkApp (g := .app Core.coreLoc g e) (by simp [Expr.hasCon, hg, h e (.head _)])
      fun x hx => h x (.tail _ hx)

mutual
/-- Substituting expressions that mention no `d` in one that mentions no `d` gives one that
mentions no `d`. -/
theorem hasCon_substFvars {σ : List (String × Expr)} (hσ : ∀ p ∈ σ, p.2.hasCon d = false) :
    ∀ e : Expr, e.hasCon d = false → (substFvars σ e).hasCon d = false
  | .const .. | .op .. | .bvar .. => fun he => by simpa [substFvars, mapExpr] using he
  | .read m l ty => fun he => hasCon_substFvars_read hσ m ty l he
  | .abs m n ty e => fun he => by
    have ih := hasCon_substFvars hσ e
    simp only [substFvars] at ih ⊢
    rw [mapExpr.eq_def]
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at he ⊢
    exact ⟨he.1, ih he.2⟩
  | .quant m k n ty tr e => fun he => by
    have ih1 := hasCon_substFvars hσ tr
    have ih2 := hasCon_substFvars hσ e
    simp only [substFvars] at ih1 ih2 ⊢
    rw [mapExpr.eq_def]
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at he ⊢
    exact ⟨⟨he.1.1, ih1 he.1.2⟩, ih2 he.2⟩
  | .app m f x => fun he => by
    have ih1 := hasCon_substFvars hσ f
    have ih2 := hasCon_substFvars hσ x
    simp only [substFvars] at ih1 ih2 ⊢
    rw [mapExpr.eq_def]
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at he ⊢
    exact ⟨ih1 he.1, ih2 he.2⟩
  | .eq m f x => fun he => by
    have ih1 := hasCon_substFvars hσ f
    have ih2 := hasCon_substFvars hσ x
    simp only [substFvars] at ih1 ih2 ⊢
    rw [mapExpr.eq_def]
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at he ⊢
    exact ⟨ih1 he.1, ih2 he.2⟩
  | .ite m c t e => fun he => by
    have ih1 := hasCon_substFvars hσ c
    have ih2 := hasCon_substFvars hσ t
    have ih3 := hasCon_substFvars hσ e
    simp only [substFvars] at ih1 ih2 ih3 ⊢
    rw [mapExpr.eq_def]
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at he ⊢
    exact ⟨⟨ih1 he.1.1, ih2 he.1.2⟩, ih3 he.2⟩
/-- `hasCon_substFvars` for a read. -/
theorem hasCon_substFvars_read {σ : List (String × Expr)} (hσ : ∀ p ∈ σ, p.2.hasCon d = false)
    (m : Core.ExpressionMetadata) (ty : Option LMonoTy) : ∀ l : Location,
    Expr.hasCon d (.read m l ty) = false → (substFvars σ (.read m l ty)).hasCon d = false
  | .var x => fun he => by
    simp only [substFvars]
    rw [mapExpr.eq_def]
    cases hl : σ.lookup x.name with
    | none => simpa [hl, mapLocExprsIn] using he
    | some r =>
      obtain ⟨l₁, l₂, hl', -⟩ := List.lookup_eq_some_iff.1 hl
      simpa [hl] using hσ (x.name, r) (by rw [hl']; simp)
  | .field r f => fun he => by
    have ih := hasCon_substFvars hσ r
    simp only [substFvars] at ih ⊢
    rw [mapExpr.eq_def]
    simp only [Expr.hasCon, Location.hasCon, mapLocExprsIn, Bool.or_eq_false_iff] at he ⊢
    exact ⟨he.1, ih he.2⟩
  | .elem x i => fun he => by
    have ih1 := hasCon_substFvars hσ x
    have ih2 := hasCon_substFvars hσ i
    simp only [substFvars] at ih1 ih2 ⊢
    rw [mapExpr.eq_def]
    simp only [Expr.hasCon, Location.hasCon, mapLocExprsIn, Bool.or_eq_false_iff] at he ⊢
    exact ⟨he.1, ih1 he.2.1, ih2 he.2.2⟩
  | .stateAt e l => fun he => by
    simp only [substFvars]
    rw [mapExpr.eq_def]
    simpa [mapLocExprsIn] using he
end

/-- The atoms of a constraint on an expression that mentions no `d` mention no `d`, when no
constraint does. -/
theorem hasCon_atomsFuel {cs : List ConstrainedDecl}
    (hcs : ∀ k ∈ cs, k.constraint.hasCon d = false) {e : Expr} (he : e.hasCon d = false) :
    ∀ fuel n, ∀ a ∈ atomsFuel cs n e fuel, a.2.hasCon d = false := by
  intro fuel
  induction fuel with
  | zero => intro n a ha; cases ha
  | succ fuel ih =>
    intro n a ha
    simp only [atomsFuel] at ha
    split at ha
    · cases ha
    · rename_i c hc
      rcases List.mem_append.1 ha with ha | ha
      · cases hb : conTyName? c.base with
        | none => simp [hb] at ha
        | some b =>
          simp only [hb, Option.map_some, Option.getD_some] at ha
          exact ih b a ha
      · simp only [List.mem_singleton] at ha
        subst ha
        exact hasCon_substFvars (by simpa using he) _ (hcs c (List.mem_of_find?_eq_some hc))

/-- A conjunction of expressions that mention no `d` mentions no `d`, for `d` other than `bool`,
which the conjunction's operator mentions. -/
theorem hasCon_conjoin (hd : d ≠ "bool") :
    ∀ {l : List Expr} {p : Expr}, (∀ e ∈ l, e.hasCon d = false) →
    conjoin l = some p → p.hasCon d = false
  | [], _, _, h => by cases h
  | e :: es, p, hl, h => by
    simp only [conjoin, Option.some.injEq] at h
    subst h
    suffices hs : ∀ (xs : List Expr) (acc : Expr), acc.hasCon d = false →
        (∀ x ∈ xs, x.hasCon d = false) →
        (xs.foldl mkAnd acc).hasCon d = false from
      hs es e (hl e (.head _)) fun x hx => hl x (.tail _ hx)
    intro xs
    induction xs with
    | nil => exact fun _ h _ => h
    | cons x xs ih =>
      intro acc hacc hx
      refine ih _ ?_ fun y hy => hx y (.tail _ hy)
      exact hasCon_mkApp (by simp [Expr.hasCon, boolOpTy, LMonoTy.hasCon, LMonoTy.hasCon.list,
        LMonoTy.arrow, LMonoTy.bool, Ne.symm hd]) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro _ (rfl | rfl)
        · exact hacc
        · exact hx _ (.head _))

/-- The constraint check of an expression that mentions no `d` mentions no `d`, when no
constraint does and `d` is not `bool`. -/
theorem hasCon_pred {cs : List ConstrainedDecl} (hcs : ∀ k ∈ cs, k.constraint.hasCon d = false)
    {e : Expr} (he : e.hasCon d = false) {n : String} {co : Bool} {p : Expr}
    (h : pred cs n e co = some p) (hd : d ≠ "bool" := by decide) : p.hasCon d = false := by
  refine hasCon_conjoin hd (fun x hx => ?_) h
  simp only [List.mem_map, List.mem_filter] at hx
  obtain ⟨a, ⟨ha, -⟩, rfl⟩ := hx
  exact hasCon_atomsFuel hcs he _ _ a ha

/-- The atoms of the range of a binder of a constrained type (`rangeAtoms`) mention no `d`, when
no constraint does. -/
theorem hasCon_rangeAtoms {Γ : UnorderedProgram}
    (hcs : ∀ k ∈ Γ.constrained, k.constraint.hasCon d = false) {c : String} {p : Expr}
    (hp : p ∈ rangeAtoms Γ c) : p.hasCon d = false := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
  exact hasCon_atomsFuel hcs (by simp [mkFvar, Expr.hasCon, Location.hasCon]) _ _ a ha

end DynFree

/-- A signature map renames the annotations of the free variables and keeps their names. -/
theorem freeVars_sigCExpr (g : CExpr) :
    (sigCExpr a b on g).freeVars = g.freeVars.map fun p => (p.1, p.2.map (LMonoTy.renCon a b)) := by
  induction g with
  | read m x ty => simp [sigCExpr, LExpr.renSig, LExpr.replaceMetadata]
  | _ => simp_all [sigCExpr, LExpr.renSig, LExpr.replaceMetadata]

/-- A signature map keeps whether a term is closed. -/
theorem closed_sigCExpr (g : CExpr) : (sigCExpr a b on g).closed = g.closed := by
  simp [LExpr.closed, freeVars_sigCExpr]

/-- A signature map keeps the loose bound variables of a term. -/
theorem lcAt_sigCExpr (g : CExpr) : ∀ k, LExpr.lcAt k (sigCExpr a b on g) = LExpr.lcAt k g := by
  induction g with
  | _ => intro k; simp_all [sigCExpr, LExpr.renSig, LExpr.replaceMetadata, LExpr.lcAt]

variable {a b} in
/-- A signature map that renames no type to `$Stamp` and none from it keeps whether a term has an
abstraction over `$Stamp`. -/
theorem stampAbsFree_sigCExpr (hs : ∀ t, LMonoTy.renCon a b t = stampTy ↔ t = stampTy)
    (g : CExpr) : stampAbsFree (sigCExpr a b on g) = stampAbsFree g := by
  induction g with
  | abs m n ty e ih =>
    have hty : (ty.map (LMonoTy.renCon a b) ≠ some stampTy) ↔ (ty ≠ some stampTy) := by
      cases ty <;> simp [hs]
    simp only [sigCExpr, LExpr.renSig, LExpr.replaceMetadata, stampAbsFree] at ih ⊢
    simp only [ih, hty]
  | _ => simp_all [sigCExpr, LExpr.renSig, LExpr.replaceMetadata, stampAbsFree]

/-- A renaming of a type constructor other than `$Stamp` to one other than `$Stamp` renames no
type to `$Stamp` and none from it. -/
theorem renCon_eq_stampTy_iff {a b : String} (ha : a ≠ "$Stamp") (hb : b ≠ "$Stamp")
    (t : LMonoTy) : LMonoTy.renCon a b t = stampTy ↔ t = stampTy := by
  cases t with
  | tcons n args =>
    rw [LMonoTy.renCon_tcons]
    by_cases hn : args = [] ∧ n = a
    · obtain ⟨rfl, rfl⟩ := hn
      simp [stampTy, hb, ha]
    · simp only [hn, ↓reduceIte, stampTy, LMonoTy.tcons.injEq, List.map_eq_nil_iff]
  | _ => simp [LMonoTy.renCon, stampTy]

/-- A name no constrained type has has no class base. -/
theorem classBase?_none {classes : List TypeName} {cs : List ConstrainedDecl} {n : String}
    (h : ∀ k ∈ cs, k.name ≠ n) : ∀ fuel, classBase? classes cs n fuel = none
  | 0 => rfl
  | _ + 1 => by
    have : cs.find? (·.name == n) = none := List.find?_eq_none.2 fun k hk => by simpa using h k hk
    simp [classBase?, this]

variable {a b} in
/-- A signature map keeps the class bases of the constrained types. -/
theorem classBase?_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) :
    ∀ fuel n, classBase? (Γ.composites.map (·.name)) (sigCtx a b on Γ).constrained n fuel =
      classBase? (Γ.composites.map (·.name)) Γ.constrained n fuel := by
  intro fuel
  induction fuel with
  | zero => intro n; rfl
  | succ fuel ih =>
    intro n
    simp only [classBase?, find_sigCtx_constrained]
    cases hc : Γ.constrained.find? (·.name == n) with
    | none => rfl
    | some c =>
      rcases c with ⟨cn, ⟨vs, t⟩, cb, cc, cw, cf, ccomp, csum⟩
      simp only [Option.map_some]
      cases t with
      | ftvar => rfl
      | bitvec => rfl
      | tcons n' args =>
        cases args with
        | cons x xs => simp [sigLTy, mapLTyTys, sigTy, LMonoTy.renCon_tcons]
        | nil =>
          simp only [sigLTy, mapLTyTys, sigTy_tcon]
          by_cases hna : n' = a
          · subst hna
            have h1 : (Γ.composites.map (·.name)).contains n' = false := by
              simp only [List.contains_eq_any_beq, List.any_map, List.any_eq_false,
                Function.comp_def, beq_iff_eq]
              exact fun c hc h => (hΓ.composites c hc).1 h.symm
            have h2 : (Γ.composites.map (·.name)).contains b = false := by
              simp only [List.contains_eq_any_beq, List.any_map, List.any_eq_false,
                Function.comp_def, beq_iff_eq]
              exact fun c hc h => (hΓ.composites c hc).2 h.symm
            simp only [sigName, ↓reduceIte, h1, h2, Bool.false_eq_true]
            rw [classBase?_none (sigCtx_constrained_ne _ _ on fun k hk => (hΓ.constrained k hk).2),
              classBase?_none fun k hk => (hΓ.constrained k hk).1]
          · simp only [sigName, hna, ↓reduceIte, ih]

variable {a b} in
/-- A signature map of the objects of a class allocated in the heap (`classRange`) is that
condition in the mapped context, on the mapped object. -/
theorem sigCExpr_classRange {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ)
    (hg : GuardOpsKept a b on Γ) (c : TypeName) (o : CExpr) (s : StateLabel) :
    sigCExpr a b on (classRange Γ c o s) =
      classRange (sigCtx a b on Γ) c (sigCExpr a b on o) s := by
  have hal := sigCExpr_apiCall a b on "Heap.allocated" [heapTy, compositeTy] .bool
    [.read Core.coreLoc (s.ident heapIdent) none, o]
  rw [hg.2.2.2.1, List.map_cons, List.map_cons, List.map_nil, (sigTy_api hΓ).1,
    sigTy_compositeTy hΓ, sigTy_bool hΓ, List.map_cons, List.map_cons, List.map_nil] at hal
  have hh : sigCExpr a b on (.read Core.coreLoc (s.ident heapIdent) none) =
      .read Core.coreLoc (s.ident heapIdent) none := by
    simp [sigCExpr, LExpr.renSig, LExpr.replaceMetadata]
  rw [hh] at hal
  simp only [classRange, sigCExpr_boolOpT on hΓ, hg.1, allocatedT, hal, sigCExpr_tagInT on hΓ hg,
    isSubtype_sig]
  congr 2
  simp only [sigCtx, List.filter_map, List.map_map]
  simp only [Function.comp_def]
  apply List.map_congr_left
  intro d hd
  exact hg.2.2.2.2.2.2 d (List.mem_filter.1 hd).1

variable {a b} in
/-- `sigCExpr_classRange` with the heap read as a term `h` that the map keeps. -/
theorem sigCExpr_classRangeAt {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ)
    (hg : GuardOpsKept a b on Γ) (c : TypeName) (h o : CExpr) (hh : sigCExpr a b on h = h) :
    sigCExpr a b on (boolOpT "Bool.And" (allocatedT h o)
        (tagInT o ((Γ.composites.filter (Γ.isSubtype ·.name c)).map fun d => s!"{d.name}$Tag"))) =
      boolOpT "Bool.And" (allocatedT h (sigCExpr a b on o))
        (tagInT (sigCExpr a b on o) (((sigCtx a b on Γ).composites.filter
          ((sigCtx a b on Γ).isSubtype ·.name c)).map fun d => s!"{d.name}$Tag")) := by
  have hal := sigCExpr_apiCall a b on "Heap.allocated" [heapTy, compositeTy] .bool [h, o]
  rw [hg.2.2.2.1, List.map_cons, List.map_cons, List.map_nil, (sigTy_api hΓ).1,
    sigTy_compositeTy hΓ, sigTy_bool hΓ, List.map_cons, List.map_cons, List.map_nil] at hal
  rw [hh] at hal
  simp only [sigCExpr_boolOpT on hΓ, hg.1, allocatedT, hal, sigCExpr_tagInT on hΓ hg,
    isSubtype_sig]
  congr 2
  simp only [sigCtx, List.filter_map, List.map_map]
  simp only [Function.comp_def]
  apply List.map_congr_left
  intro d hd
  exact hg.2.2.2.2.2.2 d (List.mem_filter.1 hd).1

/-- The operator map keeps the operators of the range of a nullable binder (`nullRangeT`) that
are not those of a guard (`GuardOpsKept`): `NullableRef..isNull` and `NullableRef..value!`. -/
@[expose] def NullOpsKept : Prop :=
  on s!"{nullableName}..isNull" = s!"{nullableName}..isNull" ∧
    on s!"{nullableName}..value!" = s!"{nullableName}..value!"

/-- The identity keeps the operators of the range of a nullable binder. -/
theorem nullOpsKept_id : NullOpsKept id := ⟨rfl, rfl⟩

variable {a b on} in
/-- A signature map keeps the range of a nullable binder (`nullRangeT`) of a type it keeps, in a
heap it keeps, when it keeps the operators of the range. -/
theorem sigCExpr_nullRangeT {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ)
    (hg : GuardOpsKept a b on Γ) (hnull : NullOpsKept on) {t : LMonoTy} (ht : sigTy a b t = t)
    (h o : CExpr) (hh : sigCExpr a b on h = h) :
    sigCExpr a b on (nullRangeT t h o) = nullRangeT t h (sigCExpr a b on o) := by
  simp only [nullRangeT, sigCExpr_boolOpT on hΓ, hg.2.1, isNullT, allocatedT, nullableValueT,
    sigCExpr_apiCall, List.map_cons, List.map_nil, hnull.1, hnull.2, hg.2.2.2.1, ht, sigTy_bool hΓ,
    sigTy_compositeTy hΓ, (sigTy_api hΓ).1, hh]

variable {a b} in
/-- The atoms of the range of a binder of a constrained type (`rangeAtoms`), after a signature
map. -/
theorem rangeAtoms_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (hbs : SigStable a b Γ)
    (c : String) : rangeAtoms (sigCtx a b on Γ) c = (rangeAtoms Γ c).map (sigExpr a b on) := by
  have hlen : (sigCtx a b on Γ).constrained.length = Γ.constrained.length := by simp [sigCtx]
  have h := atomsFuel_sig on hΓ hbs (mkFvar quantRangeVar) (Γ.constrained.length + 1) c
  rw [show sigExpr a b on (mkFvar quantRangeVar) = mkFvar quantRangeVar from rfl] at h
  simp only [rangeAtoms, hlen, h, List.map_map]
  rfl

variable {a b} in
/-- **The constraint part of a range commutes with signature maps** (`predRangeWith`), when the
reading of each of its atoms does and the map keeps Core's `Bool.And`. -/
theorem predRangeWith_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (hbs : SigStable a b Γ)
    (hand : on "Bool.And" = "Bool.And") (c : String) {L L' : Expr → Option CExpr}
    (hR : ∀ p ∈ rangeAtoms Γ c, L' (sigExpr a b on p) = (L p).map (sigCExpr a b on)) :
    predRangeWith (sigCtx a b on Γ) L' c = (predRangeWith Γ L c).map (sigCExpr a b on) := by
  simp only [predRangeWith, rangeAtoms_sig on hΓ hbs, List.mapM_option_map hR]
  cases (rangeAtoms Γ c).mapM L with
  | none => rfl
  | some gs =>
    simp only [Option.map_some, bind, Option.bind_some]
    exact conjoinT_map _ (fun x y => by rw [sigCExpr_boolOpT on hΓ, hand]) gs

variable {a b} in
/-- **The constraint part of a range commutes with signature maps** (`predRange`), when the Core
term of each of its atoms does and the map keeps Core's `Bool.And`. -/
theorem predRange_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (hbs : SigStable a b Γ)
    (hand : on "Bool.And" = "Bool.And") (c : String)
    (hR : ∀ p ∈ rangeAtoms Γ c, LocExpr.lowerRange (sigCtx a b on Γ) (sigExpr a b on p) =
      (LocExpr.lowerRange Γ p).map (sigCExpr a b on)) :
    predRange (sigCtx a b on Γ) c = (predRange Γ c).map (sigCExpr a b on) :=
  predRangeWith_sig on hΓ hbs hand c hR

variable {a b} in
/-- A signature map that renames no type to `$Stamp` and none from it commutes with the constraint
part of a range (`conPart`) in a heap it keeps. -/
theorem conPart_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ)
    (hstamp : ∀ t, LMonoTy.renCon a b t = stampTy ↔ t = stampTy) (g h : CExpr)
    (hh : sigCExpr a b on h = h) :
    conPart (sigCExpr a b on g) h = (conPart g h).map (sigCExpr a b on) := by
  have hrk : ∀ x, rangeOk (sigCExpr a b on x) = rangeOk x := fun x => by
    simp only [rangeOk, closed_sigCExpr, stampAbsFree_sigCExpr on hstamp, lcAt_sigCExpr]
  have hH : LMonoTy.renCon a b heapTy = heapTy := (sigTy_api hΓ).1
  have habs : sigCExpr a b on (heapAbs g) = heapAbs (sigCExpr a b on g) := by
    have h1 : sigCExpr a b on (heapAbs g) = .abs Core.coreLoc "$h" (some heapTy)
        (sigCExpr a b on (LExpr.varClose 0 (heapIdent, none)
          (LExpr.varClose 1 (⟨quantRangeVar, ()⟩, none) g))) := by
      simp [heapAbs, sigCExpr, LExpr.renSig, LExpr.replaceMetadata, hH]
    rw [h1, sigCExpr_varClose, sigCExpr_varClose]; rfl
  unfold conPart
  rw [← sigCExpr_varClose, hrk, ← habs, hrk]
  split
  · rfl
  · split
    · simp only [Option.map_some, Option.some.injEq]
      conv => rhs; rw [show sigCExpr a b on (.app Core.coreLoc (heapAbs g) h) =
        .app Core.coreLoc (sigCExpr a b on (heapAbs g)) (sigCExpr a b on h) from rfl]
      rw [hh]
    · rfl

variable {a b} in
/-- **The range of a quantifier binder with the heap read as a term commutes with signature maps**
(`rangeWith`), when the map keeps the tags of the binder type (`binderTags_sig`), the two names are
equal or neither is that of nullable references, the map keeps the operators of the range of a
nullable binder and the term of the heap, and the constraint parts commute with it. -/
theorem rangeWith_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ)
    (hg : GuardOpsKept a b on Γ) {ty : Option LMonoTy}
    (hE : ∀ t, ty = some t → eraseMono (sigCtx a b on Γ) (sigTy a b t) = sigTy a b (eraseMono Γ t))
    (hA : ∀ e, ty = some (.tcons "Array" [e]) → e.hasCon b = false ∨ a = b)
    (hab : a = b ∨ (a ≠ nullableName ∧ b ≠ nullableName))
    (hstamp : ∀ t, LMonoTy.renCon a b t = stampTy ↔ t = stampTy)
    (hnull : nullBinder ty = true → NullOpsKept on)
    {P P' : String → Option CExpr} (hP : ∀ c, P' c = (P c).map (sigCExpr a b on))
    (h : CExpr) (hh : sigCExpr a b on h = h) :
    rangeWith (sigCtx a b on Γ) P' (ty.map (sigTy a b)) h =
      (rangeWith Γ P ty h).map (sigCExpr a b on) := by
  have hbt := binderTags_sig on hΓ hg hE hA
  have hna : sigName a b nullableName = nullableName := by
    rcases hab with hab | hab
    · subst hab; simp only [sigName]; split <;> simp_all
    · simp [sigName, Ne.symm hab.1]
  unfold rangeWith
  rw [hbt, Option.isSome_map]
  split
  · rfl
  cases ty with
  | none => rfl
  | some t =>
    cases t with
    | ftvar => rfl
    | bitvec => rfl
    | tcons c args =>
      cases args with
      | cons x xs =>
        have hl : (xs.map (sigTy a b)).length = xs.length := List.length_map ..
        simp only [Option.map_some, sigTy_tcons_cons _ _ _ (List.cons_ne_nil x xs), List.map_cons,
          List.length_cons, hl, List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        by_cases hn : (c == nullableName && decide (xs.length + 1 ≤ 1)) = true
        · have ht : sigTy a b (.tcons nullableName [compositeTy]) = .tcons nullableName [compositeTy] := by
            rw [sigTy_tcons_cons _ _ _ (List.cons_ne_nil _ _), List.map_cons, List.map_nil,
              sigTy_compositeTy hΓ]
          have hnull' := hnull (by simpa [nullBinder] using hn)
          simp only [hn, ↓reduceIte, Option.map_some, sigCExpr_nullRangeT hΓ hg hnull' ht _ _ hh]
          rfl
        · simp only [hn, Bool.false_eq_true, ↓reduceIte, Option.map_none]
      | nil =>
        by_cases hcn : c = nullableName
        · subst hcn
          have ht : sigTy a b (.tcons nullableName []) = .tcons nullableName [] := by
            rw [sigTy_tcon, hna]
          simp only [Option.map_some, sigTy_tcon, hna, beq_self_eq_true, List.length_nil,
            Nat.zero_le, decide_true, Bool.and_self, ↓reduceIte, List.isEmpty_nil]
          rw [sigCExpr_nullRangeT hΓ hg (hnull rfl) ht _ _ hh]
          rfl
        have h1 : (c == nullableName && decide (([] : List LMonoTy).length ≤ 1)) = false := by simp [hcn]
        have h2 : (sigName a b c == nullableName && decide (([] : List LMonoTy).length ≤ 1)) = false := by
          by_cases hca : c = a
          · rcases hab with hab | hab
            · subst hab; subst hca; simp [sigName, hcn]
            · simp [sigName, hca, hab.2]
          · simp [sigName, hca, hcn]
        simp only [Option.map_some, sigTy_tcon, h1, h2, Bool.false_eq_true, ↓reduceIte,
          List.isEmpty_nil, Bool.true_and]
        have hany : (sigCtx a b on Γ).constrained.any (·.name == sigName a b c) =
            Γ.constrained.any (·.name == c) := by
          by_cases hca : c = a
          · subst hca
            simp only [sigName, ↓reduceIte]
            rw [show Γ.constrained.any (·.name == c) = false by
              simpa using fun k hk => (hΓ.constrained k hk).1]
            simpa using fun k hk => (sigCtx_constrained_ne _ _ on
              (fun k hk => (hΓ.constrained k hk).2) k hk)
          · simp [sigName, hca, sigCtx, List.any_map, Function.comp_def]
        rw [hany]
        split
        · rename_i hc
          have hca : c ≠ a := fun h => by
            subst h
            have : Γ.constrained.any (·.name == c) = false := by
              simpa using fun k hk => (hΓ.constrained k hk).1
            rw [this] at hc; exact absurd hc (by decide)
          have hsn : sigName a b c = c := by simp [sigName, hca]
          rw [hsn]
          rw [hP c]
          have hnames : (sigCtx a b on Γ).composites.map (·.name) = Γ.composites.map (·.name) := by
            simp [sigCtx]
          have hlen : (sigCtx a b on Γ).constrained.length = Γ.constrained.length := by
            simp [sigCtx]
          rw [hnames, hlen, classBase?_sig on hΓ]
          cases P c with
          | none => rfl
          | some g =>
            simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
            rw [conPart_sig on hΓ hstamp g h hh]
            cases conPart g h with
            | none => rfl
            | some q =>
              simp only [Option.map_some, Option.bind_some]
              cases classBase? (Γ.composites.map (·.name)) Γ.constrained c
                  (Γ.constrained.length + 1) with
              | some cb =>
                simp only [Option.map_some]
                rw [sigCExpr_boolOpT on hΓ, hg.1, sigCExpr_classRangeAt on hΓ hg _ _ _ hh]
                rfl
              | none => rfl
        · rfl

variable {a b} in
/-- **The range of a quantifier binder commutes with signature maps** (`quantRange`), when the
map keeps the tags of the binder type (`binderTags_sig`), the two names are equal or neither is
that of nullable references, and the map keeps the operators of the range of a nullable binder. -/
theorem quantRange_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ)
    (hg : GuardOpsKept a b on Γ) (hbs : SigStable a b Γ) {ty : Option LMonoTy}
    (hE : ∀ t, ty = some t → eraseMono (sigCtx a b on Γ) (sigTy a b t) = sigTy a b (eraseMono Γ t))
    (hA : ∀ e, ty = some (.tcons "Array" [e]) → e.hasCon b = false ∨ a = b)
    (hab : a = b ∨ (a ≠ nullableName ∧ b ≠ nullableName))
    (hstamp : ∀ t, LMonoTy.renCon a b t = stampTy ↔ t = stampTy) (hnull : NullOpsKept on)
    (hR : ∀ c, ∀ p ∈ rangeAtoms Γ c,
      LocExpr.lowerRange (sigCtx a b on Γ) (sigExpr a b on p) =
        (LocExpr.lowerRange Γ p).map (sigCExpr a b on))
    (s : StateLabel) :
    quantRange (sigCtx a b on Γ) (ty.map (sigTy a b)) s = (quantRange Γ ty s).map (sigCExpr a b on) := by
  have hh : sigCExpr a b on (.read Core.coreLoc (s.ident heapIdent) none) =
      .read Core.coreLoc (s.ident heapIdent) none := by
    simp [sigCExpr, LExpr.renSig, LExpr.replaceMetadata]
  rw [quantRange_eq_rangeAt, quantRange_eq_rangeAt]
  exact rangeWith_sig on hΓ hg hE hA hab hstamp (fun _ => hnull)
    (fun c => predRange_sig on hΓ hbs hg.1 c (hR c)) _ hh

variable {a b} in
/-- A signature map keeps the constrained binder types (`hasRangeTy`). -/
theorem hasRangeTy_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (ty : Option LMonoTy) :
    hasRangeTy (sigCtx a b on Γ) (ty.map (sigTy a b)) = hasRangeTy Γ ty := by
  cases ty with
  | none => rfl
  | some t =>
    cases t with
    | ftvar => rfl
    | bitvec => rfl
    | tcons c args =>
      cases args with
      | cons x xs =>
        simp only [Option.map_some, sigTy_tcons_cons _ _ _ (List.cons_ne_nil x xs), List.map_cons,
          hasRangeTy, List.isEmpty_cons, Bool.false_and]
      | nil =>
        have hany : (sigCtx a b on Γ).constrained.any (·.name == sigName a b c) =
            Γ.constrained.any (·.name == c) := by
          by_cases hca : c = a
          · subst hca
            simp only [sigName, ↓reduceIte]
            rw [show Γ.constrained.any (·.name == c) = false by
              simpa using fun k hk => (hΓ.constrained k hk).1]
            simpa using fun k hk => (sigCtx_constrained_ne _ _ on
              (fun k hk => (hΓ.constrained k hk).2) k hk)
          · simp [sigName, hca, sigCtx, List.any_map, Function.comp_def]
        simp only [Option.map_some, sigTy_tcon, hasRangeTy, hany]

variable {a b} in
/-- A signature map keeps the nullable binder types (`nullBinder`), when the two names are equal
or neither is that of nullable references. -/
theorem nullBinder_sig (hab : a = b ∨ (a ≠ nullableName ∧ b ≠ nullableName))
    (ty : Option LMonoTy) : nullBinder (ty.map (sigTy a b)) = nullBinder ty := by
  cases ty with
  | none => rfl
  | some t =>
    cases t with
    | ftvar => rfl
    | bitvec => rfl
    | tcons c args =>
      cases args with
      | cons x xs =>
        simp only [Option.map_some, sigTy_tcons_cons _ _ _ (List.cons_ne_nil x xs), List.map_cons,
          nullBinder, List.length_cons, List.length_map]
      | nil =>
        have hn : (sigName a b c == nullableName) = (c == nullableName) := by
          by_cases hca : c = a
          · rw [show sigName a b c = b by simp [sigName, hca], hca]
            rcases hab with hab | hab
            · rw [hab]
            · rw [beq_eq_false_iff_ne.2 hab.2, beq_eq_false_iff_ne.2 hab.1]
          · rw [show sigName a b c = c by simp [sigName, hca]]
        simp only [Option.map_some, sigTy_tcon, nullBinder, hn]

variable {a b} in
/-- **The guard of the body of a quantifier inside a constraint commutes with signature maps**
(`innerGuard`), when the map keeps the tags of the binder type (`binderTags_sig`) and the
operators of the guards, the two names are equal or neither is that of nullable references, and
the range of a binder type that is no nullable reference commutes with it. -/
theorem innerGuard_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ)
    (hg : GuardOpsKept a b on Γ) {ty : Option LMonoTy}
    (hE : ∀ t, ty = some t → eraseMono (sigCtx a b on Γ) (sigTy a b t) = sigTy a b (eraseMono Γ t))
    (hA : ∀ e, ty = some (.tcons "Array" [e]) → e.hasCon b = false ∨ a = b)
    (hab : a = b ∨ (a ≠ nullableName ∧ b ≠ nullableName))
    {R R' : Option LMonoTy → Option CExpr}
    (hR : nullBinder ty = false → R' (ty.map (sigTy a b)) = (R ty).map (sigCExpr a b on))
    (k : QuantifierKind) (body : CExpr) :
    innerGuard (sigCtx a b on Γ) R' (ty.map (sigTy a b)) k (sigCExpr a b on body) =
      (innerGuard Γ R ty k body).map (sigCExpr a b on) := by
  have hgo := sigCExpr_guardObj on hΓ hg (ty := ty) (ty' := ty.map (sigTy a b))
    (binderTags_sig on hΓ hg hE hA) k rangeHeap (.bvar Core.coreLoc 0) body
  have hh : sigCExpr a b on rangeHeap = rangeHeap := by
    simp [rangeHeap, sigCExpr, LExpr.renSig, LExpr.replaceMetadata]
  rw [hh] at hgo
  unfold innerGuard
  rw [binderTags_sig on hΓ hg hE hA, Option.isSome_map, nullBinder_sig hab, hasRangeTy_sig on hΓ]
  cases hn : nullBinder ty with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · simp only [Option.map_some, hgo]; rfl
    · rw [hR hn]
      split
      · cases R ty with
        | none => rfl
        | some g =>
          cases k <;> simp only [Option.map_some, guardQ, sigCExpr_boolOpT on hΓ, hg.1, hg.2.2.1]
      · rfl

variable {a b} in
mutual
/-- **The Core term of a constraint with given ranges commutes with signature maps**
(`LocExpr.lowerRangeWith`), for an expression that mentions no `b`, when the ranges of the binder
types that mention no `b` commute with it. -/
theorem lowerRangeWith_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ)
    (hsf : SfOpsKept on Γ) (hst : SfTysKept a b Γ)
    (hm : MangleStable a b Γ) (hbs : SigStable a b Γ) (hon : ReadOpsKept a b on Γ)
    (hfd : ∀ r d, Γ.findField? r = some d → (fieldDeclTy d).hasCon b = false)
    (hab : a = b ∨ (a ≠ nullableName ∧ b ≠ nullableName))
    {R R' : Option LMonoTy → Option CExpr}
    (hR : ∀ ty, (∀ t, ty = some t → t.hasCon b = false) → nullBinder ty = false →
      R' (ty.map (sigTy a b)) = (R ty).map (sigCExpr a b on)) :
    ∀ e : Expr, e.hasCon b = false →
      LocExpr.lowerRangeWith (sigCtx a b on Γ) R' (sigExpr a b on e) =
        (LocExpr.lowerRangeWith Γ R e).map (sigCExpr a b on)
  | .const _ _, _ | .bvar _ _, _ => rfl
  | .op _ o ty, he => by
    have hE : ∀ t, t.hasCon b = false → eraseMono (sigCtx a b on Γ) (t.renCon a b) =
        (eraseMono Γ t).renCon a b := eraseMono_sig on hΓ hm hbs
    have hF : ∀ n, (sigCtx a b on Γ).findStateFunc? (on n) = Γ.findStateFunc? n := hsf.1
    simp only [sigExpr, Expr.renSig, Expr.coreMd, LocExpr.lowerRangeWith, hF, Option.map_some]
    cases hf : Γ.findStateFunc? o.name with
    | some f =>
      have hm' := List.mem_of_find?_eq_some hf
      refine congrArg some (sigCExpr_callT a b on (hsf.2 f hm') (sigTy_api hΓ).1
        (fun t ht => ?_) .current).symm
      obtain ⟨h1, h2⟩ := hst f hm' t ht
      have h := hE t h2
      rwa [show t.renCon a b = t from h1] at h
    | none =>
      cases ty <;> simp_all [sigCExpr, LExpr.renSig, LExpr.replaceMetadata, Expr.hasCon]
  | .read m l ty, he => lowerRangeWith_sig_read hΓ hsf hst hm hbs hon hfd hab hR m ty l he
  | .abs _ _ ty e, he => by
    have hE : ∀ t, t.hasCon b = false → eraseMono (sigCtx a b on Γ) (t.renCon a b) =
        (eraseMono Γ t).renCon a b := eraseMono_sig on hΓ hm hbs
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at he
    have ih := lowerRangeWith_sig hΓ hsf hst hm hbs hon hfd hab hR e he.2
    simp only [sigExpr] at ih
    simp only [sigExpr, Expr.renSig, Expr.coreMd, LocExpr.lowerRangeWith, ih, Option.map_map]
    cases LocExpr.lowerRangeWith Γ R e <;> cases ty <;> simp_all [sigCExpr, LExpr.renSig,
      LExpr.replaceMetadata]
  | .quant _ k _ ty tr e, he => by
    have hE : ∀ t, t.hasCon b = false → eraseMono (sigCtx a b on Γ) (t.renCon a b) =
        (eraseMono Γ t).renCon a b := eraseMono_sig on hΓ hm hbs
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at he
    have hty : ∀ t, ty = some t → t.hasCon b = false := fun t ht => by
      subst ht; simpa using he.1.1
    have hE' : ∀ t, ty = some t →
        eraseMono (sigCtx a b on Γ) (sigTy a b t) = sigTy a b (eraseMono Γ t) :=
      fun t ht => hE t (hty t ht)
    have hA' : ∀ e', ty = some (.tcons "Array" [e']) → e'.hasCon b = false ∨ a = b :=
      fun e' ht => .inl (by subst ht; simpa [LMonoTy.hasCon, LMonoTy.hasCon.list] using he.1.1)
    have ih1 := lowerRangeWith_sig hΓ hsf hst hm hbs hon hfd hab hR tr he.1.2
    have ih2 := lowerRangeWith_sig hΓ hsf hst hm hbs hon hfd hab hR e he.2
    simp only [sigExpr] at ih1 ih2
    simp only [sigExpr, Expr.renSig, Expr.coreMd, LocExpr.lowerRangeWith, ih1, ih2]
    cases LocExpr.lowerRangeWith Γ R tr with
    | none => rfl
    | some x =>
      cases LocExpr.lowerRangeWith Γ R e with
      | none => rfl
      | some y =>
        have hi := innerGuard_sig on hΓ hon.2.2.2.2.2 hE' hA' hab (hR ty hty) k y
        simp only [sigTy] at hi
        simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, hi]
        cases innerGuard Γ R ty k y with
        | none => rfl
        | some z =>
          cases ty <;> simp_all [sigCExpr, LExpr.renSig, LExpr.replaceMetadata]
  | .app _ f x, he | .eq _ f x, he => by
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at he
    have ih1 := lowerRangeWith_sig hΓ hsf hst hm hbs hon hfd hab hR f he.1
    have ih2 := lowerRangeWith_sig hΓ hsf hst hm hbs hon hfd hab hR x he.2
    simp only [sigExpr] at ih1 ih2
    simp only [sigExpr, Expr.renSig, Expr.coreMd, LocExpr.lowerRangeWith, ih1, ih2]
    cases LocExpr.lowerRangeWith Γ R f <;> cases LocExpr.lowerRangeWith Γ R x <;> rfl
  | .ite _ c t e, he => by
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at he
    have ih1 := lowerRangeWith_sig hΓ hsf hst hm hbs hon hfd hab hR c he.1.1
    have ih2 := lowerRangeWith_sig hΓ hsf hst hm hbs hon hfd hab hR t he.1.2
    have ih3 := lowerRangeWith_sig hΓ hsf hst hm hbs hon hfd hab hR e he.2
    simp only [sigExpr] at ih1 ih2 ih3
    simp only [sigExpr, Expr.renSig, Expr.coreMd, LocExpr.lowerRangeWith, ih1, ih2, ih3]
    cases LocExpr.lowerRangeWith Γ R c <;> cases LocExpr.lowerRangeWith Γ R t <;>
      cases LocExpr.lowerRangeWith Γ R e <;> rfl
/-- `lowerRangeWith_sig` for a read. -/
theorem lowerRangeWith_sig_read {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ)
    (hsf : SfOpsKept on Γ) (hst : SfTysKept a b Γ)
    (hm : MangleStable a b Γ) (hbs : SigStable a b Γ) (hon : ReadOpsKept a b on Γ)
    (hfd : ∀ r d, Γ.findField? r = some d → (fieldDeclTy d).hasCon b = false)
    (hab : a = b ∨ (a ≠ nullableName ∧ b ≠ nullableName))
    {R R' : Option LMonoTy → Option CExpr}
    (hR : ∀ ty, (∀ t, ty = some t → t.hasCon b = false) → nullBinder ty = false →
      R' (ty.map (sigTy a b)) = (R ty).map (sigCExpr a b on))
    (m : Core.ExpressionMetadata) (ty : Option LMonoTy) :
    ∀ l : Location, Expr.hasCon b (.read m l ty) = false →
      LocExpr.lowerRangeWith (sigCtx a b on Γ) R' (sigExpr a b on (.read m l ty)) =
        (LocExpr.lowerRangeWith Γ R (.read m l ty)).map (sigCExpr a b on)
  | .var _, _ => by
    simp [sigExpr, Expr.renSig, Expr.coreMd, LocExpr.lowerRangeWith, Location.lowerRangeWith,
      sigCExpr, LExpr.renSig, LExpr.replaceMetadata, Location.renSig, Location.coreMd]
  | .field r f, he => by
    simp only [Expr.hasCon, Location.hasCon, Bool.or_eq_false_iff] at he
    have ih := lowerRangeWith_sig hΓ hsf hst hm hbs hon hfd hab hR r he.2
    simp only [sigExpr, Expr.renSig, Expr.coreMd, Location.renSig, Location.coreMd,
      LocExpr.lowerRangeWith, Location.lowerRangeWith, findField_sig] at ih ⊢
    cases hd : Γ.findField? f with
    | none => rfl
    | some d =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, ih]
      cases LocExpr.lowerRangeWith Γ R r with
      | none => rfl
      | some r' =>
        simp only [Option.pure_def, Option.bind_some, Option.map_some]
        congr 1
        rw [fieldMonoTy_sig on hΓ hm hbs (hfd f d hd)]
        unfold readT
        rw [sigCExpr_apiCall]
        simp only [List.map_cons, List.map_nil, hon.1, (sigTy_api hΓ).1, sigTy_compositeTy hΓ,
          (sigTy_api hΓ).2.2]
        have hfT : ∀ t, LMonoTy.renCon a b (fieldTy t) = fieldTy (sigTy a b t) := (sigTy_api hΓ).2.2
        simp [sigCExpr, fieldConst, rangeHeap, LExpr.renSig, LExpr.replaceMetadata,
          hon.2.2.1 f d hd, hfT, heapIdent]
  | .elem .., _ | .stateAt .., _ => rfl
end

variable {a b} in
/-- **The Core term of a constraint at a fuel commutes with signature maps**
(`LocExpr.lowerRangeF`), for an expression that mentions no `b`, in a context whose constraints
mention none. -/
theorem lowerRangeF_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ)
    (hsf : SfOpsKept on Γ) (hst : SfTysKept a b Γ)
    (hm : MangleStable a b Γ) (hbs : SigStable a b Γ) (hon : ReadOpsKept a b on Γ)
    (hfd : ∀ r d, Γ.findField? r = some d → (fieldDeclTy d).hasCon b = false)
    (hab : a = b ∨ (a ≠ nullableName ∧ b ≠ nullableName))
    (hstamp : ∀ t, LMonoTy.renCon a b t = stampTy ↔ t = stampTy)
    (hcb : ∀ k ∈ Γ.constrained, k.constraint.hasCon b = false) :
    ∀ fuel (e : Expr), e.hasCon b = false →
      LocExpr.lowerRangeF (sigCtx a b on Γ) fuel (sigExpr a b on e) =
        (LocExpr.lowerRangeF Γ fuel e).map (sigCExpr a b on)
  | 0, e, he => lowerRangeWith_sig on hΓ hsf hst hm hbs hon hfd hab (fun _ _ _ => rfl) e he
  | fuel + 1, e, he => by
    have ih := lowerRangeF_sig hΓ hsf hst hm hbs hon hfd hab hstamp hcb fuel
    have hh : sigCExpr a b on (.read Core.coreLoc (StateLabel.ident .current heapIdent) none) =
        .read Core.coreLoc (StateLabel.ident .current heapIdent) none := by
      simp [sigCExpr, LExpr.renSig, LExpr.replaceMetadata]
    simp only [LocExpr.lowerRangeF]
    refine lowerRangeWith_sig on hΓ hsf hst hm hbs hon hfd hab (fun ty hty hnb => ?_) e he
    have hE' : ∀ t, ty = some t →
        eraseMono (sigCtx a b on Γ) (sigTy a b t) = sigTy a b (eraseMono Γ t) :=
      fun t ht => eraseMono_sig on hΓ hm hbs t (hty t ht)
    have hA' : ∀ e', ty = some (.tcons "Array" [e']) → e'.hasCon b = false ∨ a = b :=
      fun e' ht => .inl (by
        have := hty _ ht; simpa [LMonoTy.hasCon, LMonoTy.hasCon.list] using this)
    exact rangeWith_sig on hΓ hon.2.2.2.2.2 hE' hA' hab hstamp
      (fun h => by rw [hnb] at h; cases h)
      (fun c => predRangeWith_sig on hΓ hbs hon.2.2.2.2.2.1 c
        fun p hp => ih p (hasCon_rangeAtoms hcb hp)) _ hh

variable {a b} in
/-- **The Core term of a constraint commutes with signature maps** (`LocExpr.lowerRange`), for an
expression that mentions no `b`, in a context whose constraints mention none, when the map keeps
the operators of the guards, the two names are equal or neither is that of nullable references,
and neither name is `$Stamp` unless they are equal: the bodies of the quantifiers are guarded by
the ranges of their binder types. -/
theorem lowerRange_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ)
    (hsf : SfOpsKept on Γ) (hst : SfTysKept a b Γ)
    (hm : MangleStable a b Γ) (hbs : SigStable a b Γ) (hon : ReadOpsKept a b on Γ)
    (hfd : ∀ r d, Γ.findField? r = some d → (fieldDeclTy d).hasCon b = false)
    (hab : a = b ∨ (a ≠ nullableName ∧ b ≠ nullableName))
    (hstamp : ∀ t, LMonoTy.renCon a b t = stampTy ↔ t = stampTy)
    (hcb : ∀ k ∈ Γ.constrained, k.constraint.hasCon b = false) :
    ∀ e : Expr, e.hasCon b = false →
      LocExpr.lowerRange (sigCtx a b on Γ) (sigExpr a b on e) =
        (LocExpr.lowerRange Γ e).map (sigCExpr a b on) := by
  intro e he
  have hlen : (sigCtx a b on Γ).constrained.length = Γ.constrained.length := by simp [sigCtx]
  simp only [LocExpr.lowerRange, hlen]
  exact lowerRangeF_sig on hΓ hsf hst hm hbs hon hfd hab hstamp hcb _ e he

variable {a b} in
/-- **A signature map keeps whether the range of a quantifier binder reads the heap**
(`rangeReadsHeap`), when it keeps the tags of the binder type (`binderTags_sig`), the two names
are equal or neither is that of nullable references, and it keeps the operators of the range of a
nullable binder. -/
theorem rangeReadsHeap_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ)
    (hg : GuardOpsKept a b on Γ) (hbs : SigStable a b Γ) {ty : Option LMonoTy}
    (hE : ∀ t, ty = some t → eraseMono (sigCtx a b on Γ) (sigTy a b t) = sigTy a b (eraseMono Γ t))
    (hA : ∀ e, ty = some (.tcons "Array" [e]) → e.hasCon b = false ∨ a = b)
    (hab : a = b ∨ (a ≠ nullableName ∧ b ≠ nullableName))
    (hstamp : ∀ t, LMonoTy.renCon a b t = stampTy ↔ t = stampTy) (hnull : NullOpsKept on)
    (hR : ∀ c, ∀ p ∈ rangeAtoms Γ c,
      LocExpr.lowerRange (sigCtx a b on Γ) (sigExpr a b on p) =
        (LocExpr.lowerRange Γ p).map (sigCExpr a b on)) :
    rangeReadsHeap (sigCtx a b on Γ) (ty.map (sigTy a b)) = rangeReadsHeap Γ ty := by
  unfold rangeReadsHeap
  rw [quantRange_sig on hΓ hg hbs hE hA hab hstamp hnull hR]
  cases quantRange Γ ty .current with
  | none => rfl
  | some g => simp [freeVars_sigCExpr, Function.comp_def]

mutual
/-- **Erasing an expression that mentions no `b` commutes with signature maps**, for a context
whose field types mention no `b` and whose field constants `on` keeps, and whose state-reading
functions `on` and the map keep. -/
theorem lower_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ)
    (hsf : SfOpsKept on Γ) (hst : SfTysKept a b Γ) (hm : MangleStable a b Γ)
    (hbs : SigStable a b Γ) (hon : ReadOpsKept a b on Γ)
    (hfd : ∀ r d, Γ.findField? r = some d → (fieldDeclTy d).hasCon b = false)
    (hab : a ≠ nullableName ∧ b ≠ nullableName)
    (hstamp : ∀ t, LMonoTy.renCon a b t = stampTy ↔ t = stampTy) (hnull : NullOpsKept on)
    (hcb : ∀ k ∈ Γ.constrained, k.constraint.hasCon b = false) :
    ∀ e : Expr, e.hasCon b = false → ∀ (s : StateLabel := .current),
      sigCExpr a b on (LocExpr.lower Γ e s) = LocExpr.lower (sigCtx a b on Γ) (sigExpr a b on e) s
  | .const _ _, _, _ | .bvar _ _, _, _ => rfl
  | .op _ o ty, he, s => by
    have hE : ∀ t, t.hasCon b = false → eraseMono (sigCtx a b on Γ) (t.renCon a b) =
        (eraseMono Γ t).renCon a b := eraseMono_sig on hΓ hm hbs
    have hF : ∀ n, (sigCtx a b on Γ).findStateFunc? (on n) = Γ.findStateFunc? n := hsf.1
    simp only [sigExpr, Expr.renSig, Expr.coreMd, LocExpr.lower, hF]
    cases hf : Γ.findStateFunc? o.name with
    | some f =>
      have hm' := List.mem_of_find?_eq_some hf
      refine sigCExpr_callT a b on (hsf.2 f hm') (sigTy_api hΓ).1 (fun t ht => ?_) s
      obtain ⟨h1, h2⟩ := hst f hm' t ht
      have h := hE t h2
      rwa [show t.renCon a b = t from h1] at h
    | none =>
      cases ty <;> simp_all [sigCExpr, LExpr.renSig, LExpr.replaceMetadata, Expr.hasCon]
  | .read m l ty, he, s => lower_sig_read hΓ hsf hst hm hbs hon hfd hab hstamp hnull hcb m ty l he s
  | .abs _ _ ty e, he, s => by
    have hE : ∀ t, t.hasCon b = false → eraseMono (sigCtx a b on Γ) (t.renCon a b) =
        (eraseMono Γ t).renCon a b := eraseMono_sig on hΓ hm hbs
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at he
    have ih := lower_sig hΓ hsf hst hm hbs hon hfd hab hstamp hnull hcb e he.2 s
    cases ty <;> simp_all [sigCExpr, sigExpr, LocExpr.lower, LExpr.renSig, Expr.renSig,
      Expr.coreMd, LExpr.replaceMetadata]
  | .quant m k n ty tr e, he, s => by
    have hE : ∀ t, t.hasCon b = false → eraseMono (sigCtx a b on Γ) (t.renCon a b) =
        (eraseMono Γ t).renCon a b := eraseMono_sig on hΓ hm hbs
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at he
    have ih1 := lower_sig hΓ hsf hst hm hbs hon hfd hab hstamp hnull hcb tr he.1.2 s
    have ih2 := lower_sig hΓ hsf hst hm hbs hon hfd hab hstamp hnull hcb e he.2 s
    have hE' : ∀ t, ty = some t →
        eraseMono (sigCtx a b on Γ) (sigTy a b t) = sigTy a b (eraseMono Γ t) :=
      fun t ht => hE t (by subst ht; simpa using he.1.1)
    have hA' : ∀ e', ty = some (.tcons "Array" [e']) → e'.hasCon b = false ∨ a = b :=
      fun e' ht => .inl (by subst ht; simpa [LMonoTy.hasCon, LMonoTy.hasCon.list] using he.1.1)
    have hg := sigCExpr_guardObj on hΓ hon.2.2.2.2.2 (ty := ty) (ty' := ty.map (sigTy a b))
      (binderTags_sig on hΓ hon.2.2.2.2.2 hE' hA') k
    have hr : ∀ body, sigCExpr a b on (guardRange Γ ty k s body) =
        guardRange (sigCtx a b on Γ) (ty.map (sigTy a b)) k s (sigCExpr a b on body) := by
      intro body
      unfold guardRange
      have hR : ∀ c, ∀ p ∈ rangeAtoms Γ c,
          LocExpr.lowerRange (sigCtx a b on Γ) (sigExpr a b on p) =
            (LocExpr.lowerRange Γ p).map (sigCExpr a b on) := fun _ p hp =>
        lowerRange_sig on hΓ hsf hst hm hbs hon hfd (.inr hab) hstamp hcb p
          (hasCon_rangeAtoms hcb hp)
      rw [quantRange_sig on hΓ hon.2.2.2.2.2 hbs hE' hA' (.inr hab) hstamp hnull hR s]
      cases quantRange Γ ty s with
      | none => rfl
      | some g =>
        cases k <;> simp only [Option.map_some, Option.elim, guardQ, sigCExpr_boolOpT on hΓ,
          hon.2.2.2.2.2.1, hon.2.2.2.2.2.2.2.1]
    have hq : ∀ (tr' b' : CExpr) ty'', sigCExpr a b on (.quant m k n ty'' tr' b') =
        .quant Core.coreLoc k n (ty''.map (LMonoTy.renCon a b)) (sigCExpr a b on tr')
          (sigCExpr a b on b') := fun _ _ _ => rfl
    simp only [LocExpr.lower, hq, hg, hr]
    cases ty <;> simp_all [sigCExpr, sigExpr, LocExpr.lower, LExpr.renSig, Expr.renSig,
      Expr.coreMd, LExpr.replaceMetadata, sigTy]
  | .app _ f x, he, s | .eq _ f x, he, s => by
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at he
    have ih1 := lower_sig hΓ hsf hst hm hbs hon hfd hab hstamp hnull hcb f he.1 s
    have ih2 := lower_sig hΓ hsf hst hm hbs hon hfd hab hstamp hnull hcb x he.2 s
    simp_all [sigCExpr, sigExpr, LocExpr.lower, LExpr.renSig, Expr.renSig, Expr.coreMd,
      LExpr.replaceMetadata]
  | .ite _ c t f, he, s => by
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at he
    have ih1 := lower_sig hΓ hsf hst hm hbs hon hfd hab hstamp hnull hcb c he.1.1 s
    have ih2 := lower_sig hΓ hsf hst hm hbs hon hfd hab hstamp hnull hcb t he.1.2 s
    have ih3 := lower_sig hΓ hsf hst hm hbs hon hfd hab hstamp hnull hcb f he.2 s
    simp_all [sigCExpr, sigExpr, LocExpr.lower, LExpr.renSig, Expr.renSig, Expr.coreMd,
      LExpr.replaceMetadata]
/-- `lower_sig` for a read. -/
theorem lower_sig_read {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ)
    (hsf : SfOpsKept on Γ) (hst : SfTysKept a b Γ) (hm : MangleStable a b Γ)
    (hbs : SigStable a b Γ) (hon : ReadOpsKept a b on Γ)
    (hfd : ∀ r d, Γ.findField? r = some d → (fieldDeclTy d).hasCon b = false)
    (hab : a ≠ nullableName ∧ b ≠ nullableName)
    (hstamp : ∀ t, LMonoTy.renCon a b t = stampTy ↔ t = stampTy) (hnull : NullOpsKept on)
    (hcb : ∀ k ∈ Γ.constrained, k.constraint.hasCon b = false)
    (m : Core.ExpressionMetadata) (ty : Option LMonoTy) :
    ∀ l : Location, Expr.hasCon b (.read m l ty) = false → ∀ (s : StateLabel := .current),
      sigCExpr a b on (LocExpr.lower Γ (.read m l ty) s) =
        LocExpr.lower (sigCtx a b on Γ) (sigExpr a b on (.read m l ty)) s
  | .var x, he, s => by
    have hE : ∀ t, t.hasCon b = false → eraseMono (sigCtx a b on Γ) (t.renCon a b) =
        (eraseMono Γ t).renCon a b := eraseMono_sig on hΓ hm hbs
    cases ty <;> simp_all [sigCExpr, sigExpr, LocExpr.lower, Location.lower, LExpr.renSig,
      Expr.renSig, Location.renSig, Expr.coreMd, Location.coreMd, LExpr.replaceMetadata,
      Expr.hasCon]
  | .field r f, he, s => by
    simp only [Expr.hasCon, Location.hasCon, Bool.or_eq_false_iff] at he
    have ih := lower_sig hΓ hsf hst hm hbs hon hfd hab hstamp hnull hcb r he.2 s
    simp only [sigExpr, Expr.renSig, Expr.coreMd, Location.renSig, Location.coreMd,
      LocExpr.lower, Location.lower, findField_sig] at ih ⊢
    cases hd : Γ.findField? f with
    | none =>
      simp only [Option.map_none]
      rw [sigCExpr_unsupportedRead a b on hon.2.1 _ _ _, ih]
    | some d =>
      simp only [Option.map_some, readT, sigCExpr_apiCall, List.map_cons, List.map_nil,
        hon.1, (sigTy_api hΓ).1, sigTy_compositeTy hΓ, (sigTy_api hΓ).2.2,
        fieldMonoTy_sig on hΓ hm hbs (hfd f d hd), ih]
      have hfT : ∀ t, LMonoTy.renCon a b (fieldTy t) = fieldTy (sigTy a b t) := (sigTy_api hΓ).2.2
      simp [sigCExpr, fieldConst, LExpr.renSig, LExpr.replaceMetadata, hon.2.2.1 f d hd, hfT,
        heapIdent]
  | .elem x i, he, s => by
    simp only [Expr.hasCon, Location.hasCon, Bool.or_eq_false_iff] at he
    have ih1 := lower_sig hΓ hsf hst hm hbs hon hfd hab hstamp hnull hcb x he.2.1 s
    have ih2 := lower_sig hΓ hsf hst hm hbs hon hfd hab hstamp hnull hcb i he.2.2 s
    simp only [sigExpr, Expr.renSig, Expr.coreMd, Location.renSig, Location.coreMd,
      LocExpr.lower, Location.lower] at ih1 ih2 ⊢
    cases ty with
    | none =>
      rw [Option.map_none, sigCExpr_unsupportedRead a b on hon.2.1 _ _ _]
      simp only [sigCExpr, LExpr.renSig, LExpr.replaceMetadata] at ih1 ih2 ⊢
      rw [ih1, ih2]
    | some t =>
      simp only [Option.any_some] at he
      rw [Option.map_some, sigCExpr_elemAtT on hΓ hon, ih1, ih2,
        ← eraseMono_sig on hΓ hm hbs t he.1]
      simp [sigTy, sigCExpr, LExpr.renSig, LExpr.replaceMetadata, heapIdent]
  | .stateAt e t, he, _ => by
    simp only [Expr.hasCon, Location.hasCon, Bool.or_eq_false_iff] at he
    have ih := lower_sig hΓ hsf hst hm hbs hon hfd hab hstamp hnull hcb e he.2 t
    simp only [sigExpr, Expr.renSig, Expr.coreMd, Location.renSig, Location.coreMd,
      LocExpr.lower, Location.lower] at ih ⊢
    exact ih
end

variable {a b} in
/-- **Erasing an expression that mentions no `b` commutes with signature maps**, for a context
whose field types mention no `b` and whose field constants `on` keeps, and whose state-reading
functions `on` and the map keep. -/
theorem eraseExpr_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ)
    (hsf : SfOpsKept on Γ) (hst : SfTysKept a b Γ) (hm : MangleStable a b Γ)
    (hbs : SigStable a b Γ) (hon : ReadOpsKept a b on Γ)
    (hfd : ∀ r d, Γ.findField? r = some d → (fieldDeclTy d).hasCon b = false)
    (hab : a ≠ nullableName ∧ b ≠ nullableName)
    (hstamp : ∀ t, LMonoTy.renCon a b t = stampTy ↔ t = stampTy) (hnull : NullOpsKept on)
    (hcb : ∀ k ∈ Γ.constrained, k.constraint.hasCon b = false) (e : Expr)
    (he : e.hasCon b = false) :
    sigCExpr a b on (eraseExpr Γ e) = eraseExpr (sigCtx a b on Γ) (sigExpr a b on e) :=
  lower_sig a b on hΓ hsf hst hm hbs hon hfd hab hstamp hnull hcb e he

/-- The base command `c` mentions no type `b`. -/
@[expose] def BaseHasNoCon (b : String) : Cmd CortexExpression → Prop
  | .init _ t (.det e) _ => ltyHasCon b t = false ∧ Expr.hasCon b e = false
  | .init _ t .nondet _ => ltyHasCon b t = false
  | .set l (.det e) _ => (∀ x ∈ l.exprs, Expr.hasCon b x = false) ∧ Expr.hasCon b e = false
  | .set l .nondet _ => ∀ x ∈ l.exprs, Expr.hasCon b x = false
  | .assert _ e _ | .check _ e _ | .assume _ e _ | .cover _ e _ => Expr.hasCon b e = false

variable {a b} in
/-- Erasing a base command that mentions no `b` and writes no location that is not a variable
commutes with signature maps, in a context whose state-reading functions `on` and the map keep. -/
theorem eraseCmd_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ)
    (hsf : SfOpsKept on Γ) (hst : SfTysKept a b Γ) (hm : MangleStable a b Γ)
    (hbs : SigStable a b Γ) (hon : ReadOpsKept a b on Γ)
    (hfd : ∀ r d, Γ.findField? r = some d → (fieldDeclTy d).hasCon b = false)
    (hab : a ≠ nullableName ∧ b ≠ nullableName)
    (hstamp : ∀ t, LMonoTy.renCon a b t = stampTy ↔ t = stampTy) (hnull : NullOpsKept on)
    (hcb : ∀ k ∈ Γ.constrained, k.constraint.hasCon b = false)
    (c : Cmd CortexExpression) (hc : BaseHasNoCon b c) (hw : NoLocWrite c) :
    sigCCmd a b on (eraseCmd Γ c) = eraseCmd (sigCtx a b on Γ) (sigCmd a b on c) := by
  have hE := fun e he => eraseExpr_sig on hΓ hsf hst hm hbs hon hfd hab hstamp hnull hcb e he
  cases c with
  | set l e md =>
    obtain ⟨x, rfl⟩ := hw.set_var
    cases e with
    | det e =>
      simp only [BaseHasNoCon] at hc
      simp only [sigCCmd, sigCmd, eraseCmd, mapBaseCmd, mapExprOrNondet, eraseRhs,
        ExprOrNondet.map, mapLocExprs, hE e hc.2]
    | nondet => rfl
  | init x t e md =>
    cases e with
    | det e =>
      simp only [BaseHasNoCon] at hc
      simp only [sigCCmd, sigCmd, eraseCmd, mapBaseCmd, mapExprOrNondet, eraseRhs,
        ExprOrNondet.map, hE e hc.2, eraseTy_sig on hΓ hm hbs t hc.1]
    | nondet =>
      simp only [BaseHasNoCon] at hc
      simp only [sigCCmd, sigCmd, eraseCmd, mapBaseCmd, mapExprOrNondet, eraseRhs,
        ExprOrNondet.map, eraseTy_sig on hΓ hm hbs t hc]
  | assert l e md | check l e md | assume l e md | cover l e md =>
    simp only [BaseHasNoCon] at hc
    simp only [sigCCmd, sigCmd, eraseCmd, mapBaseCmd, hE e hc]

/-! ### Signature maps that keep the types -/

/-- A signature map of `b` to itself keeps a name. -/
theorem sigName_self (n : String) : sigName b b n = n := by
  unfold sigName; split <;> simp_all

/-- A signature map of `b` to itself keeps a type. -/
theorem sigTy_self (t : LMonoTy) : sigTy b b t = t := LMonoTy.renCon_self t

variable {b} in
/-- A signature map of `b` to itself keeps the constrained bases. -/
theorem constrainedBase_self {Γ : UnorderedProgram} (hΓ : NamesFree b b Γ) (fuel : Nat)
    (n : String) : constrainedBase (sigCtx b b on Γ).constrained n fuel =
      constrainedBase Γ.constrained n fuel := by
  have := constrainedBase_sig on hΓ fuel n
  rw [sigName_self] at this
  rw [this]
  cases constrainedBase Γ.constrained n fuel <;> simp [sigTy_self]

variable {b} in
/-- A signature map of `b` to itself keeps the value types. -/
theorem constrainedValueTy_self {Γ : UnorderedProgram} (hΓ : NamesFree b b Γ) :
    ∀ t : LMonoTy, constrainedValueTy (sigCtx b b on Γ).constrained t =
      constrainedValueTy Γ.constrained t := by
  intro t
  induction t with
  | ftvar | bitvec => rfl
  | tcons n args ih =>
    cases args with
    | nil => simp only [constrainedValueTy, arrayValueTy, constrainedBase_self on hΓ]
    | cons x xs =>
      rw [constrainedValueTy_cons, constrainedValueTy_cons]
      simp only [arrayValueTy, constrainedBase_self on hΓ,
        List.map_congr_left fun t ht => ih t ht]

variable {b} in
/-- A signature map of `b` to itself keeps the erasure of a type. -/
theorem eraseMono_self {Γ : UnorderedProgram} (hΓ : NamesFree b b Γ) (t : LMonoTy) :
    eraseMono (sigCtx b b on Γ) t = eraseMono Γ t := by
  have := eraseRefs_sig on hΓ (constrainedValueTy Γ.constrained t)
  simp only [sigTy_self] at this
  simp only [eraseMono, constrainedValueTy_self on hΓ, this]

variable {b} in
mutual
/-- The Core term of a constraint with given ranges (`LocExpr.lowerRangeWith`) commutes with a
signature map of `b` to itself, when the map keeps the operators of the erasure of reads and the
ranges commute with it. -/
theorem lowerRangeWith_self {Γ : UnorderedProgram} (hΓ : NamesFree b b Γ) (hsf : SfOpsKept on Γ)
    (hon : ReadOpsKept b b on Γ) {R R' : Option LMonoTy → Option CExpr}
    (hR : ∀ ty, nullBinder ty = false → R' (ty.map (sigTy b b)) = (R ty).map (sigCExpr b b on)) :
    ∀ e : Expr, LocExpr.lowerRangeWith (sigCtx b b on Γ) R' (sigExpr b b on e) =
      (LocExpr.lowerRangeWith Γ R e).map (sigCExpr b b on)
  | .const _ _ | .bvar _ _ => rfl
  | .op _ o ty => by
    have hF : ∀ n, (sigCtx b b on Γ).findStateFunc? (on n) = Γ.findStateFunc? n := hsf.1
    simp only [sigExpr, Expr.renSig, Expr.coreMd, LocExpr.lowerRangeWith, hF, Option.map_some]
    cases hf : Γ.findStateFunc? o.name with
    | some f =>
      refine congrArg some (sigCExpr_callT b b on (hsf.2 f (List.mem_of_find?_eq_some hf))
        (sigTy_self b heapTy) (fun t _ => ?_) .current).symm
      rw [eraseMono_self on hΓ, sigTy_self]
    | none =>
      cases ty <;> simp [sigCExpr, LExpr.renSig, LExpr.replaceMetadata, LMonoTy.renCon_self,
        eraseMono_self on hΓ]
  | .read m l ty => lowerRangeWith_self_read hΓ hsf hon hR m ty l
  | .abs _ _ ty e => by
    have ih := lowerRangeWith_self hΓ hsf hon hR e
    simp only [sigExpr] at ih
    simp only [sigExpr, Expr.renSig, Expr.coreMd, LocExpr.lowerRangeWith, ih, Option.map_map]
    cases LocExpr.lowerRangeWith Γ R e <;> cases ty <;> simp [sigCExpr, LExpr.renSig,
      LExpr.replaceMetadata, LMonoTy.renCon_self, eraseMono_self on hΓ]
  | .quant _ k _ ty tr e => by
    have ih1 := lowerRangeWith_self hΓ hsf hon hR tr
    have ih2 := lowerRangeWith_self hΓ hsf hon hR e
    have hE' : ∀ t, ty = some t →
        eraseMono (sigCtx b b on Γ) (sigTy b b t) = sigTy b b (eraseMono Γ t) :=
      fun t _ => by rw [sigTy_self, sigTy_self, eraseMono_self on hΓ]
    simp only [sigExpr] at ih1 ih2
    simp only [sigExpr, Expr.renSig, Expr.coreMd, LocExpr.lowerRangeWith, ih1, ih2]
    cases LocExpr.lowerRangeWith Γ R tr with
    | none => rfl
    | some x =>
      cases LocExpr.lowerRangeWith Γ R e with
      | none => rfl
      | some y =>
        have hi := innerGuard_sig on hΓ hon.2.2.2.2.2 hE' (fun _ _ => .inr rfl) (.inl rfl) (hR ty)
          k y
        simp only [sigTy] at hi
        simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, hi]
        cases innerGuard Γ R ty k y with
        | none => rfl
        | some z =>
          cases ty <;> simp [sigCExpr, LExpr.renSig, LExpr.replaceMetadata, LMonoTy.renCon_self,
            eraseMono_self on hΓ]
  | .app _ f x | .eq _ f x => by
    have ih1 := lowerRangeWith_self hΓ hsf hon hR f
    have ih2 := lowerRangeWith_self hΓ hsf hon hR x
    simp only [sigExpr] at ih1 ih2
    simp only [sigExpr, Expr.renSig, Expr.coreMd, LocExpr.lowerRangeWith, ih1, ih2]
    cases LocExpr.lowerRangeWith Γ R f <;> cases LocExpr.lowerRangeWith Γ R x <;> rfl
  | .ite _ c t e => by
    have ih1 := lowerRangeWith_self hΓ hsf hon hR c
    have ih2 := lowerRangeWith_self hΓ hsf hon hR t
    have ih3 := lowerRangeWith_self hΓ hsf hon hR e
    simp only [sigExpr] at ih1 ih2 ih3
    simp only [sigExpr, Expr.renSig, Expr.coreMd, LocExpr.lowerRangeWith, ih1, ih2, ih3]
    cases LocExpr.lowerRangeWith Γ R c <;> cases LocExpr.lowerRangeWith Γ R t <;>
      cases LocExpr.lowerRangeWith Γ R e <;> rfl
/-- `lowerRangeWith_self` for a read. -/
theorem lowerRangeWith_self_read {Γ : UnorderedProgram} (hΓ : NamesFree b b Γ)
    (hsf : SfOpsKept on Γ) (hon : ReadOpsKept b b on Γ) {R R' : Option LMonoTy → Option CExpr}
    (hR : ∀ ty, nullBinder ty = false → R' (ty.map (sigTy b b)) = (R ty).map (sigCExpr b b on))
    (m : Core.ExpressionMetadata) (ty : Option LMonoTy) :
    ∀ l : Location, LocExpr.lowerRangeWith (sigCtx b b on Γ) R' (sigExpr b b on (.read m l ty)) =
      (LocExpr.lowerRangeWith Γ R (.read m l ty)).map (sigCExpr b b on)
  | .var _ => by
    simp [sigExpr, Expr.renSig, Expr.coreMd, LocExpr.lowerRangeWith, Location.lowerRangeWith,
      sigCExpr, LExpr.renSig, LExpr.replaceMetadata, Location.renSig, Location.coreMd]
  | .field r f => by
    have ih := lowerRangeWith_self hΓ hsf hon hR r
    simp only [sigExpr, Expr.renSig, Expr.coreMd, Location.renSig, Location.coreMd,
      LocExpr.lowerRangeWith, Location.lowerRangeWith, findField_sig] at ih ⊢
    cases hd : Γ.findField? f with
    | none => rfl
    | some d =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, ih]
      cases LocExpr.lowerRangeWith Γ R r with
      | none => rfl
      | some r' =>
        have hfm : fieldMonoTy (sigCtx b b on Γ) (sigField b b d) = fieldMonoTy Γ d := by
          rcases d with ⟨n, ⟨vs, t⟩⟩
          simp only [fieldMonoTy, sigField, sigLTy, mapLTyTys, sigTy_self, eraseMono_self on hΓ]
        simp only [Option.pure_def, Option.bind_some, Option.map_some]
        congr 1
        rw [hfm]
        unfold readT
        rw [sigCExpr_apiCall]
        simp only [List.map_cons, List.map_nil, hon.1, sigTy_self]
        simp [sigCExpr, fieldConst, rangeHeap, LExpr.renSig, LExpr.replaceMetadata,
          hon.2.2.1 f d hd, LMonoTy.renCon_self, heapIdent]
  | .elem .. | .stateAt .. => rfl
end

variable {b} in
/-- The Core term of a constraint at a fuel (`LocExpr.lowerRangeF`) commutes with a signature map
of `b` to itself that keeps the operators of the erasure of reads. -/
theorem lowerRangeF_self {Γ : UnorderedProgram} (hΓ : NamesFree b b Γ) (hsf : SfOpsKept on Γ)
    (hon : ReadOpsKept b b on Γ) :
    ∀ fuel (e : Expr), LocExpr.lowerRangeF (sigCtx b b on Γ) fuel (sigExpr b b on e) =
      (LocExpr.lowerRangeF Γ fuel e).map (sigCExpr b b on)
  | 0, e => lowerRangeWith_self on hΓ hsf hon (fun _ _ => rfl) e
  | fuel + 1, e => by
    have ih := lowerRangeF_self hΓ hsf hon fuel
    have hh : sigCExpr b b on (.read Core.coreLoc (StateLabel.ident .current heapIdent) none) =
        .read Core.coreLoc (StateLabel.ident .current heapIdent) none := by
      simp [sigCExpr, LExpr.renSig, LExpr.replaceMetadata]
    simp only [LocExpr.lowerRangeF]
    refine lowerRangeWith_self on hΓ hsf hon (fun ty hnb => ?_) e
    exact rangeWith_sig on hΓ hon.2.2.2.2.2
      (fun t _ => by rw [sigTy_self, sigTy_self, eraseMono_self on hΓ])
      (fun _ _ => .inr rfl) (.inl rfl) (fun t => by rw [LMonoTy.renCon_self])
      (fun h => by rw [hnb] at h; cases h)
      (fun c => predRangeWith_sig on hΓ (sigStable_refl b Γ) hon.2.2.2.2.2.1 c fun p _ => ih p)
      _ hh

variable {b} in
/-- The Core term of a constraint (`LocExpr.lowerRange`) commutes with a signature map of `b` to
itself that keeps the operators of the erasure of reads. -/
theorem lowerRange_self {Γ : UnorderedProgram} (hΓ : NamesFree b b Γ) (hsf : SfOpsKept on Γ)
    (hon : ReadOpsKept b b on Γ) :
    ∀ e : Expr, LocExpr.lowerRange (sigCtx b b on Γ) (sigExpr b b on e) =
      (LocExpr.lowerRange Γ e).map (sigCExpr b b on) := by
  intro e
  have hlen : (sigCtx b b on Γ).constrained.length = Γ.constrained.length := by simp [sigCtx]
  simp only [LocExpr.lowerRange, hlen]
  exact lowerRangeF_self on hΓ hsf hon _ e

mutual
/-- Erasing an expression commutes with a signature map of `b` to itself whose operator map
keeps the operators of the erasure of reads and the state-reading functions. -/
theorem lower_self {Γ : UnorderedProgram} (hΓ : NamesFree b b Γ)
    (hsf : SfOpsKept on Γ) (hon : ReadOpsKept b b on Γ)
    (hnull : NullOpsKept on) :
    ∀ (e : Expr) (s : StateLabel := .current),
      sigCExpr b b on (LocExpr.lower Γ e s) = LocExpr.lower (sigCtx b b on Γ) (sigExpr b b on e) s
  | .const _ _, _ | .bvar _ _, _ => rfl
  | .op _ o ty, s => by
    have hF : ∀ n, (sigCtx b b on Γ).findStateFunc? (on n) = Γ.findStateFunc? n := hsf.1
    simp only [sigExpr, Expr.renSig, Expr.coreMd, LocExpr.lower, hF]
    cases hf : Γ.findStateFunc? o.name with
    | some f =>
      refine sigCExpr_callT b b on (hsf.2 f (List.mem_of_find?_eq_some hf)) (sigTy_self b heapTy)
        (fun t _ => ?_) s
      rw [eraseMono_self on hΓ, sigTy_self]
    | none =>
      cases ty <;> simp [sigCExpr, LExpr.renSig, LExpr.replaceMetadata, LMonoTy.renCon_self,
        eraseMono_self on hΓ]
  | .read m l ty, s => lower_self_read hΓ hsf hon hnull m ty l s
  | .abs _ _ ty e, s => by
    have ih := lower_self hΓ hsf hon hnull e s
    cases ty <;> simp_all [sigCExpr, sigExpr, LocExpr.lower, LExpr.renSig, Expr.renSig,
      Expr.coreMd, LExpr.replaceMetadata, LMonoTy.renCon_self, eraseMono_self on hΓ]
  | .quant m k n ty tr e, s => by
    have ih1 := lower_self hΓ hsf hon hnull tr s
    have ih2 := lower_self hΓ hsf hon hnull e s
    have hE' : ∀ t, ty = some t →
        eraseMono (sigCtx b b on Γ) (sigTy b b t) = sigTy b b (eraseMono Γ t) :=
      fun t _ => by rw [sigTy_self, sigTy_self, eraseMono_self on hΓ]
    have hA' : ∀ e', ty = some (.tcons "Array" [e']) → e'.hasCon b = false ∨ b = b :=
      fun _ _ => .inr rfl
    have hg := sigCExpr_guardObj on hΓ hon.2.2.2.2.2 (ty := ty) (ty' := ty.map (sigTy b b))
      (binderTags_sig on hΓ hon.2.2.2.2.2 hE' hA') k
    have hr : ∀ body, sigCExpr b b on (guardRange Γ ty k s body) =
        guardRange (sigCtx b b on Γ) (ty.map (sigTy b b)) k s (sigCExpr b b on body) := by
      intro body
      unfold guardRange
      rw [quantRange_sig on hΓ hon.2.2.2.2.2 (sigStable_refl b Γ) hE' hA' (.inl rfl)
        (fun t => by rw [LMonoTy.renCon_self]) hnull
        (fun _ p _ => lowerRange_self on hΓ hsf hon p) s]
      cases quantRange Γ ty s with
      | none => rfl
      | some g =>
        cases k <;> simp only [Option.map_some, Option.elim, guardQ, sigCExpr_boolOpT on hΓ,
          hon.2.2.2.2.2.1, hon.2.2.2.2.2.2.2.1]
    have hq : ∀ (tr' b' : CExpr) ty'', sigCExpr b b on (.quant m k n ty'' tr' b') =
        .quant Core.coreLoc k n (ty''.map (LMonoTy.renCon b b)) (sigCExpr b b on tr')
          (sigCExpr b b on b') := fun _ _ _ => rfl
    simp only [LocExpr.lower, hq, hg, hr]
    cases ty <;> simp_all [sigCExpr, sigExpr, LocExpr.lower, LExpr.renSig, Expr.renSig,
      Expr.coreMd, LExpr.replaceMetadata, LMonoTy.renCon_self, eraseMono_self on hΓ, sigTy]
  | .app _ f x, s | .eq _ f x, s => by
    have ih1 := lower_self hΓ hsf hon hnull f s
    have ih2 := lower_self hΓ hsf hon hnull x s
    simp_all [sigCExpr, sigExpr, LocExpr.lower, LExpr.renSig, Expr.renSig, Expr.coreMd,
      LExpr.replaceMetadata]
  | .ite _ c t f, s => by
    have ih1 := lower_self hΓ hsf hon hnull c s
    have ih2 := lower_self hΓ hsf hon hnull t s
    have ih3 := lower_self hΓ hsf hon hnull f s
    simp_all [sigCExpr, sigExpr, LocExpr.lower, LExpr.renSig, Expr.renSig, Expr.coreMd,
      LExpr.replaceMetadata]
/-- `lower_self` for a read. -/
theorem lower_self_read {Γ : UnorderedProgram} (hΓ : NamesFree b b Γ)
    (hsf : SfOpsKept on Γ) (hon : ReadOpsKept b b on Γ)
    (hnull : NullOpsKept on) (m : Core.ExpressionMetadata) (ty : Option LMonoTy) :
    ∀ (l : Location) (s : StateLabel := .current),
      sigCExpr b b on (LocExpr.lower Γ (.read m l ty) s) =
        LocExpr.lower (sigCtx b b on Γ) (sigExpr b b on (.read m l ty)) s
  | .var x, s => by
    cases ty <;> simp [sigCExpr, sigExpr, LocExpr.lower, Location.lower, LExpr.renSig,
      Expr.renSig, Location.renSig, Expr.coreMd, Location.coreMd, LExpr.replaceMetadata,
      LMonoTy.renCon_self, eraseMono_self on hΓ]
  | .field r f, s => by
    have ih := lower_self hΓ hsf hon hnull r s
    simp only [sigExpr, Expr.renSig, Expr.coreMd, Location.renSig, Location.coreMd,
      LocExpr.lower, Location.lower, findField_sig] at ih ⊢
    cases hd : Γ.findField? f with
    | none =>
      simp only [Option.map_none]
      rw [sigCExpr_unsupportedRead b b on hon.2.1 _ _ _, ih]
    | some d =>
      have hft : fieldMonoTy (sigCtx b b on Γ) (sigField b b d) = fieldMonoTy Γ d := by
        rcases d with ⟨n, ⟨vs, t⟩⟩
        simp [fieldMonoTy, sigField, sigLTy, mapLTyTys, sigTy_self, eraseMono_self on hΓ]
      simp only [Option.map_some, readT, sigCExpr_apiCall, List.map_cons, List.map_nil, hon.1,
        sigTy_self, hft, ih]
      simp [sigCExpr, fieldConst, LExpr.renSig, LExpr.replaceMetadata, hon.2.2.1 f d hd,
        LMonoTy.renCon_self, heapIdent]
  | .elem x i, s => by
    have ih1 := lower_self hΓ hsf hon hnull x s
    have ih2 := lower_self hΓ hsf hon hnull i s
    simp only [sigExpr, Expr.renSig, Expr.coreMd, Location.renSig, Location.coreMd,
      LocExpr.lower, Location.lower] at ih1 ih2 ⊢
    cases ty with
    | none =>
      rw [Option.map_none, sigCExpr_unsupportedRead b b on hon.2.1 _ _ _]
      simp only [sigCExpr, LExpr.renSig, LExpr.replaceMetadata] at ih1 ih2 ⊢
      rw [ih1, ih2]
    | some t =>
      rw [Option.map_some, sigCExpr_elemAtT on hΓ hon, ih1, ih2]
      simp [sigTy_self, LMonoTy.renCon_self, eraseMono_self on hΓ, sigCExpr, LExpr.renSig,
        LExpr.replaceMetadata, heapIdent]
  | .stateAt e t, _ => by
    have ih := lower_self hΓ hsf hon hnull e t
    simp only [sigExpr, Expr.renSig, Expr.coreMd, Location.renSig, Location.coreMd,
      LocExpr.lower, Location.lower] at ih ⊢
    exact ih
end

variable {b} in
/-- Erasing an expression commutes with a signature map of `b` to itself whose operator map keeps
the operators of the erasure of reads and the state-reading functions. -/
theorem eraseExpr_self {Γ : UnorderedProgram} (hΓ : NamesFree b b Γ)
    (hsf : SfOpsKept on Γ) (hon : ReadOpsKept b b on Γ)
    (hnull : NullOpsKept on) (e : Expr) :
    sigCExpr b b on (eraseExpr Γ e) = eraseExpr (sigCtx b b on Γ) (sigExpr b b on e) :=
  lower_self b on hΓ hsf hon hnull e

variable {b} in
/-- Erasing a base command that writes no location that is not a variable commutes with a
signature map of `b` to itself whose operator map keeps the operators of the erasure of reads and
the state-reading functions. -/
theorem eraseCmd_self {Γ : UnorderedProgram} (hΓ : NamesFree b b Γ)
    (hsf : SfOpsKept on Γ) (hon : ReadOpsKept b b on Γ)
    (hnull : NullOpsKept on) (c : Cmd CortexExpression) (hw : NoLocWrite c) :
    sigCCmd b b on (eraseCmd Γ c) = eraseCmd (sigCtx b b on Γ) (sigCmd b b on c) := by
  have ht : ∀ t, eraseTy (sigCtx b b on Γ) (sigLTy b b t) = sigLTy b b (eraseTy Γ t) := by
    rintro ⟨vs, m⟩
    simp [eraseTy, sigLTy, mapLTyTys, sigTy_self, eraseMono_self on hΓ]
  cases c with
  | set l e md =>
    obtain ⟨x, rfl⟩ := hw.set_var
    cases e <;> simp [sigCCmd, sigCmd, eraseCmd, mapBaseCmd, mapExprOrNondet, eraseRhs,
      ExprOrNondet.map, mapLocExprs, eraseExpr_self on hΓ hsf hon hnull]
  | init x t e md =>
    cases e <;> simp [sigCCmd, sigCmd, eraseCmd, mapBaseCmd, mapExprOrNondet, eraseRhs,
      ExprOrNondet.map, eraseExpr_self on hΓ hsf hon hnull, ht]
  | _ => simp [sigCCmd, sigCmd, eraseCmd, mapBaseCmd, eraseExpr_self on hΓ hsf hon hnull]

/-! ## Constraint checks -/

/-- The operators that the relation's checks build, kept by `on`: `Bool.And` and `Bool.Or`, and
`Heap.allocated` and `$Ref.ofComposite` of the allocation conjunct of a class or array constraint
(`compositeAllocT`). -/
@[expose] def OpsKept : Prop :=
  on "Bool.And" = "Bool.And" ∧ on "Bool.Or" = "Bool.Or" ∧ on "Heap.allocated" = "Heap.allocated" ∧
    on "$Ref.ofComposite" = "$Ref.ofComposite"

/-! ### Constraints with the allocation conjunct of classes

The relation reads the constraints of `semConstrained`, which conjoins the allocation of the
value to the constraint of each class with a conjunction (`andT`) whose operator has the default
metadata. A signature map sets that metadata to `Core.coreLoc`, so the checks of a context after
a signature map are those of the context mapped, once their metadata is reset as well
(`resetExpr`). -/

/-- The expression `e` with every metadata set to `Core.coreLoc`: the signature map that renames
no sort and no operator. -/
@[expose] def resetExpr : Expr → Expr := sigExpr "" "" id

/-- A base command with every metadata of its expressions set to `Core.coreLoc`. -/
@[expose] def resetCmd : Cmd CortexExpression → Cmd CortexExpression := sigCmd "" "" id

/-- A command with every metadata of its expressions set to `Core.coreLoc`. -/
@[expose] def resetIRCmd : IRCmd → IRCmd := sigIRCmd "" "" id

/-- A constrained type with every metadata of its constraint set to `Core.coreLoc`. -/
@[expose] def resetDecl (k : ConstrainedDecl) : ConstrainedDecl :=
  { k with constraint := resetExpr k.constraint }

/-- Resetting the metadata of the result of a signature map keeps it. -/
theorem resetExpr_sigExpr (e : Expr) : resetExpr (sigExpr a b on e) = sigExpr a b on e := by
  simp only [resetExpr, sigExpr, Expr.renSig_self, Expr.coreMd_coreMd]

/-- The signature map that renames nothing keeps every type scheme. -/
theorem sigLTy_self (t : LTy) : sigLTy "" "" t = t := by
  rcases t with ⟨vs, m⟩
  simp only [sigLTy, sigTy, mapLTyTys, LMonoTy.renCon_self]

/-- Resetting the metadata of a base command after a signature map keeps it. -/
theorem resetCmd_sigCmd (c : Cmd CortexExpression) : resetCmd (sigCmd a b on c) = sigCmd a b on c := by
  cases c with
  | init x t e md => cases e <;> simp [resetCmd, sigCmd, mapBaseCmd, mapExprOrNondet,
      ← resetExpr.eq_def, resetExpr_sigExpr, sigLTy_self]
  | set x e md => cases x <;> cases e <;> simp [mapLocExprs, resetCmd, sigCmd, mapBaseCmd, mapExprOrNondet,
      ← resetExpr.eq_def, resetExpr_sigExpr]
  | _ => simp [resetCmd, sigCmd, mapBaseCmd, ← resetExpr.eq_def, resetExpr_sigExpr]

/-- The atoms of a constraint, read in constrained types whose metadata is reset. -/
theorem atomsFuel_reset (cs : List ConstrainedDecl) (e : Expr) :
    ∀ (fuel : Nat) (n : String), atomsFuel (cs.map resetDecl) n (resetExpr e) fuel =
      (atomsFuel cs n e fuel).map fun (f, x) => (f, resetExpr x) := by
  intro fuel
  induction fuel with
  | zero => intro n; rfl
  | succ fuel ih =>
    intro n
    have hf : (cs.map resetDecl).find? (·.name == n) = (cs.find? (·.name == n)).map resetDecl := by
      rw [List.find?_map]; rfl
    simp only [atomsFuel, hf]
    cases cs.find? (·.name == n) with
    | none => rfl
    | some k =>
      simp only [Option.map_some, resetDecl, resetExpr, sigExpr_substFvars, List.map_append,
        List.map_cons, List.map_nil]
      congr 1
      cases conTyName? k.base with
      | none => rfl
      | some m => simpa only [Option.map_some, Option.getD_some, resetExpr] using ih m

/-- The constraint of a constrained type, read in constrained types whose metadata is reset. -/
theorem pred_reset (cs : List ConstrainedDecl) (n : String) (e : Expr) (co : Bool) :
    pred (cs.map resetDecl) n (resetExpr e) co = (pred cs n e co).map resetExpr := by
  simp only [pred, List.length_map]
  rw [atomsFuel_reset]
  simp only [resetExpr, ← conjoin_sig "" "" id (by decide) rfl]
  congr 1
  generalize atomsFuel cs n e (cs.length + 1) = l
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, List.filter_cons]
    split <;> simp_all

variable {a b} in
/-- A context after a signature map has the classes of the context. -/
theorem isClassName_sig (Γ : UnorderedProgram) (n : String) :
    isClassName (sigCtx a b on Γ) n = isClassName Γ n := by
  simp only [isClassName, sigCtx, List.any_map]; rfl

variable {a b} in
/-- A context after a signature map has the classes and array types of the context. -/
theorem isCompositeName_sig (Γ : UnorderedProgram) (n : String) :
    isCompositeName (sigCtx a b on Γ) n = isCompositeName Γ n := by
  simp only [isCompositeName, isClassName_sig on Γ]

variable {a b} in
/-- A signature map whose sorts are no sorts of the heap API, and that keeps `Heap.allocated`, maps
the allocation conjunct of a class constraint to the conjunct at the mapped base. -/
theorem sigExpr_compositeAllocT {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (hon : OpsKept on)
    (t : LTy) (e : Expr) :
    sigExpr a b on (compositeAllocT t e) = compositeAllocT (sigLTy a b t) (sigExpr a b on e) := by
  have hapi := hΓ.api.1
  simp only [heapApiTypeNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at hapi
  have hbool : ¬ "bool" = a := fun h => hΓ.reserved.1 (h ▸ (by decide : "bool" ∈ reservedSortNames))
  rcases t with ⟨vs, m⟩
  simp [compositeAllocT, sigLTy, sigTy, mapLTyTys, apiCall, mkFvar, sigExpr, Expr.renSig,
    Expr.coreMd, LExpr.mkApp, Location.renSig, Location.coreMd, hon.2.2.1, heapTy, LMonoTy.arrow,
    LMonoTy.bool, LMonoTy.renCon_tcons, Ne.symm hapi.2.2.2.1, hbool]

variable {a b} in
/-- A signature map whose sorts are no sorts of the relation's checks and that keeps their
operators maps the constraint of a class with its allocation conjunct to the conjunct of the
mapped constraint, once its metadata is reset. -/
theorem andAlloc_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (hon : OpsKept on)
    (k : Expr) (t : LTy) (x : String) :
    resetExpr (andT (sigExpr a b on k) (compositeAllocT (sigLTy a b t) (mkFvar x))) =
      sigExpr a b on (andT k (compositeAllocT t (mkFvar x))) := by
  have hbool : ¬ "bool" = a := fun h => hΓ.reserved.1 (h ▸ (by decide : "bool" ∈ reservedSortNames))
  have hc := sigExpr_compositeAllocT on hΓ hon t (mkFvar x)
  rw [sigExpr_mkFvar] at hc
  have hop : ∀ y z : Expr, andT y z = .app Core.coreLoc (.app Core.coreLoc
      (.op default ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool)))) y) z :=
    fun _ _ => rfl
  have hra : ∀ m (f z : Expr), resetExpr (.app m f z) =
      .app Core.coreLoc (resetExpr f) (resetExpr z) := by
    intro m f z; simp [resetExpr, sigExpr, Expr.renSig, Expr.coreMd]
  rw [← hc, hop, hop, hra, hra, resetExpr_sigExpr, resetExpr_sigExpr]
  simp [resetExpr, sigExpr, Expr.renSig, Expr.coreMd, hon.1, LMonoTy.arrow,
    LMonoTy.bool, LMonoTy.renCon_tcons, hbool]

variable {a b} in
/-- The context with the constraints the relation reads (`semConstrained`) keeps `NamesFree`. -/
theorem namesFree_sem {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) :
    NamesFree a b { Γ with constrained := semConstrained Γ } where
  composites := hΓ.composites
  parents := hΓ.parents
  constrained := by
    intro c hc
    simp only [semConstrained, List.mem_map] at hc
    obtain ⟨k, hk, rfl⟩ := hc
    split <;> exact hΓ.constrained k hk
  any := hΓ.any
  reserved := hΓ.reserved
  api := hΓ.api
  refSort := hΓ.refSort

variable {a b} in
/-- A type name stable in a context is stable in the context with the constraints the relation
reads (`semConstrained`), which has the same constrained types. -/
theorem mangleStableAt_sem {Γ : UnorderedProgram} {s : LMonoTy} (h : MangleStableAt a b Γ s) :
    MangleStableAt a b { Γ with constrained := semConstrained Γ } s := by
  intro hne c hc
  simp only [semConstrained, List.mem_map] at hc
  obtain ⟨c, hc, rfl⟩ := hc
  have h1 := h hne c hc
  split <;> exact h1

variable {a b} in
/-- The context with the constraints the relation reads (`semConstrained`) keeps `SigStable`. -/
theorem sigStable_sem {Γ : UnorderedProgram} (hbs : SigStable a b Γ) :
    SigStable a b { Γ with constrained := semConstrained Γ } where
  bases := by
    intro k hk vs s hb
    simp only [semConstrained, List.mem_map] at hk
    obtain ⟨k, hk, rfl⟩ := hk
    exact mangleStableAt_sem (hbs.bases k hk vs s (by split at hb <;> exact hb))
  procs p hp xt hxt s hs := mangleStableAt_sem (hbs.procs p hp xt hxt s hs)
variable {a b} in
/-- **The constraints the relation reads commute with signature maps**, once their metadata is
reset. -/
theorem semConstrained_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (hon : OpsKept on) :
    (semConstrained (sigCtx a b on Γ)).map resetDecl =
      (sigCtx a b on { Γ with constrained := semConstrained Γ }).constrained := by
  have h1 : (sigCtx a b on Γ).constrained = Γ.constrained.map fun c =>
      { c with base := sigLTy a b c.base, constraint := sigExpr a b on c.constraint } := rfl
  have h2 : (sigCtx a b on { Γ with constrained := semConstrained Γ }).constrained =
      (semConstrained Γ).map fun c =>
        { c with base := sigLTy a b c.base, constraint := sigExpr a b on c.constraint } := rfl
  rw [h2]
  simp only [semConstrained, isCompositeName_sig on Γ, h1, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply]
  split
  · simp only [resetDecl, andAlloc_sig on hΓ hon]
  · simp only [resetDecl, resetExpr_sigExpr]

variable {a b} in
/-- **The constraint the relation reads of a constrained type commutes with signature maps**,
once its metadata is reset. -/
theorem predSem_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (hbs : SigStable a b Γ)
    (hon : OpsKept on)
    (n : String) (e : Expr) (co : Bool) :
    (pred (semConstrained (sigCtx a b on Γ)) n (sigExpr a b on e) co).map resetExpr =
      (pred (semConstrained Γ) n e co).map (sigExpr a b on) := by
  have h := pred_sig on (namesFree_sem hΓ) (sigStable_sem hbs) hon.1 n e co
  rw [← semConstrained_sig on hΓ hon, ← resetExpr_sigExpr a b on e, pred_reset] at h
  exact h

/-- A filtered option is the option read through the test. -/
theorem filter_eq_getD {α : Type} (p : α → Bool) (o : Option α) :
    o.filter p = (o.map fun n => if p n then some n else none).getD none := by
  cases o <;> rfl

variable {a b} in
/-- The constrained type a type scheme names, after a signature map, when its name is stable
under the map or names no constrained type before or after it. -/
theorem constrainedName_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) {t : LTy}
    (ht : TyStable a b Γ t) :
    constrainedName? (sigCtx a b on Γ) (sigLTy a b t) = constrainedName? Γ t := by
  have hany : ∀ n, (sigCtx a b on Γ).constrained.any (·.name == n) = Γ.constrained.any (·.name == n) := by
    intro n; simp only [sigCtx, List.any_map]; rfl
  have hf : ∀ n, (∀ k ∈ Γ.constrained, k.name ≠ n) →
      (if Γ.constrained.any (·.name == n) then some n else none) = none := by
    intro n h
    have : Γ.constrained.any (·.name == n) = false := by
      simp only [List.any_eq_false, beq_iff_eq]; exact h
    simp [this]
  simp only [constrainedName?, hany, filter_eq_getD]
  refine conTyName_sig_elim hΓ ht none _ _ hf hf fun n => ?_
  by_cases hna : n = a
  · subst hna
    simp only [sigName, ↓reduceIte]
    rw [hf _ fun k hk => (hΓ.constrained k hk).2, hf _ fun k hk => (hΓ.constrained k hk).1]
  · simp [sigName, hna]

variable {a b} in
/-- Adding a variable of a type, after a signature map, when the name of the type is stable
(`TyStable`). -/
theorem addConstrainedVar_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ)
    (m : List (String × String)) (x : Core.Expression.Ident) {t : LTy} (ht : TyStable a b Γ t) :
    addConstrainedVar (sigCtx a b on Γ) m x (sigLTy a b t) = addConstrainedVar Γ m x t := by
  simp only [addConstrainedVar, constrainedName_sig on hΓ ht]

/-- The types the variables of the body `bd` are declared with have stable names
(`TyStable`). -/
@[expose] def InitsStable (Γ : UnorderedProgram) (bd : Body) : Prop :=
  ∀ lb ∈ bd.cfg.blocks, ∀ c ∈ lb.2.cmds, ∀ x t e md, c = .cmd (.init x t e md) → TyStable a b Γ t

/-- The types of the parameters of the procedure `p` and of the variables its body declares have
stable names (`TyStable`). -/
structure ProcStable (Γ : UnorderedProgram) (p : Procedure) : Prop where
  /-- The parameters' types have stable names. -/
  params : ∀ xt ∈ p.inputs ++ p.outputs, TyStable a b Γ xt.2
  /-- The declared variables' types have stable names. -/
  inits : ∀ bd, p.body = some bd → InitsStable a b Γ bd

/-- A signature map of `b` to itself keeps the names of the types of every procedure. -/
theorem procStable_refl (Γ : UnorderedProgram) (p : Procedure) : ProcStable b b Γ p :=
  ⟨fun _ _ => tyStable_refl b Γ _, fun _ _ _ _ _ _ _ _ _ _ _ => tyStable_refl b Γ _⟩

variable {a b} in
/-- **The constrained variables of a body commute with signature maps**, when the names of the
types of the parameters and of the declared variables are stable. -/
theorem constrainedVars_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ)
    (ps : List (Core.Expression.Ident × LTy)) (bo : Option Body)
    (hps : ∀ p ∈ ps, TyStable a b Γ p.2) (hbo : ∀ bd, bo = some bd → InitsStable a b Γ bd) :
    constrainedVars (sigCtx a b on Γ) (ps.map fun (x, t) => (x, sigLTy a b t))
        (bo.map (sigBody a b on)) = constrainedVars Γ ps bo := by
  have hps : (ps.map fun (x, t) => (x, sigLTy a b t)).foldl
      (fun m (x, t) => addConstrainedVar (sigCtx a b on Γ) m x t) [] =
      ps.foldl (fun m (x, t) => addConstrainedVar Γ m x t) [] := by
    generalize ([] : List (String × String)) = m₀
    induction ps generalizing m₀ with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons, List.foldl_cons,
        addConstrainedVar_sig on hΓ _ _ (hps p (.head _)), ih fun q hq => hps q (.tail _ hq)]
  have hcmds : ∀ (cs : List IRCmd) (m : List (String × String)),
      (∀ c ∈ cs, ∀ x t e md, c = .cmd (.init x t e md) → TyStable a b Γ t) →
      (cs.flatMap fun c => [sigIRCmd a b on c]).foldl (fun m c => match c with
        | .cmd (.init x t _ _) => addConstrainedVar (sigCtx a b on Γ) m x t
        | _ => m) m = cs.foldl (fun m c => match c with
        | .cmd (.init x t _ _) => addConstrainedVar Γ m x t
        | _ => m) m := by
    intro cs
    induction cs with
    | nil => intros; rfl
    | cons c cs ih =>
      intro m hcs
      simp only [List.flatMap_cons, List.singleton_append, List.foldl_cons]
      rw [ih _ fun c hc => hcs c (.tail _ hc)]
      congr 1
      cases c with
      | cmd c =>
        cases c with
        | init x t e md =>
          simp [sigIRCmd, mapCmd, mapBaseCmd,
            addConstrainedVar_sig on hΓ _ _ (hcs _ (.head _) x t e md rfl)]
        | _ => rfl
      | _ => rfl
  cases bo with
  | none => simp only [constrainedVars, Option.map_none, hps]
  | some bd =>
    have hbd := hbo bd rfl
    unfold InitsStable at hbd
    simp only [constrainedVars, Option.map_some, hps, sigBody, mapBody]
    generalize ps.foldl (fun m (x, t) => addConstrainedVar Γ m x t) [] = m₀
    generalize bd.cfg.blocks = bs at hbd ⊢
    induction bs generalizing m₀ with
    | nil => rfl
    | cons lb bs ih =>
      simp only [List.map_cons, List.foldl_cons]
      rw [ih _ (fun lb' hlb => hbd lb' (.tail _ hlb))]
      congr 1
      exact hcmds lb.2.cmds m₀ (hbd lb (.head _))

/-- The property summaries of the constrained types (`constraintMd`) are those of the types a map
keeps the names and summaries of. -/
private theorem constraintMd_map (cs : List ConstrainedDecl) (f : ConstrainedDecl → ConstrainedDecl)
    (hn : ∀ c, (f c).name = c.name) (hs : ∀ c, (f c).summary = c.summary) :
    constraintMd (cs.map f) = constraintMd cs := by
  funext t md
  have hp : (fun c => (f c).name == t) = (fun c => c.name == t) := by funext c; rw [hn]
  simp only [constraintMd, List.find?_map, Function.comp_def, hp]
  cases cs.find? (·.name == t) <;> simp [hs]

variable {a b} in
/-- A check of a constrained type commutes with signature maps, once its metadata is reset. -/
theorem checkOf_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (hbs : SigStable a b Γ)
    (hon : OpsKept on)
    (assert : Bool) (t : String) (e : Expr) (md : MD) :
    (checkOf (sigCtx a b on Γ) assert t (sigExpr a b on e) md).map resetCmd =
      (checkOf Γ assert t e md).map (sigCmd a b on) := by
  have hp := predSem_sig on hΓ hbs hon t e assert
  have hmd : constraintMd (sigCtx a b on Γ).constrained = constraintMd Γ.constrained :=
    constraintMd_map Γ.constrained _ (fun _ => rfl) (fun _ => rfl)
  simp only [checkOf, hmd]
  revert hp
  cases pred (semConstrained (sigCtx a b on Γ)) t (sigExpr a b on e) assert <;>
    cases pred (semConstrained Γ) t e assert <;> intro hp <;>
    simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hp
  · rfl
  · cases assert <;> simp [resetCmd, sigCmd, mapBaseCmd, ← resetExpr.eq_def, hp]

variable {a b} in
/-- A check of a variable commutes with signature maps, once its metadata is reset. -/
theorem checkVar_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (hbs : SigStable a b Γ)
    (hon : OpsKept on)
    (vars : List (String × String)) (assert : Bool) (x : Core.Expression.Ident) (md : MD) :
    (checkVar (sigCtx a b on Γ) vars assert x md).map resetCmd =
      (checkVar Γ vars assert x md).map (sigCmd a b on) := by
  simp only [checkVar]
  cases vars.lookup x.name with
  | none => rfl
  | some t =>
    have h := checkOf_sig on hΓ hbs hon assert t (mkFvar x.name) md
    rw [sigExpr_mkFvar] at h
    exact h

/-- A signature map that keeps `bool` and `Bool.Or` maps a disjunction to the disjunction of
the maps. -/
theorem sigExpr_mkOr (ha : a ≠ "bool") (hon : on "Bool.Or" = "Bool.Or") (x y : Expr) :
    sigExpr a b on (mkOr x y) = mkOr (sigExpr a b on x) (sigExpr a b on y) := by
  simp [sigExpr, mkOr, boolOpTy, mkApp, Expr.renSig, Expr.coreMd,
    LMonoTy.arrow, LMonoTy.bool, LMonoTy.renCon_tcons, Ne.symm ha, hon]

/-- A guarded check commutes with signature maps that keep `bool`. -/
theorem guardCheck_sig (ha : a ≠ "bool") (hon : OpsKept on) (v : String)
    (c : Cmd CortexExpression) :
    sigCmd a b on (guardCheck v c) = guardCheck v (sigCmd a b on c) := by
  cases c <;> simp [guardCheck, sigCmd, mapBaseCmd, sigExpr_mkOr a b on ha hon.2.1, sigExpr_mkFvar]

/-- Resetting the metadata of a guarded check is guarding the reset check. -/
theorem resetCmd_guardCheck (v : String) (c : Cmd CortexExpression) :
    resetCmd (guardCheck v c) = guardCheck v (resetCmd c) :=
  guardCheck_sig "" "" id (by decide) ⟨rfl, rfl, rfl, rfl⟩ v c

/-- The procedures of a context after a signature map. -/
theorem findProcedure_sig (Γ : UnorderedProgram) (n : ProcName) :
    (sigCtx a b on Γ).findProcedure? n = (Γ.findProcedure? n).map (sigProc a b on) := by
  simp only [UnorderedProgram.findProcedure?, sigCtx, List.find?_map]; rfl

variable {a b} in
/-- The constrained types of a callee's parameters commute with signature maps. -/
theorem procConstrained_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (hbs : SigStable a b Γ)
    (q : ProcName) : procConstrained (sigCtx a b on Γ) q = procConstrained Γ q := by
  simp only [procConstrained]
  rw [show (sigCtx a b on Γ).procedures.reverse = Γ.procedures.reverse.map (sigProc a b on) from
    by simp [sigCtx, List.map_reverse], List.find?_map,
    show (fun x : Procedure => x.name == q) ∘ sigProc a b on = fun x => x.name == q from rfl]
  cases hp : Γ.procedures.reverse.find? (·.name == q) with
  | none => rfl
  | some p =>
    have hp' := List.mem_reverse.1 (List.mem_of_find?_eq_some hp)
    simp only [Option.map_some, sigProc, List.map_map, Function.comp_def,
      Prod.mk.injEq]
    exact ⟨List.map_congr_left fun xt hxt =>
        constrainedName_sig on hΓ (hbs.procs p hp' xt (List.mem_append_left _ hxt)),
      List.map_congr_left fun xt hxt =>
        constrainedName_sig on hΓ (hbs.procs p hp' xt (List.mem_append_right _ hxt))⟩

variable {a b} in
/-- The checks before a call commute with signature maps, once their metadata is reset. -/
theorem callPreChecks_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (hbs : SigStable a b Γ)
    (hon : OpsKept on)
    (q : ProcName) (args : List Expr) (md : MD) :
    (callPreChecks (sigCtx a b on Γ) q (args.map (sigExpr a b on)) md).map resetCmd =
      (callPreChecks Γ q args md).map (sigCmd a b on) := by
  simp only [callPreChecks, procConstrained_sig on hΓ hbs]
  generalize (procConstrained Γ q).1 = ts
  induction ts generalizing args with
  | nil => simp
  | cons t ts ih =>
    cases args with
    | nil => simp
    | cons e es =>
      simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons, List.map_append, ih]
      congr 1
      cases t with
      | none => rfl
      | some t => exact checkOf_sig on hΓ hbs hon true t e md

variable {a b} in
/-- The checks after a call commute with signature maps, once their metadata is reset. -/
theorem callPostChecks_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (hbs : SigStable a b Γ)
    (hon : OpsKept on)
    (vars : List (String × String)) (lhs : List Core.Expression.Ident) (q : ProcName) (md : MD) :
    (callPostChecks (sigCtx a b on Γ) vars lhs q md).map resetCmd =
      (callPostChecks Γ vars lhs q md).map (sigCmd a b on) := by
  simp only [callPostChecks, procConstrained_sig on hΓ hbs]
  generalize (procConstrained Γ q).2.zip lhs = l
  have hpost : ∀ (F' F G' G : Option String × Core.Expression.Ident → List (Cmd CortexExpression)),
      (∀ x, (F' x).map resetCmd = (F x).map (sigCmd a b on)) →
      (∀ x, (G' x).map resetCmd = (G x).map (sigCmd a b on)) →
      (l.flatMap fun x => F' x ++ G' x).map resetCmd =
        (l.flatMap fun x => F x ++ G x).map (sigCmd a b on) := by
    intro F' F G' G hF hG
    rw [List.map_flatMap, List.map_flatMap]
    congr 1; funext x; rw [List.map_append, List.map_append, hF x, hG x]
  have hF : ∀ x : Option String × Core.Expression.Ident, ∀ t, x.fst = some t →
      (checkOf (sigCtx a b on Γ) false t (mkFvar x.snd.name) md).map resetCmd =
        (checkOf Γ false t (mkFvar x.snd.name) md).map (sigCmd a b on) := by
    intro x t _
    have h := checkOf_sig on hΓ hbs hon false t (mkFvar x.snd.name) md
    rw [sigExpr_mkFvar] at h
    exact h
  have hG : ∀ x : Option String × Core.Expression.Ident,
      (checkVar (sigCtx a b on Γ) vars true x.snd md).map resetCmd =
        (checkVar Γ vars true x.snd md).map (sigCmd a b on) :=
    fun x => checkVar_sig on hΓ hbs hon vars true x.snd md
  split
  · rw [List.map_map, List.map_map, show (sigCmd a b on ∘ guardCheck "$callThrown") =
      (guardCheck "$callThrown" ∘ sigCmd a b on) from funext fun c =>
        guardCheck_sig a b on (fun h => hΓ.reserved.1 (h ▸ by decide)) hon _ c,
      show (resetCmd ∘ guardCheck "$callThrown") = (guardCheck "$callThrown" ∘ resetCmd) from
        funext fun c => resetCmd_guardCheck _ c,
      ← List.map_map, ← List.map_map]
    congr 1
    apply hpost
    · intro x; rcases x with ⟨_ | t, y⟩
      · rfl
      · exact hF (some t, y) t rfl
    · intro x; split
      · rfl
      · exact hG x
  · apply hpost
    · intro x; rcases x with ⟨_ | t, y⟩
      · rfl
      · exact hF (some t, y) t rfl
    · intro x; split
      · rfl
      · exact hG x

/-- The constrained variables `vars` give only constrained types of `Γ`. -/
@[expose] def VarsConstrained (Γ : UnorderedProgram) (vars : List (String × String)) : Prop :=
  ∀ p ∈ vars, ∃ k ∈ Γ.constrained, k.name = p.2

/-- A check of a name that is no constrained type is empty. -/
theorem checkOf_none {Γ : UnorderedProgram} {t : String} (ht : ∀ k ∈ Γ.constrained, k.name ≠ t)
    (assert : Bool) (e : Expr) (md : MD) : checkOf Γ assert t e md = [] := by
  have hf : (semConstrained Γ).find? (·.name == t) = none := by
    rw [List.find?_eq_none]
    intro k hk
    simp only [semConstrained, List.mem_map] at hk
    obtain ⟨k₀, hk₀, rfl⟩ := hk
    split <;> simpa using ht k₀ hk₀
  simp only [checkOf, pred]
  have hnil : atomsFuel (semConstrained Γ) t e ((semConstrained Γ).length + 1) = [] := by
    simp [atomsFuel, hf]
  simp [hnil, conjoin]

/-- The constraint of a name that is no constrained type is empty. -/
theorem pred_none {cs : List ConstrainedDecl} {t : String} (ht : ∀ k ∈ cs, k.name ≠ t) (e : Expr)
    (co : Bool) : pred cs t e co = none := by
  have hf : cs.find? (·.name == t) = none := by
    rw [List.find?_eq_none]; intro k hk; simpa using ht k hk
  simp [pred, atomsFuel, hf, conjoin]

variable {a b} in
/-- The constraint of a constrained type, read at its name after a signature map. -/
theorem pred_sigName {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (hbs : SigStable a b Γ)
    (hon : on "Bool.And" = "Bool.And")
    (n : String) (e : Expr) (co : Bool) :
    pred (sigCtx a b on Γ).constrained (sigName a b n) (sigExpr a b on e) co =
      (pred Γ.constrained n e co).map (sigExpr a b on) := by
  by_cases hna : n = a
  · subst hna
    have h1 := pred_sig on hΓ hbs hon (sigName n b n) e co
    have h2 : sigName n b n = b := by simp [sigName]
    rw [h2] at h1 ⊢
    rw [h1]
    have hb : ∀ k ∈ Γ.constrained, k.name ≠ b := fun k hk => (hΓ.constrained k hk).2
    have ha : ∀ k ∈ Γ.constrained, k.name ≠ n := fun k hk => (hΓ.constrained k hk).1
    rw [pred_none hb, pred_none ha]
  · simp only [sigName, hna, ↓reduceIte]
    exact pred_sig on hΓ hbs hon n e co

/-- Resetting the metadata of a command after a signature map keeps it. -/
theorem resetIRCmd_sigIRCmd (c : IRCmd) : resetIRCmd (sigIRCmd a b on c) = sigIRCmd a b on c := by
  have he := resetExpr_sigExpr a b on
  simp only [resetExpr] at he
  cases c with
  | cmd k => exact congrArg IRCmd.cmd (resetCmd_sigCmd a b on k)
  | _ => simp [resetIRCmd, sigIRCmd, mapCmd, he, sigLTy_self, List.map_map, Function.comp_def]

/-- Commands of lists of base commands whose maps are equal have equal maps. -/
theorem map_cmd_eq {l l' : List (Cmd CortexExpression)}
    (h : l.map resetCmd = l'.map (sigCmd a b on)) :
    (l.map IRCmd.cmd).map resetIRCmd = (l'.map IRCmd.cmd).map (sigIRCmd a b on) := by
  have h' := congrArg (List.map IRCmd.cmd) h
  rw [List.map_map, List.map_map] at h' ⊢
  exact h'

/-- The chain of a name that no constrained type has is empty. -/
theorem chainFuel_none {cs : List ConstrainedDecl} {n : String} (h : ∀ k ∈ cs, k.name ≠ n) :
    ∀ fuel, chainFuel cs n fuel = []
  | 0 => rfl
  | _ + 1 => by
    have : cs.find? (·.name == n) = none := List.find?_eq_none.2 fun k hk => by simpa using h k hk
    simp [chainFuel, this]

variable {a b} in
/-- The chain of a constrained type, after a signature map, read at the renamed name, when the
names of the bases of the constrained types are stable (`SigStable`). -/
theorem chainFuel_sigName {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (hbs : SigStable a b Γ) :
    ∀ (fuel : Nat) (n : String),
      chainFuel (sigCtx a b on Γ).constrained (sigName a b n) fuel =
        (chainFuel Γ.constrained n fuel).map fun c =>
          { c with base := sigLTy a b c.base, constraint := sigExpr a b on c.constraint } := by
  intro fuel
  induction fuel with
  | zero => intro n; rfl
  | succ fuel ih =>
    intro n
    by_cases hna : n = a
    · subst hna
      simp only [sigName, ↓reduceIte, chainFuel, find_sigCtx_constrained,
        find_constrained_none hΓ (.inr rfl), find_constrained_none hΓ (.inl rfl), Option.map_none,
        List.map_nil]
    · simp only [sigName, hna, ↓reduceIte, chainFuel, find_sigCtx_constrained]
      cases hc : Γ.constrained.find? (·.name == n) with
      | none => rfl
      | some c =>
        simp only [Option.map_some, List.map_cons]
        congr 1
        rw [map_getD_map]
        refine conTyName_sig_elim hΓ
          (fun s hs => hbs.bases c (List.mem_of_find?_eq_some hc) [] s hs)
          [] _ _
          (fun n h => chainFuel_none (sigCtx_constrained_ne a b on h) _)
          (fun n h => by rw [chainFuel_none h]; rfl) (fun n => ?_)
        exact ih n

variable {a b} in
/-- The chain of a constrained type after a signature map. -/
theorem chainFuel_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (hbs : SigStable a b Γ)
    (fuel : Nat) (n : String) :
    chainFuel (sigCtx a b on Γ).constrained n fuel =
      (chainFuel Γ.constrained n fuel).map fun c =>
        { c with base := sigLTy a b c.base, constraint := sigExpr a b on c.constraint } := by
  by_cases hna : n = a
  · subst hna
    cases fuel with
    | zero => rfl
    | succ fuel =>
      simp only [chainFuel, find_sigCtx_constrained, find_constrained_none hΓ (.inl rfl),
        Option.map_none, List.map_nil]
  · have := chainFuel_sigName on hΓ hbs fuel n
    simp only [sigName, hna, ↓reduceIte] at this
    exact this

/-- A test of every element of a mapped list is the test of every element of the list, when the
map keeps the test. -/
theorem all_map_eq {α : Type} {ok ok' : α → Bool} {f : α → α} :
    ∀ {l : List α}, (∀ c ∈ l, ok' (f c) = ok c) → (l.map f).all ok' = l.all ok
  | [], _ => rfl
  | c :: l, h => by
    simp only [List.map_cons, List.all_cons, h c (List.mem_cons_self ..),
      all_map_eq (l := l) fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- The first type of a chain whose constraints meet a test is kept by a map of the chain that
keeps the names and the test. -/
theorem firstOkTy_map {ok ok' : ConstrainedDecl → Bool} {f : ConstrainedDecl → ConstrainedDecl} :
    ∀ {l : List ConstrainedDecl}, (∀ c ∈ l, ok' (f c) = ok c ∧ (f c).name = c.name) →
      firstOkTy ok' (l.map f) = firstOkTy ok l
  | [], _ => rfl
  | c :: l, h => by
    have hall : ((c :: l).map f).all ok' = (c :: l).all ok :=
      all_map_eq fun x hx => (h x hx).1
    simp only [List.map_cons] at hall
    simp only [List.map_cons, firstOkTy, hall, (h c (List.mem_cons_self ..)).2,
      firstOkTy_map (l := l) fun x hx => h x (List.mem_cons_of_mem _ hx)]

variable {a b on} in
/-- An expression whose erasure commutes with a signature map reads the heap after the map
exactly when it does before. -/
theorem readsHeapE_sig {Γ : UnorderedProgram} {e : Expr}
    (h : sigCExpr a b on (eraseExpr Γ e) = eraseExpr (sigCtx a b on Γ) (sigExpr a b on e)) :
    readsHeapE (sigCtx a b on Γ) (sigExpr a b on e) = readsHeapE Γ e := by
  simp only [readsHeapE, ← h, freeVars_sigCExpr, List.any_map, Function.comp_def]

variable {a b} in
/-- A signature map keeps the type whose constraint a read assumes, when it keeps which
constraints read the heap. -/
theorem readTy_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (hbs : SigStable a b Γ)
    (hrh : ∀ c ∈ Γ.constrained,
      readsHeapE (sigCtx a b on Γ) (sigExpr a b on c.constraint) = readsHeapE Γ c.constraint) :
    readTy (sigCtx a b on Γ) = readTy Γ := by
  funext t
  have hlen : (sigCtx a b on Γ).constrained.length = Γ.constrained.length := by simp [sigCtx]
  simp only [readTy, readTyOf, hlen, chainFuel_sig on hΓ hbs]
  refine firstOkTy_map fun c hc => ⟨?_, rfl⟩
  simp only [readOk, isCompositeName_sig on Γ, hrh c (Sem.chainFuel_subset hc)]

variable {a b} in
/-- The assumption at a read commutes with signature maps that keep the type it assumes, once
its metadata is reset. -/
theorem readCheckOf_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (hbs : SigStable a b Γ)
    (hon : OpsKept on) (hd : readTy (sigCtx a b on Γ) = readTy Γ)
    (t : String) (e : Expr) (md : MD) :
    (readCheckOf (sigCtx a b on Γ) t (sigExpr a b on e) md).map resetCmd =
      (readCheckOf Γ t e md).map (sigCmd a b on) := by
  simp only [readCheckOf, hd]
  cases readTy Γ t with
  | none => rfl
  | some u => exact checkOf_sig on hΓ hbs hon false u e md

variable {a b} in
/-- The check of a cast commutes with signature maps that keep the type a read assumes, once its
metadata is reset. -/
theorem castCheckOf_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (hbs : SigStable a b Γ)
    (hon : OpsKept on) (hd : readTy (sigCtx a b on Γ) = readTy Γ)
    (mode : CastMode) (t : String) (e : Expr) (md : MD) :
    (castCheckOf (sigCtx a b on Γ) mode t (sigExpr a b on e) md).map resetCmd =
      (castCheckOf Γ mode t e md).map (sigCmd a b on) := by
  cases mode
  · exact checkOf_sig on hΓ hbs hon true t e md
  · exact readCheckOf_sig on hΓ hbs hon hd t e md

variable {a b} in
/-- The assumption after a nondeterministic write commutes with signature maps that keep the type
a read assumes, once its metadata is reset. -/
theorem havocCheck_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (hbs : SigStable a b Γ)
    (hon : OpsKept on) (hd : readTy (sigCtx a b on Γ) = readTy Γ)
    (vars : List (String × String)) (x : Core.Expression.Ident) (md : MD) :
    (havocCheck (sigCtx a b on Γ) vars x md).map resetCmd =
      (havocCheck Γ vars x md).map (sigCmd a b on) := by
  simp only [havocCheck]
  cases vars.lookup x.name with
  | none => rfl
  | some t =>
    have h := readCheckOf_sig on hΓ hbs hon hd t (mkFvar x.name) md
    rw [sigExpr_mkFvar] at h
    exact h

variable {a b} in
/-- A base command with its check commutes with signature maps, once its metadata is reset. -/
theorem checkedBaseCmd_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (hbs : SigStable a b Γ)
    (hon : OpsKept on) (hd : readTy (sigCtx a b on Γ) = readTy Γ)
    (vars : List (String × String)) (c : Cmd CortexExpression) :
    (checkedBaseCmd (sigCtx a b on Γ) vars (sigCmd a b on c)).map resetCmd =
      (checkedBaseCmd Γ vars c).map (sigCmd a b on) := by
  have hv := checkVar_sig on hΓ hbs hon vars
  have hh := havocCheck_sig on hΓ hbs hon hd vars
  cases c with
  | init x t e md =>
    cases e with
    | det e =>
      show (sigCmd a b on (.init x t (.det e) md) :: checkVar (sigCtx a b on Γ) vars true x md).map
        resetCmd = (Cmd.init x t (.det e) md :: checkVar Γ vars true x md).map (sigCmd a b on)
      rw [List.map_cons, List.map_cons, resetCmd_sigCmd, hv]
    | nondet =>
      show (sigCmd a b on (.init x t .nondet md) :: havocCheck (sigCtx a b on Γ) vars x md).map
        resetCmd = (Cmd.init x t .nondet md :: havocCheck Γ vars x md).map (sigCmd a b on)
      rw [List.map_cons, List.map_cons, resetCmd_sigCmd, hh]
  | set l e md =>
    cases l with
    | var x =>
      cases e with
      | det e =>
        show (sigCmd a b on (.set (Location.var x) (.det e) md) ::
          checkVar (sigCtx a b on Γ) vars true x md).map resetCmd =
            (Cmd.set (Location.var x) (.det e) md :: checkVar Γ vars true x md).map (sigCmd a b on)
        rw [List.map_cons, List.map_cons, resetCmd_sigCmd, hv]
      | nondet =>
        show (sigCmd a b on (.set (Location.var x) .nondet md) ::
          havocCheck (sigCtx a b on Γ) vars x md).map resetCmd =
            (Cmd.set (Location.var x) .nondet md :: havocCheck Γ vars x md).map (sigCmd a b on)
        rw [List.map_cons, List.map_cons, resetCmd_sigCmd, hh]
    | field r f =>
      cases e <;> exact congrArg ([·]) (resetCmd_sigCmd a b on (.set (Location.field r f) _ md))
    | elem r i =>
      cases e <;> exact congrArg ([·]) (resetCmd_sigCmd a b on (.set (Location.elem r i) _ md))
    | stateAt e' lb =>
      cases e <;> exact congrArg ([·]) (resetCmd_sigCmd a b on (.set (Location.stateAt e' lb) _ md))
  | assert l e md => exact congrArg ([·]) (resetCmd_sigCmd a b on (.assert l e md))
  | check l e md => exact congrArg ([·]) (resetCmd_sigCmd a b on (.check l e md))
  | assume l e md => exact congrArg ([·]) (resetCmd_sigCmd a b on (.assume l e md))
  | cover l e md => exact congrArg ([·]) (resetCmd_sigCmd a b on (.cover l e md))

/-- The assumption at a read of a name that is no constrained type is empty. -/
theorem readCheckOf_none {Γ : UnorderedProgram} {t : String}
    (ht : ∀ k ∈ Γ.constrained, k.name ≠ t) (e : Expr) (md : MD) : readCheckOf Γ t e md = [] := by
  simp [readCheckOf, readTy, readTyOf, chainFuel_none ht, firstOkTy]

variable {a b} in
/-- The checks after a read into `x` of a value of the type `t`: the assumption of the
constraint of `t`'s name, and the assertion of the constraint of `x`'s type when that differs,
commute with signature maps, once their metadata is reset, when the name of `t` is stable or
no constrained type. -/
theorem readChecks_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (hbs : SigStable a b Γ)
    (hon : OpsKept on)
    {vars : List (String × String)} (hv : VarsConstrained Γ vars) (x : Core.Expression.Ident)
    (md : MD) {t : LMonoTy} (hst : MangleStableAt a b Γ t)
    (hd : readTy (sigCtx a b on Γ) = readTy Γ) :
    (readCheckOf (sigCtx a b on Γ) (mangle (sigTy a b t)) (mkFvar x.name) md ++
        (if vars.lookup x.name == some (mangle (sigTy a b t)) then []
          else checkVar (sigCtx a b on Γ) vars true x md)).map resetCmd =
      (readCheckOf Γ (mangle t) (mkFvar x.name) md ++
        (if vars.lookup x.name == some (mangle t) then [] else checkVar Γ vars true x md)).map
        (sigCmd a b on) := by
  rw [List.map_append, List.map_append]
  by_cases heq : mangle (sigTy a b t) = mangle t
  · have hc := readCheckOf_sig on hΓ hbs hon hd (mangle t) (mkFvar x.name) md
    rw [sigExpr_mkFvar] at hc
    rw [heq, hc]
    split
    · rfl
    · rw [checkVar_sig on hΓ hbs hon]
  · obtain h1 := fun k hk => (hst heq k hk).1
    obtain h2 := fun k hk => (hst heq k hk).2
    have hc1 : ∀ k ∈ (sigCtx a b on Γ).constrained, k.name ≠ mangle (sigTy a b t) := by
      intro k hk
      simp only [sigCtx, List.mem_map] at hk
      obtain ⟨k₀, hk₀, rfl⟩ := hk
      exact h2 k₀ hk₀
    rw [readCheckOf_none hc1, readCheckOf_none h1]
    have hl : ∀ t, (∀ k ∈ Γ.constrained, k.name ≠ t) → (vars.lookup x.name == some t) = false := by
      intro t ht
      cases hlk : vars.lookup x.name with
      | none => rfl
      | some u =>
        obtain ⟨l₁, l₂, hl, -⟩ := List.lookup_eq_some_iff.1 hlk
        have hmem : (x.name, u) ∈ vars := by rw [hl]; simp
        obtain ⟨k, hk, hku⟩ := hv _ hmem
        simp only [Option.some.injEq, beq_eq_false_iff_ne, ne_eq]
        intro hut
        exact ht k hk (hku.trans hut)
    rw [hl _ h2, hl _ h1]
    simp only [Bool.false_eq_true, ↓reduceIte, List.map_nil, List.nil_append,
      checkVar_sig on hΓ hbs hon]

variable {a b} in
/-- A context after a signature map has a composite of a name exactly when the context has one
of the name before the map. -/
theorem findComposite_isNone_sigName {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (n : String) :
    ((sigCtx a b on Γ).findComposite? (sigName a b n)).isNone = (Γ.findComposite? n).isNone := by
  have hs : ∀ m, ((sigCtx a b on Γ).findComposite? m).isNone = (Γ.findComposite? m).isNone := by
    intro m
    simp only [UnorderedProgram.findComposite?, sigCtx, List.find?_map, Option.isNone_map]
    rfl
  rw [hs]
  by_cases hna : n = a
  · subst hna
    have hnone : ∀ m, (m = n ∨ m = b) → Γ.findComposite? m = none := by
      intro m hm
      simp only [UnorderedProgram.findComposite?, List.find?_eq_none, beq_iff_eq]
      intro c hc he
      rcases hm with rfl | rfl
      · exact (hΓ.composites c hc).1 he
      · exact (hΓ.composites c hc).2 he
    simp [sigName, hnone _ (.inl rfl), hnone _ (.inr rfl)]
  · simp [sigName, hna]

section Shape

variable (X : UnorderedProgram)

/-- The composites of a context after a signature map. -/
theorem findComposite_sig (n : TypeName) :
    (sigCtx a b on X).findComposite? n = (X.findComposite? n).map fun c =>
      { c with fields := c.fields.map fun (fd : FieldDecl) =>
        { fd with ty := sigLTy a b fd.ty } } := by
  simp only [UnorderedProgram.findComposite?, sigCtx, List.find?_map]
  rfl

/-- A signature map keeps the subtype relation from a type without arguments. -/
theorem isSubtypeTy_tcon_sig (n : TypeName) (t : LMonoTy) :
    (sigCtx a b on X).isSubtypeTy (.tcons n []) t = X.isSubtypeTy (.tcons n []) t := by
  simp only [UnorderedProgram.isSubtypeTy]
  generalize arrayDepth _ + _ = k
  generalize arrayDepth _ + _ = k'
  rcases t with _ | ⟨m, _ | _⟩ | _ <;> cases k <;> cases k' <;>
    simp [UnorderedProgram.isSubtypeTy.go, isSubtype_sig]
end Shape

/-- The fields of a new object after a signature map. -/
private theorem newFields_sig (a b : String) (on : String → String) (X : UnorderedProgram)
    (ty : TypeName) :
    newFields (sigCtx a b on X) ty = (newFields X ty).map fun p => (p.1, sigField a b p.2) := by
  have hs : ∀ r : FieldRef, (sigCtx a b on X).isSubtypeTy (tcon ty) (tcon r.owner) =
      X.isSubtypeTy (tcon ty) (tcon r.owner) := fun r => isSubtypeTy_tcon_sig a b on X ty _
  have hpf : programFields (sigCtx a b on X) =
      (programFields X).map fun p => (p.1, sigField a b p.2) := by
    simp only [programFields, sigCtx, List.flatMap_map, List.map_flatMap, List.map_map]
    rfl
  simp only [newFields, hs, hpf, List.filter_map]
  rfl

/-- A field of a new object is a field of a composite. -/
private theorem mem_newFields {X : UnorderedProgram} {ty : TypeName}
    {p : FieldRef × FieldDecl} (h : p ∈ newFields X ty) : ∃ c ∈ X.composites, p.2 ∈ c.fields := by
  simp only [newFields, programFields, List.mem_filter, List.mem_flatMap, List.mem_map] at h
  obtain ⟨⟨c, hc, d, hd, rfl⟩, -⟩ := h
  exact ⟨c, hc, hd⟩

variable {a b} in
/-- A check of the constraint of the type `t` commutes with signature maps, once its metadata is
reset, when the name of `t` is stable or no constrained type (`MangleStableAt`). -/
private theorem checkOf_sigTy {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ)
    (hbs : SigStable a b Γ) (hon : OpsKept on) {t : LMonoTy} (hst : MangleStableAt a b Γ t)
    (assert : Bool) (e : Expr) (md : MD) :
    (checkOf (sigCtx a b on Γ) assert (mangle (sigTy a b t)) (sigExpr a b on e) md).map resetCmd =
      (checkOf Γ assert (mangle t) e md).map (sigCmd a b on) := by
  by_cases heq : mangle (sigTy a b t) = mangle t
  · rw [heq]
    exact checkOf_sig on hΓ hbs hon assert (mangle t) e md
  · have hc1 : ∀ k ∈ (sigCtx a b on Γ).constrained, k.name ≠ mangle (sigTy a b t) := by
      intro k hk
      simp only [sigCtx, List.mem_map] at hk
      obtain ⟨k₀, hk₀, rfl⟩ := hk
      exact (hst heq k₀ hk₀).2
    rw [checkOf_none hc1, checkOf_none fun k hk => (hst heq k hk).1]
    rfl

variable {a b} in
/-- The checks before an allocation commute with signature maps, once their metadata is reset,
when the names of the field types are stable (`MangleStableAt`). -/
private theorem newChecks_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ)
    (hbs : SigStable a b Γ) (hon : OpsKept on)
    (hm : ∀ cd ∈ Γ.composites, ∀ d ∈ cd.fields, MangleStableAt a b Γ (fieldDeclTy d))
    (ty : TypeName) (is : List (FieldRef × Expr)) (md : MD) :
    (newChecks (sigCtx a b on Γ) ty (is.map fun (r, e) => (r, sigExpr a b on e)) md).map
        resetCmd = (newChecks Γ ty is md).map (sigCmd a b on) := by
  have hlk : ∀ r, (is.map fun (r, e) => (r, sigExpr a b on e)).lookup r =
      (is.lookup r).map (sigExpr a b on) := by
    intro r
    induction is with
    | nil => rfl
    | cons q is ih =>
      cases hq : r == q.1 <;> simp [List.lookup, hq, ih]
  simp only [newChecks, listedFields, newFields_sig]
  have hmem : ∀ p ∈ newFields Γ ty, ∃ c ∈ Γ.composites, p.2 ∈ c.fields :=
    fun _ hp => mem_newFields hp
  generalize newFields Γ ty = L at hmem ⊢
  induction L with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨r, d⟩
    obtain ⟨cd, hcd, hd⟩ := hmem _ (.head _)
    have ih' := ih fun p hp => hmem p (.tail _ hp)
    simp only [hlk] at ih'
    cases he : is.lookup r with
    | none => simpa [hlk, he] using ih'
    | some e =>
      simp only [List.map_cons, List.filter_cons, hlk, he, Option.map_some, Option.isSome_some,
        ↓reduceIte, List.flatMap_cons, List.map_append, fieldDeclTy_sig]
      rw [checkOf_sigTy on hΓ hbs hon (hm cd hcd d hd), ih']

/-- A base command that is a read of a field into a variable. -/
theorem fieldRead?_cmd_some {k : Cmd CortexExpression} {x : Core.Expression.Ident} {o : Expr}
    {r : FieldRef} {md : MD} (h : (IRCmd.cmd k).fieldRead? = some (x, o, r, md)) :
    ∃ m ty, k = .set (Location.var x) (.det (.read m (Location.field o r) ty)) md := by
  rcases k with _ | ⟨l, e, md'⟩ | _ | _ | _ <;> try (simp [IRCmd.fieldRead?] at h; done)
  cases l <;> try (simp [IRCmd.fieldRead?] at h; done)
  cases e <;> try (simp [IRCmd.fieldRead?] at h; done)
  rename_i p
  cases p <;> try (simp [IRCmd.fieldRead?] at h; done)
  rename_i m loc ty
  cases loc <;> try (simp [IRCmd.fieldRead?] at h; done)
  simp only [IRCmd.fieldRead?, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  exact ⟨_, _, rfl⟩

/-- A signature map of a base command that is no field read is no field read. -/
theorem fieldRead?_sigCmd {k : Cmd CortexExpression} (h : (IRCmd.cmd k).fieldRead? = none) :
    (IRCmd.cmd (sigCmd a b on k)).fieldRead? = none := by
  rcases k with _ | ⟨l, e, md⟩ | _ | _ | _ <;> try rfl
  cases l <;> try rfl
  cases e <;> try rfl
  rename_i p
  cases p <;> try rfl
  rename_i m loc ty
  cases loc <;> try rfl
  simp [IRCmd.fieldRead?] at h

/-- The checked form of a base command that is no field read and no field write of an expression
is the checked form of the base command. -/
private theorem checkedCmd_base {Γ : UnorderedProgram} {vars : List (String × String)}
    {c : Cmd CortexExpression} (h : (IRCmd.cmd c).fieldRead? = none)
    (hw : ∀ o r v md, c ≠ .set (.field o r) (.det v) md) :
    checkedCmd Γ vars (.cmd c) = (checkedBaseCmd Γ vars c).map .cmd := by
  rcases c with _ | ⟨l, e, md⟩ | _ | _ | _ <;> try (simp [checkedCmd]; done)
  cases l with
  | field o r => cases e with
    | det v => exact (hw _ _ _ _ rfl).elim
    | nondet => simp [checkedCmd]
  | elem | stateAt => simp [checkedCmd]
  | var x =>
    cases e <;> try (simp [checkedCmd]; done)
    rename_i p
    cases p <;> try (simp [checkedCmd]; done)
    rename_i m loc ty
    cases loc <;> try (simp [checkedCmd]; done)
    simp [IRCmd.fieldRead?] at h

variable {a b} in
/-- **The checks the relation puts around a command commute with signature maps**, once their
metadata is reset, when the names of the field types and of the element type a read states are
stable (`MangleStableAt`). -/
theorem checkedCmd_sig {Γ : UnorderedProgram} (hΓ : NamesFree a b Γ) (hbs : SigStable a b Γ)
    (hon : OpsKept on)
    (hm : ∀ cd ∈ Γ.composites, ∀ d ∈ cd.fields, MangleStableAt a b Γ (fieldDeclTy d))
    {vars : List (String × String)} (hv : VarsConstrained Γ vars) (c : IRCmd)
    (he : ∀ x arr i vs m md, c = .readElem x arr i (.forAll vs m) md → MangleStableAt a b Γ m)
    (hd : readTy (sigCtx a b on Γ) = readTy Γ) :
    (checkedCmd (sigCtx a b on Γ) vars (sigIRCmd a b on c)).map resetIRCmd =
      (checkedCmd Γ vars c).map (sigIRCmd a b on) := by
  have hone : ∀ c : IRCmd, [sigIRCmd a b on c].map resetIRCmd = [c].map (sigIRCmd a b on) :=
    fun c => by simp only [List.map_cons, List.map_nil, resetIRCmd_sigIRCmd]
  cases c with
  | cmd k =>
    by_cases hw : ∃ o r v md, k = .set (.field o r) (.det v) md
    · obtain ⟨o, r, v, md, rfl⟩ := hw
      cases hfd : Γ.findField? r with
      | none =>
        have hfd' : (sigCtx a b on Γ).findField? r = none := by rw [findField_sig, hfd]; rfl
        show (match (sigCtx a b on Γ).findField? r with
          | some d => (checkOf (sigCtx a b on Γ) true (mangle (fieldDeclTy d)) (sigExpr a b on v)
              md).map IRCmd.cmd ++ [sigIRCmd a b on (.writeField o r v md)]
          | none => [sigIRCmd a b on (.writeField o r v md)]).map resetIRCmd =
          (match Γ.findField? r with
          | some d => (checkOf Γ true (mangle (fieldDeclTy d)) v md).map IRCmd.cmd ++
              [IRCmd.writeField o r v md]
          | none => [IRCmd.writeField o r v md]).map (sigIRCmd a b on)
        rw [hfd, hfd']
        exact hone _
      | some d =>
        have hfd' : (sigCtx a b on Γ).findField? r = some (sigField a b d) := by
          rw [findField_sig, hfd]; rfl
        have hd : ∃ c ∈ Γ.composites, d ∈ c.fields := by
          simp only [UnorderedProgram.findField?, Option.bind_eq_some_iff] at hfd
          obtain ⟨c, hc, hd⟩ := hfd
          exact ⟨c, List.mem_of_find?_eq_some hc, List.mem_of_find?_eq_some hd⟩
        obtain ⟨cd, hcd, hdc⟩ := hd
        show (match (sigCtx a b on Γ).findField? r with
          | some d => (checkOf (sigCtx a b on Γ) true (mangle (fieldDeclTy d)) (sigExpr a b on v)
              md).map IRCmd.cmd ++ [sigIRCmd a b on (.writeField o r v md)]
          | none => [sigIRCmd a b on (.writeField o r v md)]).map resetIRCmd =
          (match Γ.findField? r with
          | some d => (checkOf Γ true (mangle (fieldDeclTy d)) v md).map IRCmd.cmd ++
              [IRCmd.writeField o r v md]
          | none => [IRCmd.writeField o r v md]).map (sigIRCmd a b on)
        rw [hfd, hfd']
        dsimp only
        rw [fieldDeclTy_sig, List.map_append, List.map_append, hone,
          map_cmd_eq a b on (checkOf_sigTy on hΓ hbs hon (hm cd hcd d hdc) true v md)]
    have hw' : ∀ o r v md, sigCmd a b on k ≠ .set (.field o r) (.det v) md := by
      rcases k with _ | ⟨l, e, md⟩ | _ | _ | _ <;> try (simp [sigCmd, mapBaseCmd]; done)
      cases l <;> cases e <;> simp_all [sigCmd, mapBaseCmd, mapLocExprs, mapExprOrNondet]
    have hw : ∀ o r v md, k ≠ .set (.field o r) (.det v) md := fun o r v md h => hw ⟨o, r, v, md, h⟩
    cases hk : (IRCmd.cmd k).fieldRead? with
    | none =>
      show (checkedCmd (sigCtx a b on Γ) vars (.cmd (sigCmd a b on k))).map resetIRCmd = _
      rw [checkedCmd_base (fieldRead?_sigCmd a b on hk) hw', checkedCmd_base hk hw]
      exact map_cmd_eq a b on (checkedBaseCmd_sig on hΓ hbs hon hd vars k)
    | some p =>
      obtain ⟨x, o, r, md⟩ := p
      obtain ⟨m, ty, rfl⟩ := fieldRead?_cmd_some hk
      show (match (sigCtx a b on Γ).findField? r with
        | some d => sigIRCmd a b on (.cmd (.set (Location.var x) (.det (.read m (Location.field o r) ty)) md)) ::
            (readCheckOf (sigCtx a b on Γ) (mangle (fieldDeclTy d)) (mkFvar x.name) md ++
              (if vars.lookup x.name == some (mangle (fieldDeclTy d)) then []
                else checkVar (sigCtx a b on Γ) vars true x md)).map IRCmd.cmd
        | none => [sigIRCmd a b on (.cmd (.set (Location.var x) (.det (.read m (Location.field o r) ty)) md))]).map
          resetIRCmd =
        (match Γ.findField? r with
        | some d => IRCmd.cmd (.set (Location.var x) (.det (.read m (Location.field o r) ty)) md) ::
            (readCheckOf Γ (mangle (fieldDeclTy d)) (mkFvar x.name) md ++
              (if vars.lookup x.name == some (mangle (fieldDeclTy d)) then []
                else checkVar Γ vars true x md)).map IRCmd.cmd
        | none => [IRCmd.cmd (.set (Location.var x) (.det (.read m (Location.field o r) ty)) md)]).map
          (sigIRCmd a b on)
      rw [findField_sig]
      cases hfd : Γ.findField? r with
      | none => exact hone _
      | some d =>
        have hd : ∃ c ∈ Γ.composites, d ∈ c.fields := by
          simp only [UnorderedProgram.findField?, Option.bind_eq_some_iff] at hfd
          obtain ⟨c, hc, hd⟩ := hfd
          exact ⟨c, List.mem_of_find?_eq_some hc, List.mem_of_find?_eq_some hd⟩
        obtain ⟨cd, hcd, hdc⟩ := hd
        dsimp only [Option.map_some]
        rw [fieldDeclTy_sig, List.map_cons, List.map_cons, resetIRCmd_sigIRCmd]
        exact congrArg _ (map_cmd_eq a b on
          (readChecks_sig on hΓ hbs hon hv x md (hm cd hcd d hdc) hd))
  | instanceOf x o t md =>
    have hs : ((conTyName? (sigLTy a b t)).filter fun n =>
          ((sigCtx a b on Γ).findComposite? n).isNone &&
            (LTy.toMonoType? (sigLTy a b t) >>= arrayElem?).isNone) >>=
        (fun n => pred (sigCtx a b on Γ).constrained n (sigExpr a b on o)) =
        (((conTyName? t).filter fun n => (Γ.findComposite? n).isNone &&
            (LTy.toMonoType? t >>= arrayElem?).isNone) >>=
          fun n => pred Γ.constrained n o).map (sigExpr a b on) := by
      rw [toMonoType_arrayElem_sig]
      cases harr : (LTy.toMonoType? t >>= arrayElem?) with
      | some m =>
        cases conTyName? (sigLTy a b t) <;> cases conTyName? t <;> simp
      | none =>
        rw [conTyName_sig a b t harr]
        cases conTyName? t with
        | none => rfl
        | some n =>
          simp only [Option.map_some, Option.filter_some, findComposite_isNone_sigName on hΓ,
            Option.map_none, Option.isNone_none, Bool.and_true]
          split
          · exact pred_sigName on hΓ hbs hon.1 n o false
          · rfl
    show (match ((conTyName? (sigLTy a b t)).filter fun n =>
          ((sigCtx a b on Γ).findComposite? n).isNone &&
            (LTy.toMonoType? (sigLTy a b t) >>= arrayElem?).isNone) >>=
        (fun n => pred (sigCtx a b on Γ).constrained n (sigExpr a b on o)) with
      | some test => IRCmd.cmd (.set (Location.var x) (.det test) md) ::
          (checkVar (sigCtx a b on Γ) vars true x md).map IRCmd.cmd
      | none => [IRCmd.instanceOf x (sigExpr a b on o) (sigLTy a b t) md]).map resetIRCmd =
      (match ((conTyName? t).filter fun n => (Γ.findComposite? n).isNone &&
            (LTy.toMonoType? t >>= arrayElem?).isNone) >>=
          (fun n => pred Γ.constrained n o) with
      | some test => IRCmd.cmd (.set (Location.var x) (.det test) md) ::
          (checkVar Γ vars true x md).map IRCmd.cmd
      | none => [IRCmd.instanceOf x o t md]).map (sigIRCmd a b on)
    rw [hs]
    cases ((conTyName? t).filter fun n => (Γ.findComposite? n).isNone &&
          (LTy.toMonoType? t >>= arrayElem?).isNone) >>=
        (fun n => pred Γ.constrained n o) with
    | none => exact hone (.instanceOf x o t md)
    | some test =>
      simp only [Option.map_some, List.map_cons]
      exact congr (congrArg List.cons
        (resetIRCmd_sigIRCmd a b on (.cmd (.set (Location.var x) (.det test) md))))
        (map_cmd_eq a b on (checkVar_sig on hΓ hbs hon vars true x md))
  | call lhs q args md =>
    show ((callPreChecks (sigCtx a b on Γ) q (args.map (sigExpr a b on)) md).map IRCmd.cmd ++
        [sigIRCmd a b on (IRCmd.call lhs q args md)] ++
        (callPostChecks (sigCtx a b on Γ) vars lhs q md).map IRCmd.cmd).map resetIRCmd =
      ((callPreChecks Γ q args md).map IRCmd.cmd ++ [IRCmd.call lhs q args md] ++
        (callPostChecks Γ vars lhs q md).map IRCmd.cmd).map (sigIRCmd a b on)
    rw [List.map_append, List.map_append, List.map_append, List.map_append,
      map_cmd_eq a b on (callPreChecks_sig on hΓ hbs hon q args md),
      map_cmd_eq a b on (callPostChecks_sig on hΓ hbs hon vars lhs q md), hone]
  | virtualCall lhs o m args md =>
    show (sigIRCmd a b on (.virtualCall lhs o m args md) ::
        (callPostChecks (sigCtx a b on Γ) vars lhs (implName o m) md).map IRCmd.cmd).map
        resetIRCmd = (.virtualCall lhs o m args md ::
          (callPostChecks Γ vars lhs (implName o m) md).map IRCmd.cmd).map (sigIRCmd a b on)
    rw [List.map_cons, List.map_cons, resetIRCmd_sigIRCmd,
      map_cmd_eq a b on (callPostChecks_sig on hΓ hbs hon vars lhs (implName o m) md)]
  | cast x t e mode md =>
    show (sigIRCmd a b on (.cmd (.set (Location.var x) (.det e) md)) ::
        (castCheckOf (sigCtx a b on Γ) mode t (mkFvar x.name) md ++
          (if vars.lookup x.name == some t then []
            else checkVar (sigCtx a b on Γ) vars true x md)).map IRCmd.cmd).map resetIRCmd =
      (IRCmd.cmd (.set (Location.var x) (.det e) md) :: (castCheckOf Γ mode t (mkFvar x.name) md ++
        (if vars.lookup x.name == some t then [] else checkVar Γ vars true x md)).map
          IRCmd.cmd).map (sigIRCmd a b on)
    rw [List.map_cons, List.map_cons, resetIRCmd_sigIRCmd]
    congr 1
    refine map_cmd_eq a b on ?_
    have hc := castCheckOf_sig on hΓ hbs hon hd mode t (mkFvar x.name) md
    rw [sigExpr_mkFvar] at hc
    rw [List.map_append, List.map_append, hc]
    split
    · rfl
    · rw [checkVar_sig on hΓ hbs hon]
  | readElem x arr i ty md =>
    rcases ty with ⟨vs, m⟩
    show (sigIRCmd a b on (.readElem x arr i (.forAll vs m) md) ::
        (readCheckOf (sigCtx a b on Γ) (mangle (sigTy a b m)) (mkFvar x.name) md ++
          (if vars.lookup x.name == some (mangle (sigTy a b m)) then []
            else checkVar (sigCtx a b on Γ) vars true x md)).map IRCmd.cmd).map resetIRCmd =
      (IRCmd.readElem x arr i (.forAll vs m) md ::
        (readCheckOf Γ (mangle m) (mkFvar x.name) md ++
          (if vars.lookup x.name == some (mangle m) then [] else checkVar Γ vars true x md)).map
          IRCmd.cmd).map (sigIRCmd a b on)
    rw [List.map_cons, List.map_cons, resetIRCmd_sigIRCmd]
    exact congrArg _ (map_cmd_eq a b on
      (readChecks_sig on hΓ hbs hon hv x md (he x arr i vs m md rfl) hd))
  | arrayLength x arr md =>
    show (sigIRCmd a b on (.arrayLength x arr md) ::
        (checkVar (sigCtx a b on Γ) vars true x md).map IRCmd.cmd).map resetIRCmd =
      (IRCmd.arrayLength x arr md :: (checkVar Γ vars true x md).map IRCmd.cmd).map
        (sigIRCmd a b on)
    rw [List.map_cons, List.map_cons, resetIRCmd_sigIRCmd,
      map_cmd_eq a b on (checkVar_sig on hΓ hbs hon vars true x md)]
  | instanceOfComponent x o arr md =>
    show (sigIRCmd a b on (.instanceOfComponent x o arr md) ::
        (checkVar (sigCtx a b on Γ) vars true x md).map IRCmd.cmd).map resetIRCmd =
      (IRCmd.instanceOfComponent x o arr md :: (checkVar Γ vars true x md).map IRCmd.cmd).map
        (sigIRCmd a b on)
    rw [List.map_cons, List.map_cons, resetIRCmd_sigIRCmd,
      map_cmd_eq a b on (checkVar_sig on hΓ hbs hon vars true x md)]
  | new x t is md =>
    show ((newChecks (sigCtx a b on Γ) t (is.map fun (r, e) => (r, sigExpr a b on e)) md).map
        IRCmd.cmd ++ [sigIRCmd a b on (.new x t is md)]).map resetIRCmd =
      ((newChecks Γ t is md).map IRCmd.cmd ++ [IRCmd.new x t is md]).map (sigIRCmd a b on)
    rw [List.map_append, List.map_append, hone,
      map_cmd_eq a b on (newChecks_sig on hΓ hbs hon hm t is md)]
  | newArray x t len md => exact hone _
  | writeElem arr i v t md => exact hone _
  | throw e md => exact hone _
  | snapshot l md => exact hone _


/-! ## The output of `LowerDynamic` reads back as its input

`LowerDynamic.run` lowers each body (`lowerExpr`), then renames the type `$Dynamic` to `$Box`
everywhere (`mapTys`). Reading the result back (`sigExpr` at `$Box`, `$Dynamic` and `boxOp`)
gives the input with its metadata reset (`sigExpr` at `$Box`, `$Box` and `id`), for an input
that mentions no `$Box`, names no operator with the prefix of a box operator, and annotates its
`$toDynamic`/`$fromDynamic` with `$Dynamic` (`BoxReady`). -/

/-- `mapMonoTyList` maps each type of the list. -/
theorem mapMonoTyList_eq (f : String → Option LMonoTy) (ts : List LMonoTy) :
    mapMonoTyList f ts = ts.map (mapMonoTy f) := by
  induction ts <;> simp_all [mapMonoTyList]

/-- Replacing the type constructor `a` without arguments by `b` is renaming `a` to `b`. -/
theorem mapMonoTy_ren : ∀ t : LMonoTy,
    mapMonoTy (fun n => if n == a then some (tcon b) else none) t = t.renCon a b
  | .ftvar _ | .bitvec _ => by simp [mapMonoTy, LMonoTy.renCon]
  | .tcons n [] => by
    by_cases h : n = a <;> simp [mapMonoTy, LMonoTy.renCon, LMonoTy.renCon.map, h, tcon]
  | .tcons n (x :: xs) => by
    rw [LMonoTy.renCon_tcons]
    simp only [mapMonoTy, mapMonoTyList_eq, reduceCtorEq, false_and, ite_false]
    congr 1
    exact List.map_congr_left fun t _ => mapMonoTy_ren t

/-- `mapMonoTy_ren` as an equation of functions. -/
theorem mapMonoTy_ren' :
    mapMonoTy (fun n => if n == a then some (tcon b) else none) = LMonoTy.renCon a b :=
  funext (mapMonoTy_ren a b)

/-- Mapping a sort by the renaming of its type is renaming the sort. -/
theorem mapSort_renCon (s : LSort) : mapSort (LMonoTy.renCon a b) s = s.renCon a b := by
  simp only [mapSort, ← LSort.toMonoTy_renCon, LSort.toSort?_toMonoTy, Option.getD_some]

mutual
/-- Mapping the sorts of a constant by a renaming is renaming the constant. -/
theorem mapConstSorts_renCon : ∀ c : LConst, mapConstSorts (LSort.renCon a b) c = c.renCon a b id
  | .intConst _ | .strConst _ _ | .rationalConst _ | .bitvecConst _ _ | .boolConst _ => rfl
  | .mapConst k v d ⟨es⟩ => by
    simp only [mapConstSorts, LConst.renCon, mapConstSorts_renCon d, mapConstSortsEntries_renCon es]
  | .sequenceConst s ⟨es⟩ => by
    simp only [mapConstSorts, LConst.renCon, mapConstSortsElems_renCon es]
  | .dataConst n as s ⟨es⟩ => by
    simp only [mapConstSorts, LConst.renCon, id, mapConstSortsElems_renCon es]
/-- `mapConstSorts_renCon` for map entries. -/
theorem mapConstSortsEntries_renCon : ∀ es : List (LConst × LConst),
    mapConstSortsEntries (LSort.renCon a b) es = LConst.renConEntries a b id es
  | [] => rfl
  | (x, y) :: rest => by
    simp only [mapConstSortsEntries, LConst.renConEntries, mapConstSorts_renCon x,
      mapConstSorts_renCon y, mapConstSortsEntries_renCon rest]
/-- `mapConstSorts_renCon` for lists of constants. -/
theorem mapConstSortsElems_renCon : ∀ es : List LConst,
    mapConstSortsElems (LSort.renCon a b) es = LConst.renConElems a b id es
  | [] => rfl
  | x :: rest => by
    simp only [mapConstSortsElems, LConst.renConElems, mapConstSorts_renCon x,
      mapConstSortsElems_renCon rest]
end

mutual
/-- Mapping the types of an expression by a renaming is renaming the expression, keeping its
operators. -/
theorem mapExprMonoTys_renCon : ∀ e : Expr, mapExprMonoTys (LMonoTy.renCon a b) e = e.renSig a b id
  | .const _ c => by
    have hs : mapSort (LMonoTy.renCon a b) = LSort.renCon a b := funext (mapSort_renCon a b)
    simp only [mapExprMonoTys, Expr.renSig, hs, mapConstSorts_renCon]
  | .op _ _ _ | .bvar _ _ => by simp [mapExprMonoTys, Expr.renSig]
  | .read _ l _ => by simp only [mapExprMonoTys, Expr.renSig, mapLocExprMonoTys_renCon l]
  | .abs _ _ _ e => by simp only [mapExprMonoTys, Expr.renSig, mapExprMonoTys_renCon e]
  | .quant _ _ _ _ x y | .app _ x y | .eq _ x y => by
    simp only [mapExprMonoTys, Expr.renSig, mapExprMonoTys_renCon x, mapExprMonoTys_renCon y]
  | .ite _ c x y => by
    simp only [mapExprMonoTys, Expr.renSig, mapExprMonoTys_renCon c, mapExprMonoTys_renCon x,
      mapExprMonoTys_renCon y]
/-- `mapExprMonoTys_renCon` for a location. -/
theorem mapLocExprMonoTys_renCon : ∀ l : Location,
    mapLocExprMonoTys (LMonoTy.renCon a b) l = l.renSig a b id
  | .var _ => rfl
  | .field r _ => by simp only [mapLocExprMonoTys, Location.renSig, mapExprMonoTys_renCon r]
  | .elem x i => by
    simp only [mapLocExprMonoTys, Location.renSig, mapExprMonoTys_renCon x,
      mapExprMonoTys_renCon i]
  | .stateAt e _ => by simp only [mapLocExprMonoTys, Location.renSig, mapExprMonoTys_renCon e]
end

/-- The renaming that `LowerDynamic` applies to the types of its output. -/
theorem mapMonoTy_dyn :
    mapMonoTy (fun n => if n == dynamicTy then some (tcon boxTy) else none) =
      LMonoTy.renCon dynamicTy boxTy :=
  mapMonoTy_ren' dynamicTy boxTy

/-- A type scheme that mentions no `$Box` reads back after the renaming of `$Dynamic` to `$Box`. -/
theorem sigLTy_dyn {t : LTy} (h : ltyHasCon boxTy t = false) :
    sigLTy boxTy dynamicTy (mapLTyTys (LMonoTy.renCon dynamicTy boxTy) t) =
      sigLTy boxTy boxTy t := by
  obtain ⟨vs, m⟩ := t
  simp only [ltyHasCon] at h
  simp [sigLTy, sigTy, mapLTyTys, LMonoTy.renCon_renCon m h, LMonoTy.renCon_self]

/-- A string interpolated into a string is itself. -/
private theorem toString_string (s : String) : toString s = s := rfl

/-- A box constructor reads back as `$toDynamic`. -/
theorem boxOp_boxCtor (t : LMonoTy) : boxOp (boxCtor t) = toDynamicOp := by
  have h : "$Box$".isPrefixOf (boxCtor t) = true := by
    unfold String.isPrefixOf
    rw [String.startsWith_string_iff]
    simp [boxCtor, String.toList_append, toString_string]
  simp [boxOp, h]

/-- A box destructor reads back as `$fromDynamic`. -/
theorem boxOp_boxDtor (t : LMonoTy) : boxOp s!"$Box..{boxField t}!" = fromDynamicOp := by
  have h1 : "$Box$".isPrefixOf s!"$Box..{boxField t}!" = false := by
    unfold String.isPrefixOf
    rw [Bool.eq_false_iff]
    intro h
    rw [String.startsWith_string_iff] at h
    simp [String.toList_append, toString_string] at h
  have h2 : "$Box..".isPrefixOf s!"$Box..{boxField t}!" = true := by
    unfold String.isPrefixOf
    rw [String.startsWith_string_iff]
    simp [String.toList_append, toString_string]
  simp [boxOp, h1, h2]

/-- A name whose first ten characters are not `Array$Tag$` is no array tag name. -/
theorem not_arrayTagName {n : String} (h : n.toList.take 10 ≠ "Array$Tag$".toList) :
    ¬ ∃ t, arrayTagName t = n := by
  rintro ⟨t, rfl⟩
  exact h (by simp [arrayTagName, String.toList_append])

/-- A name whose first twelve characters are not `Array$elems$` is no element field name. -/
theorem not_elemsName {n : String} (h : n.toList.take 12 ≠ "Array$elems$".toList) :
    ¬ ∃ t, elemsName t = n := by
  rintro ⟨t, rfl⟩
  exact h (by simp [elemsName, String.toList_append])

/-- The tag of the arrays of `t` reads back as the tag of the arrays of `t` with `$Box` and
`$Dynamic` exchanged. -/
theorem boxOp_arrayTagName (t : LMonoTy) : boxOp (arrayTagName t) = arrayTagName (boxSwapTy t) := by
  have hp : ∀ p : String, p.toList.head? = some '$' → p.isPrefixOf (arrayTagName t) = false := by
    intro p hp
    unfold String.isPrefixOf
    rw [Bool.eq_false_iff]
    intro hs
    rw [String.startsWith_string_iff] at hs
    obtain ⟨r, hr⟩ := hs
    have := congrArg List.head? hr
    cases hq : p.toList <;> simp_all [arrayTagName, String.toList_append]
  have he : ∃ t', arrayTagName t' = arrayTagName t := ⟨t, rfl⟩
  rw [boxOp, hp _ (by decide), hp _ (by decide), dite_eq_left he]
  simp only [Bool.false_eq_true, ite_false]
  rw [arrayTagName_inj he.choose_spec]

/-- The element field of `t` reads back as the element field of `t` with `$Box` read as
`$Dynamic`. -/
theorem boxOp_elemsName (t : LMonoTy) :
    boxOp (elemsName t) = elemsName (t.renCon boxTy dynamicTy) := by
  have hp : ∀ p : String, p.toList.head? = some '$' → p.isPrefixOf (elemsName t) = false := by
    intro p hp
    unfold String.isPrefixOf
    rw [Bool.eq_false_iff]
    intro hs
    rw [String.startsWith_string_iff] at hs
    obtain ⟨r, hr⟩ := hs
    have := congrArg List.head? hr
    cases hq : p.toList <;> simp_all [elemsName, String.toList_append]
  have hn : ¬ ∃ t', arrayTagName t' = elemsName t :=
    not_arrayTagName (by simp [elemsName, String.toList_append])
  have he : ∃ t', elemsName t' = elemsName t := ⟨t, rfl⟩
  rw [boxOp, hp _ (by decide), hp _ (by decide), dite_eq_right hn, dite_eq_left he]
  simp only [Bool.false_eq_true, ite_false]
  rw [elemsName_inj he.choose_spec]

/-- Exchanging `$Box` and `$Dynamic` twice gives the name back. -/
theorem boxSwapName_boxSwapName (n : String) : boxSwapName (boxSwapName n) = n := by
  unfold boxSwapName; by_cases h1 : n = boxTy <;> by_cases h2 : n = dynamicTy <;>
    simp_all [boxTy, dynamicTy]

/-- `boxSwapTy` on a list of types is the map of `boxSwapTy`. -/
theorem boxSwapTy.map_eq (ts : List LMonoTy) : boxSwapTy.map ts = ts.map boxSwapTy := by
  induction ts <;> simp_all [boxSwapTy.map]

/-- Exchanging `$Box` and `$Dynamic` twice gives the type back. -/
theorem boxSwapTy_boxSwapTy : ∀ t : LMonoTy, boxSwapTy (boxSwapTy t) = t
  | .tcons n args => by
    have ih : ∀ a ∈ args, boxSwapTy (boxSwapTy a) = a := fun a _ => boxSwapTy_boxSwapTy a
    cases args with
    | nil => simp [boxSwapTy, boxSwapTy.map, boxSwapName_boxSwapName]
    | cons a as =>
      simp only [boxSwapTy, boxSwapTy.map_eq, List.map_map, reduceCtorEq, ite_false]
      congr 1
      exact List.map_congr_left ih |>.trans (List.map_id _)
  | .bitvec _ | .ftvar _ => rfl

/-- On a type that mentions no `$Dynamic`, the exchange is the renaming of `$Box` to
`$Dynamic`. -/
theorem boxSwapTy_eq_renCon : ∀ t : LMonoTy, t.hasCon dynamicTy = false →
    boxSwapTy t = t.renCon boxTy dynamicTy
  | .tcons n args, h => by
    have ih : ∀ a ∈ args, boxSwapTy a = a.renCon boxTy dynamicTy := fun a ha =>
      boxSwapTy_eq_renCon a (by
        simp only [LMonoTy.hasCon, LMonoTy.hasCon.list_eq, Bool.or_eq_false_iff,
          List.any_eq_false] at h
        simpa using h.2 a ha)
    rw [LMonoTy.renCon_tcons]
    simp only [boxSwapTy, boxSwapTy.map_eq]
    congr 1
    · cases args with
      | nil =>
        simp only [LMonoTy.hasCon, List.isEmpty_nil, Bool.true_and, LMonoTy.hasCon.list,
          Bool.or_false, beq_eq_false_iff_ne] at h
        simp [boxSwapName, h]
      | cons => simp
    · exact List.map_congr_left ih
  | .bitvec _, _ | .ftvar _, _ => rfl

/-- The expression `e` reads back after `LowerDynamic`: it mentions no `$Box`, its operators
and datatype values have no name with the prefix of a box operator (`boxOp` keeps them), and its
`$toDynamic`/`$fromDynamic` are annotated with `$Dynamic` (`dynAnnotated`). -/
@[expose] def BoxReady (e : Expr) : Prop :=
  e.hasCon boxTy = false ∧ (∀ n ∈ e.opNames, boxOp n = n) ∧ dynAnnotated e = true

/-- The location of a read that `lowerExpr` lowers: the receiver, the array and the index
lowered; a location read at a stamp is kept. -/
private def lowerReadLoc : Location → Location
  | .stateAt e t => .stateAt e t
  | l => mapLocExprs lowerExpr l

/-- `lowerExpr` keeps an expression that is no `$toDynamic`/`$fromDynamic` at its root, and
lowers its subexpressions. -/
private theorem lowerExpr_none {e : Expr} (h : dynamicOp? e = none) :
    lowerExpr e = match e with
      | .read m l ty => .read m (lowerReadLoc l) ty
      | .abs m n ty b => .abs m n ty (lowerExpr b)
      | .quant m k n ty tr b => .quant m k n ty (lowerExpr tr) (lowerExpr b)
      | .app m a b => .app m (lowerExpr a) (lowerExpr b)
      | .ite m c t f => .ite m (lowerExpr c) (lowerExpr t) (lowerExpr f)
      | .eq m a b => .eq m (lowerExpr a) (lowerExpr b)
      | e => e := by
  unfold lowerExpr
  rw [mapExpr.eq_def]
  dsimp only
  rw [h, Option.map_none]
  cases e <;> try rfl
  rename_i l _
  cases l <;> rfl

/-- `dynamicOp?` recognizes an operator annotated with a function type, named `$toDynamic` (the
boxing of its argument type) or `$fromDynamic` (the unboxing to its result type). -/
private theorem dynamicOp?_eq_some {m o}
    {ty : Option LMonoTy} {k : Bool} {t : LMonoTy}
    (h : dynamicOp? (.op m o ty : Expr) = some (k, t)) :
    ∃ x y, ty = some (.tcons "arrow" [x, y]) ∧
      ((o.name = toDynamicOp ∧ k = true ∧ t = x) ∨
        (o.name ≠ toDynamicOp ∧ o.name = fromDynamicOp ∧ k = false ∧ t = y)) := by
  unfold dynamicOp? at h
  split at h
  · rename_i x y heq
    cases heq
    refine ⟨x, y, rfl, ?_⟩
    split at h
    · rename_i ho
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact .inl ⟨by simpa using ho, h.1.symm, h.2.symm⟩
    · rename_i ho
      split at h
      · rename_i hf
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact .inr ⟨by simpa using ho, by simpa using hf, h.1.symm, h.2.symm⟩
      · cases h
  · cases h

/-- The annotations `dynAnnotated` asks of an operator annotated with a function type. -/
private theorem dynAnnotated_op {m nm x y}
    (h : dynAnnotated (.op m ⟨nm, ()⟩ (some (.tcons "arrow" [x, y])) : Expr) = true) :
    (nm = toDynamicOp → y = tcon dynamicTy) ∧ (nm = fromDynamicOp → x = tcon dynamicTy) := by
  simp only [dynAnnotated, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at h
  exact ⟨fun hn => h.1.resolve_left (not_not_intro hn),
    fun hn => h.2.resolve_left (not_not_intro hn)⟩

mutual
/-- A lowered expression that mentions no `$Box`, whose operators `boxOp` keeps and whose
`$toDynamic`/`$fromDynamic` are annotated with `$Dynamic` reads back as the expression, up to
metadata. -/
private theorem lowerExpr_readBack : ∀ e : Expr, e.hasCon boxTy = false →
    (∀ n ∈ e.opNames, boxOp n = n) → dynAnnotated e = true →
    Expr.coreMd (((lowerExpr e).renSig dynamicTy boxTy id).renSig boxTy dynamicTy boxOp) =
      Expr.coreMd e
  | .const m c, hc, hn, _ => by
    simp only [Expr.hasCon] at hc
    simp only [Expr.opNames] at hn
    rw [lowerExpr_none (by simp [dynamicOp?])]
    simp [Expr.renSig, Expr.coreMd, LConst.renCon_renCon boxOp c hc hn]
  | .bvar m i, _, _, _ => by
    rw [lowerExpr_none (by simp [dynamicOp?])]
    rfl
  | .read m l ty, hc, hn, ha => by
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at hc
    simp only [Expr.opNames] at hn
    simp only [dynAnnotated] at ha
    rw [lowerExpr_none (by simp [dynamicOp?])]
    have hl := lowerLoc_readBack l hc.2 hn ha
    cases ty with
    | none => simp [Expr.renSig, Expr.coreMd, hl]
    | some t =>
      have := hc.1
      simp only [Option.any_some] at this
      simp [Expr.renSig, Expr.coreMd, hl, LMonoTy.renCon_renCon t this]
  | .op m o ty, hc, hn, ha => by
    obtain ⟨nm, ⟨⟩⟩ := o
    simp only [Expr.hasCon] at hc
    simp only [Expr.opNames, List.mem_singleton, forall_eq] at hn
    cases hd : dynamicOp? (.op m ⟨nm, ()⟩ ty) with
    | none =>
      rw [lowerExpr_none hd]
      cases ty with
      | none => simp [Expr.renSig, Expr.coreMd, hn]
      | some t =>
        simp only [Option.any_some] at hc
        simp [Expr.renSig, Expr.coreMd, hn, LMonoTy.renCon_renCon t hc]
    | some p =>
      obtain ⟨k, t⟩ := p
      obtain ⟨x, y, rfl, hk⟩ := dynamicOp?_eq_some hd
      simp only [Option.any_some, LMonoTy.hasCon, LMonoTy.hasCon.list_eq, List.any_cons,
        List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at hc
      replace ha := dynAnnotated_op ha
      rcases hk with ⟨ho, rfl, hx⟩ | ⟨ho1, ho2, rfl, hy⟩
      · subst hx
        obtain rfl : y = tcon dynamicTy := ha.1 ho
        simp only at ho
        subst ho
        have hl : lowerExpr (.op m ⟨toDynamicOp, ()⟩ (some (.tcons "arrow" [t, tcon dynamicTy]))) =
            mkOpAt (boxCtor t) (.arrow t (tcon boxTy)) := by
          unfold lowerExpr
          rw [mapExpr.eq_def]
          dsimp only
          rw [hd]
          rfl
        rw [hl]
        have hr := LMonoTy.renCon_renCon (a := dynamicTy) t hc.2.1
        simp only [boxTy, dynamicTy] at hr
        simp [mkOpAt, Expr.renSig, Expr.coreMd, boxOp_boxCtor, LMonoTy.arrow,
          LMonoTy.renCon_tcons, hr, tcon, boxTy, dynamicTy]
      · subst hy
        obtain rfl : x = tcon dynamicTy := ha.2 ho2
        simp only at ho2
        subst ho2
        have hl :
            lowerExpr (.op m ⟨fromDynamicOp, ()⟩ (some (.tcons "arrow" [tcon dynamicTy, t]))) =
            mkOpAt s!"$Box..{boxField t}!" (.arrow (tcon boxTy) t) := by
          unfold lowerExpr
          rw [mapExpr.eq_def]
          dsimp only
          rw [hd]
          rfl
        rw [hl]
        have hr := LMonoTy.renCon_renCon (a := dynamicTy) t hc.2.2
        simp only [boxTy, dynamicTy] at hr
        simp [mkOpAt, Expr.renSig, Expr.coreMd, boxOp_boxDtor, LMonoTy.arrow,
          LMonoTy.renCon_tcons, hr, tcon, boxTy, dynamicTy]
  | .abs m n ty b, hc, hn, ha => by
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at hc
    simp only [Expr.opNames] at hn
    simp only [dynAnnotated] at ha
    rw [lowerExpr_none (by simp [dynamicOp?])]
    have ih := lowerExpr_readBack b hc.2 hn ha
    cases ty with
    | none => simp [Expr.renSig, Expr.coreMd, ih]
    | some t =>
      have := hc.1
      simp only [Option.any_some] at this
      simp [Expr.renSig, Expr.coreMd, ih, LMonoTy.renCon_renCon t this]
  | .quant m k n ty tr b, hc, hn, ha => by
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at hc
    simp only [Expr.opNames, List.mem_append] at hn
    simp only [dynAnnotated, Bool.and_eq_true] at ha
    rw [lowerExpr_none (by simp [dynamicOp?])]
    have h1 := lowerExpr_readBack tr hc.1.2 (fun n h => hn n (.inl h)) ha.1
    have h2 := lowerExpr_readBack b hc.2 (fun n h => hn n (.inr h)) ha.2
    cases ty with
    | none => simp [Expr.renSig, Expr.coreMd, h1, h2]
    | some t =>
      have ht := hc.1.1
      simp only [Option.any_some] at ht
      simp [Expr.renSig, Expr.coreMd, h1, h2, LMonoTy.renCon_renCon t ht]
  | .app m f x, hc, hn, ha | .eq m f x, hc, hn, ha => by
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at hc
    simp only [Expr.opNames, List.mem_append] at hn
    simp only [dynAnnotated, Bool.and_eq_true] at ha
    rw [lowerExpr_none (by simp [dynamicOp?])]
    simp [Expr.renSig, Expr.coreMd,
      lowerExpr_readBack f hc.1 (fun n h => hn n (.inl h)) ha.1,
      lowerExpr_readBack x hc.2 (fun n h => hn n (.inr h)) ha.2]
  | .ite m c t f, hc, hn, ha => by
    simp only [Expr.hasCon, Bool.or_eq_false_iff] at hc
    simp only [Expr.opNames, List.mem_append] at hn
    simp only [dynAnnotated, Bool.and_eq_true] at ha
    rw [lowerExpr_none (by simp [dynamicOp?])]
    simp [Expr.renSig, Expr.coreMd,
      lowerExpr_readBack c hc.1.1 (fun n h => hn n (.inl (.inl h))) ha.1.1,
      lowerExpr_readBack t hc.1.2 (fun n h => hn n (.inl (.inr h))) ha.1.2,
      lowerExpr_readBack f hc.2 (fun n h => hn n (.inr h)) ha.2]
/-- `lowerExpr_readBack` for the receiver, the array and the index of a location. -/
private theorem lowerLoc_readBack : ∀ l : Location, l.hasCon boxTy = false →
    (∀ n ∈ l.opNames, boxOp n = n) → dynAnnotatedLoc l = true →
    Location.coreMd (((lowerReadLoc l).renSig dynamicTy boxTy id).renSig boxTy
      dynamicTy boxOp) = Location.coreMd l
  | .var _, _, _, _ => rfl
  | .field r _, hc, hn, ha => by
    simp only [Location.hasCon] at hc
    simp only [Location.opNames] at hn
    simp only [dynAnnotatedLoc] at ha
    simp only [lowerReadLoc, mapLocExprs, Location.renSig, Location.coreMd,
      lowerExpr_readBack r hc hn ha]
  | .elem x i, hc, hn, ha => by
    simp only [Location.hasCon, Bool.or_eq_false_iff] at hc
    simp only [Location.opNames, List.mem_append] at hn
    simp only [dynAnnotatedLoc, Bool.and_eq_true] at ha
    simp only [lowerReadLoc, mapLocExprs, Location.renSig, Location.coreMd,
      lowerExpr_readBack x hc.1 (fun n h => hn n (.inl h)) ha.1,
      lowerExpr_readBack i hc.2 (fun n h => hn n (.inr h)) ha.2]
  | .stateAt e _, hc, hn, _ => by
    simp only [Location.hasCon] at hc
    simp only [Location.opNames] at hn
    simp only [lowerReadLoc, Location.renSig, Expr.renSig_renSig (a := dynamicTy) boxOp e hc hn]
end

/-- **A lowered expression reads back as the expression**, up to metadata. -/
theorem sigExpr_lowerExpr (e : Expr) (he : BoxReady e) :
    sigExpr boxTy dynamicTy boxOp (mapExprMonoTys (LMonoTy.renCon dynamicTy boxTy) (lowerExpr e)) =
      sigExpr boxTy boxTy id e := by
  simp only [sigExpr, mapExprMonoTys_renCon, Expr.renSig_self]
  exact lowerExpr_readBack e he.1 he.2.1 he.2.2

/-- **An expression the pass does not lower reads back as itself**, up to metadata: the
conditions of contracts and constraints, whose types the pass renames. -/
theorem sigExpr_renamed {e : Expr} (hc : e.hasCon boxTy = false)
    (hn : ∀ n ∈ e.opNames, boxOp n = n) :
    sigExpr boxTy dynamicTy boxOp (mapExprMonoTys (LMonoTy.renCon dynamicTy boxTy) e) =
      sigExpr boxTy boxTy id e := by
  simp only [sigExpr, mapExprMonoTys_renCon, Expr.renSig_self, Expr.renSig_renSig boxOp e hc hn]

/-- The output of `LowerDynamic` never mentions `$Dynamic`: an expression after the renaming of
`$Dynamic` to `$Box`. -/
theorem hasCon_dyn_renamed (e : Expr) :
    (mapExprMonoTys (LMonoTy.renCon dynamicTy boxTy) e).hasCon dynamicTy = false := by
  rw [mapExprMonoTys_renCon]
  exact Expr.hasCon_renSig (by decide) id e

/-- A type scheme of the output of `LowerDynamic` never mentions `$Dynamic`. -/
theorem ltyHasCon_dyn_renamed (t : LTy) :
    ltyHasCon dynamicTy (mapLTyTys (LMonoTy.renCon dynamicTy boxTy) t) = false := by
  obtain ⟨vs, m⟩ := t
  exact LMonoTy.hasCon_renCon (by decide) m

/-! ### Commands, bodies, procedures and contexts -/

/-- The types a command states: the type an `init` declares, the type an `instanceOf` tests, and
the element type of an array command. -/
@[expose] def cmdTys : IRCmd → List LTy
  | .cmd (.init _ ty _ _) => [ty]
  | .instanceOf _ _ ty _ | .newArray _ ty _ _ | .readElem _ _ _ ty _ | .writeElem _ _ _ ty _ => [ty]
  | _ => []

/-- Mapping the expression of an `init`'s or a `set`'s right side twice is mapping it once by
the composition. -/
theorem mapExprOrNondet_comp (g g' : Expr → Expr) (e : ExprOrNondet CortexExpression) :
    mapExprOrNondet g (mapExprOrNondet g' e) = mapExprOrNondet (g ∘ g') e := by
  cases e <;> rfl

/-- Mapping the expressions of a location twice is mapping them once by the composition. -/
theorem mapLocExprs_comp (g g' : Expr → Expr) (l : Location) :
    mapLocExprs g (mapLocExprs g' l) = mapLocExprs (g ∘ g') l := by
  cases l <;> rfl

/-- Mapping the expressions of a location depends only on the map at them. -/
theorem mapLocExprs_congr {g g' : Expr → Expr} {l : Location} (h : ∀ e ∈ l.exprs, g e = g' e) :
    mapLocExprs g l = mapLocExprs g' l := by
  cases l <;> simp_all [mapLocExprs, Location.exprs]

/-- Mapping a command twice is mapping it once by the compositions. -/
theorem mapCmd_mapCmd (g g' : Expr → Expr) (t t' : LTy → LTy) (c : IRCmd) :
    mapCmd g t t t (mapCmd g' t' t' t' c) = mapCmd (g ∘ g') (t ∘ t') (t ∘ t') (t ∘ t') c := by
  cases c with
  | cmd c => cases c <;> simp [mapCmd, mapBaseCmd, mapExprOrNondet_comp, mapLocExprs_comp]
  | _ => simp [mapCmd, List.map_map]

/-- Mapping a command depends only on the maps at its expressions and its types. -/
theorem mapCmd_congr {g g' : Expr → Expr} {t t' : LTy → LTy} {c : IRCmd}
    (hg : ∀ e ∈ LowerGlobals.cmdExprs c, g e = g' e) (ht : ∀ ty ∈ cmdTys c, t ty = t' ty) :
    mapCmd g t t t c = mapCmd g' t' t' t' c := by
  cases c with
  | cmd c =>
    cases c with
    | init x ty e md =>
      cases e <;> simp_all [mapCmd, mapBaseCmd, mapExprOrNondet, LowerGlobals.cmdExprs,
        LowerGlobals.eOrN, cmdTys]
    | set x e md =>
      have hx : mapLocExprs g x = mapLocExprs g' x :=
        mapLocExprs_congr fun y hy => hg y (by simp [LowerGlobals.cmdExprs, hy])
      cases e <;> simp_all [mapCmd, mapBaseCmd, mapExprOrNondet, LowerGlobals.cmdExprs,
        LowerGlobals.eOrN]
    | _ => simp_all [mapCmd, mapBaseCmd, LowerGlobals.cmdExprs]
  | call lhs q args md | virtualCall lhs q m args md =>
    simp only [mapCmd, IRCmd.call.injEq, IRCmd.virtualCall.injEq, true_and, and_true]
    exact List.map_congr_left hg
  | new lhs ty inits md =>
    simp_all only [LowerGlobals.cmdExprs, List.mem_map, Prod.exists, exists_eq_right,
      forall_exists_index, mapCmd, IRCmd.new.injEq, List.map_inj_left, Prod.mk.injEq, true_and,
      Prod.forall, and_true]
    exact fun x e h => hg e x h
  | _ => simp_all [mapCmd, LowerGlobals.cmdExprs, cmdTys]

/-- The command `c` reads back after `LowerDynamic`: its expressions do (`BoxReady`) and its
types mention no `$Box`. -/
@[expose] def CmdReady (c : IRCmd) : Prop :=
  (∀ e ∈ LowerGlobals.cmdExprs c, BoxReady e) ∧ ∀ t ∈ cmdTys c, ltyHasCon boxTy t = false

/-- **A lowered command reads back as the command**, up to the metadata of its expressions. -/
theorem sigIRCmd_lowered {c : IRCmd} (h : CmdReady c) :
    sigIRCmd boxTy dynamicTy boxOp (mapCmd (mapExprMonoTys (LMonoTy.renCon dynamicTy boxTy))
      (mapLTyTys (LMonoTy.renCon dynamicTy boxTy)) (mapLTyTys (LMonoTy.renCon dynamicTy boxTy))
      (mapLTyTys (LMonoTy.renCon dynamicTy boxTy))
      (mapCmdExprs lowerExpr id c)) = sigIRCmd boxTy boxTy id c := by
  simp only [sigIRCmd, mapCmdExprs, mapCmd_mapCmd]
  exact mapCmd_congr (fun e he => sigExpr_lowerExpr e (h.1 e he)) fun t ht => sigLTy_dyn (h.2 t ht)

/-- Mapping each element of a list to a one-element list maps the list. -/
theorem flatMap_singleton_map {α β : Type} (f : α → β) (l : List α) :
    l.flatMap (fun x => [f x]) = l.map f := by
  induction l <;> simp_all

/-- Mapping the expressions of metadata twice is mapping them once by a map that agrees with
the composition on them. -/
theorem MetaData.mapExprs_mapExprs_congr {f g h : Expr → Expr}
    {md : Imperative.MetaData CortexExpression}
    (hgf : ∀ e ∈ md.exprs, g (f e) = h e) : (md.mapExprs f).mapExprs g = md.mapExprs h := by
  rcases md with ⟨l⟩
  simp only [Imperative.MetaData.exprs, List.mem_filterMap] at hgf
  simp only [Imperative.MetaData.mapExprs, Imperative.MetaData.mapExprsM, bind_pure_comp,
    map_pure, List.mapM_toArray, Id.run_map, List.idRun_mapM, Array.mk.injEq, List.map_map]
  refine List.map_congr_left fun e he => ?_
  rcases e with ⟨fld, v⟩
  cases v with
  | expr x => simp only [Function.comp_apply, Id.run_pure, hgf x ⟨_, he, rfl⟩]
  | _ => rfl

/-- The expressions of a body that `mapBody` maps: those of its commands, of its transfers, of
its blocks' metadata and of its loop invariants. -/
@[expose] def bodyExprs (b : Body) : List Expr :=
  (b.cfg.blocks.flatMap fun lb => lb.2.cmds.flatMap LowerGlobals.cmdExprs ++
    TransferCmd.guards lb.2.transfer ++ lb.2.md.exprs) ++
  b.invariants.flatMap fun inv => inv.invariants.map (·.2)

/-- Mapping a body twice is mapping it once by maps that agree with the compositions on its
commands and its expressions. -/
theorem mapBody_mapBody_congr {h₁ h₂ h : IRCmd → IRCmd} {g₁ g₂ g : Expr → Expr} {b : Body}
    (hc : ∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, h₁ (h₂ c) = h c)
    (he : ∀ e ∈ bodyExprs b, g₁ (g₂ e) = g e) :
    mapBody (fun c => [h₁ c]) g₁ (mapBody (fun c => [h₂ c]) g₂ b) =
      mapBody (fun c => [h c]) g b := by
  obtain ⟨⟨entry, blocks⟩, handlers, op, invs⟩ := b
  simp only [mapBody, List.map_map, Body.mk.injEq, Imperative.CFG.mk.injEq, true_and]
  refine ⟨List.map_congr_left fun ⟨l, blk⟩ hm => ?_, List.map_congr_left fun inv hi => ?_⟩
  · obtain ⟨cmds, tr, md⟩ := blk
    have hx : ∀ e, e ∈ TransferCmd.guards tr ++ md.exprs → g₁ (g₂ e) = g e :=
      fun e hx => he e (List.mem_append_left _ (List.mem_flatMap.2 ⟨(l, ⟨cmds, tr, md⟩), hm,
        by
          simp only [List.mem_append] at hx ⊢
          exact hx.elim (fun h => .inl (.inr h)) .inr⟩))
    have e1 : List.map (h₁ ∘ h₂) cmds = List.map h cmds :=
      List.map_congr_left fun c hc' => hc _ hm c hc'
    have e2 : (tr.mapGuard g₂).mapGuard g₁ = tr.mapGuard g := by
      cases tr with
      | condGoto c lt lf md' => simp [hx c (by simp [TransferCmd.guards])]
      | finish => rfl
      | nondetGoto => rfl
    have e3 := MetaData.mapExprs_mapExprs_congr (md := md) fun e h =>
      hx e (List.mem_append_right _ h)
    simp only [Function.comp_apply, mapBlock, flatMap_singleton_map, List.map_map]
    rw [e1, e2, e3]
  · simp only [Function.comp_apply, List.map_map]
    congr 1
    refine List.map_congr_left fun ⟨n, e⟩ hn => ?_
    simp only [Function.comp_apply, Prod.mk.injEq, true_and]
    exact he e (List.mem_append_right _ (List.mem_flatMap.2 ⟨inv, hi, List.mem_map.2 ⟨_, hn, rfl⟩⟩))

/-- The expression `e` reads back after the renaming of `$Dynamic` to `$Box`: it mentions no
`$Box`, and its operators and datatype values have no name with the prefix of a box operator. -/
@[expose] def Renameable (e : Expr) : Prop :=
  e.hasCon boxTy = false ∧ ∀ n ∈ e.opNames, boxOp n = n

/-- The body `b` reads back after `LowerDynamic`: its expressions (`bodyExprs`) and its
commands do. -/
@[expose] def BodyReady (b : Body) : Prop :=
  (∀ e ∈ bodyExprs b, BoxReady e) ∧ ∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, CmdReady c

/-- The body `LowerDynamic` gives the body `b`: its operators `$toDynamic`/`$fromDynamic`
lowered (`lowerExpr`), and `$Dynamic` renamed to `$Box`. -/
@[expose] def lowerBody (b : Body) : Body :=
  mapBody (fun c => [mapCmd (mapExprMonoTys (LMonoTy.renCon dynamicTy boxTy))
      (mapLTyTys (LMonoTy.renCon dynamicTy boxTy)) (mapLTyTys (LMonoTy.renCon dynamicTy boxTy))
      (mapLTyTys (LMonoTy.renCon dynamicTy boxTy)) c])
    (mapExprMonoTys (LMonoTy.renCon dynamicTy boxTy))
    (mapBody (fun c => [mapCmdExprs lowerExpr id c]) lowerExpr b)

/-- **A lowered body reads back as the body**, up to the metadata of its expressions. -/
theorem sigBody_lowerBody {b : Body} (h : BodyReady b) :
    sigBody boxTy dynamicTy boxOp (lowerBody b) = sigBody boxTy boxTy id b := by
  unfold lowerBody sigBody
  rw [mapBody_mapBody_congr (fun _ _ _ _ => rfl) fun _ _ => rfl]
  exact mapBody_mapBody_congr (fun lb hlb c hc => sigIRCmd_lowered (h.2 lb hlb c hc))
    fun e he => sigExpr_lowerExpr e (h.1 e he)

/-- The procedure `pr` reads back after `LowerDynamic`: its parameters' types mention no `$Box`,
its contracts read back after the renaming (`Renameable`), and its body does (`BodyReady`). -/
@[expose] def ProcReady (pr : Procedure) : Prop :=
  (∀ xt ∈ pr.inputs ++ pr.outputs, ltyHasCon boxTy xt.2 = false) ∧
    (∀ pre ∈ pr.requires, Renameable pre.cond) ∧ (∀ post ∈ pr.ensures, Renameable post.cond) ∧
    ∀ b, pr.body = some b → BodyReady b

/-- The program context `Γ` reads back after `LowerDynamic`: its field, constrained, global and
procedure declarations do. -/
structure CtxReady (Γ : UnorderedProgram) : Prop where
  /-- No field type mentions `$Box`. -/
  fields : ∀ c ∈ Γ.composites, ∀ fd ∈ c.fields, ltyHasCon boxTy fd.ty = false
  /-- No constrained type's base mentions `$Box`, and its constraint reads back. -/
  constrained : ∀ k ∈ Γ.constrained, ltyHasCon boxTy k.base = false ∧ Renameable k.constraint
  /-- No global's type mentions `$Box`. -/
  globals : ∀ xt ∈ Γ.globals, ltyHasCon boxTy xt.2 = false
  /-- Every procedure reads back. -/
  procs : ∀ pr ∈ Γ.procedures, ProcReady pr
  /-- No component of a constrained type mentions `$Box` or `$Dynamic`, as the renaming keeps
  components. -/
  components : ∀ k ∈ Γ.constrained, ∀ m, k.component = some m →
    m.hasCon boxTy = false ∧ m.hasCon dynamicTy = false
  /-- Every witness of a constrained type reads back as itself and mentions no `$Dynamic`, as the
  renaming keeps witnesses. -/
  witnesses : ∀ k ∈ Γ.constrained, ∀ e, k.witness = some e →
    e.renSig boxTy dynamicTy boxOp = e ∧ e.hasCon dynamicTy = false

/-- The procedures of `LowerDynamic`'s output read back as its input's. -/
private theorem sigProc_lowered {pr : Procedure} (h : ProcReady pr)
    (hd : ∀ e ∈ pr.requires.map (·.cond) ++ pr.ensures.map (·.cond), dynAnnotated e = true)
    {f : LMonoTy → LMonoTy} (hf : f = LMonoTy.renCon dynamicTy boxTy) :
    sigProc boxTy dynamicTy boxOp
      { pr with
        inputs := pr.inputs.map fun (x, ty) => (x, mapLTyTys (LMonoTy.renCon dynamicTy boxTy) ty)
        outputs := pr.outputs.map fun (x, ty) => (x, mapLTyTys (LMonoTy.renCon dynamicTy boxTy) ty)
        requires := pr.requires.map fun pre =>
          { pre with cond := mapExprMonoTys (LMonoTy.renCon dynamicTy boxTy) (lowerExpr pre.cond) }
        ensures := pr.ensures.map fun post =>
          { post with
            cond := mapExprMonoTys (LMonoTy.renCon dynamicTy boxTy) (lowerExpr post.cond) }
        body := (pr.body.map (mapBody (fun c => [mapCmdExprs lowerExpr id c]) lowerExpr)).map
          (mapBody (fun c => [mapCmd (mapExprMonoTys (LMonoTy.renCon dynamicTy boxTy))
            (mapLTyTys f)
            (mapLTyTys (LMonoTy.renCon dynamicTy boxTy))
            (mapLTyTys (LMonoTy.renCon dynamicTy boxTy)) c])
            (mapExprMonoTys (LMonoTy.renCon dynamicTy boxTy))) } =
      sigProc boxTy boxTy id pr := by
  subst hf
  obtain ⟨hp, hr, he, hb⟩ := h
  simp only [sigProc, List.map_map, Procedure.mk.injEq, true_and, and_true]
  refine ⟨List.map_congr_left fun xt hx => ?_, List.map_congr_left fun xt hx => ?_, ?_,
    List.map_congr_left fun pre hx => ?_, List.map_congr_left fun post hx => ?_⟩
  · simp [sigLTy_dyn (hp xt (List.mem_append_left _ hx))]
  · simp [sigLTy_dyn (hp xt (List.mem_append_right _ hx))]
  · cases hpb : pr.body with
    | none => rfl
    | some b => exact congrArg some (sigBody_lowerBody (hb b hpb))
  · have hd' := hd pre.cond (List.mem_append_left _ (List.mem_map_of_mem hx))
    simp [sigExpr_lowerExpr _ ⟨(hr pre hx).1, (hr pre hx).2, hd'⟩]
  · have hd' := hd post.cond (List.mem_append_right _ (List.mem_map_of_mem hx))
    simp [sigExpr_lowerExpr _ ⟨(he post hx).1, (he post hx).2, hd'⟩]

/-- A successful run of `LowerDynamic` can keep the state-reading functions (`sfKept`). -/
theorem sfKept_of_run {p p' : UnorderedProgram} (h : run p = .ok p') : sfKept p = true := by
  simp only [run] at h
  split at h
  · assumption
  · cases h

/-- A successful run of `LowerDynamic` annotates the `$toDynamic`/`$fromDynamic` of the contracts
of its input with `$Dynamic` (`dynAnnotated`). -/
theorem contractsAnnotated_of_run {p p' : UnorderedProgram} (h : run p = .ok p') :
    p.contractExprs.all dynAnnotated = true := by
  simp only [run, sfKept_of_run h, ite_true] at h
  split at h
  · assumption
  · cases h

/-- **The output of `LowerDynamic` reads back as its input**, up to expression metadata: the
signature map at `$Box`, `$Dynamic` and `boxOp` of the output's context is the input's with
its metadata reset. -/
theorem ctx_readBack {p p' : UnorderedProgram} (h : run p = .ok p')
    (hr : CtxReady (Program.unordered p).ctx) :
    sigCtx boxTy dynamicTy boxOp (Program.unordered p').ctx =
      sigCtx boxTy boxTy id (Program.unordered p).ctx := by
  have hd := contractsAnnotated_of_run h
  simp only [run, sfKept_of_run h, hd, ite_true, Except.ok.injEq] at h
  subst h
  simp only [UnorderedProgram.contractExprs, List.all_eq_true, List.mem_flatMap] at hd
  simp only [Program.ctx, sigCtx, UnorderedProgram.mapTys, UnorderedProgram.mapMonoTys,
    mapProgramMonoTys, UnorderedProgram.mapProcedures, mapMonoTy_dyn, List.map_map,
    UnorderedProgram.mk.injEq, true_and]
  refine ⟨List.map_congr_left fun c hc => ?_, List.map_congr_left fun k hk => ?_,
    List.map_congr_left fun xt hx => ?_, List.map_congr_left fun pr hp => ?_⟩
  · simp only [Function.comp_apply, List.map_map]
    congr 1
    exact List.map_congr_left fun fd hfd => by simp [sigLTy_dyn (hr.fields c hc fd hfd)]
  · obtain ⟨h1, h2, h3⟩ := hr.constrained k hk
    simp [sigLTy_dyn h1, sigExpr_renamed h2 h3]
  · simp [sigLTy_dyn (hr.globals xt hx)]
  · simp only [Function.comp_apply, List.map_map]
    exact sigProc_lowered (hr.procs pr hp) (fun e he => hd e ⟨pr, hp, he⟩) mapMonoTy_dyn

end

end Cortex.LowerDynamic
