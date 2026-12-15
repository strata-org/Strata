/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Identifiers
public import Strata.Languages.Core.CoreOp
public import Strata.DL.Imperative.HasVars
public import Strata.DL.Imperative.Cmd
public import Strata.DL.Lambda.LExprTypeEnv
public import Strata.DL.Lambda.LState
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.LTy
public import Strata.DL.Lambda.LExprEval
public import Strata.DL.Lambda.IntBoolFactory
import Strata.DL.Lambda.OperationalSemanticsProps
public import Strata.DL.Lambda.DenoteEval.LExprDenoteEval
public import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import Strata.DL.Lambda.LExprWFProps

namespace Core
open Std (ToFormat Format format)
---------------------------------------------------------------------

public section

open Imperative

/-- Location of expressions this file builds itself. -/
abbrev coreLoc : ExprSourceLoc := ExprSourceLoc.synthesized "core"

/-- Location of values and of expressions whose real source location has been
erased (equal to `default`). -/
abbrev valueLoc : ExprSourceLoc := ExprSourceLoc.synthesized "value"

/-- Replace every location in `e` by `valueLoc`. Used by tests to normalize the
real source locations a parsed program carries, so shape assertions are stable;
typing and evaluation ignore locations, so the normalized program behaves as the
parsed one does. -/
@[expose] def eraseLocs (e : Core.CoreExpr) : Core.CoreExpr :=
  e.replaceMetadata (fun _ => valueLoc)

abbrev ExpressionMetadata := CoreExprMetadata

/-- How evaluation relabels the expression it substitutes for a bound variable
when applying a lambda; the beta-reduction phase uses the same merge
(`LExpr.mergeMetadataForSubst`). The merge takes the first *parsed* location in
the order `ReplacementVar` (the replaced bound variable or variable reference),
`Original` (the inserted expression), `Abstraction` (the lambda), falling back
to a synthesized one only if none is parsed; the other parsed locations go into
`relatedLocs`, each once — their *direct* locations only, not their own
`relatedLocs`, so the list holds at most the two non-primary locations and does
not grow across chained substitutions. Only the formatter reads `relatedLocs`
(the `related:` suffix); SARIF and counterexamples use obligation metadata.
Keeping only the direct locations bounds the list at two entries, so
location-sensitive equality and hashing stay independent of substitution depth.
Store lookups, function inlining and CSE do not use this merge — they keep the
replaced occurrence's own location directly. -/
instance : Lambda.Traceable Lambda.LExpr.EvalProvenance ExprSourceLoc where
  combine reasons :=
    let find (p : Lambda.LExpr.EvalProvenance) : Option ExprSourceLoc :=
      reasons.find? (fun r => match r.1, p with
        | .Original, .Original | .ReplacementVar, .ReplacementVar
        | .Abstraction, .Abstraction => Bool.true
        | _, _ => Bool.false) |>.map (·.2)
    let order := [Lambda.LExpr.EvalProvenance.ReplacementVar, .Original, .Abstraction]
    let parsed := order.findSome? fun p => (find p).filter (!·.isSynthesized)
    match parsed <|> order.findSome? find with
    | none => ExprSourceLoc.synthesized "eval"
    | some primary =>
      let related := order.foldr (init := []) fun p acc =>
        match find p with
        | some loc =>
          if loc == primary || loc.isSynthesized then acc
          else (loc.uri, loc.range) :: acc
        | none => acc
      { primary with
        relatedLocs :=
          (related.filter (· != (primary.uri, primary.range))).eraseDups }

/-- Core's expression language.  Its runtime factory is a Lambda factory bundled with a
consistent interpretation (`Lambda.ModeledFactory`); runtime values are semantic values
(`Lambda.SemValue`) of that interpretation, and expressions evaluate by
`Lambda.LExpr.denoteEval`, i.e. by their denotation.  The evaluator is not computable:
its compiled stand-in (`Lambda.LExpr.denoteEvalCode`) never returns, so executable code
must not call `Expression.eval`; it evaluates with the fuel-based `Lambda.LExpr.eval`. -/
abbrev Expression : PureExpr :=
   { Ident := CoreIdent,
     EqIdent := inferInstanceAs (DecidableEq (Lambda.Identifier Unit))
     Location := CoreIdent,
     ofIdent := fun x => x,
     toIdent? := some,
     renameLoc := fun f x => f x,
     Expr := Core.CoreExpr,
     Ty := Lambda.LTy,
     ExprMetadata := ExpressionMetadata,
     TyEnv := @Lambda.TEnv Unit inferInstance inferInstance,
     TyContext := @Lambda.LContext ⟨ExpressionMetadata, Unit⟩,
     Factory := Lambda.ModeledFactory CoreLParams,
     Val := Lambda.SemValue,
     eval := fun F σ e => Lambda.LExpr.denoteEval F σ e }

@[simp] theorem Expression.ofIdent_eq (x : CoreIdent) : Expression.ofIdent x = x := rfl
@[simp] theorem Expression.toIdent?_eq (x : Expression.Location) : Expression.toIdent? x = some x := rfl
@[simp] theorem Expression.renameLoc_eq (f : CoreIdent → CoreIdent) (x : Expression.Location) :
    Expression.renameLoc f x = f x := rfl
@[simp] theorem Expression.locFvars_eq (x : Expression.Location) : Expression.locFvars x = [] := rfl
@[simp] theorem Expression.locUses_eq (x : Expression.Location) : Expression.locUses x = [x] := rfl
@[simp] theorem Expression.locVars_eq (x : Expression.Location) : Expression.locVars x = [x] := rfl
@[simp] theorem Expression.mapLocIdent_eq (f : CoreIdent → CoreIdent) (x : Expression.Location) :
    Expression.mapLocIdent f x = f x := rfl

-- Kept here, not in ExpressionsProps: its loop-elim consumer sees Expressions but not the privately-imported Props file.
/-- Core evaluation ignores source locations: erasing them does not change the value. This is
the metadata-only invariance behind verification conditions being identical up to locations. -/
theorem Expression.eval_eraseLocs (F : Lambda.ModeledFactory CoreLParams)
    (σ : Lambda.ValStore CoreLParams) (e : Expression.Expr) :
    Expression.eval F σ (eraseLocs e) = Expression.eval F σ e :=
  Lambda.LExpr.denoteEval_replaceMetadata F σ (fun _ => valueLoc) e

/-- The annotated free-variable occurrences of a Core expression, each annotation read as a
    monomorphic type scheme. -/
@[expose] def Expression.typedFvars (e : Expression.Expr) : List (CoreIdent × Expression.Ty) :=
  e.freeVars.filterMap fun (x, τ?) => τ?.map fun τ => (x, .forAll [] τ)

/-- The typing the annotations of a Core expression give: a free variable has the annotation of
    its first occurrence, read as a monomorphic type scheme, and no type when that occurrence is
    unannotated. -/
@[expose] def Expression.annotationTyping (e : Expression.Expr) : VarTyping Expression :=
  fun x => ((Lambda.LExpr.freeVars e).lookup x).bind (·.map (Lambda.LTy.forAll [] ·))

/-- The typing of type schemes a monotype typing `TyOf` gives. -/
@[expose] def Expression.liftTy (TyOf : Expression.Ident → Option Lambda.LMonoTy) :
    VarTyping Expression :=
  fun x => (TyOf x).map (Lambda.LTy.forAll [])

instance : HasFvars Expression where
  getFvars := Lambda.LExpr.LExpr.getVars
  getTypedFvars := Expression.typedFvars

instance : HasOps Expression where
  getOps := Lambda.LExpr.getOps

instance : Inhabited Expression.Expr where
  default := .intConst coreLoc 0

/-- Build an `LExpr.op` node from a structured `CoreOp`. -/
def coreOpExpr (op : CoreOp) (ty : Option Lambda.LMonoTy := none) : Expression.Expr :=
  .op coreLoc op.toString ty

/-- A runtime value belongs to a factory when it was produced under the factory's
interpretation of type constructors; it is a value of `ty` when moreover `ty` is the
(monomorphic) type of its sort. -/
instance : HasVal Core.Expression where
  value := fun f v => v.tc = f.model.tcInterp
  valueOfTy := fun f v ty => v.tc = f.model.tcInterp ∧ ty.toMonoType? = some v.sort.toMonoTy

instance : LawfulHasVal Core.Expression where
  valueOfTy_isVal := fun _ _ _ h => h.1
  value_typed := fun _ v h => ⟨.forAll [] v.sort.toMonoTy, h, rfl⟩
  valueOfTy_congr := by
    rintro f a b ty₁ ty₂ ⟨-, ha₁⟩ ⟨-, ha₂⟩ ⟨hb, hb₂⟩
    exact ⟨hb, ha₁.trans (ha₂.symm.trans hb₂)⟩

instance : HasFvar Core.Expression where
  mkFvar := (.read coreLoc · none)
  -- A Core variable's annotation is a monomorphic type, so a polymorphic one
  -- annotates nothing: `toMonoType?` yields `none` and the variable stays bare.
  mkTypedFvar := fun v ty => .read coreLoc v ty.toMonoType?
  getFvar
  | .read _ v _ => some v
  | _ => none

/-- Structural free-variable name rewrite for `Core.Expression`: rewrites each
`.read m name ty` to `.read m (g name) ty`, reconstructing every other node
unchanged.  Metadata `m`, binder names and type annotations `ty` are carried
through on every constructor, so this maps only free-variable *names*.  It is the
annotation-preserving counterpart of `Lambda.LExpr.substFvars`, which would
instead replace a whole node with a freshly built bare free variable and so drop
`ty`. -/
@[expose] def Expression.mapFvarNames (g : CoreIdent → CoreIdent) :
    Core.CoreExpr →
    Core.CoreExpr
  | .const m c => .const m c
  | .bvar m i => .bvar m i
  | .op m o ty => .op m o ty
  | .read m name ty => .read m (g name) ty
  | .abs m name ty e' => .abs m name ty (Expression.mapFvarNames g e')
  | .quant m qk name ty tr' e' =>
      .quant m qk name ty (Expression.mapFvarNames g tr') (Expression.mapFvarNames g e')
  | .app m fn e' => .app m (Expression.mapFvarNames g fn) (Expression.mapFvarNames g e')
  | .ite m c t e' =>
      .ite m (Expression.mapFvarNames g c) (Expression.mapFvarNames g t)
        (Expression.mapFvarNames g e')
  | .eq m e1 e2 => .eq m (Expression.mapFvarNames g e1) (Expression.mapFvarNames g e2)

/-- Rename the free variables of a `Core.Expression` by name, defined as a
`mapFvarNames` through the first-match rename of each name (unchanged off the
sources).  Expressed in terms of `mapFvarNames`, so it preserves each node's
metadata, binder names and type annotations by construction — in particular it
never drops a `.read`'s type annotation `ty`. -/
@[expose] def Expression.renameFvars
    (e : Core.CoreExpr)
    (subst : List (CoreIdent × CoreIdent)) :
    Core.CoreExpr :=
  Expression.mapFvarNames (Imperative.renameLookup (P := Core.Expression) subst) e

instance : HasSubstFvar Core.Expression where
  substFvar := Lambda.LExpr.substFvar
  substFvars := Lambda.LExpr.substFvars
  renameFvars := Expression.renameFvars

instance : HasIdent Core.Expression where
  ident s := ⟨s, ()⟩

/-- Syntactic free-variable laws for `Core.Expression`'s structural `Has*`
operations, independent of the evaluator: `mkFvar`/`getFvars`/`ident`
agree with the abstract `Lawful*` contracts. -/
instance : LawfulHasFvar Core.Expression where
  getFvar_mkFvar := fun _ => rfl
  getFvar_mkTypedFvar := fun _ _ => rfl
  getOps_mkTypedFvar := fun _ _ => by
    simp [HasOps.getOps, HasFvar.mkTypedFvar]

instance : LawfulHasFvars Core.Expression where
  mkFvar_getFvars := fun _ => by
    simp [HasFvars.getFvars, HasFvar.mkFvar]
  mkTypedFvar_getFvars := fun _ _ => by
    simp [HasFvars.getFvars, HasFvar.mkTypedFvar,
      Lambda.LocShape.vars]
  mkFvar_getTypedFvars := fun x => by
    simp [HasFvars.getTypedFvars, Expression.typedFvars, HasFvar.mkFvar]
  mem_getFvars_of_typed := fun e x ty h => by
    simp only [HasFvars.getTypedFvars, Expression.typedFvars, List.mem_filterMap,
      Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨y, τ?⟩, hmem, τ, -, rfl, -⟩ := h
    show y ∈ Lambda.LExpr.LExpr.getVars e
    rw [Lambda.getVars_eq_freeVars_idents]
    exact List.mem_map.mpr ⟨_, hmem, rfl⟩
  mkTypedFvar_getTypedFvars := fun x ty => by
    intro p hp
    simp only [HasFvars.getTypedFvars, Expression.typedFvars, HasFvar.mkTypedFvar,
      Lambda.LExpr.freeVars] at hp
    cases ty with
    | forAll vs τ =>
      cases vs <;> simp_all [Lambda.LTy.toMonoType?]

instance : LawfulHasIdent Core.Expression where
  ident_inj := by
    intro a b h
    cases h
    rfl

@[expose, match_pattern]
def Core.true : Core.Expression.Expr := .boolConst valueLoc Bool.true
@[expose, match_pattern]
def Core.false : Core.Expression.Expr := .boolConst valueLoc Bool.false

/-- Syntactic check for integer numeral literals in Core. -/
@[expose] def Core.isNumeral : Core.Expression.Expr → Bool
  | .const _ (.intConst _) => Bool.true
  | _ => Bool.false

/-- Core's Boolean type is the monomorphic type `bool`. -/
theorem boolTy_toMonoType :
    (Lambda.LTy.forAll [] (.tcons "bool" [])).toMonoType? = some Lambda.LMonoTy.bool := by
  simp [Lambda.LTy.toMonoType?]; rfl

instance : HasBool Core.Expression where
  tt := Core.true
  ff := Core.false
  tt_is_not_ff := by unfold Core.true Core.false; unfold Lambda.LExpr.boolConst; simp
  boolTy := .forAll [] (.tcons "bool" [])
  ttVal f := Lambda.SemValue.ofBool f.model.tcInterp Bool.true
  ffVal f := Lambda.SemValue.ofBool f.model.tcInterp Bool.false
  ttVal_ne_ffVal _ h := by cases Lambda.SemValue.ofBool_injective h
  boolIsValOfTy := fun _ => ⟨⟨rfl, boolTy_toMonoType⟩, ⟨rfl, boolTy_toMonoType⟩⟩

instance : HasInt Core.Expression where
  zero        := .intConst valueLoc 0
  intTy       := .forAll [] (.tcons "int" [])
  isNumeral   := Core.isNumeral
  isNumeralVal v := v.sort.isInt
  zeroIsNumeral := by
    show Core.isNumeral (.intConst valueLoc 0) = Bool.true
    rfl
  numeralHasNoFvars n hn := by
    cases n with
    | const _ c => cases c <;> first | simp [HasFvars.getFvars] | simp [Core.isNumeral] at hn
    | _ => simp [Core.isNumeral] at hn

instance : LawfulHasBool Core.Expression where
  tt_getFvars := by
    simp [HasFvars.getFvars, HasBool.tt, Core.true, Lambda.LExpr.boolConst,
      ]
  ff_getFvars := by
    simp [HasFvars.getFvars, HasBool.ff, Core.false, Lambda.LExpr.boolConst,
      ]

instance : HasIntOps Core.Expression where
  eq    e1 e2 := .eq coreLoc e1 e2
  lt    e1 e2 := .app coreLoc (.app coreLoc (@Lambda.intLtFunc CoreLParams _).opExpr e1) e2

instance : HasBoolOps Core.Expression where
  -- Negating a literal keeps the literal's location.
  not
  | .const m (.boolConst b) => .boolConst m (!b)
  | e => Lambda.LExpr.app coreLoc (Lambda.boolNotFunc (T:=CoreLParams)).opExpr e
  and e1 e2 := Lambda.LExpr.app coreLoc (Lambda.LExpr.app coreLoc
    (Lambda.boolAndFunc (T:=CoreLParams)).opExpr e1) e2
  or e1 e2 := Lambda.LExpr.app coreLoc (Lambda.LExpr.app coreLoc
    (Lambda.boolOrFunc (T:=CoreLParams)).opExpr e1) e2
  imp e1 e2 := Lambda.LExpr.app coreLoc (Lambda.LExpr.app coreLoc
    (Lambda.boolImpliesFunc (T:=CoreLParams)).opExpr e1) e2

---------------------------------------------------------------------

end

/-- `getVars_eq_freeVars_idents` at the literal Core expression type, usable by `simp`. -/
public theorem getVars_core_eq (e : CoreExpr) :
    Lambda.LExpr.LExpr.getVars e = (Lambda.LExpr.freeVars e).map Prod.fst :=
  Lambda.getVars_eq_freeVars_idents e

end Core
