/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.Denote.LExprDenote
public import Strata.DL.Lambda.Denote.LExprAnnotated
public import Strata.DL.Lambda.LExprWF

/-!
## Denotational Evaluation over Value Stores

An evaluator for Lambda expressions whose variables are bound in a store of
*semantic* values (elements of `SortDenote`), computed with `LExpr.denote`.
Its laws are in `Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps`.

- `SemValue` — a runtime value: a sort and an element of its denotation under a
  type-constructor interpretation; `SemValue.ofBool`, `ofInt`, `ofBitVec`, `ofConst`
  build values
- `ModeledFactory` — a factory bundled with a consistent interpretation
- `ValStore` — a store of semantic values; `ValStore.Defines` says a store binds
  every free variable of an expression
- `LExpr.denoteEval` — evaluation: annotate every free variable with the sort of its
  stored value (`LExpr.annotateFvars`), type check at a ground type, and denote

Evaluation is restricted to monomorphic code.  Free variables are annotated with ground
sorts, so an expression whose operator or binder annotations mention a type variable does
not type check and has no value: a polymorphic procedure body is stuck.

A function's type parameters are read at every sort: its axioms must hold under every
type-variable valuation (`FactoryG.AxiomsSatisfied`).  Procedures with type parameters are not
yet given a meaning (their bodies are stuck); when they are, their parameters should be read
at every sort, as functions' are.  A residual type variable, which no declaration binds,
denotes the sort the model chooses for it (`ModeledFactory.tyVarVal`), as an opaque type
denotes the carrier the model chooses for it.  An assumption that holds at some sort
therefore holds in the model that chooses that sort, and a condition is valid only if it
holds under every choice.  This includes a top-level `axiom` whose expression mentions a
type variable: it is assumed at the model's chosen sort only, so a phase that instantiates
such an axiom at several sorts assumes more than its input and is not sound.
-/

namespace Lambda

public section

/-! ### Semantic values -/

/-- A runtime value: a sort together with an element of its denotation under the
type-constructor interpretation `tc` that produced it. -/
structure SemValue : Type 1 where
  /-- The interpretation of type constructors the value was produced under. -/
  tc : TyConstrInterp
  /-- The sort of the value. -/
  sort : LSort
  /-- The element of the sort's denotation under `tc`. -/
  val : SortDenote tc sort

/-- Read the value `v` as an element of sort `s` under `tc`, if it has that sort and
was produced under `tc`. -/
noncomputable def SemValue.read (v : SemValue) (tc : TyConstrInterp) (s : LSort) :
    Option (SortDenote tc s) :=
  open Classical in
  if h : v.tc = tc ∧ v.sort = s then
    some (cast (by obtain ⟨h1, h2⟩ := h; rw [h1, h2]) v.val)
  else none

/-- The Boolean value `b` under `tc`. -/
@[expose] def SemValue.ofBool (tc : TyConstrInterp) (b : Bool) : SemValue :=
  ⟨tc, .bool, b⟩

/-- The integer value `i` under `tc`. -/
@[expose] def SemValue.ofInt (tc : TyConstrInterp) (i : Int) : SemValue :=
  ⟨tc, .int, i⟩

/-- The width-`n` bitvector value `w` under `tc`. -/
@[expose] def SemValue.ofBitVec (tc : TyConstrInterp) (n : Nat) (w : BitVec n) : SemValue :=
  ⟨tc, .bitvec n, w⟩

/-! ### Modeled factories -/

/-- A factory bundled with a consistent interpretation of its functions, axioms,
and datatypes. -/
structure ModeledFactory (T : LExprParams) [DecidableEq T.IDMeta] : Type 1 where
  /-- The factory of functions. -/
  factory : @Factory T
  /-- A consistent interpretation of `factory`. -/
  model : Interp factory
  /-- The sort each residual type variable denotes. -/
  tyVarVal : TyVarVal

/-! ### Evaluation -/

variable {T : LExprParams}

/-- A value store: each variable is bound to a semantic value, or unbound. -/
abbrev ValStore (T : LExprParams) := Identifier T.IDMeta → Option SemValue

/-- The type annotation a value store gives a variable: the sort of its value. -/
@[expose] def ValStore.ann (σ : ValStore T) : Identifier T.IDMeta → Option LMonoTy :=
  fun x => (σ x).map (·.sort.toMonoTy)

/-- The free-variable valuation that reads every variable from the store, and
picks a default value for a variable that is unbound or bound at another sort or
interpretation. -/
@[expose] noncomputable def ValStore.fvarVal (tc : TyConstrInterp) [TyConstrInterp.AllInhabited tc]
    (σ : ValStore T) : FreeVarVal T tc :=
  fun x s => ((σ x).bind (·.read tc s)).getD default

/-- A fixed type-variable valuation, used where the choice cannot matter: to state that
a type is ground, and to denote literals, whose types are ground. -/
@[expose] def refTyVarVal : TyVarVal := fun _ => .bool

/-- The value of the literal `c` under `tc` and the operator interpretation `op`. -/
@[expose] noncomputable def SemValue.ofConst (tc : TyConstrInterp) (op : OpInterp tc)
    (c : LConst) : SemValue :=
  ⟨tc, c.ty.substTyVars refTyVarVal, denoteConst tc op refTyVarVal c⟩

/-- The type `τ` is ground: it is the type of the sort it denotes, so it mentions no type
variable and denotes the same sort under every type-variable valuation
(`LMonoTy.IsGround.substTyVars_eq`). -/
abbrev LMonoTy.IsGround (τ : LMonoTy) : Prop := (τ.substTyVars refTyVarVal).toMonoTy = τ

/-- A type scheme with no bound variables whose body is a ground monotype. -/
@[expose] def LTy.GroundMono (ty : LTy) : Prop :=
  ∃ τ, ty = .forAll [] τ ∧ τ.IsGround

/-- Every free variable of `e` is bound in `σ` to a value produced under `tc`. -/
@[expose] def ValStore.Defines [DecidableEq T.IDMeta] (σ : ValStore T)
    (tc : TyConstrInterp) (e : LExprM T) : Prop :=
  ∀ x ∈ LExpr.LExpr.getVars e, ∃ v, σ x = some v ∧ v.tc = tc

/-! ### States that give meaning to locations -/

/-- A state `S` that gives meaning to the locations `L` of expressions: the annotation it gives a
variable, which locations an expression needs it to define, and the valuation under a
type-constructor interpretation that turns a location and the values of its children into a value.
Core's variable stores and Cortex's variable store with a separate heap both instantiate it. -/
public class LocState (T : LExprParams) (L : Type) (I : outParam Type) [LocShape T.mono L I]
    (S : Type 1) where
  /-- The type annotation the state gives a variable. -/
  ann : S → Identifier I → Option LMonoTy
  /-- The state defines everything the expression reads, at values produced under `tc`. -/
  defines : S → TyConstrInterp → LExpr T.mono L → Prop
  /-- The type of valuations under a type-constructor interpretation. -/
  Val : TyConstrInterp → Type
  /-- A valuation gives meaning to locations. -/
  [valInst : ∀ tc, LocValuation tc L (Val tc)]
  /-- The valuation of the state under `tc`, given the interpretation of the operators, which a
  location such as a field of a heap reads through. -/
  valuation : (tc : TyConstrInterp) → [TyConstrInterp.AllInhabited tc] → OpInterp tc → S → Val tc

/-- The compiled stand-in for a value of the sort `s`.  It never returns: one that returned a
value (such as `default`) would disagree with the valuation of the instance it stands in for, and
`native_decide`, which trusts compiled code, could then prove `False`; with this one, a
`native_decide` goal that reads a valuation does not terminate. -/
public partial def LocState.stuck (tc : TyConstrInterp) [TyConstrInterp.AllInhabited tc]
    (s : LSort) : SortDenote tc s :=
  LocState.stuck tc s

/-- The compiled stand-in for the instance of a store of values: the evaluator it serves never
runs (`LExpr.denoteEvalCode`), so the valuation never returns (`LocState.stuck`). -/
@[instance_reducible] public def LocState.coreCode {T : LExprParams} {I : Type} :
    LocState T (Identifier I) I (Identifier I → Option SemValue) where
  ann σ x := (σ x).map (·.sort.toMonoTy)
  defines σ tc e := ∀ x ∈ LExpr.LExpr.getVars (T := T.mono) e, ∃ v, σ x = some v ∧ v.tc = tc
  Val tc := Identifier I → (s : LSort) → SortDenote tc s
  valuation tc _ _ _ _ s := LocState.stuck tc s

/-- A store of semantic values is a state for the variables of an expression: a variable has the
sort of its value as annotation, its value is read from the store, and a location is defined when
every variable of the expression is bound. -/
@[implemented_by LocState.coreCode] public noncomputable instance {T : LExprParams} {I : Type} :
    LocState T (Identifier I) I (Identifier I → Option SemValue) where
  ann σ x := (σ x).map (·.sort.toMonoTy)
  defines σ tc e := ∀ x ∈ LExpr.LExpr.getVars (T := T.mono) e, ∃ v, σ x = some v ∧ v.tc = tc
  Val tc := Identifier I → (s : LSort) → SortDenote tc s
  valuation tc _ _ σ x s := ((σ x).bind (·.read tc s)).getD default

/-- The annotation a store of values gives a variable is the sort of its value. -/
@[simp] public theorem LocState.ann_valStore {T : LExprParams} (σ : ValStore T) :
    LocState.ann (T := T) (L := Identifier T.IDMeta) σ = σ.ann := rfl

/-- A store of values defines an expression when it binds every variable of it. -/
@[simp] public theorem LocState.defines_valStore {T : LExprParams} [DecidableEq T.IDMeta]
    (σ : ValStore T) (tc : TyConstrInterp) (e : LExprM T) :
    LocState.defines (T := T) (L := Identifier T.IDMeta) σ tc e = σ.Defines tc e := rfl

/-- The valuation of a store of values reads each variable from the store. -/
@[simp] public theorem LocState.valuation_valStore {T : LExprParams} (tc : TyConstrInterp)
    [TyConstrInterp.AllInhabited tc] (ops : OpInterp tc) (σ : ValStore T) :
    LocState.valuation (T := T) (L := Identifier T.IDMeta) tc ops σ = σ.fvarVal tc := rfl

/-- The compiled stand-in for `LExpr.denoteEval`, which is not computable (it decides
equalities and quantifiers over denotations).  Programs never run the evaluator; the
stand-in only lets languages that use it in their (data) definitions compile, as a
`PureExpr` carries its evaluator at run time.

It never returns.  A stand-in that returned a result (such as `none`) would disagree with
`denoteEval`, and `native_decide`, which trusts compiled code, could then prove `False`;
with this one, a `native_decide` goal that evaluates `denoteEval` does not terminate. -/
partial def LExpr.denoteEvalCode {L I : Type} {S : Type 1} [DecidableEq T.IDMeta]
    [LocShape T.mono L I] [LawfulLocShape T.mono L I] [LocState T L I S]
    (M : ModeledFactory T) (σ : S) (e : LExpr T.mono L) : Option SemValue :=
  LExpr.denoteEvalCode M σ e

/-- The result of evaluating `e`, given a typing derivation of its annotation. -/
noncomputable def LExpr.denoteEvalResult {L I : Type} {S : Type 1} [DecidableEq T.IDMeta]
    [LocShape T.mono L I] [LawfulLocShape T.mono L I] [LocState T L I S]
    (M : ModeledFactory T) (σ : S) (e : LExpr T.mono L) (τ : LMonoTy)
    (h : (e.annotateFvars (LocState.ann (T := T) (L := L) σ)).HasTypeA [] τ) : SemValue :=
  letI := M.model.allInhabited
  letI := LocState.valInst (T := T) (L := L) (S := S) M.model.tcInterp
  ⟨M.model.tcInterp, τ.substTyVars M.tyVarVal,
    LExpr.denote M.model.tcInterp M.model.opInterp
      (LocState.valuation (T := T) (L := L) M.model.tcInterp M.model.opInterp σ)
      M.tyVarVal .nil (e.annotateFvars (LocState.ann (T := T) (L := L) σ)) τ h⟩

/-- **Denotational evaluation.**  Annotate every free variable of `e` with the sort
of its value in the state, type check, and denote under the factory's model, with the sorts it
chooses for type variables, a location taking its value from the state and the values of its
children.  Evaluation fails (`none`) when the state does not define what `e` reads, or when the
annotated expression is not well-typed at a ground type. -/
@[implemented_by LExpr.denoteEvalCode]
noncomputable def LExpr.denoteEval {L I : Type} {S : Type 1} [DecidableEq T.IDMeta]
    [LocShape T.mono L I] [LawfulLocShape T.mono L I] [LocState T L I S]
    (M : ModeledFactory T) (σ : S) (e : LExpr T.mono L) : Option SemValue :=
  open Classical in
  if LocState.defines (T := T) (L := L) σ M.model.tcInterp e then
    match h : LExpr.typeCheck [] (e.annotateFvars (LocState.ann (T := T) (L := L) σ)) with
    | some τ =>
      if τ.IsGround then some (e.denoteEvalResult M σ τ (LExpr.typeCheck_to_HasTypeA h))
      else none
    | none => none
  else none

/-- Evaluation over a store of values, unfolded: the store gives the annotations and the valuation. -/
public theorem LExpr.denoteEvalResult_core [DecidableEq T.IDMeta] (M : ModeledFactory T)
    (σ : ValStore T) (e : LExprM T) (τ : LMonoTy) (h : (e.annotateFvars σ.ann).HasTypeA [] τ) :
    e.denoteEvalResult M σ τ h =
      (letI := M.model.allInhabited
       ⟨M.model.tcInterp, τ.substTyVars M.tyVarVal,
        LExpr.denote M.model.tcInterp M.model.opInterp (σ.fvarVal M.model.tcInterp)
          M.tyVarVal .nil (e.annotateFvars σ.ann) τ h⟩ : SemValue) := by
  unfold LExpr.denoteEvalResult; rfl

/-- Denotational evaluation over a store of values, unfolded. -/
public theorem LExpr.denoteEval_core [DecidableEq T.IDMeta] (M : ModeledFactory T)
    (σ : ValStore T) (e : LExprM T) :
    e.denoteEval M σ =
      (open Classical in
        if σ.Defines M.model.tcInterp e then
          match h : LExpr.typeCheck [] (e.annotateFvars σ.ann) with
          | some τ =>
            if τ.IsGround then some (e.denoteEvalResult M σ τ (LExpr.typeCheck_to_HasTypeA h))
            else none
          | none => none
        else none) := by
  unfold LExpr.denoteEval; rfl

end -- public section

end Lambda
