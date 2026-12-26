/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.ContextualRewrite.Rules
public import Strata.DL.Lambda.DenoteEval.LExprDenoteEval
public import Strata.DL.Lambda.Denote.Assumptions
public import Strata.DL.Imperative.CmdSemantics
public import Strata.DL.Lambda.TypeFactoryWF
public import Strata.DL.Lambda.TypeFactoryElimProps

/-! # Contextual rewriting: what the engine's soundness means

This file defines what the soundness theorems of the contextual rewriting engine
(`ContextualRewrite.Engine`, `ContextualRewrite.Rules`) and of its walk read. It proves
nothing.

* Models. `ModelOf F M`: the model of the runtime factory `M` interprets the function table
  `F`, its bodies, evaluators, axioms and constructors (`FactoryG.InterpConsistent`,
  `FactoryG.AxiomsSatisfied`, `ConstrInterpConsistent`).
* Terms. `TermOk F σ e`: the operators of `e` are annotated at instances of their signatures
  in `F` (`OpsConsistentR`), and each free variable of `e` is bound in the store `σ` and
  annotated with the sort of its value (`StoreAnnotated`). Type checking gives the first;
  the second holds of an annotated term over a store typed as the program declares.
* Facts. `Facts.Holds M σ fs`: the path is not marked dead, every recorded value and
  definition is right in `σ`, and every conditional fact holds there. `Facts.WF F fs`: the
  recorded terms have operators consistent with `F`.
* Rules. `RuleStep F tc op e rhs hs`: the step `e → rhs if hs` keeps the type and the value of
  `e` wherever the hypotheses `hs` are `true`, adds no free variable, and keeps operators
  consistent. `CondRule.Sound F Model r`: every step the rule `r` gives, over what a theory
  knows (`σ`) satisfying `Model`, is such a step. `CondRule.heads` and `CondRule.needsHead`
  only say where the engine tries a rule, so soundness does not mention them.
* The environment. `Env.Sound env tc op`: the connectives of `env` have their meaning in the
  model, its rules are sound, and `Bool.Not` is a connective of the table, as the walk
  builds negations.
* The theories' model conditions: what the operators each theory recognizes mean
  (`BoolEnv.Model`, `IntEnv.Model`, `MapEnv.Model`, `SeqEnv.Model`, `DatatypeEnv.Model`,
  `EvalEnv.Model`, `Builders`, gathered in `Theories.Model`), and the facts about the function
  table they are derived from (`BuiltinsKept`, `DatatypeFuncs`). `BuiltinsKept` and
  `DatatypeFuncs` are assumed, not proved; their docstrings give the reasons they hold of a
  type-checked program's table and what a proof needs. -/

namespace Core.ContextualRewrite

open Lambda Imperative

public section

/-! ## Models and terms -/

/-- **`M` is a model of the function table `F`**: its interpretation agrees with the bodies and
    evaluators of `F`'s functions, satisfies their axioms, and respects their constructors. The
    verifier checks a goal in every model of the program's declarations, so these are the
    models a goal is checked in. -/
@[expose] def ModelOf (F : Lambda.Factory CoreLParams) (M : Expression.Factory) : Prop :=
  FactoryG.InterpConsistent M.model.tcInterp M.model.opInterp F ∧
  ConstrInterpConsistent M.model.tcInterp M.model.opInterp F ∧
  FactoryG.AxiomsSatisfied M.model.tcInterp M.model.opInterp F

/-- Every free-variable occurrence of `e` is bound in `σ` and annotated with the sort of its
    value. Evaluation annotates free variables from the store, so it reads such a term as
    written. -/
@[expose] def StoreAnnotated (σ : SemanticStore Expression) (e : Expression.Expr) : Prop :=
  ∀ y ty, (y, ty) ∈ LExpr.freeVars e → ∃ v, σ y = some v ∧ ty = some v.sort.toMonoTy

/-- **`e` is a term the engine is sound on**, for the function table `F` and the store `σ`: its
    operators are annotated at instances of their signatures in `F`, and its free variables
    are bound and annotated as `σ` says. -/
structure TermOk (F : Lambda.Factory CoreLParams) (σ : SemanticStore Expression)
    (e : Expression.Expr) : Prop where
  ops : OpsConsistentR F e
  ann : StoreAnnotated σ e

/-- The value `b` in the model `M`. -/
@[expose] def boolVal (M : Expression.Factory) (b : Bool) : Expression.Val :=
  SemValue.ofBool M.model.tcInterp b

/-! ## Facts -/

/-- **The facts `fs` hold in the store `σ`** under the model `M`:

    * the path is not marked dead;
    * each recorded value `t ↦ v`: `t` and `v` are equal (`t == v` is `true`);
    * each definition `x := d`: `x`, the definition as written and as simplified have the
      same value;
    * each conditional fact "where `a` has the value `b`, `d` holds": where `a` has the
      value `b`, `d` is `true`;
    * each term recorded is annotated as `σ` says. -/
structure Facts.Holds (M : Expression.Factory) (σ : SemanticStore Expression) (fs : Facts) :
    Prop where
  live : fs.dead = false
  values : ∀ h b, fs.values.get? h = some b → ∀ t v, (t, some v) ∈ b →
    Expression.eval M σ (.eq valueLoc t v) = some (HasBool.ttVal M)
  defs : ∀ x d, fs.defs.get? x = some d →
    ∃ w, σ x = some w ∧ Expression.eval M σ d.written = some w ∧
      Expression.eval M σ d.simplified = some w
  condRwrs : ∀ h l, fs.condRwrs.get? h = some l → ∀ c ∈ l,
    Expression.eval M σ c.cond = some (boolVal M c.value) →
    Expression.eval M σ c.concl = some (HasBool.ttVal M)
  valuesAnn : ∀ h b, fs.values.get? h = some b → ∀ t v, (t, some v) ∈ b →
    StoreAnnotated σ t ∧ StoreAnnotated σ v
  defsAnn : ∀ x d, fs.defs.get? x = some d →
    StoreAnnotated σ d.written ∧ StoreAnnotated σ d.simplified
  condRwrsAnn : ∀ h l, fs.condRwrs.get? h = some l → ∀ c ∈ l,
    StoreAnnotated σ c.cond ∧ StoreAnnotated σ c.concl

/-- **The facts `fs` are well formed for the function table `F`**: every term they record has
    its operators annotated at instances of their signatures in `F`. Unlike `Facts.Holds`, this
    does not depend on the store. -/
structure Facts.WF (F : Lambda.Factory CoreLParams) (fs : Facts) : Prop where
  values : ∀ h b, fs.values.get? h = some b → ∀ t v, (t, some v) ∈ b →
    OpsConsistentR F t ∧ OpsConsistentR F v
  defs : ∀ x d, fs.defs.get? x = some d →
    OpsConsistentR F d.written ∧ OpsConsistentR F d.simplified
  condRwrs : ∀ h l, fs.condRwrs.get? h = some l → ∀ c ∈ l,
    OpsConsistentR F c.cond ∧ OpsConsistentR F c.concl

/-- The facts `fs` mention the variable `x`: a recorded term or value, a defined variable or a
    definition, or a part of a conditional fact does. -/
@[expose] def Facts.Mentions (fs : Facts) (x : CoreIdent) : Prop :=
  (∃ h b t v, fs.values.get? h = some b ∧ (t, v) ∈ b ∧
    (x ∈ HasFvars.getFvars (P := Expression) t ∨
      ∃ w, v = some w ∧ x ∈ HasFvars.getFvars (P := Expression) w)) ∨
  (∃ y d, fs.defs.get? y = some d ∧ (x = y ∨ x ∈ HasFvars.getFvars (P := Expression) d.written ∨
    x ∈ HasFvars.getFvars (P := Expression) d.simplified)) ∨
  (∃ h l c, fs.condRwrs.get? h = some l ∧ c ∈ l ∧
    (x ∈ HasFvars.getFvars (P := Expression) c.cond ∨
      x ∈ HasFvars.getFvars (P := Expression) c.concl))

/-! ## Rules -/

/-- **A sound step `e → rhs if hs`** over the function table `F`, in the model given by `tc`
    and `op`. When `e`'s operators are consistent with `F`:

    * `rhs` and the hypotheses keep the operators consistent;
    * at every typing of `e` under the bound-variable types `Δ`, `rhs` has the same type and
      each hypothesis is Boolean;
    * under every valuation where each hypothesis denotes `true`, `rhs` denotes the value of
      `e`.

    And `rhs` and the hypotheses mention only free-variable occurrences of `e`, with their
    annotations. The valuation of free variables is arbitrary, so a rule cannot use what holds
    on a path; the engine supplies that by discharging the hypotheses. -/
structure RuleStep (F : Lambda.Factory CoreLParams) (tc : TyConstrInterp) (op : OpInterp tc)
    (e rhs : Expression.Expr) (hs : List Expression.Expr) : Prop where
  ops : OpsConsistentR F e → OpsConsistentR F rhs ∧ ∀ h ∈ hs, OpsConsistentR F h
  fvars : ∀ p ∈ LExpr.freeVars rhs, p ∈ LExpr.freeVars e
  hypFvars : ∀ h ∈ hs, ∀ p ∈ LExpr.freeVars h, p ∈ LExpr.freeVars e
  typed : OpsConsistentR F e → ∀ Δ τ, LExpr.HasTypeA Δ e τ →
    LExpr.HasTypeA Δ rhs τ ∧ ∀ h ∈ hs, LExpr.HasTypeA Δ h .bool
  sound : OpsConsistentR F e → ∀ Δ τ (he : LExpr.HasTypeA Δ e τ) (hr : LExpr.HasTypeA Δ rhs τ)
    (fv : FreeVarVal CoreLParams tc) (vt : TyVarVal) (bv : BVarVal tc vt Δ),
    (∀ h ∈ hs, ∀ hh : LExpr.HasTypeA Δ h .bool,
      (LExpr.denote tc op fv vt bv h .bool hh : Bool) = true) →
    LExpr.denote tc op fv vt bv rhs τ hr = LExpr.denote tc op fv vt bv e τ he

/-- **The rule `r` is sound** over the function table `F` for the model condition `Model`: in
    every model `(tc, op)` in which what the theory knows (`s`) satisfies `Model`, every step
    the rule gives is sound (`RuleStep`). -/
@[expose] def CondRule.Sound {σ : Type} (F : Lambda.Factory CoreLParams)
    (Model : σ → (tc : TyConstrInterp) → OpInterp tc → Prop) (r : CondRule σ) : Prop :=
  ∀ (s : σ) (tc : TyConstrInterp) (op : OpInterp tc), Model s tc op →
    ∀ e rhs hs, r.apply s e = some (rhs, hs) → RuleStep F tc op e rhs hs

/-! ## The Boolean theory -/

/-- The sort of the functions from `a` to `b`. -/
abbrev arrowS (a b : LSort) : LSort := .tcons "arrow" [a, b]

/-- The Core signature of a Boolean connective: `bool → bool` for `¬`, `bool → bool → bool`
    for the others. -/
@[expose] def boolOpSig : BoolOpKind → LMonoTy
  | .Not => .arrow .bool .bool
  | _ => .arrow .bool (.arrow .bool .bool)

/-- The Boolean kind of a binary connective. -/
@[expose] def BinConn.kind : BinConn → BoolOpKind
  | .and => .And
  | .or => .Or
  | .implies => .Implies

/-- The meaning of a binary connective. -/
@[expose] def BinConn.fn : BinConn → Bool → Bool → Bool
  | .and => fun x y => x && y
  | .or => fun x y => x || y
  | .implies => fun x y => !x || y

/-- **The connectives `cs` have their meaning** in the model `(tc, op)`, over the function table
    `F`: each function `cs` gives a Boolean kind is annotated, wherever its annotation is
    consistent with `F`, at its Core signature, and is that operation there. -/
structure ConnModel (F : Lambda.Factory CoreLParams) (cs : Std.HashMap String BoolOpKind)
    (tc : TyConstrInterp) (op : OpInterp tc) : Prop where
  sig : ∀ o k, cs.get? o = some k → ∀ m ty, OpsConsistentR F (.op m ⟨o, ()⟩ ty) →
    ty = some (boolOpSig k)
  not : ∀ o, cs.get? o = some .Not → op o (arrowS .bool .bool) = fun (x : Bool) => !x
  and : ∀ o, cs.get? o = some .And →
    op o (arrowS .bool (arrowS .bool .bool)) = fun (x y : Bool) => x && y
  or : ∀ o, cs.get? o = some .Or →
    op o (arrowS .bool (arrowS .bool .bool)) = fun (x y : Bool) => x || y
  implies : ∀ o, cs.get? o = some .Implies →
    op o (arrowS .bool (arrowS .bool .bool)) = fun (x y : Bool) => !x || y
  equiv : ∀ o, cs.get? o = some .Equiv →
    op o (arrowS .bool (arrowS .bool .bool)) = fun (x y : Bool) => x == y

/-- The Boolean theory's model condition: its connectives have their meaning. -/
@[expose] def BoolEnv.Model (F : Lambda.Factory CoreLParams) (b : BoolEnv) (tc : TyConstrInterp)
    (op : OpInterp tc) : Prop :=
  ConnModel F b.connectives tc op

/-- **The operators the rules build have their meaning**: Core's `Bool.Not`, `Bool.And`,
    `Bool.Or`, `Bool.Implies` and `Int.Add`, as the rules annotate them, are consistent with
    `F` and are negation, conjunction, disjunction, implication and addition. -/
structure Builders (F : Lambda.Factory CoreLParams) (tc : TyConstrInterp) (op : OpInterp tc) :
    Prop where
  ops : OpsConsistentR F boolNotOp ∧ OpsConsistentR F boolAndOp ∧ OpsConsistentR F boolOrOp ∧
    OpsConsistentR F boolImpliesOp ∧ OpsConsistentR F intAddOp
  not : op "Bool.Not" (arrowS .bool .bool) = fun (x : Bool) => !x
  and : op "Bool.And" (arrowS .bool (arrowS .bool .bool)) = fun (x y : Bool) => x && y
  or : op "Bool.Or" (arrowS .bool (arrowS .bool .bool)) = fun (x y : Bool) => x || y
  implies : op "Bool.Implies" (arrowS .bool (arrowS .bool .bool)) = fun (x y : Bool) => !x || y
  add : op "Int.Add" (arrowS .int (arrowS .int .int)) = fun (x y : Int) => x + y

/-! ## The integer theory -/

/-- The Core signature of an integer operation: `int → int → int` for the arithmetic ones,
    `int → int → bool` for the comparisons. -/
@[expose] def intOpSig (k : NumericOpKind) : LMonoTy :=
  if isComparison k then .arrow .int (.arrow .int .bool) else .arrow .int (.arrow .int .int)

/-- **The integer theory's model condition**: each function it recognizes is annotated, wherever
    its annotation is consistent with `F`, at its Core signature, and is the integer operation
    of its kind there; and its connectives have their meaning. -/
structure IntEnv.Model (F : Lambda.Factory CoreLParams) (ie : IntEnv) (tc : TyConstrInterp)
    (op : OpInterp tc) : Prop where
  bool : BoolEnv.Model F ie.bool tc op
  sig : ∀ o k, ie.ops.get? o = some k → ∀ m ty, OpsConsistentR F (.op m ⟨o, ()⟩ ty) →
    ty = some (intOpSig k)
  add : ∀ o, ie.ops.get? o = some .Add →
    op o (arrowS .int (arrowS .int .int)) = fun (x y : Int) => x + y
  sub : ∀ o, ie.ops.get? o = some .Sub →
    op o (arrowS .int (arrowS .int .int)) = fun (x y : Int) => x - y
  lt : ∀ o, ie.ops.get? o = some .Lt →
    op o (arrowS .int (arrowS .int .bool)) = fun (x y : Int) => Decidable.decide (x < y)
  le : ∀ o, ie.ops.get? o = some .Le →
    op o (arrowS .int (arrowS .int .bool)) = fun (x y : Int) => Decidable.decide (x ≤ y)
  gt : ∀ o, ie.ops.get? o = some .Gt →
    op o (arrowS .int (arrowS .int .bool)) = fun (x y : Int) => Decidable.decide (x > y)
  ge : ∀ o, ie.ops.get? o = some .Ge →
    op o (arrowS .int (arrowS .int .bool)) = fun (x y : Int) => Decidable.decide (x ≥ y)

/-! ## The map and sequence theories -/

/-- The annotations a map operator of the kind `k` may have: `Map k v → k → v` for a read,
    `Map k v → k → v → Map k v` for an update, `v → Map k v` for a constant map. -/
@[expose] def MapOp.Shape : MapOp → LMonoTy → Prop
  | .select, ty => ∃ k v, ty = .arrow (.tcons "Map" [k, v]) (.arrow k v)
  | .update, ty => ∃ k v, ty = .arrow (.tcons "Map" [k, v]) (.arrow k (.arrow v (.tcons "Map" [k, v])))
  | .const, ty => ∃ k v, ty = .arrow v (.tcons "Map" [k, v])

/-- **The map theory's model condition**: each operator it recognizes is annotated, wherever its
    annotation is consistent with `F`, with the shape of its kind; and for a read and an update
    (or a constant map) of one family, annotated so at the same key and value types, a read of
    an update is the written value at the written key and a read of the map below at every
    other key, and a read of a constant map is the constant. -/
structure MapEnv.Model (F : Lambda.Factory CoreLParams) (me : MapEnv) (tc : TyConstrInterp)
    (op : OpInterp tc) : Prop where
  shape : ∀ o k, me.ops.get? o = some k → ∀ m ty, OpsConsistentR F (.op m ⟨o, ()⟩ ty) →
    ∃ t, ty = some t ∧ k.Shape t
  selectUpdate : ∀ so uo, me.ops.get? so = some .select → me.ops.get? uo = some .update →
    sameFamily so uo = true → ∀ m m' (k v : LMonoTy),
    OpsConsistentR F (.op m ⟨so, ()⟩ (some (.arrow (.tcons "Map" [k, v]) (.arrow k v)))) →
    OpsConsistentR F (.op m' ⟨uo, ()⟩
      (some (.arrow (.tcons "Map" [k, v]) (.arrow k (.arrow v (.tcons "Map" [k, v])))))) →
    ∀ vt : TyVarVal,
      let K := k.substTyVars vt
      let V := v.substTyVars vt
      let sel : SortDenote tc (.map K V) → SortDenote tc K → SortDenote tc V :=
        op so (arrowS (.map K V) (arrowS K V))
      let upd : SortDenote tc (.map K V) → SortDenote tc K → SortDenote tc V →
          SortDenote tc (.map K V) :=
        op uo (arrowS (.map K V) (arrowS K (arrowS V (.map K V))))
      ∀ mp x y z, sel (upd mp x y) z = open Classical in if z = x then y else sel mp z
  selectConst : ∀ so co, me.ops.get? so = some .select → me.ops.get? co = some .const →
    sameFamily so co = true → ∀ m m' (k v : LMonoTy),
    OpsConsistentR F (.op m ⟨so, ()⟩ (some (.arrow (.tcons "Map" [k, v]) (.arrow k v)))) →
    OpsConsistentR F (.op m' ⟨co, ()⟩ (some (.arrow v (.tcons "Map" [k, v])))) →
    ∀ vt : TyVarVal,
      let K := k.substTyVars vt
      let V := v.substTyVars vt
      let sel : SortDenote tc (.map K V) → SortDenote tc K → SortDenote tc V :=
        op so (arrowS (.map K V) (arrowS K V))
      let cst : SortDenote tc V → SortDenote tc (.map K V) := op co (arrowS V (.map K V))
      ∀ y z, sel (cst y) z = y

/-- The annotations a sequence operator of the kind `k` may have: `Sequence a → int` for a
    length, `Sequence a → a → Sequence a` for a build, `Sequence a` for the empty sequence. -/
@[expose] def SeqOp.Shape : SeqOp → LMonoTy → Prop
  | .length, ty => ∃ a, ty = .arrow (.tcons "Sequence" [a]) .int
  | .build, ty => ∃ a, ty = .arrow (.tcons "Sequence" [a]) (.arrow a (.tcons "Sequence" [a]))
  | .empty, ty => ∃ a, ty = .tcons "Sequence" [a]

/-- **The sequence theory's model condition**: each operator it recognizes is annotated,
    wherever its annotation is consistent with `F`, with the shape of its kind; and for a
    length and a build (or an empty sequence) of one family, annotated so at the same element
    type, the length of a built sequence is one more than the length of the sequence it
    extends, and the length of the empty sequence is `0`. -/
structure SeqEnv.Model (F : Lambda.Factory CoreLParams) (se : SeqEnv) (tc : TyConstrInterp)
    (op : OpInterp tc) : Prop where
  shape : ∀ o k, se.ops.get? o = some k → ∀ m ty, OpsConsistentR F (.op m ⟨o, ()⟩ ty) →
    ∃ t, ty = some t ∧ k.Shape t
  lengthBuild : ∀ lo bo, se.ops.get? lo = some .length → se.ops.get? bo = some .build →
    sameFamily lo bo = true → ∀ m m' (a : LMonoTy),
    OpsConsistentR F (.op m ⟨lo, ()⟩ (some (.arrow (.tcons "Sequence" [a]) .int))) →
    OpsConsistentR F (.op m' ⟨bo, ()⟩
      (some (.arrow (.tcons "Sequence" [a]) (.arrow a (.tcons "Sequence" [a]))))) →
    ∀ vt : TyVarVal,
      let A := a.substTyVars vt
      let len : SortDenote tc (.seq A) → Int := op lo (arrowS (.seq A) .int)
      let bld : SortDenote tc (.seq A) → SortDenote tc A → SortDenote tc (.seq A) :=
        op bo (arrowS (.seq A) (arrowS A (.seq A)))
      ∀ xs x, len (bld xs x) = len xs + 1
  lengthEmpty : ∀ lo eo, se.ops.get? lo = some .length → se.ops.get? eo = some .empty →
    sameFamily lo eo = true → ∀ m m' (a : LMonoTy),
    OpsConsistentR F (.op m ⟨lo, ()⟩ (some (.arrow (.tcons "Sequence" [a]) .int))) →
    OpsConsistentR F (.op m' ⟨eo, ()⟩ (some (.tcons "Sequence" [a]))) →
    ∀ vt : TyVarVal,
      let A := a.substTyVars vt
      let len : SortDenote tc (.seq A) → Int := op lo (arrowS (.seq A) .int)
      len (op eo (.seq A)) = 0

/-! ## The datatype theory -/

/-- **The tester `t`, of the constructor `info.ctor`, means what it says** in the model
    `(tc, op)`, at every instance of its signature in `F`:

    * applied to an application of a constructor `f` of `F` that the theory knows (in
      `ctors`), it is whether `f` is `info.ctor`;
    * where it holds, no tester of `info.siblings` holds; and, when `info.siblings` has the
      testers of all other constructors, it holds where none of them does. -/
structure TesterModeled (F : Lambda.Factory CoreLParams) (ctors : Std.HashMap String Nat)
    (tc : TyConstrInterp) (op : OpInterp tc) (t : String) (info : CtorInfo) : Prop where
  ctor : ∀ m (ty : LMonoTy), OpsConsistentR F (.op m ⟨t, ()⟩ (some (.arrow ty .bool))) →
    ∀ f : LFunc CoreLParams, f ∈ F.toArray → f.isConstr = true →
    (∃ n, ctors.get? f.name.name = some n) →
    ∀ (vt vt' : TyVarVal) (h : f.output.substTyVars vt' = ty.substTyVars vt)
      (args : HList (SortDenote tc) (f.inputs.values.map (LMonoTy.substTyVars vt'))),
      (op t (arrowS (ty.substTyVars vt) .bool) : SortDenote tc (ty.substTyVars vt) → Bool)
        (cast (congrArg (SortDenote tc) h) (constrApp tc op f vt' args)) =
        Decidable.decide (f.name.name = info.ctor)
  siblings : ∀ m (ty : LMonoTy), OpsConsistentR F (.op m ⟨t, ()⟩ (some (.arrow ty .bool))) →
    ∀ (vt : TyVarVal) (x : SortDenote tc (ty.substTyVars vt)),
      let val : String → Bool := fun n =>
        (op n (arrowS (ty.substTyVars vt) .bool) : SortDenote tc (ty.substTyVars vt) → Bool) x
      (val t = true → ∀ s ∈ info.siblings, val s = false) ∧
      (info.complete = true → (∀ s ∈ info.siblings, val s = false) → val t = true)

/-- **The datatype theory's model condition**, for the function table `F`:

    * the model respects `F`'s constructors (`ConstrInterpConsistent`);
    * each constructor the theory knows is a constructor function of `F` with that many
      inputs, whose inputs mention only type variables of its output;
    * two constructors the theory knows that give a common type have the same output type
      (they are constructors of one datatype);
    * testers and selectors are annotated, wherever consistently with `F`, as functions, a
      tester to `bool`;
    * a tester's siblings take the annotations the tester takes;
    * each tester means what it says (`TesterModeled`);
    * a selector applied to an application of its constructor, at an instance of its
      signature, has the type of the constructor's field and gives the field. -/
structure DatatypeEnv.Model (F : Lambda.Factory CoreLParams) (dt : DatatypeEnv)
    (tc : TyConstrInterp) (op : OpInterp tc) : Prop where
  constr : ConstrInterpConsistent tc op F
  ctor : ∀ c n, dt.ctors.get? c = some n → ∃ f, F[c]? = some f ∧ f.isConstr = true ∧
    f.inputs.length = n ∧ ∀ a ∈ f.inputs.values, ∀ x ∈ a.freeVars, x ∈ f.output.freeVars
  ctorOutput : ∀ c c' n n' f f', dt.ctors.get? c = some n → dt.ctors.get? c' = some n' →
    F[c]? = some f → F[c']? = some f' → ∀ S S' : Subst, f.output.subst S = f'.output.subst S' →
    f.output = f'.output
  testerShape : ∀ t info, dt.testers.get? t = some info → ∀ m ty,
    OpsConsistentR F (.op m ⟨t, ()⟩ ty) → ∃ a, ty = some (.arrow a .bool)
  selectorShape : ∀ o info, dt.selectors.get? o = some info → ∀ m ty,
    OpsConsistentR F (.op m ⟨o, ()⟩ ty) → ∃ a r, ty = some (.arrow a r)
  siblingOps : ∀ t info, dt.testers.get? t = some info → ∀ s ∈ info.siblings, ∀ m ty,
    OpsConsistentR F (.op m ⟨t, ()⟩ ty) → OpsConsistentR F (.op m ⟨s, ()⟩ ty)
  testers : ∀ t info, dt.testers.get? t = some info → TesterModeled F dt.ctors tc op t info
  selectorCtor : ∀ o ctor idx, dt.selectors.get? o = some (ctor, idx) → ∀ m (ty r : LMonoTy),
    OpsConsistentR F (.op m ⟨o, ()⟩ (some (.arrow ty r))) →
    ∀ f : LFunc CoreLParams, F[ctor]? = some f → f.isConstr = true →
    (∃ n, dt.ctors.get? ctor = some n) →
    (∀ S : Subst, ty = f.output.subst S →
      ((f.inputs.map Prod.snd)[idx]?).map (LMonoTy.subst S) = some r) ∧
    ∀ (vt vt' : TyVarVal) (h : f.output.substTyVars vt' = ty.substTyVars vt)
      (hi : (f.inputs.values.map (LMonoTy.substTyVars vt'))[idx]? = some (r.substTyVars vt))
      (args : HList (SortDenote tc) (f.inputs.values.map (LMonoTy.substTyVars vt'))),
      (op o (arrowS (ty.substTyVars vt) (r.substTyVars vt)) :
          SortDenote tc (ty.substTyVars vt) → SortDenote tc (r.substTyVars vt))
        (cast (congrArg (SortDenote tc) h) (constrApp tc op f vt' args)) =
        args.get idx hi

/-! ## The evaluation theory -/

/-- **The evaluation theory's model condition**: its function table is `F`, and the model
    interprets each function of `F` with a concrete evaluator as the evaluator computes
    (`FactoryG.InterpConsistent`). -/
@[expose] def EvalEnv.Model (F : Lambda.Factory CoreLParams) (ev : EvalEnv) (tc : TyConstrInterp)
    (op : OpInterp tc) : Prop :=
  ev.functions = F ∧ FactoryG.InterpConsistent tc op F

/-! ## All theories -/

/-- **The theories' model condition** for the function table `F`: each theory's operators have
    their meaning, and so do the operators the rules build. -/
structure Theories.Model (F : Lambda.Factory CoreLParams) (th : Theories) (tc : TyConstrInterp)
    (op : OpInterp tc) : Prop where
  bool : BoolEnv.Model F th.bool tc op
  dt : DatatypeEnv.Model F th.dt tc op
  maps : MapEnv.Model F th.maps tc op
  seqs : SeqEnv.Model F th.seqs tc op
  ints : IntEnv.Model F th.ints tc op
  eval : EvalEnv.Model F th.eval tc op
  builders : Builders F tc op

/-! ## The environment -/

/-- **The engine's environment `env` is sound** in the model `(tc, op)`, when it is enabled:

    * its connectives are annotated at their signatures and have their meaning (the engine
      passes context through them);
    * `Bool.Not` is one of them, annotated consistently with the table (the walk assumes
      the negation of a condition on the branch that it does not take);
    * every rule the engine may try on a term gives sound steps (`RuleStep`). -/
structure Env.Sound {σ : Type} (env : Env σ) (tc : TyConstrInterp) (op : OpInterp tc) : Prop where
  conn : env.enabled = true → ConnModel env.functions env.connectives tc op
  negation : env.enabled = true →
    env.connectives.get? "Bool.Not" = some .Not ∧ OpsConsistentR env.functions boolNotOp
  rules : env.enabled = true → ∀ e, ∀ r ∈ env.rulesFor e, ∀ rhs hs,
    r.apply env.theories e = some (rhs, hs) → RuleStep env.functions tc op e rhs hs

/-! ## Facts about the function table -/

/-- Core's function for each Boolean connective and integer operation the theories recognize
    by name. -/
@[expose] def coreBuiltin : CoreOp → Option (LFunc CoreLParams)
  | .bool .Not => some (boolNotFunc (T := CoreLParams)).func
  | .bool .And => some (boolAndFunc (T := CoreLParams)).func
  | .bool .Or => some (boolOrFunc (T := CoreLParams)).func
  | .bool .Implies => some (boolImpliesFunc (T := CoreLParams)).func
  | .bool .Equiv => some (boolEquivFunc (T := CoreLParams)).func
  | .numeric ⟨.int, .Add⟩ => some (intAddFunc (T := CoreLParams)).func
  | .numeric ⟨.int, .Sub⟩ => some (intSubFunc (T := CoreLParams)).func
  | .numeric ⟨.int, .Lt⟩ => some (intLtFunc (T := CoreLParams)).func
  | .numeric ⟨.int, .Le⟩ => some (intLeFunc (T := CoreLParams)).func
  | .numeric ⟨.int, .Gt⟩ => some (intGtFunc (T := CoreLParams)).func
  | .numeric ⟨.int, .Ge⟩ => some (intGeFunc (T := CoreLParams)).func
  | _ => none

/-- **The function table `F` keeps Core's Boolean connectives and integer operations**: every
    function of `F` with the name of one of them has its inputs, output and concrete
    evaluator. The Boolean and integer theories recognize these functions by name and
    signature only, so their meaning comes from the evaluator.

    This is an assumption, not proved. Reason it holds of the table of a type-checked program:
    the transform state's factory starts as Core's, type checking rejects a function
    declaration named like one of its functions (a variable may be named like a function,
    but it is a free variable of the expressions, not an operator, and no theory reads it as
    one), and monomorphization copies only polymorphic functions. A proof needs an invariant
    of the transform state: its factory starts as Core's, and no pass replaces a function
    named like a Core connective or integer operation. That proof belongs in a change of its
    own. -/
@[expose] def BuiltinsKept (F : Lambda.Factory CoreLParams) : Prop :=
  ∀ f ∈ F.toArray, ∀ g, coreBuiltin (CoreOp.ofString f.name.name) = some g →
    f.inputs = g.inputs ∧ f.output = g.output ∧ f.concreteEval = g.concreteEval

/-- The function `f` is `g` at an instance of `g`'s type parameters: its inputs and output are
    `g`'s under a substitution, and it has `g`'s evaluator and is a constructor when `g` is. -/
@[expose] def IsInstanceOf (f g : LFunc CoreLParams) : Prop :=
  ∃ S : Subst, f.inputs = g.inputs.map (fun (x, t) => (x, t.subst S)) ∧
    f.output = g.output.subst S ∧ f.concreteEval = g.concreteEval ∧ f.isConstr = g.isConstr

/-- The functions `genBlockFactory` generates for the datatype blocks `blocks`. -/
@[expose] def generatedFuncs (blocks : List (List (LDatatype Unit))) : List (LFunc CoreLParams) :=
  blocks.flatMap fun b =>
    match genBlockFactory (T := CoreLParams) b with
    | .ok G => G.toArray.toList
    | .error _ => []

/-- **The datatype functions of `F` are the generated ones**, for the datatype blocks
    `blocks`:

    * `instances`: each function of `F` read by the name (`readName`) of a function
      `genBlockFactory` generates for them (a constructor, tester, selector or eliminator) is
      that function at an instance of its type parameters. A function is read by its own name
      unless it is marked as a copy (`FuncAttr.monoCopyOf`);
    * `constrs`: every constructor of `F` is the constructor function of a constructor of one
      of the blocks (`FactoryG.ConstrWellFormed`);
    * `generated`: `genBlockFactory` succeeds on each block;
    * `names`: no two datatypes of the blocks have the same name (`TypeFactoryWF`);
    * `checked`: each block passes the checks `TypeFactory.addMutualBlock` runs when type
      checking adds it (`validateMutualBlock`: among others, the datatypes of a block have the
      same type parameters; `checkConstructorArgVarsScoped`: a constructor's fields mention
      only type parameters of its datatype);
    * `noArrow`: no datatype of the blocks is named `arrow`, the type of functions
      (`NoArrowDatatype`);
    * `kept`: each function `genBlockFactory` generates for the blocks is the function of `F`
      by its name, as generated;
    * `testerCopies`: no function of `F` marked as a copy is read by the name of a tester of
      the blocks.

    This is an assumption, not proved. Reasons it holds of the table of a type-checked
    program: type checking rejects a function declaration named like a generated function;
    only monomorphization marks a function, and only the copies it adds to the function table,
    built by record updates that keep the `isConstr` flag, with the original's evaluator;
    Core's function table has no constructor and a declared function is not one; the
    function table is built by running `genBlockFactory` on each block and adding what it
    generates as it is, and no declaration replaces a generated function, since none is
    named like one; type checking adds each block with `LContext.addMutualBlock`, which
    rejects a datatype named like a known type (`arrow` is one) and runs
    `TypeFactory.addMutualBlock`, which runs the checks above and rejects a datatype named
    like one added before; and the copies monomorphization marks are of polymorphic
    functions of the function table it starts from, Core's and those the caller supplies,
    none of which is named like a tester, since type checking rejects a supplied function
    named like a generated function.

    `instances` relies on copy marks being unforgeable: a mark on any other function is
    dropped before the theories read it, by the phase on the functions the program declares
    (`withoutCopyMarks`), by type checking (`Core.Env.addFactoryFunc`), and by
    `Core.verifyPipeline` on the functions its caller supplies (`moreFns`).

    A proof needs that type checking rejects declarations and supplied functions named like
    generated functions, for `instances`, `kept` and `testerCopies`; that monomorphization
    keeps the evaluator and `isConstr` of what it copies, for `instances`, and marks only
    copies of functions of the table it starts from, for `testerCopies`; and, for
    `testerCopies`, that precondition elimination (`precondElim`) restores the function table
    it saved: it adds each block's generated functions to the transform state's table while it
    runs and then restores the saved one, so monomorphization never sees the polymorphic
    testers and never copies them; `constrs`,
    `generated`, `names`, `checked` and `noArrow` would follow from
    `LContext.addMutualBlock`. That proof belongs in a change of its own. -/
structure DatatypeFuncs (F : Lambda.Factory CoreLParams)
    (blocks : List (List (LDatatype Unit))) : Prop where
  instances : ∀ f ∈ F.toArray, ∀ g ∈ generatedFuncs blocks,
    readName f = g.name.name → IsInstanceOf f g
  constrs : FactoryG.ConstrWellFormed F (blocks.toArray : @TypeFactory Unit)
  generated : ∀ b ∈ blocks, ∃ G, genBlockFactory (T := CoreLParams) b = .ok G
  names : TypeFactoryWF (blocks.toArray : @TypeFactory Unit)
  checked : ∀ b ∈ blocks,
    validateMutualBlock b = .ok () ∧ checkConstructorArgVarsScoped b = .ok ()
  noArrow : ∀ b ∈ blocks, NoArrowDatatype b
  kept : ∀ g ∈ generatedFuncs blocks, F[g.name.name]? = some g
  testerCopies : ∀ f ∈ F.toArray, isMonoCopy f = true →
    ∀ d ∈ blocks.flatten, ∀ c ∈ d.constrs, readName f ≠ c.testerName

end -- public section

end Core.ContextualRewrite
