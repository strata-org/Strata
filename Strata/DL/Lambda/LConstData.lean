/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.Factory
public import Strata.DL.Lambda.TypeFactory

/-! # Datatype values and constructor applications

A datatype value (`LConst.dataConst`) stands for the application of its operator to its
arguments. The evaluators of collection operations hold datatype values inside literals, where an
expression cannot occur; these functions move between the two forms, and compare datatype values.

- `LConst.toLExpr` — the expression a constant stands for: a datatype value becomes the
  application of its operator to its arguments.
- `LExpr.toConst?` — the constant an expression stands for: a constant, or a full application of
  a constructor of a factory, at a ground signature, to expressions that stand for constants.
- `FactoryG.isGroundConstr` — whether a name is a constructor of a factory at a given ground
  signature, an instance of its signature under the valuation sending every type variable to
  one sort (`LSort.paramSort`, `LMonoTy.sortAt`).
- `LConst.ctorsIn` — whether every datatype value in a constant names such a constructor.
- `LConst.tyRefs` — the type constructor names in the sorts a constant carries.
- `LExpr.CtorsIn` — every datatype value in a constant of an expression names such a
  constructor; `LExpr.ctorsIn` decides it. The evaluator-consistency condition of a model
  (`LFuncG.InterpConsistentEval`) constrains a concrete evaluator only on such arguments and
  results.
- `LFuncG.EvalKeepsCtorsIn` — the concrete evaluator of a function keeps `LExpr.CtorsIn` at every
  factory; `FactoryG.EvalKeepsCtorsIn` — the concrete evaluators of a factory keep it at the
  factory itself.
- `LConst.eqlIn` — the equality of two constants, deciding datatype values whose operators are
  such constructors by the disjointness and injectivity of constructors.

Their denotations are related in `Strata.DL.Lambda.Denote.LConstDataProps`.
-/

namespace Lambda

public section

variable {T : LExprParams}

/-- The result sort of an `n`-ary function sort: `s` without its first `n` argument sorts. A sort
    with fewer argument sorts is its own result. -/
@[expose] def LSort.dropArrows : Nat → LSort → LSort
  | n + 1, .tcons "arrow" [_, b] => dropArrows n b
  | _, s => s

/-- The sort `FactoryG.isGroundConstr` reads every type variable of a constructor's signature as,
    at the sort `s`: the first argument sort of `s`, or `bool` when `s` has none. -/
@[expose] def LSort.paramSort : LSort → LSort
  | .tcons _ (a :: _) => a
  | _ => .bool

/-- The sort a type names when every type variable in it is read as the sort `t`. -/
@[expose] def LMonoTy.sortAt (t : LSort) : LMonoTy → LSort
  | .ftvar _ => t
  | .bitvec n => .bitvec n
  | .tcons name args => .tcons name (map args)
where
  map : List LMonoTy → List LSort
  | [] => []
  | x :: xs => sortAt t x :: map xs

/-- Whether `n` names a constructor of `F` whose signature, with every type variable read as
    `s.paramSort` (`LMonoTy.sortAt`), is the ground signature `as → s`: its input types then name
    the sorts `as` and its output type names `s`. A monomorphic constructor is taken at its own
    signature. All the constructors taken at one sort `s` are thus instances under one valuation
    of the type variables, the one sending each to `s.paramSort`; a polymorphic constructor is
    taken only at the sorts whose type arguments are all that sort, such as every instance of a
    datatype with one type parameter. -/
@[expose] def FactoryG.isGroundConstr (F : Factory T) (n : String) (as : List LSort) (s : LSort) :
    Bool :=
  match F[n]? with
  | some f =>
    f.isConstr && decide (f.output.sortAt s.paramSort = s) &&
      decide (f.inputs.values.map (·.sortAt s.paramSort) = as)
  | none => false

mutual
/-- The expression a constant stands for, with metadata `md`: a datatype value is the application
    of its operator, annotated with its signature, to the expressions of its arguments; any other
    constant is itself. -/
@[expose] def LConst.toLExpr [Inhabited T.IDMeta] (md : T.Metadata) : LConst → LExprM T
  | .dataConst n as s ⟨es⟩ =>
    LConst.toLExprApp md
      (.op md ⟨n, default⟩ (some (LMonoTy.mkArrow' s.toMonoTy (as.map (·.toMonoTy))))) es
  | .intConst i => .const md (.intConst i)
  | .strConst c x => .const md (.strConst c x)
  | .rationalConst r => .const md (.rationalConst r)
  | .bitvecConst n b => .const md (.bitvecConst n b)
  | .boolConst b => .const md (.boolConst b)
  | .mapConst k v d es => .const md (.mapConst k v d es)
  | .sequenceConst a es => .const md (.sequenceConst a es)
/-- `f` applied to the expressions of the constants `es`, in order. -/
@[expose] def LConst.toLExprApp [Inhabited T.IDMeta] (md : T.Metadata) (f : LExprM T) :
    List LConst → LExprM T
  | [] => f
  | e :: r => LConst.toLExprApp md (.app md f (LConst.toLExpr md e)) r
end

/-- The datatype value the operator `n`, annotated with `ty`, applied to the constants `cs` stands
    for: when `ty` is the ground signature from the sorts of `cs` to a datatype sort `r`, at which
    `n` is a constructor of `F` (`FactoryG.isGroundConstr`), and the constants of `cs` are well
    typed. -/
@[expose] def LConst.dataOf? (F : Factory T) (n : String) (ty : LMonoTy) (cs : List LConst) :
    Option LConst :=
  match ty.toSort? with
  | some s =>
    let as := cs.map (·.sort)
    let r := s.dropArrows cs.length
    if decide (s = LSort.mkArrow r as) && F.isGroundConstr n as r && r.isDataSort &&
        LConst.wtArgs as cs then
      some (.dataConst n as r ⟨cs⟩)
    else none
  | none => none

/-- The constant an expression stands for (first component), and, for an application of an
    annotated operator to expressions that stand for constants, the operator's name, its
    annotation and those constants (second component). -/
@[expose] def LExpr.toConstAux {L : Type} (F : Factory T) :
    LExpr T.mono L → Option LConst × Option (String × LMonoTy × List LConst)
  | .const _ c => (some c, none)
  | .op _ o (some ty) => (LConst.dataOf? F o.name ty [], some (o.name, ty, []))
  | .app _ f a =>
    let sp := (toConstAux F f).2.bind fun p =>
      (toConstAux F a).1.map fun c => (p.1, p.2.1, p.2.2 ++ [c])
    (sp.bind fun p => LConst.dataOf? F p.1 p.2.1 p.2.2, sp)
  | _ => (none, none)

/-- The constant an expression stands for: a constant is itself, and a full application of a
    constructor of `F`, annotated at a ground signature, to expressions that stand for constants
    is the datatype value of that constructor and those constants (`LConst.dataOf?`). -/
@[expose] def LExpr.toConst? {L : Type} (F : Factory T) (e : LExpr T.mono L) : Option LConst :=
  (LExpr.toConstAux F e).1

mutual
/-- Whether every datatype value in a constant names a constructor of `F` at its ground signature
    (`FactoryG.isGroundConstr`). -/
@[expose] def LConst.ctorsIn (F : Factory T) : LConst → Bool
  | .intConst _ | .strConst _ _ | .rationalConst _ | .bitvecConst _ _ | .boolConst _ => true
  | .mapConst _ _ d ⟨es⟩ => d.ctorsIn F && LConst.ctorsInEntries F es
  | .sequenceConst _ ⟨es⟩ => LConst.ctorsInElems F es
  | .dataConst n as s ⟨es⟩ => F.isGroundConstr n as s && LConst.ctorsInElems F es
/-- `LConst.ctorsIn` for every key and value of map entries. -/
@[expose] def LConst.ctorsInEntries (F : Factory T) : List (LConst × LConst) → Bool
  | [] => true
  | (a, b) :: rest => a.ctorsIn F && b.ctorsIn F && LConst.ctorsInEntries F rest
/-- `LConst.ctorsIn` for every element of a list. -/
@[expose] def LConst.ctorsInElems (F : Factory T) : List LConst → Bool
  | [] => true
  | a :: rest => a.ctorsIn F && LConst.ctorsInElems F rest
end

mutual
/-- The type constructor names (`getTypeRefs`) in the sorts a constant carries: the key and value
    sorts of a map literal, the element sort of a sequence literal, the sort and argument sorts of
    a datatype value, and those of the constants inside it. -/
@[expose] def LConst.tyRefs : LConst → List String
  | .intConst _ | .strConst _ _ | .rationalConst _ | .bitvecConst _ _ | .boolConst _ => []
  | .mapConst k v d ⟨es⟩ =>
    getTypeRefs k.toMonoTy ++ getTypeRefs v.toMonoTy ++ d.tyRefs ++ LConst.tyRefsEntries es
  | .sequenceConst a ⟨es⟩ => getTypeRefs a.toMonoTy ++ LConst.tyRefsElems es
  | .dataConst _ as s ⟨es⟩ =>
    getTypeRefs s.toMonoTy ++ as.flatMap (fun a => getTypeRefs a.toMonoTy) ++
      LConst.tyRefsElems es
/-- `LConst.tyRefs` for every key and value of map entries. -/
@[expose] def LConst.tyRefsEntries : List (LConst × LConst) → List String
  | [] => []
  | (a, b) :: rest => a.tyRefs ++ b.tyRefs ++ LConst.tyRefsEntries rest
/-- `LConst.tyRefs` for every element of a list. -/
@[expose] def LConst.tyRefsElems : List LConst → List String
  | [] => []
  | a :: rest => a.tyRefs ++ LConst.tyRefsElems rest
end

mutual
/-- The equality of two constants of one sort, knowing the constructors of `F`: two datatype
    values whose operators are constructors of `F` at their ground signatures
    (`FactoryG.isGroundConstr`) are different when their constructors differ, and otherwise
    compare as their arguments (`LConst.eqlInArgs`). Any other two constants compare by
    `LConst.eql`: equal when they are equal, and different when they differ and are both
    `LConst.eqDecidable`. `none` when undecided. -/
@[expose] def LConst.eqlIn (F : Factory T) : LConst → LConst → Option Bool
  | .dataConst n₁ as₁ s₁ ⟨xs⟩, .dataConst n₂ as₂ s₂ ⟨ys⟩ =>
    if n₁ = n₂ ∧ as₁ = as₂ ∧ s₁ = s₂ ∧ xs = ys then some true
    else if F.isGroundConstr n₁ as₁ s₁ && F.isGroundConstr n₂ as₂ s₂ then
      if n₁ = n₂ then LConst.eqlInArgs F xs ys else some false
    else none
  | c₁, c₂ => LConst.eql c₁ c₂
/-- `LConst.eqlIn` of the arguments of two datatype values, position by position: different when
    two arguments are, equal when all are, and `none` otherwise. -/
@[expose] def LConst.eqlInArgs (F : Factory T) : List LConst → List LConst → Option Bool
  | x :: xs, y :: ys =>
    match LConst.eqlIn F x y, LConst.eqlInArgs F xs ys with
    | some false, _ | _, some false => some false
    | some true, some true => some true
    | _, _ => none
  | [], [] => some true
  | _, _ => none
end

/-! ### Expressions whose datatype values name constructors of a factory -/

section CtorsIn

/-- Every datatype value in a constant of `e` names a constructor of `F` at its ground signature
    (`LConst.ctorsIn`). -/
@[expose] def LExpr.CtorsIn {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] (F : Factory T) (e : LExpr T.mono L) : Prop :=
  ∀ c ∈ e.getConsts, c.ctorsIn F = true

/-- The decided form of `LExpr.CtorsIn`. -/
@[expose] def LExpr.ctorsIn {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] (F : Factory T) (e : LExpr T.mono L) : Bool :=
  e.getConsts.all (·.ctorsIn F)

/-- The concrete evaluator of `fn`, if any, keeps `LExpr.CtorsIn` at every factory `G`: on
    arguments whose datatype values name constructors of `G`, its result has the same property. -/
@[expose] def LFuncG.EvalKeepsCtorsIn (fn : LFunc T) : Prop :=
  ∀ (G : Factory T) ceval, fn.concreteEval = some ceval →
    ∀ md opTy args r, ceval md opTy args = some r →
      (∀ a ∈ args, LExpr.CtorsIn G a) → LExpr.CtorsIn G r

/-- Every concrete evaluator of `F` keeps `LExpr.CtorsIn` at `F` itself: on arguments whose
    datatype values name constructors of `F`, its result has the same property. -/
@[expose] def FactoryG.EvalKeepsCtorsIn [DecidableEq T.IDMeta] (F : @Factory T) : Prop :=
  ∀ (f : String), (hf : f ∈ F) → ∀ ceval md opTy args result, (F[f]).concreteEval = some ceval →
    .some result = ceval md opTy args → (∀ a ∈ args, LExpr.CtorsIn F a) →
      LExpr.CtorsIn F result

end CtorsIn

end -- public section

end Lambda
