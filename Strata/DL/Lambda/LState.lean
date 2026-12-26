/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.Pipeline.Messages

public import Strata.DL.Lambda.Factory
public import Strata.DL.Lambda.Scopes
import all Strata.DL.Lambda.LExpr
import Strata.Util.Name
public import Std.Data.HashMap.Basic

/-! ## State for (Partial) Evaluation of Lambda Expressions

See `Strata.DL.Lambda.LExprEval` for the partial evaluator.
-/

namespace Lambda
open Strata
open Std (ToFormat Format format)

public section

variable {T : LExprParams} [Inhabited T.Metadata] [BEq T.Metadata] [DecidableEq T.IDMeta] [BEq T.IDMeta] [ToFormat T.IDMeta] [ToFormat (LFunc T)] [ToFormat (Scopes T)] [Inhabited (LExprM T)]
---------------------------------------------------------------------

/-- The names in use (reserved or generated), and for each base name the suffix after that
    of the last name generated with it. -/
structure NameSupply where
  usedNames : Std.HashSet String := {}
  nextSuffix : Std.HashMap String Nat := {}

/-- A name not in `usedNames`, with the base name of `x`. The search starts at `x`'s own
    suffix or at the suffix after that of the last name generated with the same base name,
    whichever is larger, so generating many names with one base name does not try the earlier ones
    again. -/
def NameSupply.fresh (x : String) (s : NameSupply) : String × NameSupply :=
  let (base, startSuffix) := Strata.Name.breakDisambiguated x
  let startSuffix := max startSuffix (s.nextSuffix.getD base 1)
  let new_var := Strata.Name.findUnique base startSuffix s.usedNames
  let (_, next) := Strata.Name.breakDisambiguated new_var
  (new_var, { usedNames := s.usedNames.insert new_var,
              nextSuffix := s.nextSuffix.insert base next })

/-
Configuration for symbolic execution: the supply of generated names, a `fuel` argument
for the evaluation function, and the factory functions.
-/
structure EvalConfig (T : LExprParams) where
  factory : @Factory T
  fuel : Nat := 200
  names : NameSupply := {}

instance : ToFormat (EvalConfig T) where
  format c :=
    f!"Eval Depth: {(repr c.fuel)}" ++ Format.line ++
    f!"Factory Functions:" ++ Format.line ++
    Std.Format.joinSep c.factory.toArray.toList f!"{Format.line}"

def EvalConfig.init : EvalConfig T :=
  { factory := @FactoryG.default T _,
    fuel := 200 }

/-- A name not used so far, with the base name of `x` (`NameSupply.fresh`). -/
def EvalConfig.genSym (x : String) (c : EvalConfig T) : String × EvalConfig T :=
  let (new_var, names) := c.names.fresh x
  (new_var, { c with names })

---------------------------------------------------------------------

/-- The Lambda evaluation state. -/
structure LState (T : LExprParams) where
  config : EvalConfig T
  state : Scopes T

-- scoped notation (name := lstate) "Σ" => LState

def LState.init : LState T :=
  { state := [],
    config := EvalConfig.init }

/-- An empty `LState` -/
instance : EmptyCollection (LState T) where
  emptyCollection := LState.init

instance : Inhabited (LState T) where
  default := LState.init

instance : ToFormat (LState T) where
  format s :=
    let { state, config }  := s
    format f!"State:{Format.line}{state}{Format.line}{Format.line}\
              Evaluation Config:{Format.line}{config}{Format.line}\
              {Format.line}"

/--
Update the factory of `σ` with `f`, taking it out of `σ` first, so that `f` holds the only
reference and extends it in place. While `σ` still holds it, every update would copy it.
-/
@[inline] def LState.updateFactoryM (σ : LState T) (f : Factory T → Except Message (Factory T)) :
    Except Message (LState T) := do
  let oldF := σ.config.factory
  let σ := { σ with config := { σ.config with factory := default } }
  let F ← f oldF
  .ok { σ with config := { σ.config with factory := F } }

/--
Add function `func` to the existing factory of functions in `σ`. Redefinitions
are not allowed.
-/
def LState.addFactoryFunc (σ : LState T) (func : (LFunc T)) : Except Message (LState T) :=
  σ.updateFactoryM (·.tryPush func)

/--
Append `Factory f` to the existing factory of functions in `σ`, checking for
redefinitions.
-/
def LState.addFactory (σ : (LState T)) (F : @Factory T) : Except Message (LState T) :=
  σ.updateFactoryM (·.addFactory F)

/--
Replace the `factory` field of σ with F.
-/
def LState.setFactory (σ : (LState IDMeta)) (F : @Factory IDMeta)
    : (LState IDMeta) :=
  { σ with config := { σ.config with factory := F } }

/--
Get all the known variables from the scopes in state `σ`.
-/
def LState.knownVars (σ : LState T) : List T.Identifier :=
  go σ.state []
  where go (s : Scopes T) (acc : List T.Identifier) :=
  match s with
  | [] => acc
  | m :: rest => go rest (acc ++ m.keys)

/--
Generate a fresh (internal) identifier with the base name
`x`, reusing the bare name when possible and adding `@N` suffixes
only when disambiguation is needed.
-/
def LState.genVar {IDMeta} [Inhabited IDMeta] [DecidableEq IDMeta] (x : String) (σ : LState ⟨Unit, IDMeta⟩) : String × LState ⟨Unit, IDMeta⟩ :=
  let (new_var, config) := σ.config.genSym x
  let σ := { σ with config := config }
  let known_vars := LState.knownVars σ
  let new_var := ⟨ new_var, Inhabited.default  ⟩
  if new_var ∈ known_vars then
    panic s!"[LState.genVar] Generated variable {new_var} is not fresh!\n\
             Known variables: {known_vars}"
  else
    (new_var.name, σ)

/--
Generate fresh identifiers, each with the base name in `xs`.
-/
def LState.genVars (xs : List String) (σ : (LState ⟨Unit, Unit⟩)) : (List String × (LState ⟨Unit, Unit⟩)) :=
  let (vars, σ') := go xs σ []
  (vars.reverse, σ')
  where go (xs : List String) (σ : LState ⟨Unit, Unit⟩) (acc : List String) :=
    match xs with
    | [] => (acc, σ)
    | x :: rest =>
      let (x', σ) := LState.genVar x σ
      go rest σ (x' :: acc)

instance : ToFormat (T.Identifier × LState T) where
  format im :=
    f!"New Variable: {im.fst}{Format.line}\
       {im.snd}"

---------------------------------------------------------------------

/--
A free variable -> expression mapping.
Compatible with `Imperative.SemanticStore` from `Strata.DL.Imperative.CmdSemantics`.
-/
abbrev Env (T : LExprParams) := T.Identifier → Option (LExprM T)

/-- `env₁` holds a subset of the bindings of `env₂`. -/
def Env.Sub {T : LExprParams} (env₁ env₂ : Env T) : Prop :=
  ∀ x v, env₁ x = some v → env₂ x = some v

instance : CoeFun (Env T) (fun _ => T.Identifier → Option (LExprM T)) where
  coe f := f

def Env.mk (f : T.Identifier → Option (LExprM T)) : Env T := f

def Scopes.toEnv (s : Scopes T) : Env T :=
  Env.mk (fun t => (s.find? t).map (·.snd))

/-- A state `S` that gives a location of `L` its value as an expression, from the values of the
children it contains. Core's variable environments instantiate it with locations that are
variables and no children. -/
class LocEnv (T : LExprParams) (L : Type) (S : Type) [LocShape T.mono L T.IDMeta] where
  /-- The value a state gives a location with the given children, if it defines one. -/
  read : S → L → List (LExpr T.mono L) → Option (LExpr T.mono L)

/-- An environment gives a variable its value and ignores children. -/
instance Env.instLocEnv {T : LExprParams} :
    LocEnv T (no_index (Identifier T.IDMeta)) (no_index (Env T)) where
  read env l _ := env l

/--
Substitute `.read`s in `e` by looking up their values in `env`.
The replacement expressions must be closed (no dangling bvars).
-/
def LExpr.substFvarsFromEnv {T : LExprParams} {L S : Type} [LocShape T.mono L T.IDMeta]
    [LawfulLocShape T.mono L T.IDMeta] [LocEnv T L S] (env : S) (e : LExpr T.mono L) :
    LExpr T.mono L :=
  match e with
  | .const _ _ => e | .bvar _ _ => e | .op _ _ _ => e
  | .read m l ty =>
    let l' := LocShape.mapChildren (T := T.mono) (I := T.IDMeta) l
      (fun c hc => have := LExpr.rank_lt_read m l ty ⟨c, hc⟩; substFvarsFromEnv env c)
    match LocEnv.read env l' (LocShape.children (T := T.mono) (I := T.IDMeta) l') with
    | some to => replaceMetadata1 m to
    | none => .read m l' ty
  | .abs m nm ty e' => .abs m nm ty (substFvarsFromEnv env e')
  | .quant m qk nm ty tr' e' => .quant m qk nm ty (substFvarsFromEnv env tr') (substFvarsFromEnv env e')
  | .app m fn e' => .app m (substFvarsFromEnv env fn) (substFvarsFromEnv env e')
  | .ite m c t e' => .ite m (substFvarsFromEnv env c) (substFvarsFromEnv env t) (substFvarsFromEnv env e')
  | .eq m e1 e2 => .eq m (substFvarsFromEnv env e1) (substFvarsFromEnv env e2)
termination_by LExpr.rank (I := T.IDMeta) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)


section SubstFvarsFromEnvEqns
variable {T : LExprParams} {L S : Type} [LocShape T.mono L T.IDMeta] [LawfulLocShape T.mono L T.IDMeta]
  [LocEnv T L S]

@[simp] theorem LExpr.substFvarsFromEnv_const (env : S) (m : T.Metadata) (c : LConst) :
    LExpr.substFvarsFromEnv env (.const m c : LExpr T.mono L) = .const m c := by
  rw [LExpr.substFvarsFromEnv]

@[simp] theorem LExpr.substFvarsFromEnv_op (env : S) (m : T.Metadata) (o : Identifier T.IDMeta)
    (ty : Option LMonoTy) : LExpr.substFvarsFromEnv env (.op m o ty : LExpr T.mono L) = .op m o ty := by
  rw [LExpr.substFvarsFromEnv]

@[simp] theorem LExpr.substFvarsFromEnv_bvar (env : S) (m : T.Metadata) (i : Nat) :
    LExpr.substFvarsFromEnv env (.bvar m i : LExpr T.mono L) = .bvar m i := by
  rw [LExpr.substFvarsFromEnv]

@[simp] theorem LExpr.substFvarsFromEnv_abs (env : S) (m : T.Metadata) (nm : String)
    (ty : Option LMonoTy) (e : LExpr T.mono L) :
    LExpr.substFvarsFromEnv env (.abs m nm ty e) = .abs m nm ty (LExpr.substFvarsFromEnv env e) := by
  rw [LExpr.substFvarsFromEnv]

@[simp] theorem LExpr.substFvarsFromEnv_quant (env : S) (m : T.Metadata) (qk : QuantifierKind)
    (nm : String) (ty : Option LMonoTy) (tr e : LExpr T.mono L) :
    LExpr.substFvarsFromEnv env (.quant m qk nm ty tr e) =
      .quant m qk nm ty (LExpr.substFvarsFromEnv env tr) (LExpr.substFvarsFromEnv env e) := by
  rw [LExpr.substFvarsFromEnv]

@[simp] theorem LExpr.substFvarsFromEnv_app (env : S) (m : T.Metadata) (f e : LExpr T.mono L) :
    LExpr.substFvarsFromEnv env (.app m f e) =
      .app m (LExpr.substFvarsFromEnv env f) (LExpr.substFvarsFromEnv env e) := by
  rw [LExpr.substFvarsFromEnv]

@[simp] theorem LExpr.substFvarsFromEnv_ite (env : S) (m : T.Metadata) (c t e : LExpr T.mono L) :
    LExpr.substFvarsFromEnv env (.ite m c t e) =
      .ite m (LExpr.substFvarsFromEnv env c) (LExpr.substFvarsFromEnv env t)
        (LExpr.substFvarsFromEnv env e) := by
  rw [LExpr.substFvarsFromEnv]

@[simp] theorem LExpr.substFvarsFromEnv_eq (env : S) (m : T.Metadata) (a b : LExpr T.mono L) :
    LExpr.substFvarsFromEnv env (.eq m a b) =
      .eq m (LExpr.substFvarsFromEnv env a) (LExpr.substFvarsFromEnv env b) := by
  rw [LExpr.substFvarsFromEnv]

end SubstFvarsFromEnvEqns

/-- On a variable, the substitution looks the variable up in the environment. -/
@[simp] theorem LExpr.substFvarsFromEnv_read_identifier {T : LExprParams} (env : Env T)
    (m : T.Metadata) (x : Identifier T.IDMeta) (ty : Option LMonoTy) :
    LExpr.substFvarsFromEnv env (.read m x ty : LExprM T) =
      match env x with | some to => replaceMetadata1 m to | none => .read m x ty := by
  rw [LExpr.substFvarsFromEnv]
  simp only [LocShape.mapChildren_identifier, LocShape.children_identifier, LocEnv.read]
  cases env x <;> simp

end -- public section
end Lambda
