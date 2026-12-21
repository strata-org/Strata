/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.FactoryWF
import all Strata.DL.Lambda.LTy
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.FactoryWF
import all Strata.Util.ListMap
import all Strata.Util.ListMapProps

/-! ## A Minimal Factory with Support for Unbounded Integer and Boolean Operations

See also `Strata.DL.Lambda.Factory`.

Key theorem: `LExpr.denoteStrOf_eraseMetadata`, that reading a string of any carrier ignores
metadata, which the `LambdaLeanType` instances of the string types other than SMT-LIB's
(`strOfLeanType`) are built on.
-/

---------------------------------------------------------------------

namespace Lambda
open Std (ToFormat Format format)
open LExpr LTy

public section

section IntBoolFactory

-- Inhabited T.IDMeta is needed for the arg_nodup proofs in WFLFunc.
variable {T : LExprParams} [Inhabited T.IDMeta]

open Strata.DL.Util (Func FuncWF FuncPrecondition TyIdentifier)

/--
A typeclass that bundles `mkConst` and `cevalTy` for a given
`(LMonoTy, ValTy)` pair, allowing eval combinators to infer them
automatically.
-/
class LambdaLeanType (ty : outParam LMonoTy) (ValTy : Type) where
  mkConst : ∀(T : LExprParams), T.Metadata → ValTy → LExprM T
  cevalTy : ∀(T : LExprParams), LExprM T → Option ValTy
  /-- `cevalTy` is metadata-insensitive: expressions with the same
      `eraseMetadata` yield the same result. -/
  cevalTy_eraseMetadata :
    ∀ (T : LExprParams) (e1 e2 : LExprM T),
      LExpr.eraseMetadata e1 = LExpr.eraseMetadata e2 →
      cevalTy T e1 = cevalTy T e2
  /-- `mkConst` after `eraseMetadata` is independent of the metadata argument. -/
  mkConst_eraseMetadata :
    ∀ (T : LExprParams) (md1 md2 : T.Metadata) (v : ValTy),
      LExpr.eraseMetadata (mkConst T md1 v) = LExpr.eraseMetadata (mkConst T md2 v)
  /-- `mkConst` produces closed expressions (no free variables). -/
  mkConst_closed :
    ∀ (T : LExprParams) (md : T.Metadata) (v : ValTy),
      LExpr.LExpr.getVars (mkConst T md v) = [] := by
    intro T md v; simp [LExpr.LExpr.getVars, LExpr.intConst, LExpr.boolConst, LExpr.strConst, LExpr.bitvecConst, LExpr.strConstOf, LExpr.const]
  /-- `cevalTy` reads the same value after substituting sorts for opaque types. -/
  cevalTy_substOpaque :
    ∀ (T : LExprParams) (σ : OpaqueTypeSubst) (e : LExprM T),
      cevalTy T (e.substOpaque σ) = cevalTy T e := by
    intro T σ e
    cases e <;> try rfl
    rename_i c; cases c <;> rfl
  /-- `mkConst` builds a constant with no sort to substitute. -/
  mkConst_substOpaque :
    ∀ (T : LExprParams) (σ : OpaqueTypeSubst) (md : T.Metadata) (v : ValTy),
      (mkConst T md v).substOpaque σ = mkConst T md v := by
    intro T σ md v; rfl
  /-- `cevalTy` reads the same value after renaming free variables. -/
  cevalTy_relabelFvars :
    ∀ (T : LExprParams) (ρ : Identifier T.IDMeta → Option LMonoTy → Identifier T.IDMeta)
      (e : LExprM T), cevalTy T (e.relabelFvars ρ) = cevalTy T e := by
    intro T ρ e
    cases e <;> rfl
  /-- `mkConst` builds a closed expression, which renaming leaves alone. -/
  mkConst_relabelFvars :
    ∀ (T : LExprParams) (ρ : Identifier T.IDMeta → Option LMonoTy → Identifier T.IDMeta)
      (md : T.Metadata) (v : ValTy), (mkConst T md v).relabelFvars ρ = mkConst T md v := by
    intro T ρ md v; rfl
  /-- `cevalTy` reads the same value after renaming operators: it reads only constants without
      datatype values. -/
  cevalTy_renameOps :
    ∀ (T : LExprParams) [Inhabited T.IDMeta]
      (g : Identifier T.IDMeta → Option LMonoTy → Identifier T.IDMeta)
      (e : LExprM T), cevalTy T (e.renameOps g) = cevalTy T e := by
    intro T _ g e
    cases e <;> try rfl
    rename_i c; cases c <;> rfl
  /-- `mkConst` builds a constant without datatype values, which renaming leaves alone. -/
  mkConst_renameOps :
    ∀ (T : LExprParams) [Inhabited T.IDMeta]
      (g : Identifier T.IDMeta → Option LMonoTy → Identifier T.IDMeta)
      (md : T.Metadata) (v : ValTy), (mkConst T md v).renameOps g = mkConst T md v := by
    intro T _ g md v; rfl

private theorem cevalTy_of_eraseMetadata_eq
    {T : LExprParams}
    (f : LExprM T → Option V)
    (hf_const : ∀ (m1 m2 : T.Metadata) (c : LConst), f (.const m1 c) = f (.const m2 c))
    (hf_non_const : ∀ e, (∀ m c, e ≠ .const m c) → f e = none)
    (e1 e2 : LExprM T)
    (h : LExpr.eraseMetadata e1 = LExpr.eraseMetadata e2) :
    f e1 = f e2 := by
  cases e1 <;> cases e2 <;>
    simp_all [LExpr.eraseMetadata, LExpr.replaceMetadata]
  next m1 _ m2 _ => exact hf_const m1 m2 _

instance : LambdaLeanType .int Int where
  mkConst T := @intConst T.mono (Identifier T.mono.base.IDMeta)
  cevalTy _ := LExpr.denoteInt
  cevalTy_eraseMetadata := by
    intro T e1 e2 h
    exact cevalTy_of_eraseMetadata_eq LExpr.denoteInt
      (by intro m1 m2 c; cases c <;> simp [LExpr.denoteInt])
      (by intro e he; cases e <;> simp_all [LExpr.denoteInt])
      e1 e2 h
  mkConst_eraseMetadata := by
    intro T md1 md2 v
    simp [LExpr.eraseMetadata, LExpr.replaceMetadata]

instance : LambdaLeanType .bool Bool where
  mkConst T := @boolConst T.mono (Identifier T.mono.base.IDMeta)
  cevalTy _ := LExpr.denoteBool
  cevalTy_eraseMetadata := by
    intro T e1 e2 h
    exact cevalTy_of_eraseMetadata_eq LExpr.denoteBool
      (by intro m1 m2 c; cases c <;> simp [LExpr.denoteBool])
      (by intro e he; cases e <;> simp_all [LExpr.denoteBool])
      e1 e2 h
  mkConst_eraseMetadata := by
    intro T md1 md2 v
    simp [LExpr.eraseMetadata, LExpr.replaceMetadata]

instance : LambdaLeanType .string Strata.SmtStr where
  mkConst T := @LExpr.strConst T.mono (Identifier T.mono.base.IDMeta)
  cevalTy _ := LExpr.denoteString
  cevalTy_eraseMetadata := by
    intro T e1 e2 h
    exact cevalTy_of_eraseMetadata_eq LExpr.denoteString
      (by intro m1 m2 k; cases k with | strConst d _ => cases d <;> rfl | _ => rfl)
      (by intro e he; cases e <;> simp_all [LExpr.denoteString])
      e1 e2 h
  mkConst_eraseMetadata := by
    intro T md1 md2 v
    simp [LExpr.eraseMetadata, LExpr.replaceMetadata]

/-- `denoteStrOf c` reads the same string from two expressions equal up to metadata. -/
theorem LExpr.denoteStrOf_eraseMetadata (c : Strata.Str.Carrier) (T : LExprParams)
    (e1 e2 : LExprM T) (h : LExpr.eraseMetadata e1 = LExpr.eraseMetadata e2) :
    LExpr.denoteStrOf c e1 = LExpr.denoteStrOf c e2 :=
  cevalTy_of_eraseMetadata_eq (LExpr.denoteStrOf c)
    (by intro m1 m2 k; cases k <;> simp [LExpr.denoteStrOf])
    (by intro e he; cases e <;> simp_all [LExpr.denoteStrOf])
    e1 e2 h

/-- The strings of carrier `c` as the Lean values of the type `LMonoTy.strOf c`. Only the
    carriers other than `smt` get an instance: SMT-LIB's strings have theirs at `.string`. -/
@[reducible, expose] def strOfLeanType (c : Strata.Str.Carrier) (ty : LMonoTy) :
    LambdaLeanType ty (Strata.Str.StrOf c) where
  mkConst _ m v := LExpr.strConstOf m c v
  cevalTy T := LExpr.denoteStrOf (T := T) c
  cevalTy_eraseMetadata T := LExpr.denoteStrOf_eraseMetadata c T
  mkConst_eraseMetadata := by
    intro T md1 md2 v
    simp [LExpr.eraseMetadata, LExpr.replaceMetadata]

instance : LambdaLeanType .cpString (Strata.Str.StrOf .codePoints) := strOfLeanType .codePoints _
instance : LambdaLeanType .u16String (Strata.Str.StrOf .units) := strOfLeanType .units _
instance : LambdaLeanType .u8String (Strata.Str.StrOf .bytes) := strOfLeanType .bytes _
instance : LambdaLeanType .u32String (Strata.Str.StrOf .units32) := strOfLeanType .units32 _

instance (n : Nat) : LambdaLeanType (.bitvec n) (BitVec n) where
  mkConst _ m v := LExpr.bitvecConst m n v
  cevalTy _ := LExpr.denoteBitVec n
  cevalTy_eraseMetadata := by
    intro T e1 e2 h
    exact cevalTy_of_eraseMetadata_eq (LExpr.denoteBitVec n)
      (by intro m1 m2 c; cases c <;> simp [LExpr.denoteBitVec])
      (by intro e he; cases e <;> simp_all [LExpr.denoteBitVec])
      e1 e2 h
  mkConst_eraseMetadata := by
    intro T md1 md2 v
    simp [LExpr.eraseMetadata, LExpr.replaceMetadata]

/-! ### Uneval combinators (no concrete evaluation)

These build well-formed `WFLFunc`s that have no `concreteEval` or `body`. -/

/-- General polymorphic unevaluated function with optional axioms, preconditions and
    attributes. Handles any arity and any number of type arguments. -/
@[inline]
def polyUneval (n : T.Identifier) (typeArgs : List String)
    (inputs : List (T.Identifier × LMonoTy)) (output : LMonoTy)
    (axioms : List (LExprM T) := [])
    (preconditions :
      List (FuncPrecondition (LExprM T) T.Metadata) := [])
    (attr : Array Strata.DL.Util.FuncAttr := #[])
    (h_nodup : List.Nodup (inputs.map (·.1.name)) := by first | decide | grind)
    (h_ta_nodup : List.Nodup typeArgs := by grind)
    (h_inputs : ∀ ty, ty ∈ ListMap.values inputs →
      ty.freeVars ⊆ typeArgs := by first | decide | grind)
    (h_output : output.freeVars ⊆ typeArgs
      := by first | decide | grind)
    (h_precond : ∀ p, p ∈ preconditions →
      (LExpr.freeVars p.expr).map (·.1.name) ⊆ inputs.map (·.1.name)
      := by first | decide | grind)
    (h_ta_no_gen : ∀ ta, ta ∈ typeArgs → ¬ (genTyPrefix.toList.isPrefixOf ta.toList = true)
      := by first | decide | grind) : WFLFunc T :=
  ⟨{ name := n, typeArgs := typeArgs, inputs := inputs, output := output,
     axioms := axioms, preconditions := preconditions, attr := attr }, {
    arg_nodup := h_nodup
    concreteEval_argmatch := by intro fn _ _ _ _ hfn; simp at hfn
    body_or_concreteEval := by simp
    constr_no_eval := by simp
    typeArgs_nodup := h_ta_nodup
    inputs_typevars_in_typeArgs := h_inputs
    output_typevars_in_typeArgs := h_output
    typeArgs_no_gen_prefix := h_ta_no_gen
    body_freevars := by intro b hb; simp at hb
    precond_freevars := h_precond
  }⟩

/-- Nullary unevaluated function (0 inputs). -/
@[inline]
def nullaryUneval (n : T.Identifier) (ty : LMonoTy)
    (hty : ty.freeVars = [] := by decide) : WFLFunc T :=
  polyUneval n [] [] ty
    (h_inputs := by intro _ h; simp [ListMap.values] at h)

/-- Unary unevaluated function with mixed input/output types. -/
@[inline]
def unaryFuncUneval (n : T.Identifier) (inTy outTy : LMonoTy)
    (hInTy : inTy.freeVars = [] := by decide)
    (hOutTy : outTy.freeVars = [] := by decide) : WFLFunc T :=
  polyUneval n [] [("x", inTy)] outTy
    (h_inputs := by
      intro ty hty; simp only [ListMap.values, List.mem_cons, List.not_mem_nil, or_false] at hty
      subst hty; simp [hInTy])


/-- Binary unevaluated function with heterogeneous input types. -/
@[inline]
def binaryFuncUneval (n : T.Identifier) (inTy1 inTy2 outTy : LMonoTy)
    (hInTy1 : inTy1.freeVars = [] := by decide)
    (hInTy2 : inTy2.freeVars = [] := by decide)
    (hOutTy : outTy.freeVars = [] := by decide) : WFLFunc T :=
  polyUneval n [] [("x", inTy1), ("y", inTy2)] outTy
    (h_inputs := by
      intro ty hty; simp only [ListMap.values, List.mem_cons, List.not_mem_nil, or_false] at hty
      rcases hty with rfl | rfl <;> simp [*])


/-- Ternary unevaluated function with mixed input types.
    First input has type `inTy1`; second and third share type `inTy2`. -/
@[inline]
def ternaryFuncUneval (n : T.Identifier) (inTy1 inTy2 outTy : LMonoTy)
    (hInTy1 : inTy1.freeVars = [] := by decide)
    (hInTy2 : inTy2.freeVars = [] := by decide)
    (hOutTy : outTy.freeVars = [] := by decide) : WFLFunc T :=
  polyUneval n [] [("x", inTy1), ("y", inTy2), ("z", inTy2)] outTy
    (h_inputs := by
      intro ty hty; simp only [ListMap.values, List.mem_cons, List.not_mem_nil, or_false, or_self] at hty
      rcases hty with rfl | rfl | rfl <;> simp [*])

/-! ### Eval combinators (with concrete evaluation)

These build well-formed `WFLFunc`s with a `concreteEval` for constant folding.
Types are resolved via `LambdaLeanType` instances. -/

/-! #### Parameter name constants

These are used by `unaryOp`/`binaryOp` for their input parameter names,
and must be referenced by any code constructing precondition expressions
(e.g., `Factory.lean` overflow check preconditions). -/

/-- Parameter name for unary operations. -/
def unaryParamName : String := "x"
/-- First parameter name for binary operations. -/
def binaryParam1Name : String := "x"
/-- Second parameter name for binary operations. -/
def binaryParam2Name : String := "y"

/-! #### Unary -/

/-- Unary operation with mixed input/output types, optional guard, and concrete evaluation.
    Types are resolved via `LambdaLeanType` instances. The guard is checked on the
    argument; `none` is returned if it fails, so the term is left to the solver. -/
@[inline]
def unaryOp (n : T.Identifier)
    {inTy outTy InValTy OutValTy} [ToString OutValTy]
    [hIn : LambdaLeanType inTy InValTy] [hOut : LambdaLeanType outTy OutValTy]
    (op : InValTy → OutValTy)
    (guard : InValTy → Bool := fun _ => true)
    (preconditions :
      List (FuncPrecondition (LExprM T) T.Metadata) := [])
    (hInTy : inTy.freeVars = [] := by decide)
    (hOutTy : outTy.freeVars = [] := by decide)
    (h_precond : ∀ p, p ∈ preconditions →
      (LExpr.freeVars p.expr).map (·.1.name) ⊆ [unaryParamName]
      := by simp [unaryParamName]) : WFLFunc T :=
  let mkConst := LambdaLeanType.mkConst (ValTy := OutValTy) T
  let cevalInTy := LambdaLeanType.cevalTy (ValTy := InValTy) T
  ⟨{ name := n,
     inputs := [(unaryParamName, inTy)],
     output := outTy,
     preconditions := preconditions,
     concreteEval := some (fun md _ args => match args with
       | [x] => match cevalInTy x with
         | some a => if guard a then .some (mkConst md (op a)) else .none
         | _ => .none
       | _ => none) }, {
    arg_nodup := by simp
    concreteEval_argmatch := by
      intro fn md _ args res hfn heval
      simp only [Option.some.injEq] at hfn; subst hfn
      match args with
      | [] | _ :: _ :: _ => simp at heval
      | [_] => rfl
    body_or_concreteEval := by simp
    typeArgs_nodup := by simp
    inputs_typevars_in_typeArgs := by
      intro ity hity; simp only [ListMap.values, List.mem_cons, List.not_mem_nil, or_false] at hity; subst hity; simp [hInTy]
    output_typevars_in_typeArgs := by simp [hOutTy]
    typeArgs_no_gen_prefix := by simp
    constr_no_eval := by simp
    concreteEval_freeVars := by
      intro ceval h md _ args res heval z hz
      simp only [Option.some.injEq] at h; subst h
      match args, heval with
      | [x], heval =>
        simp only [] at heval
        match hc : cevalInTy x with
        | none => simp [hc] at heval
        | some a =>
          simp only [hc] at heval
          split at heval
          · simp only [Option.some.injEq] at heval; subst heval
            rw [hOut.mkConst_closed] at hz; simp at hz
          · simp at heval
    concreteEval_eraseMetadata := by
      intro ceval h md1 md2 _ args1 args2 res1 hmap heval
      simp only [Option.some.injEq] at h; subst h
      match args1, heval with
      | [x1], heval =>
        have hlen : args2.length = 1 := by
          have := congrArg List.length hmap; simp at this; omega
        match args2, hlen with
        | [x2], _ =>
        simp only [List.map, List.cons.injEq, and_true] at hmap
        have hceq := hIn.cevalTy_eraseMetadata T x1 x2 hmap
        simp only [] at heval ⊢
        match hc1 : cevalInTy x1 with
        | none => simp [hc1] at heval
        | some a =>
          have hc2 : cevalInTy x2 = some a := by
            change LambdaLeanType.cevalTy T x2 = some a; rw [← hceq]; exact hc1
          simp only [hc2]
          simp only [hc1] at heval
          split at heval
          · rename_i hg
            simp only [Option.some.injEq] at heval; subst heval
            exact ⟨mkConst md2 (op a), by simp [hg], hOut.mkConst_eraseMetadata T md1 md2 (op a)⟩
          · simp at heval
    body_freevars := by intro b hb; simp at hb
    precond_freevars := by
      intro p hp
      exact h_precond p hp
  }⟩

/-! #### Binary -/

/-- Binary operation with mixed input/output types, optional guard,
    optional preconditions, and concrete evaluation. The guard is
    checked on the second argument; `none` is returned if it
    fails. -/
@[inline]
def binaryOp (n : T.Identifier)
    {inTy outTy InValTy OutValTy} [ToString OutValTy]
    [hIn : LambdaLeanType inTy InValTy]
    [hOut : LambdaLeanType outTy OutValTy]
    (op : InValTy → InValTy → OutValTy)
    (guard : InValTy → Bool := fun _ => true)
    (preconditions :
      List (FuncPrecondition (LExprM T) T.Metadata) := [])
    (hInTy : inTy.freeVars = [] := by decide)
    (hOutTy : outTy.freeVars = [] := by decide)
    (h_precond : ∀ p, p ∈ preconditions →
      (LExpr.freeVars p.expr).map (·.1.name) ⊆ [binaryParam1Name, binaryParam2Name]
      := by simp [binaryParam1Name, binaryParam2Name]) : WFLFunc T :=
  let mkConst := LambdaLeanType.mkConst (ValTy := OutValTy) T
  let cevalInTy := LambdaLeanType.cevalTy (ValTy := InValTy) T
  ⟨{ name := n,
     inputs := [(binaryParam1Name, inTy), (binaryParam2Name, inTy)],
     output := outTy,
     preconditions := preconditions,
     concreteEval := some (fun md _ args => match args with
       | [x, y] => match cevalInTy x, cevalInTy y with
         | some a, some b =>
           if guard b then mkConst md (op a b) else .none
         | _, _ => .none
       | _ => none) }, {
    arg_nodup := by simp [binaryParam1Name, binaryParam2Name]
    concreteEval_argmatch := by
      intro fn md _ args res hfn heval
      simp only [Option.some.injEq] at hfn; subst hfn
      match args with
      | [] | [_] | _ :: _ :: _ :: _ => simp at heval
      | [_, _] => rfl
    body_or_concreteEval := by simp
    typeArgs_nodup := by simp
    inputs_typevars_in_typeArgs := by
      intro ity hity; simp only [ListMap.values, List.mem_cons, List.not_mem_nil, or_false, or_self] at hity
      rcases hity with rfl | rfl <;> simp [hInTy]
    output_typevars_in_typeArgs := by simp [hOutTy]
    typeArgs_no_gen_prefix := by simp
    constr_no_eval := by simp
    concreteEval_freeVars := by
      intro ceval h md _ args res heval z hz
      simp only [Option.some.injEq] at h; subst h
      match args, heval with
      | [x, y], heval =>
        simp only [] at heval
        match hcx : cevalInTy x, hcy : cevalInTy y with
        | none, _ => simp [hcx] at heval
        | some a, none => simp [hcx, hcy] at heval
        | some a, some b =>
          simp only [hcx, hcy] at heval
          split at heval
          · simp only [Option.some.injEq] at heval; subst heval
            rw [hOut.mkConst_closed] at hz; simp at hz
          · simp at heval
    concreteEval_eraseMetadata := by
      intro ceval h md1 md2 _ args1 args2 res1 hmap heval
      simp only [Option.some.injEq] at h; subst h
      match args1, heval with
      | [x1, y1], heval =>
        have hlen : args2.length = 2 := by
          have := congrArg List.length hmap; simp at this; omega
        match args2, hlen with
        | [x2, y2], _ =>
          simp only [List.map, List.cons.injEq, and_true] at hmap
          obtain ⟨hxeq, hyeq⟩ := hmap
          have hcx := hIn.cevalTy_eraseMetadata T x1 x2 hxeq
          have hcy := hIn.cevalTy_eraseMetadata T y1 y2 hyeq
          simp only [] at heval ⊢
          match hcx1 : cevalInTy x1, hcy1 : cevalInTy y1 with
          | none, _ => simp [hcx1] at heval
          | some _, none => simp [hcy1] at heval
          | some a, some b =>
            have hcx2 : cevalInTy x2 = some a := by
              change LambdaLeanType.cevalTy T x2 = some a; rw [← hcx]; exact hcx1
            have hcy2 : cevalInTy y2 = some b := by
              change LambdaLeanType.cevalTy T y2 = some b; rw [← hcy]; exact hcy1
            simp only [hcx2, hcy2]
            simp only [hcx1, hcy1] at heval
            split at heval
            · rename_i hg
              simp only [Option.some.injEq] at heval; subst heval
              exact ⟨mkConst md2 (op a b), by simp [hg], hOut.mkConst_eraseMetadata T md1 md2 (op a b)⟩
            · simp at heval
    body_freevars := by intro b hb; simp at hb
    precond_freevars := h_precond
  }⟩

/-- A binary operator whose two inputs have different primitive types, such as
    `Str.At : string → int → string`; otherwise as `binaryOp`. The optional `guard` on the
    second argument blocks evaluation when it is false. -/
def heteroBinaryOp (n : T.Identifier)
    {inTy1 inTy2 outTy InValTy1 InValTy2 OutValTy} [ToString OutValTy]
    [hIn1 : LambdaLeanType inTy1 InValTy1]
    [hIn2 : LambdaLeanType inTy2 InValTy2]
    [hOut : LambdaLeanType outTy OutValTy]
    (op : InValTy1 → InValTy2 → OutValTy)
    (guard : InValTy2 → Bool := fun _ => true)
    (preconditions :
      List (FuncPrecondition (LExprM T) T.Metadata) := [])
    (hInTy1 : inTy1.freeVars = [] := by decide)
    (hInTy2 : inTy2.freeVars = [] := by decide)
    (hOutTy : outTy.freeVars = [] := by decide)
    (h_precond : ∀ p, p ∈ preconditions →
      (LExpr.freeVars p.expr).map (·.1.name) ⊆ [binaryParam1Name, binaryParam2Name]
      := by simp [binaryParam1Name, binaryParam2Name]) : WFLFunc T :=
  let mkConst := LambdaLeanType.mkConst (ValTy := OutValTy) T
  let cevalInTy1 := LambdaLeanType.cevalTy (ValTy := InValTy1) T
  let cevalInTy2 := LambdaLeanType.cevalTy (ValTy := InValTy2) T
  ⟨{ name := n,
     inputs := [(binaryParam1Name, inTy1), (binaryParam2Name, inTy2)],
     output := outTy,
     preconditions := preconditions,
     concreteEval := some (fun md _ args => match args with
       | [x, y] => match cevalInTy1 x, cevalInTy2 y with
         | some a, some b =>
           if guard b then mkConst md (op a b) else .none
         | _, _ => .none
       | _ => none) }, {
    arg_nodup := by simp [binaryParam1Name, binaryParam2Name]
    concreteEval_argmatch := by
      intro fn md _ args res hfn heval
      simp only [Option.some.injEq] at hfn; subst hfn
      match args with
      | [] | [_] | _ :: _ :: _ :: _ => simp at heval
      | [_, _] => rfl
    body_or_concreteEval := by simp
    typeArgs_nodup := by simp
    inputs_typevars_in_typeArgs := by
      intro ity hity; simp only [ListMap.values, List.mem_cons, List.not_mem_nil, or_false] at hity
      rcases hity with rfl | rfl
      · simp [hInTy1]
      · simp [hInTy2]
    output_typevars_in_typeArgs := by simp [hOutTy]
    typeArgs_no_gen_prefix := by simp
    constr_no_eval := by simp
    concreteEval_freeVars := by
      intro ceval h md _ args res heval z hz
      simp only [Option.some.injEq] at h; subst h
      match args, heval with
      | [x, y], heval =>
        simp only [] at heval
        match hcx : cevalInTy1 x, hcy : cevalInTy2 y with
        | none, _ => simp [hcx] at heval
        | some a, none => simp [hcx, hcy] at heval
        | some a, some b =>
          simp only [hcx, hcy] at heval
          split at heval
          · simp only [Option.some.injEq] at heval; subst heval
            rw [hOut.mkConst_closed] at hz; simp at hz
          · simp at heval
    concreteEval_eraseMetadata := by
      intro ceval h md1 md2 _ args1 args2 res1 hmap heval
      simp only [Option.some.injEq] at h; subst h
      match args1, heval with
      | [x1, y1], heval =>
        have hlen : args2.length = 2 := by
          have := congrArg List.length hmap; simp at this; omega
        match args2, hlen with
        | [x2, y2], _ =>
          simp only [List.map, List.cons.injEq, and_true] at hmap
          obtain ⟨hxeq, hyeq⟩ := hmap
          have hcx := hIn1.cevalTy_eraseMetadata T x1 x2 hxeq
          have hcy := hIn2.cevalTy_eraseMetadata T y1 y2 hyeq
          simp only [] at heval ⊢
          match hcx1 : cevalInTy1 x1, hcy1 : cevalInTy2 y1 with
          | none, _ => simp [hcx1] at heval
          | some _, none => simp [hcy1] at heval
          | some a, some b =>
            have hcx2 : cevalInTy1 x2 = some a := by
              change LambdaLeanType.cevalTy T x2 = some a; rw [← hcx]; exact hcx1
            have hcy2 : cevalInTy2 y2 = some b := by
              change LambdaLeanType.cevalTy T y2 = some b; rw [← hcy]; exact hcy1
            simp only [hcx2, hcy2]
            simp only [hcx1, hcy1] at heval
            split at heval
            · rename_i hg
              simp only [Option.some.injEq] at heval; subst heval
              exact ⟨mkConst md2 (op a b), by simp [hg], hOut.mkConst_eraseMetadata T md1 md2 (op a b)⟩
            · simp at heval
    body_freevars := by intro b hb; simp at hb
    precond_freevars := h_precond
  }⟩

/-- Third parameter name for ternary operations. -/
def ternaryParam3Name : String := "z"

/-- Ternary operation whose inputs may have different types, with concrete evaluation: the
    evaluator applies `op` to any three literals. -/
@[inline]
def ternaryOp (n : T.Identifier)
    {inTy1 inTy2 inTy3 outTy InValTy1 InValTy2 InValTy3 OutValTy} [ToString OutValTy]
    [hIn1 : LambdaLeanType inTy1 InValTy1] [hIn2 : LambdaLeanType inTy2 InValTy2]
    [hIn3 : LambdaLeanType inTy3 InValTy3] [hOut : LambdaLeanType outTy OutValTy]
    (op : InValTy1 → InValTy2 → InValTy3 → OutValTy)
    (hInTy1 : inTy1.freeVars = [] := by decide)
    (hInTy2 : inTy2.freeVars = [] := by decide)
    (hInTy3 : inTy3.freeVars = [] := by decide)
    (hOutTy : outTy.freeVars = [] := by decide)
    (names : String × String × String := (binaryParam1Name, binaryParam2Name, ternaryParam3Name))
    (hnames : [names.1, names.2.1, names.2.2].Nodup := by decide) : WFLFunc T :=
  let mkConst := LambdaLeanType.mkConst (ValTy := OutValTy) T
  let ceval1 := LambdaLeanType.cevalTy (ValTy := InValTy1) T
  let ceval2 := LambdaLeanType.cevalTy (ValTy := InValTy2) T
  let ceval3 := LambdaLeanType.cevalTy (ValTy := InValTy3) T
  ⟨{ name := n,
     inputs := [(names.1, inTy1), (names.2.1, inTy2), (names.2.2, inTy3)],
     output := outTy,
     concreteEval := some (fun md _ args => match args with
       | [x, y, w] => match ceval1 x, ceval2 y, ceval3 w with
         | some a, some b, some c => mkConst md (op a b c)
         | _, _, _ => .none
       | _ => none) }, {
    arg_nodup := by simpa using hnames
    concreteEval_argmatch := by
      intro fn md _ args res hfn heval
      simp only [Option.some.injEq] at hfn; subst hfn
      match args with
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at heval
      | [_, _, _] => rfl
    body_or_concreteEval := by simp
    typeArgs_nodup := by simp
    inputs_typevars_in_typeArgs := by
      intro ity hity; simp only [ListMap.values, List.mem_cons, List.not_mem_nil, or_false] at hity
      rcases hity with rfl | rfl | rfl <;> simp [hInTy1, hInTy2, hInTy3]
    output_typevars_in_typeArgs := by simp [hOutTy]
    typeArgs_no_gen_prefix := by simp
    constr_no_eval := by simp
    concreteEval_freeVars := by
      intro ceval h md _ args res heval z hz
      simp only [Option.some.injEq] at h; subst h
      match args, heval with
      | [x, y, w], heval =>
        simp only [] at heval
        match hcx : ceval1 x, hcy : ceval2 y, hcw : ceval3 w with
        | none, _, _ => simp [hcx] at heval
        | some a, none, _ => simp [hcx, hcy] at heval
        | some a, some b, none => simp [hcx, hcy, hcw] at heval
        | some a, some b, some c =>
          simp only [hcx, hcy, hcw, Option.some.injEq] at heval; subst heval
          rw [hOut.mkConst_closed] at hz; simp at hz
    concreteEval_eraseMetadata := by
      intro ceval h md1 md2 _ args1 args2 res1 hmap heval
      simp only [Option.some.injEq] at h; subst h
      match args1, heval with
      | [x1, y1, w1], heval =>
        have hlen : args2.length = 3 := by
          have := congrArg List.length hmap; simp at this; omega
        match args2, hlen with
        | [x2, y2, w2], _ =>
          simp only [List.map, List.cons.injEq, and_true] at hmap
          obtain ⟨hxeq, hyeq, hweq⟩ := hmap
          have hcx := hIn1.cevalTy_eraseMetadata T x1 x2 hxeq
          have hcy := hIn2.cevalTy_eraseMetadata T y1 y2 hyeq
          have hcw := hIn3.cevalTy_eraseMetadata T w1 w2 hweq
          simp only [] at heval ⊢
          match hcx1 : ceval1 x1, hcy1 : ceval2 y1, hcw1 : ceval3 w1 with
          | none, _, _ => simp [hcx1] at heval
          | some _, none, _ => simp [hcy1] at heval
          | some _, some _, none => simp [hcw1] at heval
          | some a, some b, some c =>
            have hcx2 : ceval1 x2 = some a := by
              change LambdaLeanType.cevalTy T x2 = some a; rw [← hcx]; exact hcx1
            have hcy2 : ceval2 y2 = some b := by
              change LambdaLeanType.cevalTy T y2 = some b; rw [← hcy]; exact hcy1
            have hcw2 : ceval3 w2 = some c := by
              change LambdaLeanType.cevalTy T w2 = some c; rw [← hcw]; exact hcw1
            simp only [hcx2, hcy2, hcw2]
            simp only [hcx1, hcy1, hcw1, Option.some.injEq] at heval; subst heval
            exact ⟨mkConst md2 (op a b c), rfl, hOut.mkConst_eraseMetadata T md1 md2 (op a b c)⟩
    body_freevars := by intro b hb; simp at hb
    precond_freevars := by intro p hp; simp at hp
  }⟩

/-! ### Integer Arithmetic Operations -/

def intAddFunc : WFLFunc T :=
  binaryOp "Int.Add" Int.add

def intSubFunc : WFLFunc T :=
  binaryOp "Int.Sub" Int.sub

def intMulFunc : WFLFunc T :=
  binaryOp "Int.Mul" Int.mul

def intDivFunc : WFLFunc T :=
  binaryOp (InValTy := Int) "Int.Div" (· / ·) (· != 0)

def intModFunc : WFLFunc T :=
  binaryOp (InValTy := Int) "Int.Mod" (· % ·) (· != 0)

def intDivTFunc : WFLFunc T :=
  binaryOp (InValTy := Int) "Int.DivT" Int.tdiv (· != 0)

def intModTFunc : WFLFunc T :=
  binaryOp (InValTy := Int) "Int.ModT" Int.tmod (· != 0)

def intNegFunc : WFLFunc T :=
  unaryOp "Int.Neg" Int.neg

def intLtFunc : WFLFunc T :=
  binaryOp (InValTy := Int) (OutValTy := Bool) "Int.Lt" (· < ·)

def intLeFunc : WFLFunc T :=
  binaryOp (InValTy := Int) (OutValTy := Bool) "Int.Le" (· ≤ ·)

def intGtFunc : WFLFunc T :=
  binaryOp (InValTy := Int) (OutValTy := Bool) "Int.Gt" (· > ·)

def intGeFunc : WFLFunc T :=
  binaryOp (InValTy := Int) (OutValTy := Bool) "Int.Ge" (· ≥ ·)

/-! ### Boolean Operations -/

/-- A Boolean connective that the evaluator also folds when only its first operand is known.
    `absorb` is the first-operand value that decides the result on its own, as `decided`
    (`false` for `and`, `true` for `or` and implies); with the other first-operand value the
    result is the second operand, whatever it is, since `true && y`, `false || y` and
    `true → y` are all `y`. The `shortCircuit` attribute makes the evaluator call
    `concreteEval` once the first operand is a value, before it evaluates the second
    operand, and then evaluate only what `concreteEval` returns.

    Dropping the second operand is sound even when it is ill-defined (say, a partial
    function applied outside its domain): functions denote total functions, so such an
    operand still has some Boolean value, and `false && y = false` holds for all of them. -/
def shortCircuitOp (n : T.Identifier) (absorb decided : Bool) : WFLFunc T :=
  let mkConst := LambdaLeanType.mkConst (ValTy := Bool) T
  let cevalB := LambdaLeanType.cevalTy (ValTy := Bool) T
  ⟨{ name := n,
     inputs := [(binaryParam1Name, .bool), (binaryParam2Name, .bool)],
     output := .bool,
     attr := #[.shortCircuit],
     concreteEval := some (fun md _ args => match args with
       | [x, y] => match cevalB x with
         | some a => if a == absorb then some (mkConst md decided) else some y
         | none => none
       | _ => none) }, {
    arg_nodup := by simp [binaryParam1Name, binaryParam2Name]
    concreteEval_argmatch := by
      intro fn md _ args res hfn heval
      simp only [beq_iff_eq, Option.some.injEq] at hfn; subst hfn
      match args with
      | [] | [_] | _ :: _ :: _ :: _ => simp at heval
      | [_, _] => rfl
    body_or_concreteEval := by simp
    typeArgs_nodup := by simp
    inputs_typevars_in_typeArgs := by
      intro ity hity; simp only [ListMap.values, List.mem_cons, List.not_mem_nil, or_false, or_self] at hity
      rcases hity with rfl | rfl <;> simp [LMonoTy.freeVars, LMonoTys.freeVars]
    output_typevars_in_typeArgs := by simp [LMonoTy.freeVars, LMonoTys.freeVars]
    typeArgs_no_gen_prefix := by simp
    constr_no_eval := by simp
    concreteEval_freeVars := by
      intro ceval h md _ args res heval z hz
      simp only [beq_iff_eq, Option.some.injEq] at h; subst h
      match args, heval with
      | [x, y], heval =>
        simp only [] at heval
        match hcx : cevalB x with
        | none => simp [hcx] at heval
        | some a =>
          simp only [hcx] at heval
          split at heval
          · simp only [Option.some.injEq] at heval; subst heval
            rw [LambdaLeanType.mkConst_closed] at hz; simp at hz
          · simp only [Option.some.injEq] at heval; subst heval
            exact ⟨y, by simp, hz⟩
    concreteEval_eraseMetadata := by
      intro ceval h md1 md2 _ args1 args2 res1 hmap heval
      simp only [beq_iff_eq, Option.some.injEq] at h; subst h
      match args1, heval with
      | [x1, y1], heval =>
        have hlen : args2.length = 2 := by
          have := congrArg List.length hmap; simp at this; omega
        match args2, hlen with
        | [x2, y2], _ =>
          simp only [List.map, List.cons.injEq, and_true] at hmap
          obtain ⟨hxeq, hyeq⟩ := hmap
          have hcx := LambdaLeanType.cevalTy_eraseMetadata (ValTy := Bool) T x1 x2 hxeq
          simp only [] at heval ⊢
          match hcx1 : cevalB x1 with
          | none => simp [hcx1] at heval
          | some a =>
            have hcx2 : cevalB x2 = some a := by
              change LambdaLeanType.cevalTy T x2 = some a; rw [← hcx]; exact hcx1
            simp only [hcx2]
            simp only [hcx1] at heval
            split at heval
            · rename_i hg
              simp only [Option.some.injEq] at heval; subst heval
              exact ⟨mkConst md2 decided, by simp [hg],
                LambdaLeanType.mkConst_eraseMetadata T md1 md2 decided⟩
            · rename_i hg
              simp only [Option.some.injEq] at heval; subst heval
              exact ⟨y2, by simp [hg], hyeq⟩
    body_freevars := by intro b hb; simp at hb
    precond_freevars := by intro p hp; simp at hp
    shortCircuit_substFvars := by
      intro _ ceval h _ md _ a rest sm
      simp only [beq_iff_eq, Option.some.injEq] at h; subst h
      match rest with
      | [] | _ :: _ :: _ => simp
      | [y] =>
        simp only [List.map_cons, List.map_nil]
        generalize cevalB a = c
        cases c with
        | none => rfl
        | some b =>
          simp only
          split
          · simp [mkConst, LambdaLeanType.mkConst, LExpr.substFvars, LExpr.boolConst,
              ]
          · rfl
  }⟩

def boolAndFunc : WFLFunc T :=
  shortCircuitOp "Bool.And" false false

def boolOrFunc : WFLFunc T :=
  shortCircuitOp "Bool.Or" true true

def boolImpliesFunc : WFLFunc T :=
  shortCircuitOp "Bool.Implies" false true

def boolEquivFunc : WFLFunc T :=
  binaryOp (InValTy := Bool) "Bool.Equiv" (· == ·)

def boolNotFunc : WFLFunc T :=
  unaryOp "Bool.Not" Bool.not

def wrapImplications [Inhabited T.Metadata]
    (implications : List (T.Metadata × LExprM T))
    (ob : LExprM T) : LExprM T :=
  implications.foldr (fun (md, lhs) acc =>
    .app md (.app md (@boolImpliesFunc T).opExpr lhs) acc) ob

/-- The condition under which the second operand of a call of the operator `opName` to `lhs`
    and a second operand is evaluated, when `opName` is a short-circuit connective: `lhs` for
    `&&` and `==>`, its negation (with metadata `md`) for `||`. `none` for every other operator.
    The obligations of an operand are stated under this condition. -/
def shortCircuitGuard [DecidableEq T.IDMeta] [Inhabited T.Metadata] (md : T.Metadata)
    (opName : T.Identifier) (lhs : LExprM T) : Option (LExprM T) :=
  if opName == (@boolAndFunc T).name || opName == (@boolImpliesFunc T).name then some lhs
  else if opName == (@boolOrFunc T).name then some (.app md (@boolNotFunc T).opExpr lhs)
  else none

/-! ### Safe (preconditioned) operations -/

section

variable [Inhabited T.mono.base.Metadata]

private def yNeZeroPrecond :
    FuncPrecondition (LExprM T) T.Metadata :=
  let yVar : LExprM T := .read default "y" (some .int)
  let zero : LExprM T := .intConst default 0
  ⟨.app default boolNotFunc.func.opExpr
      (.eq default yVar zero), default⟩

@[simp]
private theorem yNeZeroPrecond_freeVars :
    (yNeZeroPrecond (T := T)).expr.freeVars = [(⟨"y", default⟩, some LMonoTy.int)] := by
  simp [yNeZeroPrecond, LExpr.intConst,
    LFuncG.opExpr, LFuncDefined.opExpr, boolNotFunc, unaryOp]

def intSafeDivFunc : WFLFunc T :=
  binaryOp (InValTy := Int) "Int.SafeDiv" (· / ·) (· != 0)
    (preconditions := [yNeZeroPrecond])

def intSafeModFunc : WFLFunc T :=
  binaryOp (InValTy := Int) "Int.SafeMod" (· % ·) (· != 0)
    (preconditions := [yNeZeroPrecond])

def intSafeDivTFunc : WFLFunc T :=
  binaryOp (InValTy := Int) "Int.SafeDivT" Int.tdiv (· != 0)
    (preconditions := [yNeZeroPrecond])

def intSafeModTFunc : WFLFunc T :=
  binaryOp (InValTy := Int) "Int.SafeModT" Int.tmod (· != 0)
    (preconditions := [yNeZeroPrecond])

end

def IntBoolFactory [Inhabited T.mono.base.Metadata] : Factory T :=
  .ofArray <| (#[
    intAddFunc,
    intSubFunc,
    intMulFunc,
    intDivFunc,
    intSafeDivFunc,
    intModFunc,
    intSafeModFunc,
    intDivTFunc,
    intSafeDivTFunc,
    intModTFunc,
    intSafeModTFunc,
    intNegFunc,
    intLtFunc,
    intLeFunc,
    intGtFunc,
    intGeFunc,

    boolAndFunc,
    boolOrFunc,
    boolImpliesFunc,
    boolEquivFunc,
    boolNotFunc,
  ] : Array (WFLFunc T)).map (·.func)

end IntBoolFactory

end -- public section

---------------------------------------------------------------------
