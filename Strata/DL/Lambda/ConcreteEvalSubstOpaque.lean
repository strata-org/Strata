/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.LExpr
public import Strata.DL.Lambda.Denote.LExprDenote
public import Strata.DL.Lambda.Factory

/-!
## Evaluators and interpretations under opaque-type substitution

The syntactic substitution `substOpaque σ` of sorts for opaque types, and `LExpr.relabelFvars`,
are defined with their types (`LSort.lean`, `LExpr.lean`). This file states what concrete
evaluators must satisfy under them, and reads interpretations through a substitution.

`OpaqueTypeSubst.AvoidsBuiltins σ` says `σ` maps no built-in type such as `int` or `bool`.
Concrete evaluators commute with such a substitution up to `LExpr.DenotesAs`
(`LFunc.ConcreteEvalNatural`): `e₁.DenotesAs e₂` says that `e₁` has every type `e₂` has, closed,
with the same denotation in every interpretation. They commute with renaming free variables
(`LFunc.ConcreteEvalRenames`), and with renaming operators by a renaming that keeps the names the
evaluators compare (`LFunc.ConcreteEvalRenamesOps`; for every function of a factory,
`Factory.ConcreteEvalRenamesOps`).
-/

namespace Lambda

public section

/-- `e₁` has every type the closed expression `e₂` has, with the same denotation in every
    interpretation. A substitution need not be injective, so an evaluator may return a
    different expression for the substituted arguments than the substituted result, with the
    same meaning: a map literal without an entry the substitution made shadowed, say. -/
@[expose] def LExpr.DenotesAs {T : LExprParams} (e₁ e₂ : LExpr T.mono) : Prop :=
  ∀ τ (h₂ : LExpr.HasTypeA [] e₂ τ), ∃ h₁ : LExpr.HasTypeA [] e₁ τ,
    ∀ (tc : TyConstrInterp) (op : OpInterp tc) (fv : FreeVarVal T tc) (vt : TyVarVal),
      LExpr.denote tc op fv vt .nil e₁ τ h₁ = LExpr.denote tc op fv vt .nil e₂ τ h₂

/-- `σ` leaves alone the signature of `f`: its output type and each of its input types. -/
@[expose] def LFunc.SigFixedBy {T : LExprParams} (σ : OpaqueTypeSubst) (f : LFunc T) : Prop :=
  ∀ ty ∈ f.output :: f.inputs.values, ty.substOpaque σ = ty

/-- `concreteEval` commutes with substituting sorts for opaque types
    (`LExpr.substOpaque`): for the substituted arguments at the substituted operator type it
    gives a result that denotes as the substituted result (`LExpr.DenotesAs`), for a call at
    an instance of the function's type with arguments of its input types, when the
    substitution maps no built-in type, leaves the function's signature alone and keeps a
    datatype sort for every constant of the arguments.

    This is a separate predicate, not a field of `LFuncWF`: evaluators that compare types or
    literals syntactically against fixed data (the counterexample probes, say) do not have
    it. -/
@[expose] def LFunc.ConcreteEvalNatural {T : LExprParams} (f : LFunc T) : Prop :=
  ∀ ceval, f.concreteEval = some ceval →
    ∀ (σ : OpaqueTypeSubst), σ.AvoidsBuiltins →
    f.SigFixedBy σ →
    ∀ md opTy (args : List (LExpr T.mono)) res,
      (∃ S, opTy = some (f.instTy S) ∧
        List.Rel₂ (LExpr.HasTypeA []) args ((f.inputs.map Prod.snd).map (LMonoTy.subst S))) →
      (∀ a ∈ args, ∀ c ∈ LExpr.getConsts a, c.dataSortsKept σ = true) →
      ceval md opTy args = some res →
      ∃ res', ceval md (opTy.map (LMonoTy.substOpaque σ)) (args.map (LExpr.substOpaque σ)) =
        some res' ∧ res'.DenotesAs (res.substOpaque σ)

/-! ### Renaming free variables -/

/-- `concreteEval` commutes with renaming free variables (`LExpr.relabelFvars`): on renamed
    arguments it gives the renamed result. Evaluators read literals and copy subterms of their
    arguments, so they do not depend on the names of free variables. -/
@[expose] def LFunc.ConcreteEvalRenames {T : LExprParams} (f : LFunc T) : Prop :=
  ∀ ceval, f.concreteEval = some ceval →
    ∀ (ρ : Identifier T.IDMeta → Option LMonoTy → Identifier T.IDMeta) md opTy
      (args : List (LExpr T.mono)) res,
      ceval md opTy args = some res →
      ceval md opTy (args.map (LExpr.relabelFvars ρ)) = some (res.relabelFvars ρ)

/-! ### Renaming operators -/

/-- `concreteEval` commutes with renaming operators: for every renaming `g` that leaves alone
    each operator whose name `keep` admits, the evaluator gives the renamed result
    (`LExpr.renameOps g`) on the renamed arguments. This is asked only of arguments and results
    whose datatype values all name operators `keep` admits: evaluators compare datatype values
    by the names of their operators, so renaming those names could change their answer. -/
@[expose] def LFunc.ConcreteEvalRenamesOps {T : LExprParams} [Inhabited T.IDMeta]
    (keep : String → Prop) (f : LFunc T) : Prop :=
  ∀ ceval, f.concreteEval = some ceval →
    ∀ (g : Identifier T.IDMeta → Option LMonoTy → Identifier T.IDMeta),
    (∀ o ty, keep o.name → g o ty = o) →
    ∀ md opTy (args : List (LExpr T.mono)) res,
      (∀ e ∈ res :: args, ∀ c ∈ LExpr.getConsts e, ∀ n ∈ c.dataOps, keep n.1) →
      ceval md opTy args = some res →
      ceval md opTy (args.map (LExpr.renameOps g)) = some (res.renameOps g)

/-- **Every concrete evaluator of `F` commutes with renaming operators**
    (`LFunc.ConcreteEvalRenamesOps`) for every set `keep` of names that contains the name of
    each function of `F`, so for every renaming that leaves the functions of `F` alone. An
    evaluator may return an operator of `F` (an eliminator calls itself on a recursive
    argument), which a renaming of the functions of `F` would change. -/
@[expose] def Factory.ConcreteEvalRenamesOps {T : LExprParams} [Inhabited T.IDMeta]
    (F : Factory T) : Prop :=
  ∀ f ∈ F.toArray, ∀ keep : String → Prop,
    (∀ c ∈ F.toArray, keep c.name.name) → f.ConcreteEvalRenamesOps keep

/-! ### Interpretations read through a substitution

A model of a program that mentions an opaque type `o` can be built from a model of the program
that reads `o` as a sort `s`: every type constructor, operator and free variable is read at the
sort `substOpaque σ` gives, for `σ` sending `o` to `s`. -/

/-- Interpret each sort as `tc` interprets its substitution under `σ`. -/
@[expose] def TyConstrInterp.substOpaque (σ : OpaqueTypeSubst) (tc : TyConstrInterp) :
    TyConstrInterp :=
  fun n args => SortDenote tc ((LSort.tcons n args).substOpaque σ)

/-- A sort denotes under `tc.substOpaque σ` what its substitution denotes under `tc`, when `σ`
    maps no built-in type. -/
theorem SortDenote_substOpaque {σ : OpaqueTypeSubst} (hσ : σ.AvoidsBuiltins) (tc : TyConstrInterp) :
    ∀ s : LSort, SortDenote (tc.substOpaque σ) s = SortDenote tc (s.substOpaque σ)
  | .bitvec n => rfl
  | .tcons n args => by
    have hnull : ∀ b, (LSort.tcons b []).isDataSort = false →
        SortDenote tc (.tcons b []) = SortDenote tc ((LSort.tcons b []).substOpaque σ) := by
      intro b h
      cases hs : σ b with
      | none => simp only [LSort.substOpaque, hs, Option.getD_none]
      | some s' => rw [hσ b s' hs] at h; cases h
    conv => lhs; unfold SortDenote
    split
    next heq => cases heq; exact hnull "bool" rfl
    next heq => cases heq; exact hnull "int" rfl
    next heq => cases heq; exact hnull "real" rfl
    next heq => cases heq; exact hnull "string" rfl
    next heq => cases heq; exact hnull "cpString" rfl
    next heq => cases heq; exact hnull "u16String" rfl
    next heq => cases heq; exact hnull "u8String" rfl
    next heq => cases heq; exact hnull "u32String" rfl
    next heq => cases heq
    next a b heq =>
      cases heq
      show (_ → _) = (SortDenote tc (a.substOpaque σ) → SortDenote tc (b.substOpaque σ))
      rw [SortDenote_substOpaque hσ tc a, SortDenote_substOpaque hσ tc b]
    next k v heq =>
      cases heq
      show (_ → _) = (SortDenote tc (k.substOpaque σ) → SortDenote tc (v.substOpaque σ))
      rw [SortDenote_substOpaque hσ tc k, SortDenote_substOpaque hσ tc v]
    next a heq =>
      cases heq
      show List _ = List (SortDenote tc (a.substOpaque σ))
      rw [SortDenote_substOpaque hσ tc a]
    next => rename_i heq; cases heq; rfl
termination_by s => sizeOf s

/-- Read a value of the substituted sort under `tc` as a value of the sort under
    `tc.substOpaque σ`. -/
@[expose] def SortDenote.ofSubstOpaque {σ : OpaqueTypeSubst} (hσ : σ.AvoidsBuiltins)
    {tc : TyConstrInterp} {s : LSort} (x : SortDenote tc (s.substOpaque σ)) :
    SortDenote (tc.substOpaque σ) s :=
  cast (SortDenote_substOpaque hσ tc s).symm x

/-- Interpret each operator at a sort as `op` interprets it at the substituted sort. -/
@[expose] def OpInterp.substOpaque {σ : OpaqueTypeSubst} (hσ : σ.AvoidsBuiltins)
    {tc : TyConstrInterp} (op : OpInterp tc) : OpInterp (tc.substOpaque σ) :=
  fun f s => SortDenote.ofSubstOpaque hσ (op f (s.substOpaque σ))

/-- Value each free variable at a sort as `fv` values it at the substituted sort. -/
@[expose] def IdentInterp.substOpaque {T : LExprParams} {σ : OpaqueTypeSubst}
    (hσ : σ.AvoidsBuiltins) {tc : TyConstrInterp} (fv : IdentInterp T tc) :
    IdentInterp T (tc.substOpaque σ) :=
  fun x s => SortDenote.ofSubstOpaque hσ (fv x (s.substOpaque σ))

/-- Value each type variable at the substitution of its sort. -/
@[expose] def TyVarVal.substOpaque (σ : OpaqueTypeSubst) (vt : TyVarVal) : TyVarVal :=
  fun x => (vt x).substOpaque σ

end -- public section

end Lambda
