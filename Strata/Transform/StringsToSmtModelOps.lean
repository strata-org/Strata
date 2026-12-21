/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.StringsToSmtModel
import all Strata.Transform.StringsToSmtModel
import all Strata.Transform.StringsToSmtTermProps
public import Strata.Languages.Core.InstWellFormedSemanticsEval
public import Strata.Transform.StringsToSmtFactoryModel
import all Strata.DL.Lambda.Denote.BodyInterp
import all Strata.Languages.Core.Factory
import all Strata.Languages.Core.FactoryInterp
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.Denote.LExprDenote

/-! # The operations of an arbitrary model of a factory over Core's

Every model of a factory that resolves Core's string, integer and Boolean functions to Core's
interprets them as their evaluators do: each value of those sorts is a literal's, and the
evaluators fold on literals, so the model's consistency with them pins each operation
(`Core.opInterp_of_concreteEval`). These are the hypotheses of `stringsToSmt`'s term theorem on the
source and the target interpretations (`TermProps.StrOps`, `TermProps.IntBoolOps`).

Key results: `strOps_of_model`, `intBoolOps_of_model` (the hypotheses hold in every such model);
`StrOps.congr`, `IntBoolOps.congr`, `RegexOps.congr` (they hold of an interpretation agreeing at
Core's names); `bodyOps_encoded` (interpreting functions by their translated bodies keeps an
interpretation encoded); `core_selfEncoded` (a standard source model is encoded at each function
of `Core.Factory` the phase keeps); `seqSiteParts_of` (the partial `Sequence` sites from their
cases). -/

public section

namespace Core.StringsToSmt.Model

open Lambda Strata.Str TermProps Core.FactoryInterpModel

variable {F : Lambda.Factory CoreLParams} (model : Lambda.Interp F)
  (hF : ∀ n f, Core.Factory.get? n = some f → F[n]? = some f)

/-- A string literal. -/
abbrev sLit (c : Carrier) (x : StrOf c) : Expression.Expr := .const coreLoc (.strConst c x)

/-- An integer literal. -/
abbrev iLit (i : Int) : Expression.Expr := .const coreLoc (.intConst i)

/-- The default free-variable valuation of a model. -/
noncomputable abbrev dfv : FreeVarVal CoreLParams model.tcInterp :=
  fun _ s => @default _ (@SortDenote.instInhabited model.tcInterp model.allInhabited s)

/-- The literals an evaluator reads name no datatype constructor (`LExpr.CtorsIn`). -/
local macro "ctors_args" : term =>
  `((by simp [LExpr.CtorsIn, LExpr.getConsts, LConst.ctorsIn]))

/-- The literal an evaluator returns names no datatype constructor (`LExpr.CtorsIn`). -/
local macro "ctors_res" : term =>
  `((by intro c hc
        unfold LExpr.getConsts at hc
        cases hc with
        | head => rfl
        | tail _ h => cases h))

/-- Close a goal `model.opInterp … = v` from an instance `key` of `opInterp_of_concreteEval` on
    literals, by unfolding the denotations of the literals. -/
local macro "from_key " k:term : tactic => `(tactic| (
  have key := $k
  repeat erw [Lambda.denoteArgs] at key
  repeat erw [Lambda.denote_const] at key
  exact key.symm))

/-- Look `f` up in the model's factory through `hF`, and read the model's interpretation of it at
    the literals `args` off its evaluator's result. -/
local macro "model_op" vt:ident f:ident args:term : tactic => `(tactic| (
  have hl := hF _ _ (get?_wf (wf := $f) (by wf_mem))
  from_key opInterp_of_concreteEval model hl rfl (args := $args) rfl $vt (dfv model)
    (by repeat (first | exact .nil | refine .cons (.const rfl) ?_)) (.const rfl)
    ctors_args ctors_res))

set_option maxRecDepth 1000 in -- fails at 512, builds at 1000
set_option maxHeartbeats 1200000 in -- fails at 1000000, builds at 1200000
-- Each operation at each carrier is computed by its evaluator on literals, by `rfl`.
include hF in
/-- **The string operations of every carrier mean theirs in every model of a factory that resolves
    Core's string functions to Core's** (`TermProps.StrOps`): each evaluator folds on the
    literals of the arguments. -/
theorem strOps_of_model : StrOps (tc := model.tcInterp) model.opInterp where
  len := by
    intro vt c x
    cases c
    · model_op vt u8StrLengthFunc [sLit .bytes x]
    · model_op vt u16StrLengthFunc [sLit .units x]
    · model_op vt u32StrLengthFunc [sLit .units32 x]
    · model_op vt cpStrLengthFunc [sLit .codePoints x]
    · model_op vt strLengthFunc [sLit .smt x]
  concat := by
    intro vt c x y
    cases c
    · model_op vt u8StrConcatFunc [sLit .bytes x, sLit .bytes y]
    · model_op vt u16StrConcatFunc [sLit .units x, sLit .units y]
    · model_op vt u32StrConcatFunc [sLit .units32 x, sLit .units32 y]
    · model_op vt cpStrConcatFunc [sLit .codePoints x, sLit .codePoints y]
    · model_op vt strConcatFunc [sLit .smt x, sLit .smt y]
  substr := by
    intro vt c x i n
    cases c
    · model_op vt u8StrSubstrFunc [sLit .bytes x, iLit i, iLit n]
    · model_op vt u16StrSubstrFunc [sLit .units x, iLit i, iLit n]
    · model_op vt u32StrSubstrFunc [sLit .units32 x, iLit i, iLit n]
    · model_op vt cpStrSubstrFunc [sLit .codePoints x, iLit i, iLit n]
    · model_op vt strSubstrFunc [sLit .smt x, iLit i, iLit n]
  charAt := by
    intro vt c x i
    cases c
    · model_op vt u8StrAtFunc [sLit .bytes x, iLit i]
    · model_op vt u16StrAtFunc [sLit .units x, iLit i]
    · model_op vt u32StrAtFunc [sLit .units32 x, iLit i]
    · model_op vt cpStrAtFunc [sLit .codePoints x, iLit i]
    · model_op vt strAtFunc [sLit .smt x, iLit i]
  indexOf := by
    intro vt c x y i
    cases c
    · model_op vt u8StrIndexOfFunc [sLit .bytes x, sLit .bytes y, iLit i]
    · model_op vt u16StrIndexOfFunc [sLit .units x, sLit .units y, iLit i]
    · model_op vt u32StrIndexOfFunc [sLit .units32 x, sLit .units32 y, iLit i]
    · model_op vt cpStrIndexOfFunc [sLit .codePoints x, sLit .codePoints y, iLit i]
    · model_op vt strIndexOfFunc [sLit .smt x, sLit .smt y, iLit i]
  contains := by
    intro vt c x y
    cases c
    · model_op vt u8StrContainsFunc [sLit .bytes x, sLit .bytes y]
    · model_op vt u16StrContainsFunc [sLit .units x, sLit .units y]
    · model_op vt u32StrContainsFunc [sLit .units32 x, sLit .units32 y]
    · model_op vt cpStrContainsFunc [sLit .codePoints x, sLit .codePoints y]
    · model_op vt strContainsFunc [sLit .smt x, sLit .smt y]
  prefixOf := by
    intro vt c x y
    cases c
    · model_op vt u8StrPrefixOfFunc [sLit .bytes x, sLit .bytes y]
    · model_op vt u16StrPrefixOfFunc [sLit .units x, sLit .units y]
    · model_op vt u32StrPrefixOfFunc [sLit .units32 x, sLit .units32 y]
    · model_op vt cpStrPrefixOfFunc [sLit .codePoints x, sLit .codePoints y]
    · model_op vt strPrefixOfFunc [sLit .smt x, sLit .smt y]
  suffixOf := by
    intro vt c x y
    cases c
    · model_op vt u8StrSuffixOfFunc [sLit .bytes x, sLit .bytes y]
    · model_op vt u16StrSuffixOfFunc [sLit .units x, sLit .units y]
    · model_op vt u32StrSuffixOfFunc [sLit .units32 x, sLit .units32 y]
    · model_op vt cpStrSuffixOfFunc [sLit .codePoints x, sLit .codePoints y]
    · model_op vt strSuffixOfFunc [sLit .smt x, sLit .smt y]
  replace := by
    intro vt c x y z
    cases c
    · model_op vt u8StrReplaceFunc [sLit .bytes x, sLit .bytes y, sLit .bytes z]
    · model_op vt u16StrReplaceFunc [sLit .units x, sLit .units y, sLit .units z]
    · model_op vt u32StrReplaceFunc [sLit .units32 x, sLit .units32 y, sLit .units32 z]
    · model_op vt cpStrReplaceFunc [sLit .codePoints x, sLit .codePoints y, sLit .codePoints z]
    · model_op vt strReplaceFunc [sLit .smt x, sLit .smt y, sLit .smt z]
  lt := by
    intro vt c x y
    cases c
    · model_op vt u8StrLtFunc [sLit .bytes x, sLit .bytes y]
    · model_op vt u16StrLtFunc [sLit .units x, sLit .units y]
    · model_op vt u32StrLtFunc [sLit .units32 x, sLit .units32 y]
    · model_op vt cpStrLtFunc [sLit .codePoints x, sLit .codePoints y]
    · revert x y
      show ∀ (x y : Strata.SmtStr), _
      intro x y
      have key := opInterp_of_concreteEval model
        (hF _ _ (get?_wf (wf := strLtFunc) (by wf_mem))) rfl (args := [sLit .smt x, sLit .smt y])
        rfl vt
        (dfv model) (.cons (.const rfl) (.cons (.const rfl) .nil)) (.const rfl) ctors_args ctors_res
      repeat erw [Lambda.denoteArgs] at key
      repeat erw [Lambda.denote_const] at key
      refine (Eq.trans ?_ key).symm
      show StrOf.lt (c := .smt) x y = decide ((x : Strata.SmtStr) < (y : Strata.SmtStr))
      symm
      have key : ((x : Strata.SmtStr) < (y : Strata.SmtStr)) ↔ StrOf.lt (c := .smt) x y = true := by
        rw [StrOf.lt_eq, Strata.Str.lt_iff]; exact Iff.rfl
      cases h : StrOf.lt (c := .smt) x y
      · exact decide_eq_false (fun hl => by rw [key.1 hl] at h; cases h)
      · exact decide_eq_true (key.2 h)
  le := by
    intro vt c x y
    cases c
    · model_op vt u8StrLeFunc [sLit .bytes x, sLit .bytes y]
    · model_op vt u16StrLeFunc [sLit .units x, sLit .units y]
    · model_op vt u32StrLeFunc [sLit .units32 x, sLit .units32 y]
    · model_op vt cpStrLeFunc [sLit .codePoints x, sLit .codePoints y]
    · revert x y
      show ∀ (x y : Strata.SmtStr), _
      intro x y
      have key := opInterp_of_concreteEval model
        (hF _ _ (get?_wf (wf := strLeFunc) (by wf_mem))) rfl (args := [sLit .smt x, sLit .smt y])
        rfl vt
        (dfv model) (.cons (.const rfl) (.cons (.const rfl) .nil)) (.const rfl) ctors_args ctors_res
      repeat erw [Lambda.denoteArgs] at key
      repeat erw [Lambda.denote_const] at key
      refine (Eq.trans ?_ key).symm
      show StrOf.le (c := .smt) x y = decide ((x : Strata.SmtStr) ≤ (y : Strata.SmtStr))
      symm
      have key : ((x : Strata.SmtStr) ≤ (y : Strata.SmtStr)) ↔ StrOf.le (c := .smt) x y = true := by
        rw [StrOf.le_eq, Strata.Str.le_iff]; exact Iff.rfl
      cases h : StrOf.le (c := .smt) x y
      · exact decide_eq_false (fun hl => by rw [key.1 hl] at h; cases h)
      · exact decide_eq_true (key.2 h)
  toCode := by
    intro vt c x
    cases c
    · model_op vt u8StrToCodeFunc [sLit .bytes x]
    · model_op vt u16StrToCodeFunc [sLit .units x]
    · model_op vt u32StrToCodeFunc [sLit .units32 x]
    · model_op vt cpStrToCodeFunc [sLit .codePoints x]
    · model_op vt strToCodeFunc [sLit .smt x]
  fromCode := by
    intro vt c n
    cases c
    · model_op vt u8StrFromCodeFunc [iLit n]
    · model_op vt u16StrFromCodeFunc [iLit n]
    · model_op vt u32StrFromCodeFunc [iLit n]
    · model_op vt cpStrFromCodeFunc [iLit n]
    · model_op vt strFromCodeFunc [iLit n]
  toInt := by
    intro vt c x
    cases c
    · model_op vt u8StrToIntFunc [sLit .bytes x]
    · model_op vt u16StrToIntFunc [sLit .units x]
    · model_op vt u32StrToIntFunc [sLit .units32 x]
    · model_op vt cpStrToIntFunc [sLit .codePoints x]
    · model_op vt strToIntFunc [sLit .smt x]
  fromInt := by
    intro vt c n
    cases c
    · model_op vt u8StrFromIntFunc [iLit n]
    · model_op vt u16StrFromIntFunc [iLit n]
    · model_op vt u32StrFromIntFunc [iLit n]
    · model_op vt cpStrFromIntFunc [iLit n]
    · model_op vt strFromIntFunc [iLit n]
  pred := by
    intro vt c p rs f hr hf hp x
    cases c
    · simp only [predAt, beq_iff_eq] at hp
      subst hp
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        model_op vt u8StrAsciiFunc [sLit .bytes x]
    · simp only [predAt, Bool.or_eq_true, beq_iff_eq, or_assoc] at hp
      rcases hp with rfl | rfl | rfl
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        model_op vt u16StrAsciiFunc [sLit .units x]
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        model_op vt u16StrLatin1Func [sLit .units x]
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        model_op vt u16StrNoAstralHighFunc [sLit .units x]
    · simp only [predAt, Bool.or_eq_true, beq_iff_eq, or_assoc] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        model_op vt u32StrScalarFunc [sLit .units32 x]
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        model_op vt u32StrInSmtFunc [sLit .units32 x]
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        model_op vt u32StrAsciiFunc [sLit .units32 x]
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        model_op vt u32StrLatin1Func [sLit .units32 x]
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        model_op vt u32StrFitsU16Func [sLit .units32 x]
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        model_op vt u32StrFitsCpFunc [sLit .units32 x]
    · simp only [predAt, Bool.or_eq_true, beq_iff_eq, or_assoc] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        model_op vt cpStrScalarFunc [sLit .codePoints x]
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        model_op vt cpStrInSmtFunc [sLit .codePoints x]
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        model_op vt cpStrEscOnlyFunc [sLit .codePoints x]
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        model_op vt cpStrAsciiFunc [sLit .codePoints x]
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        model_op vt cpStrLatin1Func [sLit .codePoints x]
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        model_op vt cpStrNoAstralHighFunc [sLit .codePoints x]
    · simp only [predAt, Bool.or_eq_true, beq_iff_eq, or_assoc] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        model_op vt strScalarFunc [sLit .smt x]
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        model_op vt strAsciiFunc [sLit .smt x]
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        model_op vt strLatin1Func [sLit .smt x]
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        model_op vt strNoAstralHighFunc [sLit .smt x]
  widenU16 := by
    intro vt x
    model_op vt u8StrWidenU16Func [sLit .bytes x]
  castU8 := by
    intro vt x hg
    have hl := hF _ _ (get?_wf (wf := u16StrCastU8Func) (by wf_mem))
    from_key opInterp_of_concreteEval model hl rfl
      (args := [sLit .units x])
      (res := .const coreLoc (.strConst .bytes (StrOf.unitsToBytes x)))
      (by
        show (if Strata.Str.latin1 (StrOf.val x) then _ else none) = _
        simp only [hg, ↓reduceIte]; rfl)
      vt (dfv model) (.cons (.const rfl) .nil) (.const rfl) ctors_args ctors_res

/-- A Boolean literal. -/
abbrev bLit (b : Bool) : Expression.Expr := .const coreLoc (.boolConst b)

/-- Look `f` up through `hF`, and read the model's interpretation of it at the literals `args` off
    its evaluator's result, which `heval` gives. -/
local macro "model_op_if" vt:ident f:ident args:term " using " heval:term : tactic => `(tactic| (
  have hl := hF _ _ (get?_wf (wf := $f) (by wf_mem))
  from_key opInterp_of_concreteEval model hl rfl (args := $args) $heval $vt (dfv model)
    (by repeat (first | exact .nil | refine .cons (.const rfl) ?_)) (.const rfl) ctors_args ctors_res))

set_option maxRecDepth 1000 in -- fails at 512, builds at 1000
include hF in
/-- **The integer and Boolean operations the phase emits mean theirs in every model of a factory
    that resolves Core's functions to Core's** (`TermProps.IntBoolOps`): each evaluator folds on
    literals, division and remainder at a nonzero divisor. -/
theorem intBoolOps_of_model : IntBoolOps (tc := model.tcInterp) model.opInterp where
  add vt := by funext x y; model_op vt intAddFunc [iLit x, iLit y]
  sub vt := by funext x y; model_op vt intSubFunc [iLit x, iLit y]
  mul vt := by funext x y; model_op vt intMulFunc [iLit x, iLit y]
  div vt x y hy := by
    have hy' : (y != 0) = true := by simpa using hy
    model_op_if vt intDivFunc [iLit x, iLit y] using (by
      show (if (y != 0) = true then _ else none) = _
      simp only [hy', ↓reduceIte]; rfl)
  mod vt x y hy := by
    have hy' : (y != 0) = true := by simpa using hy
    model_op_if vt intModFunc [iLit x, iLit y] using (by
      show (if (y != 0) = true then _ else none) = _
      simp only [hy', ↓reduceIte]; rfl)
  lt vt := by funext x y; model_op vt intLtFunc [iLit x, iLit y]
  le vt := by funext x y; model_op vt intLeFunc [iLit x, iLit y]
  and vt := by
    funext x y
    have hl := hF _ _ (get?_wf (wf := boolAndFunc) (by wf_mem))
    cases x <;> cases y
    · from_key opInterp_of_concreteEval model hl rfl (args := [bLit false, bLit false])
        (res := bLit false) rfl vt (dfv model) (.cons (.const rfl) (.cons (.const rfl) .nil))
        (.const rfl) ctors_args ctors_res
    · from_key opInterp_of_concreteEval model hl rfl (args := [bLit false, bLit true])
        (res := bLit false) rfl vt (dfv model) (.cons (.const rfl) (.cons (.const rfl) .nil))
        (.const rfl) ctors_args ctors_res
    · from_key opInterp_of_concreteEval model hl rfl (args := [bLit true, bLit false])
        (res := bLit false) rfl vt (dfv model) (.cons (.const rfl) (.cons (.const rfl) .nil))
        (.const rfl) ctors_args ctors_res
    · from_key opInterp_of_concreteEval model hl rfl (args := [bLit true, bLit true])
        (res := bLit true) rfl vt (dfv model) (.cons (.const rfl) (.cons (.const rfl) .nil))
        (.const rfl) ctors_args ctors_res
  implies vt := by
    funext x y
    have hl := hF _ _ (get?_wf (wf := boolImpliesFunc) (by wf_mem))
    cases x <;> cases y
    · from_key opInterp_of_concreteEval model hl rfl (args := [bLit false, bLit false])
        (res := bLit true) rfl vt (dfv model) (.cons (.const rfl) (.cons (.const rfl) .nil))
        (.const rfl) ctors_args ctors_res
    · from_key opInterp_of_concreteEval model hl rfl (args := [bLit false, bLit true])
        (res := bLit true) rfl vt (dfv model) (.cons (.const rfl) (.cons (.const rfl) .nil))
        (.const rfl) ctors_args ctors_res
    · from_key opInterp_of_concreteEval model hl rfl (args := [bLit true, bLit false])
        (res := bLit false) rfl vt (dfv model) (.cons (.const rfl) (.cons (.const rfl) .nil))
        (.const rfl) ctors_args ctors_res
    · from_key opInterp_of_concreteEval model hl rfl (args := [bLit true, bLit true])
        (res := bLit true) rfl vt (dfv model) (.cons (.const rfl) (.cons (.const rfl) .nil))
        (.const rfl) ctors_args ctors_res
/-! ## The operations an interpretation agreeing with a model at Core's functions reads -/

/-- `n` is the name of a function of `Core.Factory`. -/
@[expose] def IsCoreName (n : String) : Prop := ∃ f, Core.Factory.get? n = some f

/-- The name of a well-formed function of `Core.Factory` is a Core name. -/
local macro "core_name" f:ident : term => `(⟨_, get?_wf (wf := $f) (by wf_mem)⟩)

set_option maxRecDepth 1000 in -- fails at 512, builds at 1000
set_option maxHeartbeats 400000 in -- fails at 200000, builds at 400000
-- Each operation at each carrier is looked up in `Core.Factory` (`get?_wf`).
/-- **`StrOps` reads only Core's functions**: an interpretation agreeing with one satisfying it at
    every function of `Core.Factory` satisfies it. -/
theorem StrOps.congr {tc : Lambda.TyConstrInterp} {I K : Lambda.OpInterp tc} (h : StrOps I)
    (hag : ∀ n, IsCoreName n → K n = I n) : StrOps K where
  len := by
    intro vt c x
    rw [hag (opName c "Length") ?_]
    · exact h.len vt c x
    cases c
    · exact core_name u8StrLengthFunc
    · exact core_name u16StrLengthFunc
    · exact core_name u32StrLengthFunc
    · exact core_name cpStrLengthFunc
    · exact core_name strLengthFunc
  concat := by
    intro vt c x y
    rw [hag (opName c "Concat") ?_]
    · exact h.concat vt c x y
    cases c
    · exact core_name u8StrConcatFunc
    · exact core_name u16StrConcatFunc
    · exact core_name u32StrConcatFunc
    · exact core_name cpStrConcatFunc
    · exact core_name strConcatFunc
  substr := by
    intro vt c x i n
    rw [hag (opName c "Substr") ?_]
    · exact h.substr vt c x i n
    cases c
    · exact core_name u8StrSubstrFunc
    · exact core_name u16StrSubstrFunc
    · exact core_name u32StrSubstrFunc
    · exact core_name cpStrSubstrFunc
    · exact core_name strSubstrFunc
  charAt := by
    intro vt c x i
    rw [hag (opName c "At") ?_]
    · exact h.charAt vt c x i
    cases c
    · exact core_name u8StrAtFunc
    · exact core_name u16StrAtFunc
    · exact core_name u32StrAtFunc
    · exact core_name cpStrAtFunc
    · exact core_name strAtFunc
  indexOf := by
    intro vt c x y i
    rw [hag (opName c "IndexOf") ?_]
    · exact h.indexOf vt c x y i
    cases c
    · exact core_name u8StrIndexOfFunc
    · exact core_name u16StrIndexOfFunc
    · exact core_name u32StrIndexOfFunc
    · exact core_name cpStrIndexOfFunc
    · exact core_name strIndexOfFunc
  contains := by
    intro vt c x y
    rw [hag (opName c "Contains") ?_]
    · exact h.contains vt c x y
    cases c
    · exact core_name u8StrContainsFunc
    · exact core_name u16StrContainsFunc
    · exact core_name u32StrContainsFunc
    · exact core_name cpStrContainsFunc
    · exact core_name strContainsFunc
  prefixOf := by
    intro vt c x y
    rw [hag (opName c "PrefixOf") ?_]
    · exact h.prefixOf vt c x y
    cases c
    · exact core_name u8StrPrefixOfFunc
    · exact core_name u16StrPrefixOfFunc
    · exact core_name u32StrPrefixOfFunc
    · exact core_name cpStrPrefixOfFunc
    · exact core_name strPrefixOfFunc
  suffixOf := by
    intro vt c x y
    rw [hag (opName c "SuffixOf") ?_]
    · exact h.suffixOf vt c x y
    cases c
    · exact core_name u8StrSuffixOfFunc
    · exact core_name u16StrSuffixOfFunc
    · exact core_name u32StrSuffixOfFunc
    · exact core_name cpStrSuffixOfFunc
    · exact core_name strSuffixOfFunc
  replace := by
    intro vt c x y z
    rw [hag (opName c "Replace") ?_]
    · exact h.replace vt c x y z
    cases c
    · exact core_name u8StrReplaceFunc
    · exact core_name u16StrReplaceFunc
    · exact core_name u32StrReplaceFunc
    · exact core_name cpStrReplaceFunc
    · exact core_name strReplaceFunc
  lt := by
    intro vt c x y
    rw [hag (opName c "Lt") ?_]
    · exact h.lt vt c x y
    cases c
    · exact core_name u8StrLtFunc
    · exact core_name u16StrLtFunc
    · exact core_name u32StrLtFunc
    · exact core_name cpStrLtFunc
    · exact core_name strLtFunc
  le := by
    intro vt c x y
    rw [hag (opName c "Le") ?_]
    · exact h.le vt c x y
    cases c
    · exact core_name u8StrLeFunc
    · exact core_name u16StrLeFunc
    · exact core_name u32StrLeFunc
    · exact core_name cpStrLeFunc
    · exact core_name strLeFunc
  toCode := by
    intro vt c x
    rw [hag (opName c "ToCode") ?_]
    · exact h.toCode vt c x
    cases c
    · exact core_name u8StrToCodeFunc
    · exact core_name u16StrToCodeFunc
    · exact core_name u32StrToCodeFunc
    · exact core_name cpStrToCodeFunc
    · exact core_name strToCodeFunc
  fromCode := by
    intro vt c n
    rw [hag (opName c "FromCode") ?_]
    · exact h.fromCode vt c n
    cases c
    · exact core_name u8StrFromCodeFunc
    · exact core_name u16StrFromCodeFunc
    · exact core_name u32StrFromCodeFunc
    · exact core_name cpStrFromCodeFunc
    · exact core_name strFromCodeFunc
  toInt := by
    intro vt c x
    rw [hag (opName c "ToInt") ?_]
    · exact h.toInt vt c x
    cases c
    · exact core_name u8StrToIntFunc
    · exact core_name u16StrToIntFunc
    · exact core_name u32StrToIntFunc
    · exact core_name cpStrToIntFunc
    · exact core_name strToIntFunc
  fromInt := by
    intro vt c n
    rw [hag (opName c "FromInt") ?_]
    · exact h.fromInt vt c n
    cases c
    · exact core_name u8StrFromIntFunc
    · exact core_name u16StrFromIntFunc
    · exact core_name u32StrFromIntFunc
    · exact core_name cpStrFromIntFunc
    · exact core_name strFromIntFunc
  pred := by
    intro vt c p rs f hr hf hp x
    have hh := h.pred vt c p rs f hr hf hp x
    revert hh
    cases c
    · simp only [predAt, beq_iff_eq] at hp
      subst hp
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        intro hh
        rw [hag (opName .bytes "Ascii") (core_name u8StrAsciiFunc)]
        exact hh
    · simp only [predAt, Bool.or_eq_true, beq_iff_eq, or_assoc] at hp
      rcases hp with rfl | rfl | rfl
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        intro hh
        rw [hag (opName .units "Ascii") (core_name u16StrAsciiFunc)]
        exact hh
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        intro hh
        rw [hag (opName .units "Latin1") (core_name u16StrLatin1Func)]
        exact hh
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        intro hh
        rw [hag (opName .units "NoAstralHigh") (core_name u16StrNoAstralHighFunc)]
        exact hh
    · simp only [predAt, Bool.or_eq_true, beq_iff_eq, or_assoc] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        intro hh
        rw [hag (opName .units32 "Scalar") (core_name u32StrScalarFunc)]
        exact hh
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        intro hh
        rw [hag (opName .units32 "InSmt") (core_name u32StrInSmtFunc)]
        exact hh
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        intro hh
        rw [hag (opName .units32 "Ascii") (core_name u32StrAsciiFunc)]
        exact hh
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        intro hh
        rw [hag (opName .units32 "Latin1") (core_name u32StrLatin1Func)]
        exact hh
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        intro hh
        rw [hag (opName .units32 "FitsU16") (core_name u32StrFitsU16Func)]
        exact hh
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        intro hh
        rw [hag (opName .units32 "FitsCp") (core_name u32StrFitsCpFunc)]
        exact hh
    · simp only [predAt, Bool.or_eq_true, beq_iff_eq, or_assoc] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        intro hh
        rw [hag (opName .codePoints "Scalar") (core_name cpStrScalarFunc)]
        exact hh
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        intro hh
        rw [hag (opName .codePoints "InSmt") (core_name cpStrInSmtFunc)]
        exact hh
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        intro hh
        rw [hag (opName .codePoints "EscOnly") (core_name cpStrEscOnlyFunc)]
        exact hh
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        intro hh
        rw [hag (opName .codePoints "Ascii") (core_name cpStrAsciiFunc)]
        exact hh
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        intro hh
        rw [hag (opName .codePoints "Latin1") (core_name cpStrLatin1Func)]
        exact hh
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        intro hh
        rw [hag (opName .codePoints "NoAstralHigh") (core_name cpStrNoAstralHighFunc)]
        exact hh
    · simp only [predAt, Bool.or_eq_true, beq_iff_eq, or_assoc] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        intro hh
        rw [hag (opName .smt "Scalar") (core_name strScalarFunc)]
        exact hh
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        intro hh
        rw [hag (opName .smt "Ascii") (core_name strAsciiFunc)]
        exact hh
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        intro hh
        rw [hag (opName .smt "Latin1") (core_name strLatin1Func)]
        exact hh
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        intro hh
        rw [hag (opName .smt "NoAstralHigh") (core_name strNoAstralHighFunc)]
        exact hh
  widenU16 := by
    intro vt x
    rw [hag (opName .bytes "WidenU16") (core_name u8StrWidenU16Func)]
    exact h.widenU16 vt x
  castU8 := by
    intro vt x hg
    rw [hag (opName .units "CastU8") (core_name u16StrCastU8Func)]
    exact h.castU8 vt x hg

set_option maxRecDepth 1000 in -- fails at 512, builds at 1000
/-- **`IntBoolOps` reads only Core's functions.** -/
theorem IntBoolOps.congr {tc : Lambda.TyConstrInterp} {I K : Lambda.OpInterp tc}
    (h : IntBoolOps I) (hag : ∀ n, IsCoreName n → K n = I n) : IntBoolOps K where
  add vt := by rw [hag "Int.Add" (core_name intAddFunc)]; exact h.add vt
  sub vt := by rw [hag "Int.Sub" (core_name intSubFunc)]; exact h.sub vt
  mul vt := by rw [hag "Int.Mul" (core_name intMulFunc)]; exact h.mul vt
  div vt x y hy := by rw [hag "Int.Div" (core_name intDivFunc)]; exact h.div vt x y hy
  mod vt x y hy := by rw [hag "Int.Mod" (core_name intModFunc)]; exact h.mod vt x y hy
  lt vt := by rw [hag "Int.Lt" (core_name intLtFunc)]; exact h.lt vt
  le vt := by rw [hag "Int.Le" (core_name intLeFunc)]; exact h.le vt
  and vt := by rw [hag "Bool.And" (core_name boolAndFunc)]; exact h.and vt
  implies vt := by rw [hag "Bool.Implies" (core_name boolImpliesFunc)]; exact h.implies vt

set_option maxRecDepth 1000 in -- fails at 512, builds at 1000
/-- **`RegexOps` reads only Core's functions.** -/
theorem RegexOps.congr {tc : Lambda.TyConstrInterp} {I K : Lambda.OpInterp tc}
    {rd : (vt : Lambda.TyVarVal) → Lambda.TyDenote tc vt regexTy → List Nat → Prop}
    (h : RegexOps I rd) (hag : ∀ n, IsCoreName n → K n = I n) : RegexOps K rd where
  inRe vt x r := by rw [hag "Str.InRegEx" (core_name strInRegexFunc)]; exact h.inRe vt x r
  none vt := by rw [hag "Re.None" (core_name reNoneFunc)]; exact h.none vt
  range vt s t a b hs ht := by
    rw [hag "Re.Range" (core_name reRangeFunc)]; exact h.range vt s t a b hs ht
  cat vt r1 r2 := by rw [hag "Re.Concat" (core_name reConcatFunc)]; exact h.cat vt r1 r2
  union vt r1 r2 := by rw [hag "Re.Union" (core_name reUnionFunc)]; exact h.union vt r1 r2
  star vt r := by rw [hag "Re.Star" (core_name reStarFunc)]; exact h.star vt r

/-! ## Functions interpreted by their translated bodies, in order -/

/-- **A function of the source program and its translation, interpreted by its body**: the same
    name, the inputs and output at the translated types, the body translated, typed and closed
    over the inputs at their types, the source interpretation consistent with the source body, the
    function's only instance its own type, and its name neither a function of `Core.Factory`, nor
    `StringsToSmt.CastU8Off`, nor one `SeqSiteOps` reads. -/
structure BodyEnc {tc : Lambda.TyConstrInterp} (P : String) (T : Array AbsKey)
    (RF : Lambda.Factory CoreLParams)
    (I : Lambda.OpInterp tc) (src : Lambda.LFunc CoreLParams × Expr)
    (tgt : Lambda.BodySpec CoreLParams) : Prop where
  name : tgt.f.name = src.1.name
  inputs : tgt.f.inputs.toList = src.1.inputs.toList.map fun p => (p.1, trMono p.2)
  output : tgt.f.output = trMono src.1.output
  nodup : (src.1.inputs.toList.map Prod.fst).Nodup
  tr : Tr P T RF [] src.2 tgt.body
  typed : Lambda.LExpr.HasTypeA (T := CoreLParams) [] src.2 src.1.output
  fvars : ∀ x ty, (x, some ty) ∈ Lambda.LExpr.freeVars src.2 → (x, ty) ∈ src.1.inputs.toList
  cons : Lambda.LFuncG.InterpConsistentBody tc I src.1 src.2
  inst : ∀ ty, FactoryInst RF src.1.name.name ty →
    ty = Lambda.LMonoTy.mkArrow' src.1.output (src.1.inputs.toList.map Prod.snd)
  notCore : ¬ IsCoreName src.1.name.name
  notOff : src.1.name.name ≠ castU8OffName P
  notSeq : ¬ SeqSiteName P src.1.name.name
  /-- Nor is it the guard of a partial `Sequence` operation. -/
  notGuard : ∀ name a, src.1.name.name ≠ seqGuardName P name a
  /-- Nor a function of the table of terms with no exact translation. -/
  notAbs : ∀ n, src.1.name.name ≠ absName P n
  /-- The translation does not rename the function (`canonOp`): it is no copy of a function of
      `Core.Factory`. -/
  canon : ∀ ty, canonOp src.1.name (some ty) = src.1.name
  /-- No other operator is renamed to the function's name. -/
  notCanon : ∀ (n : String) ty, (canonOp ⟨n, ()⟩ (some ty)).name = src.1.name.name →
    n = src.1.name.name

/-- **Interpreting functions by their translated bodies keeps an interpretation encoded**: from one
    that is encoded (`OpsEncoded`, `SeqSiteOps`), reads `StringsToSmt.CastU8Off` as the source
    does `U16Str.CastU8` (`OffOps`) and agrees with the source at Core's functions, `bodyOps`
    gives one that is encoded. -/
theorem bodyOps_encoded {tc : Lambda.TyConstrInterp} {RF : Lambda.Factory CoreLParams}
    {I : Lambda.OpInterp tc} {rd : (vt : Lambda.TyVarVal) → Lambda.TyDenote tc vt regexTy →
      List Nat → Prop} (vt : Lambda.TyVarVal) (hI : StrOps I) (hIi : IntBoolOps I)
    (hIr : RegexOps I rd) (inh : Lambda.TyConstrInterp.AllInhabited tc)
    (fv₀ : Lambda.FreeVarVal CoreLParams tc) {P : String} {T : Array AbsKey} :
    ∀ (K : Lambda.OpInterp tc) {srcs : List (Lambda.LFunc CoreLParams × Expr)}
      {bs : List (Lambda.BodySpec CoreLParams)}, List.Rel₂ (BodyEnc P T RF I) srcs bs →
      OpsEncoded RF I K vt → SeqSiteOps P RF I K vt → AbsEncoded P T I K vt → OffOps P I K →
      (∀ n, IsCoreName n → K n = I n) →
      OpsEncoded RF I (Lambda.bodyOps inh vt fv₀ K bs) vt ∧
        SeqSiteOps P RF I (Lambda.bodyOps inh vt fv₀ K bs) vt ∧
        AbsEncoded P T I (Lambda.bodyOps inh vt fv₀ K bs) vt
  | _, [], [], .nil, hops, hseq, habs, _, _ => ⟨hops, hseq, habs⟩
  | K, _ :: _, b :: bs, .cons (a := src) he t, hops, hseq, habs, hO, hag => by
    have hK := bodyOp_encoded vt hI (StrOps.congr hI hag) (IntBoolOps.congr hIi hag)
      (RegexOps.congr hIr hag) hO hops hseq habs inh fv₀ he.name he.inputs he.output he.nodup he.tr
      he.typed he.fvars he.cons
    have hn : b.f.name.name = src.1.name.name := by rw [he.name]
    have hother : ∀ n, n ≠ src.1.name.name →
        Lambda.bodyOp inh K b.f b.body vt fv₀ n = K n := fun n h =>
      funext fun s => Lambda.bodyOp_other inh K b.f b.body vt fv₀ (hn ▸ h) s
    show OpsEncoded RF I (Lambda.bodyOps inh vt fv₀ (Lambda.bodyOp inh K b.f b.body vt fv₀) bs) vt ∧
      SeqSiteOps P RF I (Lambda.bodyOps inh vt fv₀ (Lambda.bodyOp inh K b.f b.body vt fv₀) bs) vt ∧
      AbsEncoded P T I (Lambda.bodyOps inh vt fv₀ (Lambda.bodyOp inh K b.f b.body vt fv₀) bs) vt
    refine bodyOps_encoded vt hI hIi hIr inh fv₀ _ t ?_ ?_ ?_ ?_ ?_
    · intro name ty h1 h2 h3 h7 h5 h6
      by_cases hname : name = src.1.name.name
      · subst hname
        obtain rfl := he.inst ty h6
        have hc := he.canon (Lambda.LMonoTy.mkArrow' src.1.output (src.1.inputs.toList.map Prod.snd))
        rw [show (⟨src.1.name.name, ()⟩ : CoreIdent) = src.1.name from rfl, hc]
        exact hK
      · rw [hother _ (fun h => hname (he.notCanon name ty h))]
        exact hops name ty h1 h2 h3 h7 h5 h6
    · exact hseq.congr fun name a => hother _ fun h => he.notGuard name a h.symm
    · exact habs.congr fun n => hother _ fun h => he.notAbs n h.symm
    · exact ⟨fun vt' x hx => by
        rw [hother (castU8OffName P) (Ne.symm he.notOff)]; exact hO.castU8Off vt' x hx⟩
    · intro n hc
      rw [hother n (fun h => he.notCore (h ▸ hc))]
      exact hag n hc

/-! ## The functions of `Core.Factory` in a standard source model -/

/-- The polymorphic functions of `Core.Factory` other than the `Map` operations. -/
@[expose] def polyNamesNotMap : List String := polyNames.drop 3

/-- A name starting with `S` is no copy `monomorphizeFunctions` made. -/
theorem copyPrefixOf_S {name : String} (h : name.toList.head? = some 'S') :
    Core.NameMangling.copyPrefixOf? name = none := by
  unfold Core.NameMangling.copyPrefixOf?
  cases hl : name.toList with
  | nil => rw [hl] at h; cases h
  | cons c cs =>
    rw [hl] at h
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    simp [Core.NameMangling.monoPrefix]

set_option hygiene false in
/-- The instance `T` of the function `F` of `Core.Factory` at `S`, its inputs `ins` and its output
    `out` written out, in the proof of `core_selfEncoded`. -/
local macro "poly_shape" F:ident " ins " ins:term " out " out:term : tactic => `(tactic| (
  have e : wf.func = ($F).func :=
    Option.some.inj (hf.symm.trans (get?_wf (wf := $F) (by wf_mem)))
  rw [e] at hT hc hsq hfree ⊢
  generalize hty : ($F).func.instTy S = T at hT hc hsq hfree ⊢
  simp only [LFuncG.instTy] at hty
  rw [show ($F).func.inputs.map Prod.snd = ($ins : List LMonoTy) from rfl,
    show ($F).func.output = ($out : LMonoTy) from rfl] at hty
  simp only [List.map, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.mkArrow'] at hty
  subst hty))

set_option maxRecDepth 1000 in -- fails at 512, builds at 1000
/-- **A standard source model is encoded at each function of `Core.Factory` the phase keeps**:
    at a type with no non-SMT string trivially; the `Map` operations and the total `Sequence`
    operations by `MapSeqStandard`; a `Set` operation at a type holding a non-SMT string is
    refused by `trTy`, and a partial `Sequence` operation is at a carrier site (`seqSite?`); and
    `TriggerGroup.addTrigger` builds triggers, which the term theorem never reads
    (`triggerOpNames`). -/
theorem core_selfEncoded {tc : Lambda.TyConstrInterp} {I : Lambda.OpInterp tc}
    {RF : Lambda.Factory CoreLParams} (vt : Lambda.TyVarVal) (hI : Lambda.MapSeqStandard tc I)
    (hSplit : SplitLaw I) (hSepConj : SepConjLaw I)
    (name : String) (f : Lambda.LFunc CoreLParams) (hf : Core.Factory.get? name = some f)
    (hRF : RF.get? name = some f) (hn : isNonSmtStrOpName name = false)
    (htg : triggerOpNames.contains name = false) :
    SelfEncodedAt vt RF I name := by
  intro ty hc hsq hT hinst
  rw [canonOp_of_not_copy _ (core_copyPrefix_none hf)]
  obtain ⟨f₁, hf₁, hinst⟩ := hinst
  rw [hRF] at hf₁; cases hf₁
  by_cases hfree : tyHasNonSmtStr ty = false
  · exact encRel_self_free vt hfree (fun σ => I name (σ.substTyVars vt))
  obtain ⟨S, rfl⟩ := hinst
  obtain ⟨hmem, hname⟩ := get?_mem hf
  have hmem' : f ∈ Core.WFFactoryArray.map (·.func) := Lambda.FactoryG.ofArray_mem hmem
  obtain ⟨wf, hwf, rfl⟩ := Array.mem_map.1 hmem'
  have hsig := List.all_eq_true.1 factory_sigs wf (Array.mem_def.1 hwf)
  split at hsig
  · simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hsig
    rcases hsig with hns | ⟨hstr, hcl⟩
    · have hflag := nonSmtNames_flagged _ (by simpa using hns)
      rw [hname, hn] at hflag
      cases hflag
    · exact absurd (instTy_free _ S hstr hcl) hfree
  · have hp : wf.func.name.name ∈ polyNames := by simpa using hsig
    rw [hname] at hp
    have hsplit : name = "mapConst" ∨ name = "select" ∨ name = "update" ∨
        name ∈ polyNamesNotMap := by
      simp only [polyNamesNotMap, polyNames, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
      simpa [List.drop] using hp
    rcases hsplit with rfl | rfl | rfl | hrn
    · -- `mapConst`
      have e : wf.func = mapConstFunc.func :=
        Option.some.inj (hf.symm.trans (get?_wf (wf := mapConstFunc) (by wf_mem)))
      rw [e] at hT hc hfree ⊢
      generalize hty : mapConstFunc.func.instTy S = T at hT hc hfree ⊢
      simp only [LFuncG.instTy] at hty
      rw [show mapConstFunc.func.inputs.map Prod.snd = ([.ftvar "v"] : List LMonoTy) from rfl,
        show mapConstFunc.func.output =
          (.tcons "Map" [.ftvar "k", .ftvar "v"] : LMonoTy) from rfl] at hty
      simp only [List.map, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.mkArrow'] at hty
      subst hty
      exact selfEnc_mapConst vt hI _ _
    · -- `select`
      have e : wf.func = mapSelectFunc.func :=
        Option.some.inj (hf.symm.trans (get?_wf (wf := mapSelectFunc) (by wf_mem)))
      rw [e] at hT hc hfree ⊢
      generalize hty : mapSelectFunc.func.instTy S = T at hT hc hfree ⊢
      simp only [LFuncG.instTy] at hty
      rw [show mapSelectFunc.func.inputs.map Prod.snd =
        ([.tcons "Map" [.ftvar "k", .ftvar "v"], .ftvar "k"] : List LMonoTy) from rfl,
        show mapSelectFunc.func.output = (.ftvar "v" : LMonoTy) from rfl] at hty
      simp only [List.map, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.mkArrow'] at hty
      subst hty
      exact selfEnc_mapSelect vt hI _ _
    · -- `update`
      have e : wf.func = mapUpdateFunc.func :=
        Option.some.inj (hf.symm.trans (get?_wf (wf := mapUpdateFunc) (by wf_mem)))
      rw [e] at hT hc hfree ⊢
      generalize hty : mapUpdateFunc.func.instTy S = T at hT hc hfree ⊢
      simp only [LFuncG.instTy] at hty
      rw [show mapUpdateFunc.func.inputs.map Prod.snd =
        ([.tcons "Map" [.ftvar "k", .ftvar "v"], .ftvar "k", .ftvar "v"] : List LMonoTy) from rfl,
        show mapUpdateFunc.func.output =
          (.tcons "Map" [.ftvar "k", .ftvar "v"] : LMonoTy) from rfl] at hty
      simp only [List.map, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.mkArrow'] at hty
      subst hty
      exact selfEnc_mapUpdate vt hI _ _ (trTy_map rfl (trTy_arrow hT).1).1
    · simp only [polyNamesNotMap, polyNames, List.drop, List.mem_cons, List.not_mem_nil,
        or_false] at hrn
      rcases hrn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      -- `Set` operations: an instance holding a non-SMT string is a set of one, which `trTy`
      -- refuses.
      · poly_shape setEmptyFunc ins [] out .tcons "Set" [.ftvar "a"]
        have := trTy_set rfl hT
        simp [tyHasNonSmtStr, tysHaveNonSmtStr, isNonSmtStrTyName, this] at hfree
      · poly_shape setContainsFunc ins [.tcons "Set" [.ftvar "a"], .ftvar "a"] out .tcons "bool" []
        have := trTy_set rfl (trTy_arrow hT).1
        simp [tyHasNonSmtStr, tysHaveNonSmtStr, isNonSmtStrTyName, this] at hfree
      · poly_shape setInsertFunc ins [.tcons "Set" [.ftvar "a"], .ftvar "a"]
          out .tcons "Set" [.ftvar "a"]
        have := trTy_set rfl (trTy_arrow hT).1
        simp [tyHasNonSmtStr, tysHaveNonSmtStr, isNonSmtStrTyName, this] at hfree
      · poly_shape setRemoveFunc ins [.tcons "Set" [.ftvar "a"], .ftvar "a"]
          out .tcons "Set" [.ftvar "a"]
        have := trTy_set rfl (trTy_arrow hT).1
        simp [tyHasNonSmtStr, tysHaveNonSmtStr, isNonSmtStrTyName, this] at hfree
      · poly_shape setUnionFunc ins [.tcons "Set" [.ftvar "a"], .tcons "Set" [.ftvar "a"]]
          out .tcons "Set" [.ftvar "a"]
        have := trTy_set rfl (trTy_arrow hT).1
        simp [tyHasNonSmtStr, tysHaveNonSmtStr, isNonSmtStrTyName, this] at hfree
      · poly_shape setIntersectFunc ins [.tcons "Set" [.ftvar "a"], .tcons "Set" [.ftvar "a"]]
          out .tcons "Set" [.ftvar "a"]
        have := trTy_set rfl (trTy_arrow hT).1
        simp [tyHasNonSmtStr, tysHaveNonSmtStr, isNonSmtStrTyName, this] at hfree
      · poly_shape setDifferenceFunc ins [.tcons "Set" [.ftvar "a"], .tcons "Set" [.ftvar "a"]]
          out .tcons "Set" [.ftvar "a"]
        have := trTy_set rfl (trTy_arrow hT).1
        simp [tyHasNonSmtStr, tysHaveNonSmtStr, isNonSmtStrTyName, this] at hfree
      · poly_shape seqLengthFunc ins [.tcons "Sequence" [.ftvar "a"]] out .tcons "int" []
        exact selfEnc_seqLength vt hI _
      · poly_shape seqEmptyFunc ins [] out .tcons "Sequence" [.ftvar "a"]
        exact selfEnc_seqEmpty vt hI _
      · poly_shape seqAppendFunc
          ins [.tcons "Sequence" [.ftvar "a"], .tcons "Sequence" [.ftvar "a"]]
          out .tcons "Sequence" [.ftvar "a"]
        exact selfEnc_seqAppend vt hI _
      · poly_shape seqSelectFunc ins [.tcons "Sequence" [.ftvar "a"], .tcons "int" []]
          out .ftvar "a"
        simp only [seqSite?, Core.NameMangling.demangledBaseNameAnyPrefix,
          Core.NameMangling.demangleFuncNameAnyPrefix,
          copyPrefixOf_S (name := "Sequence.select") rfl, Option.bind_none,
          seqBound?, seqElemTy?, LMonoTy.arrow, Option.bind_some] at hsq
        simp only [tyHasNonSmtStr, tysHaveNonSmtStr, isNonSmtStrTyName] at hfree
        split at hsq <;> simp_all
      · poly_shape seqSelectUnsafeFunc ins [.tcons "Sequence" [.ftvar "a"], .tcons "int" []]
          out .ftvar "a"
        simp only [seqSite?, Core.NameMangling.demangledBaseNameAnyPrefix,
          Core.NameMangling.demangleFuncNameAnyPrefix,
          copyPrefixOf_S (name := "Sequence.select!") rfl, Option.bind_none,
          seqBound?, seqElemTy?, LMonoTy.arrow, Option.bind_some] at hsq
        simp only [tyHasNonSmtStr, tysHaveNonSmtStr, isNonSmtStrTyName] at hfree
        split at hsq <;> simp_all
      · poly_shape seqBuildFunc ins [.tcons "Sequence" [.ftvar "a"], .ftvar "a"]
          out .tcons "Sequence" [.ftvar "a"]
        exact selfEnc_seqBuild vt hI _
      · poly_shape seqUpdateFunc ins [.tcons "Sequence" [.ftvar "a"], .tcons "int" [], .ftvar "a"]
          out .tcons "Sequence" [.ftvar "a"]
        simp only [seqSite?, Core.NameMangling.demangledBaseNameAnyPrefix,
          Core.NameMangling.demangleFuncNameAnyPrefix,
          copyPrefixOf_S (name := "Sequence.update") rfl, Option.bind_none,
          seqBound?, seqElemTy?, LMonoTy.arrow, Option.bind_some] at hsq
        simp only [tyHasNonSmtStr, tysHaveNonSmtStr, isNonSmtStrTyName] at hfree
        split at hsq <;> simp_all
      · poly_shape seqUpdateUnsafeFunc
          ins [.tcons "Sequence" [.ftvar "a"], .tcons "int" [], .ftvar "a"]
          out .tcons "Sequence" [.ftvar "a"]
        simp only [seqSite?, Core.NameMangling.demangledBaseNameAnyPrefix,
          Core.NameMangling.demangleFuncNameAnyPrefix,
          copyPrefixOf_S (name := "Sequence.update!") rfl, Option.bind_none,
          seqBound?, seqElemTy?, LMonoTy.arrow, Option.bind_some] at hsq
        simp only [tyHasNonSmtStr, tysHaveNonSmtStr, isNonSmtStrTyName] at hfree
        split at hsq <;> simp_all
      · poly_shape seqContainsFunc ins [.tcons "Sequence" [.ftvar "a"], .ftvar "a"]
          out .tcons "bool" []
        simp only [cmpUnsafe, LMonoTy.arrow, seqContains_base] at hc
        exact selfEnc_seqContains vt hI _ (by simpa using hc)
      · poly_shape seqTakeFunc ins [.tcons "Sequence" [.ftvar "a"], .tcons "int" []]
          out .tcons "Sequence" [.ftvar "a"]
        simp only [seqSite?, Core.NameMangling.demangledBaseNameAnyPrefix,
          Core.NameMangling.demangleFuncNameAnyPrefix,
          copyPrefixOf_S (name := "Sequence.take") rfl, Option.bind_none,
          seqBound?, seqElemTy?, LMonoTy.arrow, Option.bind_some] at hsq
        simp only [tyHasNonSmtStr, tysHaveNonSmtStr, isNonSmtStrTyName] at hfree
        split at hsq <;> simp_all
      · poly_shape seqTakeUnsafeFunc ins [.tcons "Sequence" [.ftvar "a"], .tcons "int" []]
          out .tcons "Sequence" [.ftvar "a"]
        simp only [seqSite?, Core.NameMangling.demangledBaseNameAnyPrefix,
          Core.NameMangling.demangleFuncNameAnyPrefix,
          copyPrefixOf_S (name := "Sequence.take!") rfl, Option.bind_none,
          seqBound?, seqElemTy?, LMonoTy.arrow, Option.bind_some] at hsq
        simp only [tyHasNonSmtStr, tysHaveNonSmtStr, isNonSmtStrTyName] at hfree
        split at hsq <;> simp_all
      · poly_shape seqDropFunc ins [.tcons "Sequence" [.ftvar "a"], .tcons "int" []]
          out .tcons "Sequence" [.ftvar "a"]
        simp only [seqSite?, Core.NameMangling.demangledBaseNameAnyPrefix,
          Core.NameMangling.demangleFuncNameAnyPrefix,
          copyPrefixOf_S (name := "Sequence.drop") rfl, Option.bind_none,
          seqBound?, seqElemTy?, LMonoTy.arrow, Option.bind_some] at hsq
        simp only [tyHasNonSmtStr, tysHaveNonSmtStr, isNonSmtStrTyName] at hfree
        split at hsq <;> simp_all
      · poly_shape seqDropUnsafeFunc ins [.tcons "Sequence" [.ftvar "a"], .tcons "int" []]
          out .tcons "Sequence" [.ftvar "a"]
        simp only [seqSite?, Core.NameMangling.demangledBaseNameAnyPrefix,
          Core.NameMangling.demangleFuncNameAnyPrefix,
          copyPrefixOf_S (name := "Sequence.drop!") rfl, Option.bind_none,
          seqBound?, seqElemTy?, LMonoTy.arrow, Option.bind_some] at hsq
        simp only [tyHasNonSmtStr, tysHaveNonSmtStr, isNonSmtStrTyName] at hfree
        split at hsq <;> simp_all
      · simp [triggerOpNames] at htg
      · -- `Set#diff`: a set of a type holding a non-SMT string, which `trTy` refuses.
        poly_shape setDiffFunc ins [.tcons "Set" [.ftvar "a"], .tcons "Set" [.ftvar "a"]]
          out .ftvar "a"
        have := trTy_set rfl (trTy_arrow hT).1
        simp [tyHasNonSmtStr, tysHaveNonSmtStr, isNonSmtStrTyName, this] at hfree
      · -- `Map.split`: at an `eqSafe` heap type (`cmpUnsafe` fails closed elsewhere).
        poly_shape mapSplitFunc ins [.tcons "Map" [.ftvar "k", .ftvar "v"], .tcons "Map" [.ftvar "k", .ftvar "v"], .tcons "Map" [.ftvar "k", .ftvar "v"], .ftvar "v"] out .tcons "bool" []
        have hb : Core.NameMangling.demangledBaseNameAnyPrefix "Map.split" = "Map.split" := by
          decide
        have hc' : eqSafe (.tcons "Map" [LMonoTy.subst S (.ftvar "k"),
            LMonoTy.subst S (.ftvar "v")]) = true := by
          simpa [cmpUnsafe, hb, LMonoTy.arrow] using hc
        simp only [eqSafe, Bool.and_eq_true, Bool.not_eq_true'] at hc'
        exact enc_mapSplit_of vt hSplit hSplit _ _ hc'.1 hc'.2
      · -- `Map.sepConj`: at an `eqSafe` heap type (`cmpUnsafe` fails closed elsewhere).
        poly_shape mapSepConjFunc ins [.tcons "Map" [.ftvar "k", .ftvar "v"], .tcons "arrow" [.tcons "Map" [.ftvar "k", .ftvar "v"], .tcons "bool" []], .tcons "arrow" [.tcons "Map" [.ftvar "k", .ftvar "v"], .tcons "bool" []], .ftvar "v"] out .tcons "bool" []
        have hb : Core.NameMangling.demangledBaseNameAnyPrefix "Map.sepConj" = "Map.sepConj" := by
          decide
        have hc' : eqSafe (.tcons "Map" [LMonoTy.subst S (.ftvar "k"),
            LMonoTy.subst S (.ftvar "v")]) = true := by
          simpa [cmpUnsafe, hb, LMonoTy.arrow] using hc
        simp only [eqSafe, Bool.and_eq_true, Bool.not_eq_true'] at hc'
        exact enc_mapSepConj_of vt hSepConj hSepConj _ _ hc'.1 hc'.2
      · -- `Map.sepImp`: `cmpUnsafe` fails closed at every type holding a non-SMT string.
        poly_shape mapSepImpFunc ins [.tcons "Map" [.ftvar "k", .ftvar "v"], .tcons "arrow" [.tcons "Map" [.ftvar "k", .ftvar "v"], .tcons "bool" []], .tcons "arrow" [.tcons "Map" [.ftvar "k", .ftvar "v"], .tcons "bool" []], .ftvar "v"] out .tcons "bool" []
        have hb : Core.NameMangling.demangledBaseNameAnyPrefix "Map.sepImp" = "Map.sepImp" := by
          decide
        exact absurd (by simpa [cmpUnsafe, hb] using hc) hfree


/-! ## The names of the factory's partial `Sequence` operations -/

/-- The bound of a factory `Sequence` operation at a carrier site is its own (`seqBound?`). -/
theorem seqSite_S {name : String} (h : name.toList.head? = some 'S') {ty : Option Lambda.LMonoTy}
    {base : String} {b : SeqBound} {a : Lambda.LMonoTy}
    (hs : seqSite? name ty = some (base, b, a)) : seqBound? name = some b := by
  simp only [seqSite?, Core.NameMangling.demangledBaseNameAnyPrefix,
    Core.NameMangling.demangleFuncNameAnyPrefix, copyPrefixOf_S h, Option.bind_none] at hs
  split at hs
  · rename_i b' a' hb ha
    split at hs
    · cases hs; exact hb
    · cases hs
  · cases hs

/-! ## The result types of the partial `Sequence` operations -/

set_option maxRecDepth 1000 in -- fails at 512, builds at 1000
/-- **An instance of `Sequence.select` or `Sequence.select!`** on sequences of `a` returns `a`. -/
theorem seqSelect_inst {RF : Lambda.Factory CoreLParams} {name : String}
    (hn : name = "Sequence.select" ∨ name = "Sequence.select!")
    (hRF : RF.get? name = Core.Factory.get? name) {a r : Lambda.LMonoTy}
    (h : FactoryInst RF name (.arrow (.tcons "Sequence" [a]) (.arrow .int r))) : r = a := by
  obtain ⟨f, hf, S, hS⟩ := h
  rw [hRF] at hf
  have e : f = seqSelectFunc.func ∨ f = seqSelectUnsafeFunc.func := by
    rcases hn with rfl | rfl
    · exact .inl (Option.some.inj (hf.symm.trans (get?_wf (wf := seqSelectFunc) (by wf_mem))))
    · exact .inr (Option.some.inj (hf.symm.trans
        (get?_wf (wf := seqSelectUnsafeFunc) (by wf_mem))))
  have hi : f.inputs.map Prod.snd =
      ([.tcons "Sequence" [.ftvar "a"], .int] : List Lambda.LMonoTy) := by
    rcases e with rfl | rfl <;> rfl
  have ho : f.output = (.ftvar "a" : Lambda.LMonoTy) := by rcases e with rfl | rfl <;> rfl
  simp only [Lambda.LFuncG.instTy] at hS
  rw [hi, ho] at hS
  simp only [List.map, Lambda.LMonoTy.subst_tcons, Lambda.LMonoTys.subst_eq_map,
    Lambda.LMonoTy.mkArrow', Lambda.LMonoTy.arrow, Lambda.LMonoTy.tcons.injEq,
    List.cons.injEq] at hS
  obtain ⟨-, ⟨-, ha, -⟩, ⟨-, -, hr, -⟩, -⟩ := hS
  rw [hr, ha]

set_option maxRecDepth 1000 in -- fails at 512, builds at 1000
/-- **An instance of `Sequence.update` or `Sequence.update!`** on sequences of `a` takes an `a` and
    returns a sequence of `a`. -/
theorem seqUpdate_inst {RF : Lambda.Factory CoreLParams} {name : String}
    (hn : name = "Sequence.update" ∨ name = "Sequence.update!")
    (hRF : RF.get? name = Core.Factory.get? name) {a r : Lambda.LMonoTy}
    (h : FactoryInst RF name (.arrow (.tcons "Sequence" [a]) (.arrow .int r))) :
    r = .arrow a (.tcons "Sequence" [a]) := by
  obtain ⟨f, hf, S, hS⟩ := h
  rw [hRF] at hf
  have e : f = seqUpdateFunc.func ∨ f = seqUpdateUnsafeFunc.func := by
    rcases hn with rfl | rfl
    · exact .inl (Option.some.inj (hf.symm.trans (get?_wf (wf := seqUpdateFunc) (by wf_mem))))
    · exact .inr (Option.some.inj (hf.symm.trans
        (get?_wf (wf := seqUpdateUnsafeFunc) (by wf_mem))))
  have hi : f.inputs.map Prod.snd =
      ([.tcons "Sequence" [.ftvar "a"], .int, .ftvar "a"] : List Lambda.LMonoTy) :=
    by rcases e with rfl | rfl <;> rfl
  have ho : f.output = (.tcons "Sequence" [.ftvar "a"] : Lambda.LMonoTy) := by
    rcases e with rfl | rfl <;> rfl
  simp only [Lambda.LFuncG.instTy] at hS
  rw [hi, ho] at hS
  simp only [List.map, Lambda.LMonoTy.subst_tcons, Lambda.LMonoTys.subst_eq_map,
    Lambda.LMonoTy.mkArrow', Lambda.LMonoTy.arrow, Lambda.LMonoTy.tcons.injEq,
    List.cons.injEq] at hS
  obtain ⟨-, ⟨-, ha, -⟩, ⟨-, -, hr, -⟩, -⟩ := hS
  rw [hr, ← ha]; rfl

set_option maxRecDepth 1000 in -- fails at 512, builds at 1000
/-- **An instance of `Sequence.take` or `Sequence.take!`** on sequences of `a` returns a sequence
    of `a`. -/
theorem seqTake_inst {RF : Lambda.Factory CoreLParams} {name : String}
    (hn : name = "Sequence.take" ∨ name = "Sequence.take!")
    (hRF : RF.get? name = Core.Factory.get? name) {a r : Lambda.LMonoTy}
    (h : FactoryInst RF name (.arrow (.tcons "Sequence" [a]) (.arrow .int r))) :
    r = .tcons "Sequence" [a] := by
  obtain ⟨f, hf, S, hS⟩ := h
  rw [hRF] at hf
  have e : f = seqTakeFunc.func ∨ f = seqTakeUnsafeFunc.func := by
    rcases hn with rfl | rfl
    · exact .inl (Option.some.inj (hf.symm.trans (get?_wf (wf := seqTakeFunc) (by wf_mem))))
    · exact .inr (Option.some.inj (hf.symm.trans
        (get?_wf (wf := seqTakeUnsafeFunc) (by wf_mem))))
  have hi : f.inputs.map Prod.snd =
      ([.tcons "Sequence" [.ftvar "a"], .int] : List Lambda.LMonoTy) :=
    by rcases e with rfl | rfl <;> rfl
  have ho : f.output = (.tcons "Sequence" [.ftvar "a"] : Lambda.LMonoTy) := by
    rcases e with rfl | rfl <;> rfl
  simp only [Lambda.LFuncG.instTy] at hS
  rw [hi, ho] at hS
  simp only [List.map, Lambda.LMonoTy.subst_tcons, Lambda.LMonoTys.subst_eq_map,
    Lambda.LMonoTy.mkArrow', Lambda.LMonoTy.arrow, Lambda.LMonoTy.tcons.injEq,
    List.cons.injEq] at hS
  obtain ⟨-, ⟨-, ha, -⟩, ⟨-, -, hr, -⟩, -⟩ := hS
  rw [hr, ← ha]

set_option maxRecDepth 1000 in -- fails at 512, builds at 1000
/-- **An instance of `Sequence.drop` or `Sequence.drop!`** on sequences of `a` returns a sequence
    of `a`. -/
theorem seqDrop_inst {RF : Lambda.Factory CoreLParams} {name : String}
    (hn : name = "Sequence.drop" ∨ name = "Sequence.drop!")
    (hRF : RF.get? name = Core.Factory.get? name) {a r : Lambda.LMonoTy}
    (h : FactoryInst RF name (.arrow (.tcons "Sequence" [a]) (.arrow .int r))) :
    r = .tcons "Sequence" [a] := by
  obtain ⟨f, hf, S, hS⟩ := h
  rw [hRF] at hf
  have e : f = seqDropFunc.func ∨ f = seqDropUnsafeFunc.func := by
    rcases hn with rfl | rfl
    · exact .inl (Option.some.inj (hf.symm.trans (get?_wf (wf := seqDropFunc) (by wf_mem))))
    · exact .inr (Option.some.inj (hf.symm.trans
        (get?_wf (wf := seqDropUnsafeFunc) (by wf_mem))))
  have hi : f.inputs.map Prod.snd =
      ([.tcons "Sequence" [.ftvar "a"], .int] : List Lambda.LMonoTy) :=
    by rcases e with rfl | rfl <;> rfl
  have ho : f.output = (.tcons "Sequence" [.ftvar "a"] : Lambda.LMonoTy) := by
    rcases e with rfl | rfl <;> rfl
  simp only [Lambda.LFuncG.instTy] at hS
  rw [hi, ho] at hS
  simp only [List.map, Lambda.LMonoTy.subst_tcons, Lambda.LMonoTys.subst_eq_map,
    Lambda.LMonoTy.mkArrow', Lambda.LMonoTy.arrow, Lambda.LMonoTy.tcons.injEq,
    List.cons.injEq] at hS
  obtain ⟨-, ⟨-, ha, -⟩, ⟨-, -, hr, -⟩, -⟩ := hS
  rw [hr, ← ha]

/-- **A standard target reads the factory's partial `Sequence` operations on the encodings in
    range** (`SeqSiteOps.inRange` at a name of `Core.Factory`): by the operation's result type
    (`seqSelect_inst`...) and its meaning in range in both models (`seqSelect_in`...), the range
    condition reading the standard length. -/
theorem seqSiteInRange_core {tc : Lambda.TyConstrInterp} {I J : Lambda.OpInterp tc}
    {RF : Lambda.Factory CoreLParams} (vt : Lambda.TyVarVal) (hI : Lambda.MapSeqStandard tc I)
    (hJ : Lambda.MapSeqStandard tc J) (name : String) (hS : name.toList.head? = some 'S')
    (hRF : RF.get? name = Core.Factory.get? name) (a r : Lambda.LMonoTy) (base : String)
    (b : SeqBound)
    (hsite : seqSite? name (some (.arrow (.tcons "Sequence" [a]) (.arrow .int r))) =
      some (base, b, a))
    (hinst : FactoryInst RF name (.arrow (.tcons "Sequence" [a]) (.arrow .int r)))
    (s : Lambda.TyDenote tc vt (.tcons "Sequence" [a]))
    (s' : Lambda.TyDenote tc vt (.tcons "Sequence" [trMono a]))
    (hs : EncRel vt (.tcons "Sequence" [a]) s s') (i : Int) (h0 : 0 ≤ i)
    (hlenJ : J (seqLengthName name (trMono a))
      ((Lambda.LMonoTy.arrow (.tcons "Sequence" [trMono a]) .int).substTyVars vt) =
      J "Sequence.length" ((Lambda.LMonoTy.arrow (.tcons "Sequence" [trMono a]) .int).substTyVars vt))
    (hb : seqBoundOk b i ((J (seqLengthName name (trMono a))
      ((Lambda.LMonoTy.arrow (.tcons "Sequence" [trMono a]) .int).substTyVars vt) :
        Lambda.TyDenote tc vt (.tcons "Sequence" [trMono a]) → Int) s')) :
    EncRel vt r
      ((I name ((Lambda.LMonoTy.arrow (.tcons "Sequence" [a]) (.arrow .int r)).substTyVars vt) :
        Lambda.TyDenote tc vt (.tcons "Sequence" [a]) → Int → Lambda.TyDenote tc vt r) s i)
      ((J name ((trMono (.arrow (.tcons "Sequence" [a]) (.arrow .int r))).substTyVars vt) :
        Lambda.TyDenote tc vt (.tcons "Sequence" [trMono a]) → Int →
          Lambda.TyDenote tc vt (trMono r)) s' i) := by
  have hbd := seqSite_S hS hsite
  rw [hlenJ] at hb
  erw [hJ.length] at hb
  unfold seqBound? at hbd
  split at hbd <;> simp only [Option.some.injEq, reduceCtorEq] at hbd <;> subst hbd <;>
    simp only [seqBoundOk] at hb
  · obtain rfl := seqSelect_inst (.inl rfl) hRF hinst
    exact TermProps.seqSelect_in vt hI hJ _ (.inl rfl) _ s s' hs i h0 hb
  · obtain rfl := seqSelect_inst (.inr rfl) hRF hinst
    exact TermProps.seqSelect_in vt hI hJ _ (.inr rfl) _ s s' hs i h0 hb
  · obtain rfl := seqUpdate_inst (.inl rfl) hRF hinst
    exact TermProps.seqUpdate_in vt hI hJ _ (.inl rfl) a s s' hs i h0 hb
  · obtain rfl := seqUpdate_inst (.inr rfl) hRF hinst
    exact TermProps.seqUpdate_in vt hI hJ _ (.inr rfl) a s s' hs i h0 hb
  · obtain rfl := seqTake_inst (.inl rfl) hRF hinst
    exact TermProps.seqTake_in vt hI hJ _ (.inl rfl) a s s' hs i h0 hb
  · obtain rfl := seqTake_inst (.inr rfl) hRF hinst
    exact TermProps.seqTake_in vt hI hJ _ (.inr rfl) a s s' hs i h0 hb
  · obtain rfl := seqDrop_inst (.inl rfl) hRF hinst
    exact TermProps.seqDrop_in vt hI hJ _ (.inl rfl) a s s' hs i h0 hb
  · obtain rfl := seqDrop_inst (.inr rfl) hRF hinst
    exact TermProps.seqDrop_in vt hI hJ _ (.inr rfl) a s s' hs i h0 hb

/-- **`SeqSiteParts` from its cases**: at each partial `Sequence` operation at a carrier site,
    either a function of `Core.Factory` in standard source and target models
    (`seqSiteInRange_core`), or an operator the target reads on the encodings at every argument
    (a lifted one), and the fallback read as the encoding of the operation. -/
theorem seqSiteParts_of {tc : Lambda.TyConstrInterp} {I J : Lambda.OpInterp tc}
    {RF : Lambda.Factory CoreLParams} {P : String} (vt : Lambda.TyVarVal) (hI : Lambda.MapSeqStandard tc I)
    (hJ : Lambda.MapSeqStandard tc J)
    (hcase : ∀ name a r base b,
      seqSite? name (some (.arrow (.tcons "Sequence" [a]) (.arrow .int r))) = some (base, b, a) →
      FactoryInst RF name (.arrow (.tcons "Sequence" [a]) (.arrow .int r)) →
      (name.toList.head? = some 'S' ∧ RF.get? name = Core.Factory.get? name ∧
        J (seqLengthName name (trMono a))
          ((Lambda.LMonoTy.arrow (.tcons "Sequence" [trMono a]) .int).substTyVars vt) =
        J "Sequence.length"
          ((Lambda.LMonoTy.arrow (.tcons "Sequence" [trMono a]) .int).substTyVars vt)) ∨
        EncRel vt (.arrow (.tcons "Sequence" [a]) (.arrow .int r))
          (I name
            ((Lambda.LMonoTy.arrow (.tcons "Sequence" [a]) (.arrow .int r)).substTyVars vt))
          (J (canonOp ⟨name, ()⟩ (some (.arrow (.tcons "Sequence" [a]) (.arrow .int r)))).name
            ((trMono (.arrow (.tcons "Sequence" [a]) (.arrow .int r))).substTyVars vt)))
    (hoff : ∀ name a r base b,
      seqSite? name (some (.arrow (.tcons "Sequence" [a]) (.arrow .int r))) = some (base, b, a) →
      FactoryInst RF name (.arrow (.tcons "Sequence" [a]) (.arrow .int r)) →
      (∃ t', trTy (.arrow (.tcons "Sequence" [a]) (.arrow .int r)) = .ok t') →
      encShaped (.arrow (.tcons "Sequence" [a]) (.arrow .int r)) = true →
      EncRel vt (.arrow (.tcons "Sequence" [a]) (.arrow .int r))
        (I name ((Lambda.LMonoTy.arrow (.tcons "Sequence" [a]) (.arrow .int r)).substTyVars vt))
        (J (seqOffName P name a)
          ((trMono (.arrow (.tcons "Sequence" [a]) (.arrow .int r))).substTyVars vt))) :
    SeqSiteParts P RF I J vt where
  inRange name a r base b hsite hinst _ s s' hs i h0 hb := by
    rcases hcase name a r base b hsite hinst with ⟨hS, hRF, hlen⟩ | henc
    · rw [canonOp_of_not_copy _ (copyPrefixOf_S hS)]
      exact seqSiteInRange_core vt hI hJ name hS hRF a r base b hsite hinst s s' hs i h0 hlen hb
    · exact henc s s' hs i i HEq.rfl
  off name a r base b hsite hinst hT hsh := hoff name a r base b hsite hinst hT hsh

/-! ## The functions the target model lifts -/

/-- The monomorphic type of a function: its inputs' types to its output's. -/
@[expose] def fnTy (f : Lambda.LFunc CoreLParams) : Lambda.LMonoTy :=
  Lambda.LMonoTy.mkArrow' f.output (f.inputs.toList.map Prod.snd)

/-- **What the target model lifts at a function `g` of the translation's factory**, from the
    source's factory `RF`:
    - a program function, its source of the same name, monomorphic, at its type;
    - the fallback a recursive function `f` declares (`trFuncOff`), `f` (the function the source's
      factory finds under `f`'s name), at its type;
    - `StringsToSmt.CastU8Off`, `U16Str.CastU8` (`castU8OffSpec`);
    - a partial `Sequence` operation's fallback, the operation at its carrier site's type. -/
@[expose] def LiftGood (P : String) (RF : Lambda.Factory CoreLParams) (l : TermProps.LiftSpec)
    (g : Lambda.LFunc CoreLParams) : Prop :=
  (l.src = l.name ∧ ¬ IsCoreName l.name ∧ ∃ f, RF.get? l.name = some f ∧ f.typeArgs = [] ∧
      l.ty = fnTy f) ∨
    (¬ IsCoreName l.src ∧ ∃ (f : Function) (off : Option Expression.Ident)
      (q : Option Function × Function) (o : Function), trFuncOff P off f = .ok q ∧
      q.1 = some o ∧ g = o.toLFunc ∧ l.src = f.name.name ∧ RF.get? l.src = some f.toLFunc ∧
      f.typeArgs = [] ∧ l.ty = fnTy f.toLFunc) ∨
    l = TermProps.castU8OffSpec P ∨
    ∃ base b a, seqSite? l.src (some l.ty) = some (base, b, a) ∧ l.name = seqOffName P l.src a ∧
      FactoryInst RF l.src l.ty

/-- A program function of the source, monomorphic and at a type the encoding reaches, has a spec
    to lift its translation from. -/
theorem liftGood_fn {P : String} {RF : Lambda.Factory CoreLParams} {g f : Lambda.LFunc CoreLParams}
    (hf : RF.get? g.name.name = some f) (hmono : f.typeArgs = []) (hcore : ¬ IsCoreName g.name.name)
    (hsh : encShaped (fnTy f) = true) :
    ∃ l : TermProps.LiftSpec, l.name = g.name.name ∧ LiftGood P RF l g :=
  ⟨⟨g.name.name, g.name.name, fnTy f, hsh⟩, rfl, .inl ⟨rfl, hcore, f, hf, hmono, rfl⟩⟩

/-- The fallback a recursive function declares has a spec to lift it from that function. -/
theorem liftGood_off {P : String} {RF : Lambda.Factory CoreLParams} {f o : Function}
    {off : Option Expression.Ident} {q : Option Function × Function}
    (hq : trFuncOff P off f = .ok q) (ho : q.1 = some o)
    (hf : RF.get? f.name.name = some f.toLFunc) (hmono : f.typeArgs = [])
    (hcore : ¬ IsCoreName f.name.name) (hsh : encShaped (fnTy f.toLFunc) = true) :
    ∃ l : TermProps.LiftSpec, l.name = o.toLFunc.name.name ∧ LiftGood P RF l o.toLFunc :=
  ⟨⟨f.name.name, o.toLFunc.name.name, fnTy f.toLFunc, hsh⟩, rfl,
    .inr (.inl ⟨hcore, f, off, q, o, hq, ho, rfl, rfl, hf, hmono, rfl⟩)⟩

end Core.StringsToSmt.Model

end -- public section
