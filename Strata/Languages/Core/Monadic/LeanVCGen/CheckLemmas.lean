/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Monadic.LeanVCGen.EvalLemmas
public import Strata.DL.Imperative.Monadic.Checks
import all Strata.DL.Lambda.LTy
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval

/-! # Reading checks and loop invariants

The check reading of a per-assertion certificate is `chkKeep (DenoteBasedInterp F) keep w`: it
reads the assertions selected by `keep` in the world `w` of the `.deductive` claim over the
Lambda factory `F`, accepts every other assertion, and reads assumptions and covers as `chkOf`
does. This file states how that reading treats each event:

- a selected assertion captured under a runtime factory over `F` is accepted when its condition
  evaluates to `true` (`chkKeep_kept`, and the equation `chkKeep_event_assert`), and so is a
  selected check-only assertion (`chkKeep_event_check`);
- an assertion not selected is accepted (`chkKeep_unkept`);
- assumptions and covers are read as `chkOf` reads them (`chkKeep_assume`, `chkKeep_cover`).

It also defines the loop invariant of a structured loop read from its syntax (`invOf`), the
annotation the Lean verification modes give a structured loop, and the reference runtime's typing tests on integers and
Booleans, which the generated conditions of `init` and `set` commands mention.

It restates the check readings with the factory hypothesis first (`chkKeep_event_assert_of`,
`chkKeep_assert_of`, `chkKeep_event_check_of`, `chkKeep_check_of`, `chkOf_event_assume_of`), the
form in which the closers instantiate them, and
holds the equations of Core's procedure headers, call arguments and runtime values that the
closers rewrite with (`inputParams_eq`, `outputParams_eq`, `mkFvar_eq`, `ref_isVal_int`, ...).

Key definitions: `invOf`. Key theorems: `chkKeep_kept`, `chkKeep_unkept`, `chkKeep_assume`,
`chkKeep_event_assert`, `chkKeep_event_assert_of`, `chkKeep_event_check`,
`chkKeep_event_check_of`.
-/

namespace Core.Monadic.LeanVCGen

open Core Core.Monadic Imperative Imperative.Monadic Lambda

public section

/-! ## The check reading of one assertion -/

/-- **Kept assertion.** The reading of the assertions selected by `keep` accepts an assertion,
    selected or not, captured under a runtime factory over `F` whose condition evaluates to
    `true`. -/
theorem chkKeep_kept {F : Lambda.Factory CoreLParams}
    {keep : EventArg Expression → Prop} {w : (Core.Logic.DenoteBasedInterp F).World}
    {c : EventArg Expression} (hF : c.factory.factory = F)
    (he : Expression.eval c.factory c.store c.expr = some (HasBool.ttVal c.factory)) :
    chkKeep (Core.Logic.DenoteBasedInterp F) keep w (.assert c) = Bool.true := by
  simp only [chkKeep, decide_eq_true_eq]
  exact fun _ => .inl ⟨hF, he⟩

/-- **Unkept assertion.** The reading of the assertions selected by `keep` accepts every
    assertion that `keep` does not select. -/
theorem chkKeep_unkept {I : ConditionInterp Expression} {keep : EventArg Expression → Prop}
    {w : I.World} {c : EventArg Expression} (hk : ¬ keep c) :
    chkKeep I keep w (.assert c) = Bool.true := by
  simp only [chkKeep, decide_eq_true_eq]
  exact fun h => absurd h hk

/-- **Assumption.** The reading of the assertions selected by `keep` reads an assumption as
    `chkOf` does. -/
theorem chkKeep_assume (I : ConditionInterp Expression) (keep : EventArg Expression → Prop)
    (w : I.World) (c : EventArg Expression) :
    chkKeep I keep w (.assume c) = chkOf I w (.assume c) := rfl

/-- The reading of the assertions selected by `keep` reads a cover as `chkOf` does. -/
theorem chkKeep_cover (I : ConditionInterp Expression) (keep : EventArg Expression → Prop)
    (w : I.World) (c : EventArg Expression) :
    chkKeep I keep w (.cover c) = chkOf I w (.cover c) := rfl

open Classical in
/-- The reading of the assertions selected by `keep` accepts an assertion command's event,
    captured under a runtime factory over `F`, exactly when the event is not selected or its
    condition evaluates to `true`. -/
theorem chkKeep_event_assert {F : Lambda.Factory CoreLParams}
    {keep : EventArg Expression → Prop} {w : (Core.Logic.DenoteBasedInterp F).World}
    {l : String} {e : Expression.Expr} {md : MetaData Expression} {f : Expression.Factory}
    {σ : Expression.Ident → Option Expression.Val} (hF : f.factory = F) :
    chkKeep (Core.Logic.DenoteBasedInterp F) keep w (Ref.event .assert l e md f σ) =
      decide (keep ⟨f, σ, l, e, md⟩ →
        LExpr.denoteEval f σ e = some (SemValue.ofBool f.model.tcInterp Bool.true)) := by
  show decide _ = decide _
  refine decide_eq_decide.mpr (imp_congr_right fun _ => ?_)
  exact ⟨fun h => h.elim (·.2) fun h' => absurd hF h'.1, fun h => .inl ⟨hF, h⟩⟩

open Classical in
/-- The reading of the assertions selected by `keep` accepts a check-only assertion command's
    event, captured under a runtime factory over `F`, exactly when the event is not selected or
    its condition evaluates to `true`. -/
theorem chkKeep_event_check {F : Lambda.Factory CoreLParams}
    {keep : EventArg Expression → Prop} {w : (Core.Logic.DenoteBasedInterp F).World}
    {l : String} {e : Expression.Expr} {md : MetaData Expression} {f : Expression.Factory}
    {σ : Expression.Ident → Option Expression.Val} (hF : f.factory = F) :
    chkKeep (Core.Logic.DenoteBasedInterp F) keep w (Ref.event .check l e md f σ) =
      decide (keep ⟨f, σ, l, e, md⟩ →
        LExpr.denoteEval f σ e = some (SemValue.ofBool f.model.tcInterp Bool.true)) := by
  show decide _ = decide _
  refine decide_eq_decide.mpr (imp_congr_right fun _ => ?_)
  exact ⟨fun h => h.elim (·.2) fun h' => absurd hF h'.1, fun h => .inl ⟨hF, h⟩⟩

open Classical in
/-- The `.deductive` reading accepts an assumption command's event, captured under a runtime
    factory over `F`, exactly when its condition evaluates to `true`. -/
theorem chkOf_event_assume {F : Lambda.Factory CoreLParams}
    {w : (Core.Logic.DenoteBasedInterp F).World} {l : String} {e : Expression.Expr}
    {md : MetaData Expression} {f : Expression.Factory}
    {σ : Expression.Ident → Option Expression.Val} (hF : f.factory = F) :
    chkOf (Core.Logic.DenoteBasedInterp F) w (Ref.event .assume l e md f σ) =
      decide (LExpr.denoteEval f σ e = some (SemValue.ofBool f.model.tcInterp Bool.true)) := by
  show decide _ = decide _
  refine decide_eq_decide.mpr ?_
  exact ⟨fun h => h.elim (·.2) fun h' => absurd hF h'.1, fun h => .inl ⟨hF, h⟩⟩

/-! ## The reference runtime's typing tests -/

/-- An integer of the factory `f` is a value of type `int`. -/
theorem ref_ofTy_int (f : Expression.Factory) (i : Int) :
    Ref.ofTy f (SemValue.ofInt f.model.tcInterp i) (.forAll [] (.tcons "int" [])) = Bool.true := by
  simp only [Ref, Runtime.ofPure, decide_eq_true_eq]
  exact ⟨rfl, rfl⟩

/-- A Boolean of the factory `f` is a value of type `bool`. -/
theorem ref_ofTy_bool (f : Expression.Factory) (b : Bool) :
    Ref.ofTy f (SemValue.ofBool f.model.tcInterp b) (.forAll [] (.tcons "bool" [])) =
      Bool.true := by
  simp only [Ref, Runtime.ofPure, decide_eq_true_eq]
  exact ⟨rfl, rfl⟩

/-- Two Booleans of the factory `f` share a stored type. -/
theorem ref_storedTy_bool (f : Expression.Factory) (a b : Bool) :
    Ref.storedTy f (SemValue.ofBool f.model.tcInterp a)
      (SemValue.ofBool f.model.tcInterp b) = Bool.true := by
  simp only [Ref, Runtime.ofPure, decide_eq_true_eq]
  exact ⟨.forAll [] .bool, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-! ## Loop invariants -/

/-- The invariant of a structured loop read from its syntax, the annotation of its iteration: for
    a loop `.loop g m invs body md`, the runtime factory of the environment is over `F`, and every
    invariant expression of `invs` evaluates to `true`; every other statement gets `True`. It
    does not depend on the pending events. -/
@[expose] def invOf (F : Lambda.Factory CoreLParams) :
    Statement → REnv Expression Ref → List (Event Expression) → Prop
  | .loop _ _ invs _ _, ρ, _ => ρ.factory.factory = F ∧
      ∀ le ∈ invs, (Ref.eval ρ.factory ρ.store le.2).bind (Ref.asBool ρ.factory) = some Bool.true
  | _, _, _ => True

/-! ## Check readings with the factory hypothesis first

The check readings of `CheckLemmas` with the hypothesis that fixes the factories first, so that
a tactic can instantiate them at one hypothesis and use them as rewriting rules. -/

open Classical in
/-- The reading of the assertions selected by `keep` accepts an assertion command's event,
    captured under a runtime factory `f` over `F`, exactly when the event is not selected or its
    condition evaluates to `true`. -/
theorem chkKeep_event_assert_of {F : Lambda.Factory Core.CoreLParams} {f : Expression.Factory}
    (hF : f.factory = F) {keep : EventArg Expression → Prop}
    {w : (Core.Logic.DenoteBasedInterp F).World} {l : String} {e : Expression.Expr}
    {md : MetaData Expression} {σ : Expression.Ident → Option Expression.Val} :
    chkKeep (Core.Logic.DenoteBasedInterp F) keep w (Ref.event .assert l e md f σ) =
      decide (keep ⟨f, σ, l, e, md⟩ →
        Lambda.LExpr.denoteEval f σ e = some (Lambda.SemValue.ofBool f.model.tcInterp Bool.true)) :=
  chkKeep_event_assert hF

open Classical in
/-- The reading of the assertions selected by `keep` accepts an assertion event written as a
    structure, captured under a runtime factory `f` over `F`, exactly when the event is not
    selected or its condition evaluates to `true`. -/
theorem chkKeep_assert_of {F : Lambda.Factory Core.CoreLParams} {f : Expression.Factory}
    (hF : f.factory = F) {keep : EventArg Expression → Prop}
    {w : (Core.Logic.DenoteBasedInterp F).World} {σ : Expression.Ident → Option Expression.Val}
    {l : String} {e : Expression.Expr} {md : MetaData Expression} :
    chkKeep (Core.Logic.DenoteBasedInterp F) keep w (.assert ⟨f, σ, l, e, md⟩) =
      decide (keep ⟨f, σ, l, e, md⟩ →
        Lambda.LExpr.denoteEval f σ e = some (Lambda.SemValue.ofBool f.model.tcInterp Bool.true)) :=
  chkKeep_event_assert hF

open Classical in
/-- The reading of the assertions selected by `keep` accepts a check-only assertion command's
    event, captured under a runtime factory `f` over `F`, exactly when the event is not selected
    or its condition evaluates to `true`. -/
theorem chkKeep_event_check_of {F : Lambda.Factory Core.CoreLParams} {f : Expression.Factory}
    (hF : f.factory = F) {keep : EventArg Expression → Prop}
    {w : (Core.Logic.DenoteBasedInterp F).World} {l : String} {e : Expression.Expr}
    {md : MetaData Expression} {σ : Expression.Ident → Option Expression.Val} :
    chkKeep (Core.Logic.DenoteBasedInterp F) keep w (Ref.event .check l e md f σ) =
      decide (keep ⟨f, σ, l, e, md⟩ →
        Lambda.LExpr.denoteEval f σ e = some (Lambda.SemValue.ofBool f.model.tcInterp Bool.true)) :=
  chkKeep_event_check hF

open Classical in
/-- The reading of the assertions selected by `keep` accepts a check-only assertion event
    written as a structure, captured under a runtime factory `f` over `F`, exactly when the event
    is not selected or its condition evaluates to `true`. -/
theorem chkKeep_check_of {F : Lambda.Factory Core.CoreLParams} {f : Expression.Factory}
    (hF : f.factory = F) {keep : EventArg Expression → Prop}
    {w : (Core.Logic.DenoteBasedInterp F).World} {σ : Expression.Ident → Option Expression.Val}
    {l : String} {e : Expression.Expr} {md : MetaData Expression} :
    chkKeep (Core.Logic.DenoteBasedInterp F) keep w (.check ⟨f, σ, l, e, md⟩) =
      decide (keep ⟨f, σ, l, e, md⟩ →
        Lambda.LExpr.denoteEval f σ e = some (Lambda.SemValue.ofBool f.model.tcInterp Bool.true)) :=
  chkKeep_event_check hF

open Classical in
/-- The `.deductive` reading accepts an assumption command's event, captured under a runtime
    factory `f` over `F`, exactly when its condition evaluates to `true`. -/
theorem chkOf_event_assume_of {F : Lambda.Factory Core.CoreLParams} {f : Expression.Factory}
    (hF : f.factory = F) {w : (Core.Logic.DenoteBasedInterp F).World} {l : String}
    {e : Expression.Expr} {md : MetaData Expression}
    {σ : Expression.Ident → Option Expression.Val} :
    chkOf (Core.Logic.DenoteBasedInterp F) w (Ref.event .assume l e md f σ) =
      decide (Lambda.LExpr.denoteEval f σ e =
        some (Lambda.SemValue.ofBool f.model.tcInterp Bool.true)) :=
  chkOf_event_assume hF

open Classical in
/-- The reading of the assertions selected by `keep` accepts an assumption command's event,
    captured under a runtime factory `f` over `F`, exactly when its condition evaluates to
    `true`, as the `.deductive` reading does. -/
theorem chkKeep_event_assume_of {F : Lambda.Factory Core.CoreLParams} {f : Expression.Factory}
    (hF : f.factory = F) {keep : EventArg Expression → Prop}
    {w : (Core.Logic.DenoteBasedInterp F).World} {l : String} {e : Expression.Expr}
    {md : MetaData Expression} {σ : Expression.Ident → Option Expression.Val} :
    chkKeep (Core.Logic.DenoteBasedInterp F) keep w (Ref.event .assume l e md f σ) =
      decide (Lambda.LExpr.denoteEval f σ e =
        some (Lambda.SemValue.ofBool f.model.tcInterp Bool.true)) :=
  chkOf_event_assume hF

/-! ## Equations of headers, call arguments and runtime values -/

/-- An integer of the factory `f` is a value of `f`. -/
theorem ref_isVal_int (f : Expression.Factory) (i : Int) :
    Ref.isVal f (SemValue.ofInt f.model.tcInterp i) = Bool.true := by
  simp only [Ref, Runtime.ofPure, decide_eq_true_eq]
  rfl

/-- A Boolean of the factory `f` is a value of `f`. -/
theorem ref_isVal_bool (f : Expression.Factory) (b : Bool) :
    Ref.isVal f (SemValue.ofBool f.model.tcInterp b) = Bool.true := by
  simp only [Ref, Runtime.ofPure, decide_eq_true_eq]
  rfl

/-- The input formals of a Core procedure header are the keys of its inputs. -/
theorem inputParams_eq (h : Procedure.Header) :
    ProcedureHeader.inputParams (P := Expression) h = h.inputs.keys := rfl

/-- The output formals of a Core procedure header are the keys of its outputs. -/
theorem outputParams_eq (h : Procedure.Header) :
    ProcedureHeader.outputParams (P := Expression) h = h.outputs.keys := rfl

/-- A Core variable expression is the free variable of its identifier. -/
theorem mkFvar_eq (x : Expression.Ident) :
    HasFvar.mkFvar (P := Expression) x = .read coreLoc x none := rfl

/-- The free variables of a Core expression are its variables. -/
theorem getFvars_eq (e : Expression.Expr) :
    HasFvars.getFvars (P := Expression) e = Lambda.LExpr.LExpr.getVars e := rfl

/-- An `old` identifier of the reference runtime is Core's `old` identifier. -/
theorem mkOld_eq (x : Expression.Ident) :
    HasOldIdent.mkOld (P := Expression) x = CoreIdent.mkOld x.name := rfl

/-- An element is not in `y :: l` when it differs from `y` and is not in `l`. -/
theorem not_mem_cons_iff {α : Type _} {x y : α} {l : List α} :
    x ∉ y :: l ↔ ¬ x = y ∧ x ∉ l := by
  simp only [List.mem_cons, not_or]

/-- Integers of one interpretation, as values of the reference runtime, are equal exactly when
    they are equal integers. -/
theorem ofInt_inj_ref {tc : TyConstrInterp} {a b : Int} :
    @Eq Ref.Val (SemValue.ofInt tc a) (SemValue.ofInt tc b) ↔ a = b :=
  ofInt_inj

/-- Booleans of one interpretation, as values of the reference runtime, are equal exactly when
    they are equal Booleans. -/
theorem ofBool_inj_ref {tc : TyConstrInterp} {a b : Bool} :
    @Eq Ref.Val (SemValue.ofBool tc a) (SemValue.ofBool tc b) ↔ a = b :=
  ofBool_inj

/-- An option kept only when it has a value is itself. -/
theorem ite_isSome_self {α : Type _} (o : Option α) :
    (if o.isSome = Bool.true then o else none) = o := by
  cases o <;> rfl

/-- A quantification over an inhabited type whose body does not mention the variable is its
    body. Unlike `forall_const`, it does not apply to implications, whose antecedent the
    simplifier would otherwise try to prove inhabited. -/
theorem forall_const_type {α : Type _} [Nonempty α] {b : Prop} : (α → b) ↔ b :=
  forall_const α

end -- public section

end Core.Monadic.LeanVCGen
