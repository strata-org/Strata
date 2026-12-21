/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Monadic.Machine
public import Strata.DL.Imperative.Monadic.RelObs

/-! # Properties of the machine primitives

The state-independent primitives of the machine (`callEntry`, `callExit`, `evalExprs`, …)
are `M.ofOption` of an `Option`-valued function, which for the reference runtime computes
exactly the corresponding relation of `StmtCFGCallSemantics` (`Calls.CallEntry`,
`Calls.CallExit`, …). These are equivalences, used in both directions.

Key theorems: `evalExprs_eq`, `readValues_eq`, `initStates_eq`, `updateStates_eq`, `callEntry_eq`,
`callExit_eq`, `evalExprsO_iff`, `readValuesO_iff`, `initStatesO_iff`, `updateStatesO_iff`,
`storedTys_iff`, `callEntryO_iff`, `callExitO_iff`, `pick_apply`, `pickBranch_apply`,
`MConfig.step_seq`, `MConfig.step_block`, `Machine.step_nonFinal`.
-/

namespace Imperative.Monadic

open Strata.Semantics.Monadic

public section

universe u v

/-! The fields of the reference runtime unify with the types of `P`, so that terms over both
(stores, traces, factories) elaborate and rewrite together. -/

unif_hint ofPure_event (P : PureExpr.{u}) [HasBool P] where ⊢ (Runtime.ofPure P).Event =?= Event P
unif_hint ofPure_val (P : PureExpr.{u}) [HasBool P] where ⊢ (Runtime.ofPure P).Val =?= P.Val
unif_hint ofPure_fac (P : PureExpr.{u}) [HasBool P] where ⊢ (Runtime.ofPure P).Fac =?= P.Factory

section Prims
variable {P : PureExpr.{u}} (R : Runtime.{u, v} P)

/-- `require b` followed by `M.ofOption o` is `M.ofOption o` when `b` holds, and `stuck`
    otherwise. -/
private theorem require_bind (b : Bool) (o : Option α) :
    (require R b >>= fun _ => M.ofOption o) = M.ofOption (if b then o else none) := by
  cases b <;> rfl

/-- The `Option` form of `evalExprs`. -/
@[expose] def evalExprsO [HasFvars P] (f : R.Fac) (σ : RStore P R) :
    List P.Expr → Option (List R.Val)
  | [] => some []
  | e :: es => if (HasFvars.getFvars e).all (fun x => (σ x).isSome) then
      (R.eval f σ e).bind fun w => (evalExprsO f σ es).map (w :: ·) else none

/-- `evalExprs` is `M.ofOption` of `evalExprsO`. -/
theorem evalExprs_eq [HasFvars P] (f : R.Fac) (σ : RStore P R) (es : List P.Expr) :
    evalExprs R f σ es = M.ofOption (evalExprsO R f σ es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [evalExprs, evalExprsO, ih, M.ofOption_bind_pure, M.ofOption_bind, require_bind]

/-- `readValues` is `M.ofOption` of `readValuesO`. -/
theorem readValues_eq (f : R.Fac) (σ : RStore P R) (xs : List P.Ident) :
    readValues R f σ xs = M.ofOption (readValuesO R f σ xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [readValues, readValuesO, ih, M.ofOption_bind_pure, M.ofOption_bind, require_bind]

/-- The `Option` form of `initStates`. -/
@[expose] def initStatesO : RStore P R → List P.Ident → List R.Val → Option (RStore P R)
  | σ, [], [] => some σ
  | σ, x :: xs, w :: ws => if (σ x).isNone then initStatesO (σ.update x w) xs ws else none
  | _, _, _ => none

/-- `initStates` is `M.ofOption` of `initStatesO`. -/
theorem initStates_eq (σ : RStore P R) (xs : List P.Ident) (ws : List R.Val) :
    initStates R σ xs ws = M.ofOption (initStatesO R σ xs ws) := by
  induction xs generalizing σ ws with
  | nil => cases ws <;> rfl
  | cons x xs ih =>
    cases ws with
    | nil => rfl
    | cons w ws => simp only [initStates, initStatesO, ih, require_bind]

/-- `updateStates` is `M.ofOption` of `updateStatesO`. -/
theorem updateStates_eq (σ : RStore P R) (xs : List P.Ident) (ws : List R.Val) :
    updateStates R σ xs ws = M.ofOption (updateStatesO R σ xs ws) := by
  induction xs generalizing σ ws with
  | nil => cases ws <;> rfl
  | cons x xs ih =>
    cases ws with
    | nil => rfl
    | cons w ws => simp only [updateStates, updateStatesO, ih, require_bind]

section Calls
variable [HasOldIdent P] [HasFvar P] [HasFvars P] {Hdr : Type} [DecidableEq Hdr] [Inhabited Hdr]
  [ProcedureHeader P Hdr]

/-- The `Option` form of `callEntry`. -/
@[expose] def callEntryO (f : R.Fac) (σ : RStore P R) (p : Procedure P (CmdExt P) Hdr)
    (args : List (CallArg P)) : Option (RStore P R) :=
  (evalExprsO R f σ (Calls.getInputExprs args)).bind fun inputVals =>
  (readValuesO R f σ (CallArg.getOutArgs args)).bind fun outOnlyVals =>
  (initStatesO R (fun _ => none) (ProcedureHeader.inputParams (P := P) p.header) inputVals).bind
    fun σA =>
  (initStatesO R σA (Calls.outputOnlyParams (P := P) p.header) outOnlyVals).map
    (RStore.withOld (Calls.inoutParams (P := P) p.header))

/-- `callEntry` is `M.ofOption` of `callEntryO`. -/
theorem callEntry_eq (f : R.Fac) (σ : RStore P R) (p : Procedure P (CmdExt P) Hdr)
    (args : List (CallArg P)) : callEntry R f σ p args = M.ofOption (callEntryO R f σ p args) := by
  simp only [callEntry, callEntryO, evalExprs_eq, readValues_eq, initStates_eq,
    M.ofOption_bind_pure, M.ofOption_bind]

omit [HasOldIdent P] [HasFvar P] [HasFvars P] in
/-- `callExit` is `M.ofOption` of `callExitO`. -/
theorem callExit_eq (f : R.Fac) (σ : RStore P R) (p : Procedure P (CmdExt P) Hdr)
    (args : List (CallArg P)) (σEnd : RStore P R) :
    callExit R f σ p args σEnd = M.ofOption (callExitO R f σ p args σEnd) := by
  simp only [callExit, callExitO, readValues_eq, updateStates_eq, M.ofOption_bind, require_bind]

end Calls

end Prims

section Ref
variable {P : PureExpr.{u}} [HasBool P]

omit [HasBool P] in
/-- `InitState` determines its result store: `σ` updated at the unbound `x`. -/
theorem initState_iff {σ σ' : SemanticStore P} {x : P.Ident} {w : P.Val} :
    InitState P σ x w σ' ↔ σ x = none ∧ σ' = σ.update x w := by
  constructor
  · rintro ⟨hx, hx', hoth⟩
    refine ⟨hx, funext fun y => ?_⟩
    by_cases hy : y = x
    · subst hy; simp [SemanticStore.update, hx']
    · simp [SemanticStore.update, hy, hoth y (Ne.symm hy)]
  · rintro ⟨hx, rfl⟩
    exact ⟨hx, by simp [SemanticStore.update],
      fun y hy => by simp [SemanticStore.update, Ne.symm hy]⟩

omit [HasBool P] in
/-- `UpdateState` determines its result store: `σ` updated at the bound `x`. -/
theorem updateState_iff {σ σ' : SemanticStore P} {x : P.Ident} {w : P.Val} :
    UpdateState P σ x w σ' ↔ (σ x).isSome ∧ σ' = σ.update x w := by
  constructor
  · rintro ⟨hx, hx', hoth⟩
    refine ⟨by simp [hx], funext fun y => ?_⟩
    by_cases hy : y = x
    · subst hy; simp [SemanticStore.update, hx']
    · simp [SemanticStore.update, hy, hoth y (Ne.symm hy)]
  · rintro ⟨hx, rfl⟩
    obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.1 hx
    exact ⟨hw', by simp [SemanticStore.update],
      fun y hy => by simp [SemanticStore.update, Ne.symm hy]⟩

/-- `evalExprsO` computes `EvalExpressions`. -/
theorem evalExprsO_iff [HasFvars P] {f : (Runtime.ofPure P).Fac} {σ : RStore P (Runtime.ofPure P)}
    {es : List P.Expr} {ws : List (Runtime.ofPure P).Val} :
    evalExprsO (Runtime.ofPure P) f σ es = some ws ↔ EvalExpressions f σ es ws := by
  induction es generalizing ws with
  | nil => exact ⟨by rintro ⟨⟩; exact .eval_none, by rintro ⟨⟩; rfl⟩
  | cons e es ih =>
    have hdef : ((HasFvars.getFvars e).all fun x => (σ x).isSome) = true ↔
        SemanticStore.varsDefined (· ∈ HasFvars.getFvars e) σ := by
      simp only [List.all_eq_true]
      exact Iff.rfl
    simp only [evalExprsO]
    constructor
    · intro h
      split at h
      · rename_i hc
        obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨ws', hws, rfl⟩ := Option.map_eq_some_iff.1 h
        exact .eval_some (hdef.1 hc) hw (ih.1 hws)
      · cases h
    · rintro (_ | ⟨hd, hw, hrest⟩)
      simp only [hdef.2 hd, ↓reduceIte]
      exact Option.bind_eq_some_iff.2 ⟨_, hw, Option.map_eq_some_iff.2 ⟨_, ih.2 hrest, rfl⟩⟩

/-- The reference `isVal` decides `HasVal.value`. -/
theorem isVal_ofPure {f : (Runtime.ofPure P).Fac} {w : (Runtime.ofPure P).Val} :
    (Runtime.ofPure P).isVal f w = true ↔ HasVal.value (P := P) f w := by
  simp [Runtime.ofPure]

/-- `readValuesO` computes `ReadValues`. -/
theorem readValuesO_iff {f : (Runtime.ofPure P).Fac} {σ : RStore P (Runtime.ofPure P)}
    {xs : List P.Ident} {ws : List (Runtime.ofPure P).Val} :
    readValuesO (Runtime.ofPure P) f σ xs = some ws ↔ ReadValues f σ xs ws := by
  induction xs generalizing ws with
  | nil => exact ⟨by rintro ⟨⟩; exact .read_none, by rintro ⟨⟩; rfl⟩
  | cons x xs ih =>
    simp only [readValuesO]
    constructor
    · intro h
      obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.1 h
      split at h
      · rename_i hc
        obtain ⟨ws', hws, rfl⟩ := Option.map_eq_some_iff.1 h
        exact .read_some hw (isVal_ofPure.1 hc) (ih.1 hws)
      · cases h
    · rintro (_ | ⟨hw, hv, hrest⟩)
      refine Option.bind_eq_some_iff.2 ⟨_, hw, ?_⟩
      simp only [isVal_ofPure.2 hv, ↓reduceIte]
      exact Option.map_eq_some_iff.2 ⟨_, ih.2 hrest, rfl⟩

/-- `initStatesO` computes `InitStates`. -/
theorem initStatesO_iff {σ σ' : RStore P (Runtime.ofPure P)} {xs : List P.Ident}
    {ws : List (Runtime.ofPure P).Val} :
    initStatesO (Runtime.ofPure P) σ xs ws = some σ' ↔ InitStates σ xs ws σ' := by
  induction xs generalizing σ ws with
  | nil =>
    cases ws with
    | nil => exact ⟨by rintro ⟨⟩; exact .init_none, by rintro ⟨⟩; rfl⟩
    | cons => exact ⟨nofun, nofun⟩
  | cons x xs ih =>
    cases ws with
    | nil => exact ⟨nofun, nofun⟩
    | cons w ws =>
      simp only [initStatesO]
      constructor
      · intro h
        split at h
        · rename_i hc
          exact .init_some (initState_iff.2 ⟨Option.isNone_iff_eq_none.1 hc, rfl⟩) (ih.1 h)
        · cases h
      · rintro (_ | ⟨hinit, hrest⟩)
        obtain ⟨hx, rfl⟩ := initState_iff.1 hinit
        split
        · exact ih.2 hrest
        · rename_i hc
          exact absurd (Option.isNone_iff_eq_none.2 hx) hc

/-- `updateStatesO` computes `UpdateStates`. -/
theorem updateStatesO_iff {σ σ' : RStore P (Runtime.ofPure P)} {xs : List P.Ident}
    {ws : List (Runtime.ofPure P).Val} :
    updateStatesO (Runtime.ofPure P) σ xs ws = some σ' ↔ UpdateStates σ xs ws σ' := by
  induction xs generalizing σ ws with
  | nil =>
    cases ws with
    | nil => exact ⟨by rintro ⟨⟩; exact .update_none, by rintro ⟨⟩; rfl⟩
    | cons => exact ⟨nofun, nofun⟩
  | cons x xs ih =>
    cases ws with
    | nil => exact ⟨nofun, nofun⟩
    | cons w ws =>
      simp only [updateStatesO]
      constructor
      · intro h
        split at h
        · rename_i hc
          exact .update_some (updateState_iff.2 ⟨hc, rfl⟩) (ih.1 h)
        · cases h
      · rintro (_ | ⟨hupd, hrest⟩)
        obtain ⟨hx, rfl⟩ := updateState_iff.1 hupd
        split
        · exact ih.2 hrest
        · rename_i hc
          exact absurd hx hc

/-- The reference `storedTy` decides that two values share a type. -/
theorem storedTy_ofPure {f : (Runtime.ofPure P).Fac} {prev w : (Runtime.ofPure P).Val} :
    (Runtime.ofPure P).storedTy f prev w = true ↔
      ∃ ty, HasVal.valueOfTy (P := P) f prev ty ∧ HasVal.valueOfTy (P := P) f w ty := by
  simp [Runtime.ofPure]

/-- `storedTys` decides `List.Rel₂ (HasVal.valueOfStoredTy f σ)`. -/
theorem storedTys_iff {f : (Runtime.ofPure P).Fac} {σ : RStore P (Runtime.ofPure P)}
    {xs : List P.Ident} {ws : List (Runtime.ofPure P).Val} :
    storedTys (Runtime.ofPure P) f σ xs ws = true ↔
      List.Rel₂ (HasVal.valueOfStoredTy (P := P) f σ) xs ws := by
  induction xs generalizing ws with
  | nil =>
    cases ws with
    | nil => exact ⟨fun _ => .nil, fun _ => rfl⟩
    | cons => exact ⟨nofun, nofun⟩
  | cons x xs ih =>
    cases ws with
    | nil => simp only [storedTys, Bool.false_eq_true, false_iff]; nofun
    | cons w ws =>
      simp only [storedTys, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨h1, h2⟩
        refine .cons ?_ h2
        cases hx : σ x with
        | none => simp [hx] at h1
        | some prev =>
          simp only [hx] at h1
          obtain ⟨ty, h3, h4⟩ := storedTy_ofPure.1 h1
          exact ⟨prev, ty, hx, h3, h4⟩
      · rintro (_ | ⟨⟨prev, ty, hx, h3, h4⟩, h2⟩)
        simp only [hx]
        exact ⟨storedTy_ofPure.2 ⟨ty, h3, h4⟩, h2⟩

/-- The reference `choose` gives only lists that the predicate accepts. -/
theorem choose_ofPure_some {ok : List (Runtime.ofPure P).Val → Bool}
    {ws : List (Runtime.ofPure P).Val} (h : (Runtime.ofPure P).choose ok = some ws) :
    ok ws = true := by
  simp only [Runtime.ofPure] at h
  split at h
  · cases h; exact Classical.choose_spec ‹_›
  · cases h

/-- The reference `choose` gives no list only when the predicate accepts none. -/
theorem choose_ofPure_none {ok : List (Runtime.ofPure P).Val → Bool}
    (h : (Runtime.ofPure P).choose ok = none) (ws : List (Runtime.ofPure P).Val) :
    ok ws = false := by
  simp only [Runtime.ofPure] at h
  split at h
  · cases h
  · rename_i hne
    exact Bool.eq_false_iff.2 fun hw => hne ⟨ws, hw⟩

/-- `havocWith` computes `Calls.HavocVars`: a havoc of `xs` from `σ` to `σO` is a run of
    `havocWith` with some values. -/
theorem havocWith_iff {f : (Runtime.ofPure P).Fac} {xs : List P.Ident} :
    ∀ {σ σO : RStore P (Runtime.ofPure P)},
      (∃ ws, havocWith (Runtime.ofPure P) f σ xs ws = some σO) ↔ Calls.HavocVars f σ xs σO := by
  induction xs with
  | nil =>
    intro σ σO
    refine ⟨fun ⟨ws, h⟩ => ?_, fun h => ?_⟩
    · cases ws with
      | nil => cases h; exact .update_none
      | cons => cases h
    · cases h; exact ⟨[], rfl⟩
  | cons x xs ih =>
    intro σ σO
    constructor
    · rintro ⟨_ | ⟨w, ws⟩, h⟩
      · cases h
      · simp only [havocWith] at h
        split at h
        · rename_i prev hx
          split at h
          · obtain ⟨ty, h1, h2⟩ := storedTy_ofPure.1 ‹_›
            exact .update_some (updateState_iff.2 ⟨by simp [hx], rfl⟩) ⟨prev, ty, hx, h1, h2⟩
              (ih.1 ⟨ws, h⟩)
          · cases h
        · cases h
    · intro h
      cases h with
      | @update_some _ _ v _ _ _ _ hupd hst hrest =>
      obtain ⟨prev, ty, hx, h1, h2⟩ := hst
      obtain ⟨-, rfl⟩ := updateState_iff.1 hupd
      obtain ⟨ws, hws⟩ := ih.2 hrest
      refine ⟨v :: ws, ?_⟩
      simp only [havocWith, hx, storedTy_ofPure.2 ⟨ty, h1, h2⟩, ↓reduceIte]
      exact hws

end Ref

section RefCalls
variable {P : PureExpr.{u}} [HasBool P] [HasOldIdent P] [HasFvar P] [HasFvars P] {Hdr : Type}
  [DecidableEq Hdr] [Inhabited Hdr] [ProcedureHeader P Hdr]

/-- `callEntryO` computes `Calls.CallEntry`. -/
theorem callEntryO_iff {f : (Runtime.ofPure P).Fac} {σ σAO : RStore P (Runtime.ofPure P)}
    {p : Procedure P (CmdExt P) Hdr} {args : List (CallArg P)} :
    callEntryO (Runtime.ofPure P) f σ p args = some σAO ↔ Calls.CallEntry f σ p args σAO := by
  simp only [callEntryO, Option.bind_eq_some_iff, Option.map_eq_some_iff, evalExprsO_iff,
    readValuesO_iff, initStatesO_iff]
  constructor
  · rintro ⟨iv, hiv, ov, hov, σA, hA, σIO, hIO, rfl⟩
    exact ⟨iv, ov, hiv, hov, σA, σIO, hA, hIO, rfl⟩
  · rintro ⟨iv, ov, hiv, hov, σA, σIO, hA, hIO, rfl⟩
    exact ⟨iv, hiv, ov, hov, σA, hA, σIO, hIO, rfl⟩

omit [HasOldIdent P] [HasFvar P] [HasFvars P] in
/-- `callExitO` computes `Calls.CallExit`. -/
theorem callExitO_iff {f : (Runtime.ofPure P).Fac} {σ σEnd σ' : RStore P (Runtime.ofPure P)}
    {p : Procedure P (CmdExt P) Hdr} {args : List (CallArg P)} :
    callExitO (Runtime.ofPure P) f σ p args σEnd = some σ' ↔
      Calls.CallExit f σ p args σEnd σ' := by
  unfold callExitO Calls.CallExit
  by_cases hn : (CallArg.getLhs args).Nodup
  · simp only [hn, decide_true, ↓reduceIte, true_and, Option.bind_eq_some_iff, readValuesO_iff]
    constructor
    · rintro ⟨ov, hov, h⟩
      split at h
      · exact ⟨ov, hov, updateStatesO_iff.1 h, storedTys_iff.1 ‹_›⟩
      · cases h
    · rintro ⟨ov, hov, hup, hrel⟩
      refine ⟨ov, hov, ?_⟩
      simp only [storedTys_iff.2 hrel, ↓reduceIte]
      exact updateStatesO_iff.2 hup
  · simp [hn]

omit [HasOldIdent P] [HasFvar P] [HasFvars P] in
/-- `opaqueStores` computes the havoc and the write-back of a call of an opaque callee: the
    stores it gives for some values are those of a `Calls.HavocVars` havoc of the output formals
    from the entry store, followed by a `Calls.CallExit`. -/
theorem opaqueStores_iff {f : (Runtime.ofPure P).Fac} {σ σAO σO σ' : RStore P (Runtime.ofPure P)}
    {p : Procedure P (CmdExt P) Hdr} {args : List (CallArg P)} :
    (∃ ws, opaqueStores (Runtime.ofPure P) f σ p args σAO ws = some (σO, σ')) ↔
      Calls.HavocVars f σAO (ProcedureHeader.outputParams (P := P) p.header) σO ∧
        Calls.CallExit f σ p args σO σ' := by
  simp only [opaqueStores, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq,
    ← havocWith_iff, ← callExitO_iff]
  constructor
  · rintro ⟨ws, σO', hh, σ'', he, rfl, rfl⟩
    exact ⟨⟨ws, hh⟩, he⟩
  · rintro ⟨⟨ws, hh⟩, he⟩
    exact ⟨ws, σO, hh, σ', he, rfl, rfl⟩

end RefCalls

section Choice
variable {P : PureExpr.{u}} [DecidableEq P.Expr] [DecidableEq P.Ty] {R : Runtime.{u, v} P}

/-- `pick`, applied to a state: the oracle value at the site's next visit when it satisfies
    `ok`, the fallback otherwise, after one more visit of the site. -/
theorem pick_apply (site : Site P) (ok : R.Val → Bool) (fb : Option R.Val) (s : MState P R) :
    pick R site ok fb s =
      if ok (s.oracle.value site (s.visits site)) then
        some (.ok (s.oracle.value site (s.visits site)), s.visit site)
      else (M.ofOption fb : MachM R R.Val) (s.visit site) := by
  simp only [pick, M.get_bind_apply, M.set_bind_apply]
  split <;> rfl

/-- `pickBranch`, applied to a state: the oracle branch at the site's next visit, after one more
    visit of the site. -/
theorem pickBranch_apply (site : Site P) (s : MState P R) :
    pickBranch R site s = some (.ok ⟨s.oracle.branch site (s.visits site)⟩, s.visit site) := rfl

/-- One more visit keeps the oracle. -/
@[simp] theorem MState.visit_oracle (s : MState P R) (site : Site P) :
    (s.visit site).oracle = s.oracle := rfl

/-- One more visit keeps the trace. -/
@[simp] theorem MState.visit_trace (s : MState P R) (site : Site P) :
    (s.visit site).trace = s.trace := rfl

omit [DecidableEq P.Expr] [DecidableEq P.Ty] in
/-- A havoc to the values `ws` has one value per slot. -/
theorem havocWith_length {f : R.Fac} {xs : List P.Ident} :
    ∀ {σ σO : RStore P R} {ws : List R.Val}, havocWith R f σ xs ws = some σO →
      ws.length = xs.length := by
  induction xs with
  | nil => intro σ σO ws h; cases ws <;> first | rfl | cases h
  | cons x xs ih =>
    intro σ σO ws h
    cases ws with
    | nil => cases h
    | cons w ws =>
      simp only [havocWith] at h
      split at h
      · split at h
        · exact congrArg (· + 1) (ih h)
        · cases h
      · cases h

/-- The havoc candidates of a call are read without failure, keeping the oracle and the
    trace. -/
theorem havocCandidates_ok (R : Runtime.{u, v} P) (scope : String) (call : CmdExt P)
    (xs : List P.Ident) : ∀ s : MState P R, ∃ ws s',
      havocCandidates R scope call xs s = some (.ok ws, s') ∧ s'.oracle = s.oracle ∧
        s'.trace = s.trace := by
  induction xs with
  | nil => intro s; exact ⟨[], s, rfl, rfl, rfl⟩
  | cons x xs ih =>
    intro s
    obtain ⟨ws, s', h, ho, ht⟩ := ih (s.visit (.havoc scope call x))
    refine ⟨s.oracle.value (.havoc scope call x) (s.visits (.havoc scope call x)) :: ws, s', ?_,
      ho, ht⟩
    simp only [havocCandidates, M.bind_apply, pick_apply, ↓reduceIte, h, M.pure_apply]

end Choice

section NonFinal
variable {P : PureExpr.{u}} {R : Runtime.{u, v} P}

/-- A structured configuration that is neither terminal nor exiting. -/
@[expose] def MConfig.NonFinal (c : MConfig P R (CmdExt P)) : Prop :=
  (∀ ρ, c ≠ .terminal ρ) ∧ ∀ l ρ, c ≠ .exiting l ρ

/-- A statement configuration is unfinished. -/
theorem MConfig.nonFinal_stmt (s : Stmt P (CmdExt P)) (ρ : REnv P R) :
    (MConfig.stmt s ρ).NonFinal := ⟨nofun, nofun⟩

/-- A statement-list configuration is unfinished. -/
theorem MConfig.nonFinal_stmts (ss : List (Stmt P (CmdExt P))) (ρ : REnv P R) :
    (MConfig.stmts ss ρ).NonFinal := ⟨nofun, nofun⟩

/-- A sequence configuration is unfinished. -/
theorem MConfig.nonFinal_seq (c : MConfig P R (CmdExt P)) (ss : List (Stmt P (CmdExt P))) :
    (MConfig.seq c ss).NonFinal := ⟨nofun, nofun⟩

/-- A block configuration is unfinished. -/
theorem MConfig.nonFinal_block (lbl : Option String) (σp : RStore P R)
    (c : MConfig P R (CmdExt P)) : (MConfig.block lbl σp c).NonFinal := ⟨nofun, nofun⟩

/-- A configuration of either kind that has not finished. -/
@[expose] def MAnyConfig.NonFinal : MAnyConfig P R (CmdExt P) → Prop
  | .stmt c => c.NonFinal
  | .cfg c => ∀ ρ, c ≠ .terminal ρ

end NonFinal

section Steps
variable {P : PureExpr.{u}} [HasOldIdent P] [HasFvar P] [HasFvars P] [DecidableEq P.Expr]
  [DecidableEq P.Ty] {Hdr : Type} [DecidableEq Hdr] [Inhabited Hdr] [ProcedureHeader P Hdr]
  [ProcedureTypeInstantiation P Hdr]
  (R : Runtime.{u, v} P) (π : String → Option (Procedure P (CmdExt P) Hdr))
  (mode : CallMode)

section
variable (scope : String)

/-- In body mode, a call whose callee is not opaque, or that has no callee, is a call to run. -/
theorem cmdStep_call_body {n : String} {tyArgs : Option (List P.Ty)} {args : List (CallArg P)}
    {md : MetaData P} (ρ : REnv P R)
    (hnop : ∀ p, Calls.typeInstantiatedCallee π n tyArgs = some p → p.body.isOpaque = false) :
    cmdStep R π .body scope (.call n tyArgs args md) ρ = pure (.call n tyArgs args md ρ) := by
  simp only [cmdStep]
  cases hp : Calls.typeInstantiatedCallee π n tyArgs with
  | none => rfl
  | some p => simp only [hnop p hp, Bool.false_eq_true, ↓reduceIte]

/-- A step of a block context whose inner configuration has not finished steps the inner one. -/
theorem MConfig.step_block (lbl : Option String) (σp : RStore P R)
    (inner : MConfig P R (CmdExt P)) (h : inner.NonFinal) :
    MConfig.step R π mode scope (.block lbl σp inner) =
      CfgStep.map R (.block lbl σp ·) <$> MConfig.step R π mode scope inner := by
  cases inner with
  | terminal ρ => exact absurd rfl (h.1 ρ)
  | exiting l ρ => exact absurd rfl (h.2 l ρ)
  | _ => rfl

/-- A step of a sequence context whose inner configuration has not finished steps the inner
    one. -/
theorem MConfig.step_seq (inner : MConfig P R (CmdExt P)) (ss : List (Stmt P (CmdExt P)))
    (h : inner.NonFinal) :
    MConfig.step R π mode scope (.seq inner ss) =
      CfgStep.map R (.seq · ss) <$> MConfig.step R π mode scope inner := by
  cases inner with
  | terminal ρ => exact absurd rfl (h.1 ρ)
  | exiting l ρ => exact absurd rfl (h.2 l ρ)
  | _ => rfl

end

variable (chk : R.Event → Bool)

/-- A machine step at an active configuration that has not finished is `Machine.advance`. -/
theorem Machine.step_nonFinal (m : Machine P R Hdr) (h : m.cur.NonFinal) :
    Machine.step R π mode chk m = Machine.advance R π mode chk m := by
  unfold Machine.step
  split <;> first | rfl | simp_all [MAnyConfig.NonFinal, MConfig.NonFinal]

end Steps

end -- public section

end Imperative.Monadic
