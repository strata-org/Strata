/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.TypeCheckRelProps
import all Strata.Languages.Cortex.TypeCheckRel
import all Strata.Languages.Cortex.Semantics
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsSteps
import Strata.Languages.Cortex.SemanticsProps

/-! # The runs of the input of the type checker simulated by the output's

The output of the type checker on a program differs from the program only in the free-variable
annotations of its expressions (`ProgRel`). A run of the input is simulated in lockstep by a run
of the output from the same states: each step of the input is matched by one step of the output,
with related remaining commands, and events that differ only in their conditions, which have the
same values.

## Key theorems

- `trace_sim`: the runs of a frame of the input, through blocks, calls and exceptions, are
  simulated, by mutual induction over commands, calls, bodies and steps.
- `entry_cfgRel`: the configuration at the entry of a procedure is related to the output's.
-/

namespace Cortex.TypeCheck

open Lambda Imperative Cortex.Sem
open CopyAssignedInputs (EvRel SameCond)
open HeapExplicit (step_one)

public section

/-! ## The simulation goals -/

/-- The run of a command of the input is simulated: every related command of the output runs to
the same state, with related events. -/
private def CmdGoal (Γ Γ' : UnorderedProgram) (s : CState) (c : IRCmd) (s₁ : CState)
    (evs : Trace Core.Expression) : Prop :=
  ∀ c', CmdRel Γ c c' → ∃ evs', EvalIRCmd Γ' s c' s₁ evs' ∧ EvRel evs evs'

/-- The run of a call of the input is simulated: the call with related arguments runs to the same
state, with related events. -/
private def CallGoal (Γ Γ' : UnorderedProgram) (s : CState) (lhs : List Core.Expression.Ident)
    (n : ProcName) (args : List Expr) (md : MD) (s₁ : CState)
    (evs : Trace Core.Expression) : Prop :=
  ∀ args', List.Rel₂ (ExprRel Γ) args args' →
    ∃ evs', CallProc Γ' s lhs n args' md s₁ evs' ∧ EvRel evs evs'

/-- The run of a body of the input is simulated: the related procedure's body runs to the same
result, with related events. -/
private def BodyGoal (Γ Γ' : UnorderedProgram) (p : Procedure) (s₀ : CState)
    (evs : Trace Core.Expression) (r : RunResult) : Prop :=
  ∀ p', ProcRel Γ p p' → ∃ evs', RunBody Γ' p' s₀ evs' r ∧ EvRel evs evs'

/-- The run of the input from `c` to `c₂` is simulated in related frames: from a related
configuration, the output runs to a configuration related to `c₂`, with related events. -/
private def CfgGoal (Γ Γ' : UnorderedProgram) (c : CConfig) (evs : Trace Core.Expression)
    (c₂ : CConfig) : Prop :=
  ∀ fr fr', FrRel Γ fr fr' → ∀ c', CfgRel Γ Γ' fr fr' c c' →
    ∃ c₂' evs', ReflTransTrace (StepCortex Γ' (EvalIRCmd Γ')) c' evs' c₂' ∧
      EvRel evs evs' ∧ CfgRel Γ Γ' fr fr' c₂ c₂'

variable {Γ Γ' : UnorderedProgram}

/-! ## Commands -/

/-- A base command of the input is simulated. -/
private theorem cmdGoal_base (hc : ProgRel Γ Γ') {s : CState} {c : Cmd Core.Expression}
    {s' : CState} {evs : List (Event Core.Expression)}
    (hev : EvalCState s.env.factory s (eraseCmd Γ c) s' evs)
    (hsafe : ∀ x v, s'.env.store x = some v → s.env.store x ≠ some v →
      WriteSafe s.env.factory s.heap v)
    (hr : c.readsHeap = false) : CmdGoal Γ Γ' s (.cmd c) s' evs := by
  intro c' h
  cases c' <;> simp only [CmdRel] at h <;> (try exact h.elim)
  obtain ⟨evs', hE, hR⟩ := h.evalStateE (fun f (s : CState) _ _ he => he.eval f s.env.store) hev
  exact ⟨_, .baseState (by rw [hc.eraseCmd_eq]; exact hE) hsafe (h.readsHeap ▸ hr), hR⟩

/-- A check of the input that reads `$heap` is simulated. -/
private theorem cmdGoal_check (hc : ProgRel Γ Γ') {s : CState} {c : Cmd Core.Expression}
    {σ : Store} {evs : List (Event Core.Expression)} (hr : c.readsHeap = true)
    (hev : EvalCmdE Core.Expression s.env.factory (heapStore s.env.store s.heap) (eraseCmd Γ c) σ
      evs) : CmdGoal Γ Γ' s (.cmd c) s evs := by
  intro c' h
  cases c' <;> simp only [CmdRel] at h <;> (try exact h.elim)
  obtain ⟨evs', hE, hR⟩ := h.evalStateE (fun f (σ : Store) _ _ he => he.eval f σ) hev
  exact ⟨_, .check (h.readsHeap ▸ hr) (by rw [hc.eraseCmd_eq]; exact hE), hR⟩

/-- The assumptions of field reads of related objects are related. -/
private theorem readSafeT_rel {o o' : Expr} (ho : ExprRel Γ o o') (t : LMonoTy) (r : FieldRef) :
    ExprRel Γ (readSafeT t o r) (readSafeT t o' r) := by
  have hr : ExprRel Γ (readT t (mkFvar readHeapVar) o (fieldConst r t))
      (readT t (mkFvar readHeapVar) o' (fieldConst r t)) :=
    (ExprRel.refl Γ _).mkApp (.cons (ExprRel.refl Γ _) (.cons ho (.cons (ExprRel.refl Γ _) .nil)))
  unfold readSafeT safeT
  split
  · exact (ExprRel.refl Γ _).mkApp (.cons ((ExprRel.refl Γ _).mkApp (.cons hr .nil))
      (.cons ((ExprRel.refl Γ _).mkApp (.cons (ExprRel.refl Γ _)
        (.cons ((ExprRel.refl Γ _).mkApp (.cons hr .nil)) .nil))) .nil))
  · exact (ExprRel.refl Γ _).mkApp (.cons (ExprRel.refl Γ _) (.cons hr .nil))

/-- The events of field reads of related objects are related. -/
private theorem readEvents_rel (hc : ProgRel Γ Γ') {o o' : Expr} (ho : ExprRel Γ o o') (f : Fac)
    (σ : Store) (h : SemValue) (r : FieldRef) (d : FieldDecl) (md : MD) :
    EvRel (readEvents Γ f σ h o r d md) (readEvents Γ' f σ h o' r d md) := by
  rw [hc.readEvents_eq]
  unfold readEvents
  by_cases hs : hasSafeT (fieldMonoTy Γ d) = true <;> simp only [hs, ↓reduceIte]
  · exact .cons ⟨rfl, rfl, rfl, (readSafeT_rel ho _ r).eval f _⟩ .nil
  · exact .nil

/-- The events of element accesses of related arrays at related indices are related. -/
private theorem boundsEvents_rel (hc : ProgRel Γ Γ') {a a' i i' : Expr} (ha : ExprRel Γ a a')
    (hi : ExprRel Γ i i') (f : Fac) (σ : Store) (h : SemValue) (md : MD) :
    EvRel (boundsEvents Γ f σ h a i md) (boundsEvents Γ' f σ h a' i' md) := by
  rw [hc.boundsEvents_eq]
  refine .cons ⟨rfl, rfl, rfl, ExprRel.eval ?_ f _⟩ .nil
  exact ((ExprRel.refl Γ _).mkApp (.cons (ExprRel.refl Γ _) (.cons hi .nil))).andT
    ((ExprRel.refl Γ _).mkApp (.cons hi (.cons ((ExprRel.refl Γ _).mkApp (.cons ha .nil)) .nil)))

/-- An allocation of an object of the input is simulated. -/
private theorem cmdGoal_new (hc : ProgRel Γ Γ') {s : CState} {x : Core.Expression.Ident}
    {ty : TypeName} {inits : List (FieldRef × Expr)} {md : MD} {cd : CompositeDecl}
    {v h₁ h' : SemValue} {σ' : Store} (hcd : Γ.findComposite? ty = some cd)
    (hn : NewObj s.env.factory s.heap ty v h₁)
    (hw : NewWrites Γ s.env.factory s.env.store s.heap v inits (listedFields Γ ty inits) h₁ h')
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x v)
    (hu : UpdateState Core.Expression s.env.store x v σ')
    (hov : ObjConstrained Γ s.env.factory h' v) :
    CmdGoal Γ Γ' s (.new x ty inits md)
      { s with env := { s.env with store := σ' }, heap := h' } [] := by
  intro c' h
  cases c' <;> simp only [CmdRel] at h <;> (try exact h.elim)
  obtain ⟨rfl, rfl, rfl, hi⟩ := h
  refine ⟨[], .new (by rwa [hc.findComposite_eq]) hn ?_ hst hu (by rwa [hc.objConstrained_eq]),
    EvRel.nil⟩
  rw [hc.listedFields_rel hi]
  exact hc.newWrites_rel hi hw

/-- A field read of the input is simulated. -/
private theorem cmdGoal_readField (hc : ProgRel Γ Γ') {s : CState} {x : Core.Expression.Ident}
    {obj : Expr} {f : FieldRef} {md : MD} {v : SemValue} {d : FieldDecl} {w : SemValue}
    {σ' : Store} (hv : Sem.ceval Γ s.env.factory s.env.store obj = some v)
    (ha : apiHolds s.env.factory [("$h", s.heap), ("$o", v)]
      (allocatedT (apiVar "$h") (apiVar "$o")))
    (hfd : Γ.findField? f = some d)
    (hrd : apiEval s.env.factory [("$h", s.heap), ("$o", v)]
      (readT (fieldMonoTy Γ d) (apiVar "$h") (apiVar "$o") (fieldConst f (fieldMonoTy Γ d)))
      = some w)
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x w)
    (hu : UpdateState Core.Expression s.env.store x w σ') :
    CmdGoal Γ Γ' s (.readField x obj f md) { s with env := { s.env with store := σ' } }
      (readEvents Γ s.env.factory s.env.store s.heap obj f d md) := by
  intro c' h
  cases c' <;> simp only [CmdRel] at h <;> (try exact h.elim)
  obtain ⟨rfl, rfl, rfl, ho⟩ := h
  refine ⟨_, .readField ?_ ha (by rwa [hc.findField_eq]) (by rwa [hc.fieldMonoTy_eq]) hst hu,
    readEvents_rel hc ho _ _ _ _ _ _⟩
  rw [hc.ceval_eq, ho.ceval]
  exact hv

/-- A field write of the input is simulated. -/
private theorem cmdGoal_writeField (hc : ProgRel Γ Γ') {s : CState} {obj : Expr} {f : FieldRef}
    {rhs : Expr} {md : MD} {v w : SemValue} {d : FieldDecl} {h' : SemValue}
    (hv : Sem.ceval Γ s.env.factory s.env.store obj = some v)
    (ha : apiHolds s.env.factory [("$h", s.heap), ("$o", v)]
      (allocatedT (apiVar "$h") (apiVar "$o")))
    (hw : Sem.ceval Γ s.env.factory s.env.store rhs = some w) (hs : SafeRef s.env.factory s.heap w)
    (hfd : Γ.findField? f = some d) (hty : IsOfTy s.env.factory w (fieldMonoTy Γ d))
    (hwr : apiEval s.env.factory [("$h", s.heap), ("$o", v), ("$w", w)]
      (writeT (fieldMonoTy Γ d) (apiVar "$h") (apiVar "$o") (fieldConst f (fieldMonoTy Γ d))
        (apiVar "$w")) = some h') (hcc : CheckedConstraint Γ s.env.factory (fieldDeclTy d) w) :
    CmdGoal Γ Γ' s (.writeField obj f rhs md) { s with heap := h' } [] := by
  intro c' h
  cases c' <;> simp only [CmdRel] at h <;> (try exact h.elim)
  obtain ⟨rfl, rfl, ho, hrh⟩ := h
  refine ⟨[], .writeField ?_ ha ?_ hs (by rwa [hc.findField_eq]) (by rwa [hc.fieldMonoTy_eq])
    (by rwa [hc.fieldMonoTy_eq]) (by rwa [hc.checkedConstraint_eq]), EvRel.nil⟩
  · rw [hc.ceval_eq, ho.ceval]
    exact hv
  · rw [hc.ceval_eq, hrh.ceval]
    exact hw

/-- A type test of the input is simulated. -/
private theorem cmdGoal_instanceOf (hc : ProgRel Γ Γ') {s : CState} {x : Core.Expression.Ident}
    {obj : Expr} {ty : Core.Expression.Ty} {md : MD} {v : SemValue} {mty : LMonoTy} {b : Bool}
    {σ' : Store} (hm : LTy.toMonoType? ty = some mty)
    (hv : Sem.ceval Γ s.env.factory s.env.store obj = some v)
    (htt : TypeTest Γ s.env.factory v mty b)
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x
      (SemValue.ofBool s.env.factory.model.tcInterp b))
    (hu : UpdateState Core.Expression s.env.store x
      (SemValue.ofBool s.env.factory.model.tcInterp b) σ') :
    CmdGoal Γ Γ' s (.instanceOf x obj ty md) { s with env := { s.env with store := σ' } } [] := by
  intro c' h
  cases c' <;> simp only [CmdRel] at h <;> (try exact h.elim)
  obtain ⟨rfl, rfl, rfl, ho⟩ := h
  refine ⟨[], .instanceOf hm ?_ (by rwa [hc.typeTest_eq]) hst hu, EvRel.nil⟩
  rw [hc.ceval_eq, ho.ceval]
  exact hv

/-- An allocation of an array of the input is simulated. -/
private theorem cmdGoal_newArray (hc : ProgRel Γ Γ') {s : CState} {x : Core.Expression.Ident}
    {ety : Core.Expression.Ty} {len : Expr} {md : MD} {t : LMonoTy} {n v h' : SemValue}
    {σ' : Store} (hm : LTy.toMonoType? ety = some t) (hat : arrayTy t ∈ arrayTys Γ)
    (hin : ElemInhabited Γ s.env.factory t)
    (hl : Sem.ceval Γ s.env.factory s.env.store len = some n) (hn : IsOfTy s.env.factory n .int)
    (hna : NewArr Γ s.env.factory s.heap t n v h')
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x v)
    (hu : UpdateState Core.Expression s.env.store x v σ') :
    CmdGoal Γ Γ' s (.newArray x ety len md) { s with env := { s.env with store := σ' }, heap := h' }
      (negLenEvents Γ s.env.factory n md) := by
  intro c' h
  cases c' <;> simp only [CmdRel] at h <;> (try exact h.elim)
  obtain ⟨rfl, rfl, rfl, hll⟩ := h
  refine ⟨_, .newArray hm (by rwa [hc.arrayTys_eq]) (hc.elemInhabited_rel hin) ?_ hn
    (by simp only [NewArr, hc.heapClosed_eq] at hna ⊢; exact hna) hst hu,
    by rw [hc.negLenEvents_eq]; exact EvRel.refl _⟩
  rw [hc.ceval_eq, hll.ceval]
  exact hl

/-- An element read of the input is simulated. -/
private theorem cmdGoal_readElem (hc : ProgRel Γ Γ') {s : CState} {x : Core.Expression.Ident}
    {arr idx : Expr} {ety : Core.Expression.Ty} {md : MD} {a i : SemValue} {t : LMonoTy}
    {w : SemValue} {σ' : Store} (ha : Sem.ceval Γ s.env.factory s.env.store arr = some a)
    (hal : apiHolds s.env.factory [("$h", s.heap), ("$o", a)]
      (allocatedT (apiVar "$h") (apiVar "$o")))
    (hi : Sem.ceval Γ s.env.factory s.env.store idx = some i) (hit : IsOfTy s.env.factory i .int)
    (hm : LTy.toMonoType? ety = some t) (hat : arrayTy t ∈ arrayTys Γ)
    (hrd : apiEval s.env.factory [("$h", s.heap), ("$o", a), ("$i", i)]
      (elemReadT (Sem.eraseMono Γ t)) = some w)
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x w)
    (hu : UpdateState Core.Expression s.env.store x w σ') :
    CmdGoal Γ Γ' s (.readElem x arr idx ety md) { s with env := { s.env with store := σ' } }
      (boundsEvents Γ s.env.factory s.env.store s.heap arr idx md) := by
  intro c' h
  cases c' <;> simp only [CmdRel] at h <;> (try exact h.elim)
  obtain ⟨rfl, rfl, rfl, haa, hii⟩ := h
  refine ⟨_, .readElem ?_ hal ?_ hit hm (by rwa [hc.arrayTys_eq]) (by rwa [hc.eraseMono_eq])
    hst hu, boundsEvents_rel hc haa hii _ _ _ _⟩
  · rw [hc.ceval_eq, haa.ceval]
    exact ha
  · rw [hc.ceval_eq, hii.ceval]
    exact hi

/-- An element write of the input is simulated. -/
private theorem cmdGoal_writeElem (hc : ProgRel Γ Γ') {s : CState} {arr idx rhs : Expr}
    {ety : Core.Expression.Ty} {md : MD} {a i w : SemValue} {t : LMonoTy} {h' : SemValue}
    (ha : Sem.ceval Γ s.env.factory s.env.store arr = some a)
    (hal : apiHolds s.env.factory [("$h", s.heap), ("$o", a)]
      (allocatedT (apiVar "$h") (apiVar "$o")))
    (hi : Sem.ceval Γ s.env.factory s.env.store idx = some i) (hit : IsOfTy s.env.factory i .int)
    (hw : Sem.ceval Γ s.env.factory s.env.store rhs = some w) (hs : SafeRef s.env.factory s.heap w)
    (hm : LTy.toMonoType? ety = some t) (hat : arrayTy t ∈ arrayTys Γ)
    (hwt : IsOfTy s.env.factory w (Sem.eraseMono Γ t))
    (hwr : apiEval s.env.factory [("$h", s.heap), ("$o", a), ("$i", i), ("$w", w)]
      (elemWriteT (Sem.eraseMono Γ t)) = some h') :
    CmdGoal Γ Γ' s (.writeElem arr idx rhs ety md) { s with heap := h' }
      (boundsEvents Γ s.env.factory s.env.store s.heap arr idx md ++
        checkEvents Γ (checkOf Γ true (mangle t) rhs md) s.env.factory
          (heapStore s.env.store s.heap)) := by
  intro c' h
  cases c' <;> simp only [CmdRel] at h <;> (try exact h.elim)
  obtain ⟨rfl, rfl, haa, hii, hww⟩ := h
  refine ⟨_, .writeElem ?_ hal ?_ hit ?_ hs hm (by rwa [hc.arrayTys_eq])
    (by rwa [hc.eraseMono_eq]) (by rwa [hc.eraseMono_eq]), ?_⟩
  · rw [hc.ceval_eq, haa.ceval]
    exact ha
  · rw [hc.ceval_eq, hii.ceval]
    exact hi
  · rw [hc.ceval_eq, hww.ceval]
    exact hw
  · exact (boundsEvents_rel hc haa hii _ _ _ _).append
      (hc.checkEvents_rel (hc.checkOf_rel hww _ _ _) _ _)

/-- An array length of the input is simulated. -/
private theorem cmdGoal_arrayLength (hc : ProgRel Γ Γ') {s : CState} {x : Core.Expression.Ident}
    {arr : Expr} {md : MD} {a n : SemValue} {σ' : Store}
    (ha : Sem.ceval Γ s.env.factory s.env.store arr = some a)
    (hal : apiHolds s.env.factory [("$h", s.heap), ("$o", a)]
      (allocatedT (apiVar "$h") (apiVar "$o")))
    (hn : apiEval s.env.factory [("$h", s.heap), ("$o", a)] lengthReadT = some n)
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x n)
    (hu : UpdateState Core.Expression s.env.store x n σ') :
    CmdGoal Γ Γ' s (.arrayLength x arr md) { s with env := { s.env with store := σ' } } [] := by
  intro c' h
  cases c' <;> simp only [CmdRel] at h <;> (try exact h.elim)
  obtain ⟨rfl, rfl, haa⟩ := h
  refine ⟨[], .arrayLength ?_ hal hn hst hu, EvRel.nil⟩
  rw [hc.ceval_eq, haa.ceval]
  exact ha

/-- A component test of the input is simulated. -/
private theorem cmdGoal_instanceOfComponent (hc : ProgRel Γ Γ') {s : CState}
    {x : Core.Expression.Ident} {obj arr : Expr} {md : MD} {v a : SemValue} {b : Bool}
    {σ' : Store} (hv : Sem.ceval Γ s.env.factory s.env.store obj = some v)
    (ha : Sem.ceval Γ s.env.factory s.env.store arr = some a)
    (hct : ComponentTest Γ s.env.factory v a b)
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x
      (SemValue.ofBool s.env.factory.model.tcInterp b))
    (hu : UpdateState Core.Expression s.env.store x
      (SemValue.ofBool s.env.factory.model.tcInterp b) σ') :
    CmdGoal Γ Γ' s (.instanceOfComponent x obj arr md)
      { s with env := { s.env with store := σ' } } [] := by
  intro c' h
  cases c' <;> simp only [CmdRel] at h <;> (try exact h.elim)
  obtain ⟨rfl, rfl, ho, haa⟩ := h
  refine ⟨[], .instanceOfComponent ?_ ?_ (by rwa [hc.componentTest_eq]) hst hu, EvRel.nil⟩
  · rw [hc.ceval_eq, ho.ceval]
    exact hv
  · rw [hc.ceval_eq, haa.ceval]
    exact ha

/-- A throw of the input is simulated. -/
private theorem cmdGoal_throw (hc : ProgRel Γ Γ') {s : CState} {e : Expr} {md : MD}
    {v : SemValue} (hv : Sem.ceval Γ s.env.factory s.env.store e = some v)
    (hs : SafeRef s.env.factory s.heap v) :
    CmdGoal Γ Γ' s (.throw e md) { s with exn := some v } [] := by
  intro c' h
  cases c' <;> simp only [CmdRel] at h <;> (try exact h.elim)
  obtain ⟨rfl, he⟩ := h
  refine ⟨[], .throw ?_ hs, EvRel.nil⟩
  rw [hc.ceval_eq, he.ceval]
  exact hv

/-- A call of the input is simulated, when the call is (`CallGoal`). -/
private theorem cmdGoal_call {s : CState} {lhs : List Core.Expression.Ident} {n : ProcName}
    {args : List Expr} {md : MD} {s' : CState} {evs : Trace Core.Expression}
    (ih : CallGoal Γ Γ' s lhs n args md s' evs) :
    CmdGoal Γ Γ' s (.call lhs n args md) s' evs := by
  intro c' h
  cases c' <;> simp only [CmdRel] at h <;> (try exact h.elim)
  obtain ⟨rfl, rfl, rfl, ha⟩ := h
  obtain ⟨evs', hC, hR⟩ := ih _ ha
  exact ⟨evs', .call hC, hR⟩

/-- A virtual call of the input is simulated, when the call it dispatches to is (`CallGoal`). -/
private theorem cmdGoal_vcall (hc : ProgRel Γ Γ') {s : CState} {lhs : List Core.Expression.Ident}
    {owner : TypeName} {meth : String} {r : Expr} {rs : List Expr} {md : MD} {v : SemValue}
    {t : LMonoTy} {s' : CState} {evs : Trace Core.Expression}
    (hv : Sem.ceval Γ s.env.factory s.env.store r = some v)
    (hdt : semDynTy Γ s.env.factory v = some t)
    (ih : CallGoal Γ Γ' s lhs (Γ.dispatch owner meth t) (r :: rs) md s' evs) :
    CmdGoal Γ Γ' s (.virtualCall lhs owner meth (r :: rs) md) s'
      (stateCheckEvents Γ (callPreChecks Γ (implName owner meth) (r :: rs) md) s ++ evs) := by
  intro c' h
  cases c' <;> simp only [CmdRel] at h <;> (try exact h.elim)
  obtain ⟨rfl, rfl, rfl, rfl, ha⟩ := h
  cases ha with
  | cons hr hrs =>
    obtain ⟨evs', hC, hR⟩ := ih _ (.cons hr hrs)
    refine ⟨_, .virtualCall ?_ (by rwa [hc.semDynTy_eq]) (by rwa [hc.dispatch_eq]),
      (hc.stateCheckEvents_rel (hc.callPreChecks_rel (.cons hr hrs) _ _) s).append hR⟩
    rw [hc.ceval_eq, hr.ceval]
    exact hv

/-! ## Calls and bodies -/

/-- The procedure a call of the input finds has a related one in the output. -/
private theorem find_rel (hc : ProgRel Γ Γ') {n : ProcName} {p : Procedure}
    (hfp : Γ.findProcedure? n = some p) :
    ∃ p', Γ'.findProcedure? n = some p' ∧ ProcRel Γ p p' := by
  have h := hc.findProcedure_rel n
  rw [hfp] at h
  exact h.exists_of_some

/-- The check of the precondition of an unwrap carries over to the related procedure. -/
private theorem nullable_rel (hc : ProgRel Γ Γ') {p p' : Procedure} (hp : ProcRel Γ p p')
    {n : ProcName} {f : Fac} {σ₀ : Store}
    (hnu : n = nullableValueName → ∀ pre ∈ p.requires, pre.free = false →
      Core.Expression.eval f σ₀ (Sem.eraseExpr Γ pre.cond) ≠
        some (HasBool.ffVal (P := Core.Expression) f)) :
    n = nullableValueName → ∀ pre ∈ p'.requires, pre.free = false →
      Core.Expression.eval f σ₀ (Sem.eraseExpr Γ' pre.cond) ≠
        some (HasBool.ffVal (P := Core.Expression) f) := by
  intro hn pre' hpre' hfree
  obtain ⟨pre, hpre, hpp⟩ := hp.requires.exists_of_mem_right hpre'
  rw [hc.eraseExpr_eq, hpp.2.eval]
  exact hnu hn pre hpre (hpp.same.2 ▸ hfree)

/-- The events of the entry of calls of related procedures, their preconditions and the
assumptions of the constraints of their inputs, are related. -/
private theorem entry_rel (hc : ProgRel Γ Γ') {p p' : Procedure} (hp : ProcRel Γ p p') {md : MD}
    {f : Fac} {σ₀ : Store} {h : SemValue} :
    EvRel (requiresEvents Γ p md f σ₀ ++ checkEvents Γ (entryChecks Γ p) f (heapStore σ₀ h))
      (requiresEvents Γ' p' md f σ₀ ++ checkEvents Γ' (entryChecks Γ' p') f (heapStore σ₀ h)) :=
  (hc.requiresEvents_rel hp _ _ _).append (hc.checkEvents_rel (hc.entryChecks_rel hp) _ _)

/-- A call of the input whose callee returns is simulated, when the callee's body is
(`BodyGoal`). -/
private theorem callGoal_normal (hc : ProgRel Γ Γ') {s : CState}
    {lhs : List Core.Expression.Ident} {n : ProcName} {args : List Expr} {md : MD} {p : Procedure}
    {σ₀ : Store} {evs : Trace Core.Expression} {sE : CState} {outs : List SemValue}
    {σG σ' : Store}
    (hfp : Γ.findProcedure? n = some p) (habs : p.isAbstract = false)
    (hcf : CallFrame Γ s.env.factory s.env.store p args lhs σ₀)
    (hss : StoreSafe s.env.factory s.heap σ₀)
    (hnu : n = nullableValueName → ∀ pre ∈ p.requires, pre.free = false →
      Core.Expression.eval s.env.factory σ₀ (Sem.eraseExpr Γ pre.cond) ≠
        some (HasBool.ffVal (P := Core.Expression) s.env.factory))
    (hnd : lhs.Nodup)
    (hrd : ReadValues s.env.factory sE.env.store (p.outputs.map Prod.fst) outs)
    (hgb : GlobalsBack Γ s.env.factory p s.env.store sE.env.store σG)
    (hrel : List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory σG) lhs outs)
    (hup : UpdateStates σG lhs outs σ')
    (ih : BodyGoal Γ Γ' p ⟨⟨σ₀, s.env.factory⟩, s.heap, none⟩ evs (.returned sE)) :
    CallGoal Γ Γ' s lhs n args md { s with env := { s.env with store := σ' }, heap := sE.heap }
      (requiresEvents Γ p md s.env.factory σ₀ ++
        checkEvents Γ (entryChecks Γ p) s.env.factory (heapStore σ₀ s.heap) ++ evs ++
          ensuresEvents Γ p.ensures (p.inputs.map Prod.fst) (p.outputs.map Prod.fst) σ₀ sE) := by
  intro args' ha
  obtain ⟨p', hfp', hp⟩ := find_rel hc hfp
  obtain ⟨evs', hB, hR⟩ := ih p' hp
  refine ⟨_, .normal hfp' (hp.isAbstract ▸ habs) (hc.callFrame_rel hp ha hcf) hss
    (nullable_rel hc hp hnu) hB hnd (hp.same.2.2.1 ▸ hrd) (by rwa [hc.globalsBack_rel hp]) hrel
    hup, ?_⟩
  rw [hp.same.2.1, hp.same.2.2.1]
  exact ((entry_rel hc hp).append hR).append (hc.ensuresEvents_rel hp.ensures _ _ _ _)

/-- A call of the input whose callee raises is simulated, when the callee's body is
(`BodyGoal`). -/
private theorem callGoal_raised (hc : ProgRel Γ Γ') {s : CState}
    {lhs : List Core.Expression.Ident} {n : ProcName} {args : List Expr} {md : MD} {p : Procedure}
    {σ₀ : Store} {evs : Trace Core.Expression} {sE : CState} {v : SemValue} {σG : Store}
    (hfp : Γ.findProcedure? n = some p) (habs : p.isAbstract = false)
    (hcf : CallFrame Γ s.env.factory s.env.store p args lhs σ₀)
    (hss : StoreSafe s.env.factory s.heap σ₀)
    (hnu : n = nullableValueName → ∀ pre ∈ p.requires, pre.free = false →
      Core.Expression.eval s.env.factory σ₀ (Sem.eraseExpr Γ pre.cond) ≠
        some (HasBool.ffVal (P := Core.Expression) s.env.factory))
    (hnd : lhs.Nodup) (hgb : GlobalsBack Γ s.env.factory p s.env.store sE.env.store σG)
    (ih : BodyGoal Γ Γ' p ⟨⟨σ₀, s.env.factory⟩, s.heap, none⟩ evs (.raised sE v)) :
    CallGoal Γ Γ' s lhs n args md
      { s with env := { s.env with store := σG }, heap := sE.heap, exn := some v }
      (requiresEvents Γ p md s.env.factory σ₀ ++
        checkEvents Γ (entryChecks Γ p) s.env.factory (heapStore σ₀ s.heap) ++ evs) := by
  intro args' ha
  obtain ⟨p', hfp', hp⟩ := find_rel hc hfp
  obtain ⟨evs', hB, hR⟩ := ih p' hp
  refine ⟨_, .raised hfp' (hp.isAbstract ▸ habs) (hc.callFrame_rel hp ha hcf) hss
    (nullable_rel hc hp hnu) hB hnd (by rwa [hc.globalsBack_rel hp]), ?_⟩
  exact (entry_rel hc hp).append hR

/-- A call of an abstract procedure of the input is simulated. -/
private theorem callGoal_abstract (hc : ProgRel Γ Γ') {s : CState}
    {lhs : List Core.Expression.Ident} {n : ProcName} {args : List Expr} {md : MD} {p : Procedure}
    {σ₀ σ₁ : Store} {outs : List SemValue} {σG σ' : Store} {h' : SemValue}
    (hfp : Γ.findProcedure? n = some p) (habs : p.isAbstract = true)
    (hcf : CallFrame Γ s.env.factory s.env.store p args lhs σ₀)
    (hss : StoreSafe s.env.factory s.heap σ₀) (hhav : Havoc Γ s.env.factory p σ₀ σ₁)
    (hht : IsOfTy s.env.factory h' heapTy) (hgr : CortexGrows Γ s.env.factory s.heap h')
    (hss₁ : StoreSafe s.env.factory h' σ₁)
    (hnd : lhs.Nodup) (hrd : ReadValues s.env.factory σ₁ (p.outputs.map Prod.fst) outs)
    (hgb : GlobalsBack Γ s.env.factory p s.env.store σ₁ σG)
    (hrel : List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory σG) lhs outs)
    (hup : UpdateStates σG lhs outs σ') :
    CallGoal Γ Γ' s lhs n args md { s with env := { s.env with store := σ' }, heap := h' }
      (requiresEvents Γ p md s.env.factory σ₀ ++
        checkEvents Γ (entryChecks Γ p) s.env.factory (heapStore σ₀ s.heap) ++
        assumeEnsuresEvents Γ p s.env.factory σ₀ σ₁) := by
  intro args' ha
  obtain ⟨p', hfp', hp⟩ := find_rel hc hfp
  refine ⟨_, .abstract hfp' (hp.isAbstract ▸ habs) (hc.callFrame_rel hp ha hcf) hss
    (by rwa [hc.havoc_rel hp]) hht (by rwa [hc.cortexGrows_eq]) hss₁ hnd (hp.same.2.2.1 ▸ hrd)
    (by rwa [hc.globalsBack_rel hp]) hrel hup, ?_⟩
  exact (entry_rel hc hp).append (hc.assumeEnsuresEvents_rel hp _ _ _)

/-- The run of a body of the input in the CFG of its frame is simulated by the run of the related
body in the CFG of the related frame, when the run is (`CfgGoal`). -/
private theorem body_core (hc : ProgRel Γ Γ') {p p' : Procedure} (hp : ProcRel Γ p p') {b : Body}
    (hb : p.body = some b) {s₀ : CState} {evs : Trace Core.Expression} {c₂ : CConfig}
    (ih : CfgGoal Γ Γ' (.atBlock ((procFrame Γ p b).cfg Γ) b.cfg.entry s₀) evs c₂) :
    ∃ b', p'.body = some b' ∧ ∃ c₂' evs',
      ReflTransTrace (StepCortex Γ' (EvalIRCmd Γ'))
        (.atBlock ((procFrame Γ' p' b').cfg Γ') b'.cfg.entry s₀) evs' c₂' ∧
      EvRel evs evs' ∧ CfgRel Γ Γ' (procFrame Γ p b) (procFrame Γ' p' b') c₂ c₂' := by
  have hbo : OptRel (BodyRel Γ) (some b) p'.body := hb ▸ hp.body
  obtain ⟨b', hb', hbb⟩ := hbo.exists_of_some
  exact ⟨b', hb', ih _ _ (hc.procFrame_rel hp hbb) _ ⟨rfl, rfl, hbb.same.1, rfl⟩⟩

/-- A body of the input that returns is simulated, when its run in the CFG of its frame is
(`CfgGoal`). -/
private theorem bodyGoal_returned (hc : ProgRel Γ Γ') {p : Procedure} {b : Body} {s₀ sE : CState}
    {evs : Trace Core.Expression} (hb : p.body = some b)
    (ih : CfgGoal Γ Γ' (.atBlock ((procFrame Γ p b).cfg Γ) b.cfg.entry s₀) evs (.returned sE)) :
    BodyGoal Γ Γ' p s₀ evs (.returned sE) := by
  intro p' hp
  obtain ⟨b', hb', c₂', evs', htr, hR, hcfg⟩ := body_core hc hp hb ih
  cases c₂' <;> simp only [CfgRel] at hcfg
  subst hcfg
  exact ⟨evs', .returned hb' htr, hR⟩

/-- A body of the input that raises is simulated, when its run in the CFG of its frame is
(`CfgGoal`). -/
private theorem bodyGoal_raised (hc : ProgRel Γ Γ') {p : Procedure} {b : Body} {s₀ sE : CState}
    {v : SemValue} {evs : Trace Core.Expression} (hb : p.body = some b)
    (ih : CfgGoal Γ Γ' (.atBlock ((procFrame Γ p b).cfg Γ) b.cfg.entry s₀) evs (.raised sE v)) :
    BodyGoal Γ Γ' p s₀ evs (.raised sE v) := by
  intro p' hp
  obtain ⟨b', hb', c₂', evs', htr, hR, hcfg⟩ := body_core hc hp hb ih
  cases c₂' <;> simp only [CfgRel] at hcfg
  obtain ⟨rfl, rfl⟩ := hcfg
  exact ⟨evs', .raised hb' htr, hR⟩

/-! ## Steps -/

/-- The empty run is simulated. -/
private theorem CfgGoal.refl (c : CConfig) : CfgGoal Γ Γ' c [] c :=
  fun _ _ _ c' h => ⟨c', [], .refl _, EvRel.nil, h⟩

/-- A simulated step followed by a simulated run is simulated. -/
private theorem CfgGoal.trans {c c₁ c₂ : CConfig} {e e' : Trace Core.Expression}
    (h : CfgGoal Γ Γ' c e c₁) (h' : CfgGoal Γ Γ' c₁ e' c₂) : CfgGoal Γ Γ' c (e ++ e') c₂ := by
  intro fr fr' hfr c' hrel
  obtain ⟨c₁', e₁, hr₁, ht₁, hc₁⟩ := h fr fr' hfr c' hrel
  obtain ⟨c₂', e₂, hr₂, ht₂, hc₂⟩ := h' fr fr' hfr c₁' hc₁
  exact ⟨c₂', e₁ ++ e₂, .trans _ hr₁ hr₂, ht₁.append ht₂, hc₂⟩

/-- A block of the CFG of a frame of the input has a related block in the CFG of the related
frame of the output: related commands and transfers, the same handler for each type, and the same
`throws` clause. -/
private theorem block_rel (hc : ProgRel Γ Γ') {fr fr' : Fr} (hfr : FrRel Γ fr fr') {t : Label}
    {blk : IBlock} (hl : List.lookup t (fr.cfg Γ).blocks = some blk) :
    ∃ blk', List.lookup t (fr'.cfg Γ').blocks = some blk' ∧
      List.Rel₂ (CmdRel Γ) blk.cmds blk'.cmds ∧ TransRel Γ blk.transfer blk'.transfer ∧
      (∀ ty, blk'.handlerFor? Γ' ty = blk.handlerFor? Γ ty) ∧ blk'.throws = blk.throws := by
  obtain ⟨b, hb, rfl⟩ := lookup_frCfg.1 hl
  have hb' := lookup_optRel (k := t)
    (R := fun (a b : LBlock) => List.Rel₂ (CmdRel Γ) a.cmds b.cmds ∧
      TransRel Γ a.transfer b.transfer)
    hfr.body.2
  rw [hb] at hb'
  obtain ⟨b', hl', hcs, htr⟩ := hb'.exists_of_some
  refine ⟨_, lookup_frCfg.2 ⟨b', hl', rfl⟩, hc.blockCmds_rel hfr hcs htr, htr, fun ty => ?_,
    hfr.throws⟩
  simp only [IBlock.handlerFor?, Handler.catches, hc.isSubtypeTy_eq, hfr.body.same.2.1]

/-- A fetch of the input is simulated. -/
private theorem fetch_goal (hc : ProgRel Γ Γ') {cfg : CFG Label IBlock} {t : Label} {s : CState}
    {blk : IBlock} (hl : List.lookup t cfg.blocks = some blk) (hs : s.exn = none) :
    CfgGoal Γ Γ' (.atBlock cfg t s) [] (.inBlock cfg t blk.cmds blk.transfer s) := by
  intro fr fr' hfr c' hrel
  cases c' with
  | atBlock cfg₁ t₁ s₁ =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hrel
    obtain ⟨blk', hl', hcs, htr, -⟩ := block_rel hc hfr hl
    exact ⟨_, [], step_one (stepFetch hl' hs), EvRel.nil, rfl, rfl, rfl, hcs, htr, rfl⟩
  | _ => simp only [CfgRel] at hrel

/-- A command step of the input in a block is simulated, when the command is (`CmdGoal`). -/
private theorem stepCmd_goal {cfg : CFG Label IBlock} {t : Label} {c : IRCmd} {cs : List IRCmd}
    {tr : TransferCmd Label Core.Expression} {s r : CState} {evs : Trace Core.Expression}
    (hs : s.exn = none) (hr : r.exn = none) (ih : CmdGoal Γ Γ' s c r evs) :
    CfgGoal Γ Γ' (.inBlock cfg t (c :: cs) tr s) evs (.inBlock cfg t cs tr r) := by
  intro fr fr' hfr c' hrel
  cases c' with
  | inBlock cfg₁ t₁ cs₁ tr₁ s₁ =>
    obtain ⟨rfl, rfl, rfl, hcs, htr, rfl⟩ := hrel
    cases hcs with
    | cons hcc hcs =>
      obtain ⟨evs', hE, hR⟩ := ih _ hcc
      exact ⟨_, evs', step_one (stepCmd hE (hr.trans hs.symm) hs), hR, rfl, rfl, rfl, hcs, htr,
        rfl⟩
  | _ => simp only [CfgRel] at hrel

/-- A jump of the input is simulated. -/
private theorem goto_goal (hc : ProgRel Γ Γ') {cfg : CFG Label IBlock} {t : Label} {c : Expr}
    {lt lf l : Label} {md : MetaData Core.Expression} {s : CState} {v : Bool}
    (hcond : Sem.ceval Γ s.env.factory s.env.store c =
      some (cond v (HasBool.ttVal (P := Core.Expression) s.env.factory)
        (HasBool.ffVal (P := Core.Expression) s.env.factory)))
    (hl : l = if v then lt else lf) (hs : s.exn = none) :
    CfgGoal Γ Γ' (.inBlock cfg t [] (.condGoto c lt lf md) s) [] (.atBlock cfg l s) := by
  intro fr fr' hfr c' hrel
  subst hl
  cases c' with
  | inBlock cfg₁ t₁ cs₁ tr₁ s₁ =>
    obtain ⟨rfl, rfl, rfl, hcs, htr, rfl⟩ := hrel
    cases hcs
    cases tr₁ with
    | condGoto c₁ lt₁ lf₁ md₁ =>
      obtain ⟨rfl, rfl, rfl, hce⟩ := htr
      have hcv := hcond
      rw [← hce.ceval, ← hc.ceval_eq] at hcv
      exact ⟨_, [], step_one (stepGoto (b := v) (by rw [hcv]; cases v <;> rfl) hs), EvRel.nil,
        rfl, rfl, rfl, rfl⟩
    | finish => exact htr.elim
    | nondetGoto => exact htr.elim
  | _ => simp only [CfgRel] at hrel

/-- A nondeterministic jump of the input is simulated. -/
private theorem nondet_goal {cfg : CFG Label IBlock} {t lt lf l : Label}
    {md : MetaData Core.Expression} {s : CState} (v : Bool) (hl : l = if v then lt else lf)
    (hs : s.exn = none) :
    CfgGoal Γ Γ' (.inBlock cfg t [] (.nondetGoto lt lf md) s) [] (.atBlock cfg l s) := by
  intro fr fr' hfr c' hrel
  subst hl
  cases c' with
  | inBlock cfg₁ t₁ cs₁ tr₁ s₁ =>
    obtain ⟨rfl, rfl, rfl, hcs, htr, rfl⟩ := hrel
    cases hcs
    cases tr₁ with
    | condGoto => exact htr.elim
    | finish => exact htr.elim
    | nondetGoto lt₁ lf₁ md₁ =>
      obtain ⟨rfl, rfl, rfl⟩ := htr
      exact ⟨_, [], step_one (stepNondet v hs), EvRel.nil, rfl, rfl, rfl, rfl⟩
  | _ => simp only [CfgRel] at hrel

/-- A `finish` of the input is simulated. -/
private theorem finish_goal {cfg : CFG Label IBlock} {t : Label} {md : MetaData Core.Expression}
    {s : CState} (hs : s.exn = none) :
    CfgGoal Γ Γ' (.inBlock cfg t [] (.finish md) s) [] (.returned s) := by
  intro fr fr' hfr c' hrel
  cases c' with
  | inBlock cfg₁ t₁ cs₁ tr₁ s₁ =>
    obtain ⟨rfl, rfl, rfl, hcs, htr, rfl⟩ := hrel
    cases hcs
    cases tr₁ with
    | condGoto => exact htr.elim
    | finish => exact ⟨_, _, step_one (stepFinish hs), EvRel.nil, rfl⟩
    | nondetGoto => exact htr.elim
  | _ => simp only [CfgRel] at hrel

/-- An exception of the input caught by a handler is simulated, when its command is
(`CmdGoal`). -/
private theorem caught_goal (hc : ProgRel Γ Γ') {cfg : CFG Label IBlock} {t : Label} {c : IRCmd}
    {cs : List IRCmd} {tr : TransferCmd Label Core.Expression} {s s' : CState} {v : SemValue}
    {evs : Trace Core.Expression} {ty : LMonoTy} {h : Handler} {blk : IBlock}
    (hx : s'.exn = some v) (hdt : semDynTy Γ s.env.factory v = some ty)
    (hl : List.lookup t cfg.blocks = some blk) (hh : blk.handlerFor? Γ ty = some h)
    (ih : CmdGoal Γ Γ' s c s' evs) :
    CfgGoal Γ Γ' (.inBlock cfg t (c :: cs) tr s) evs
      (.atBlock cfg h.target
        ⟨{ s'.env with store := s'.env.store.update h.binder v }, s'.heap, none⟩) := by
  intro fr fr' hfr c' hrel
  cases c' with
  | inBlock cfg₁ t₁ cs₁ tr₁ s₁ =>
    obtain ⟨rfl, rfl, rfl, hcs, htr, rfl⟩ := hrel
    cases hcs with
    | cons hcc hcs =>
      obtain ⟨evs', hE, hR⟩ := ih _ hcc
      obtain ⟨blk', hl', -, -, hh', -⟩ := block_rel hc hfr hl
      exact ⟨_, evs', step_one (StepCortex.cmd_caught hE hx (by rwa [hc.semDynTy_eq]) hl'
        ((hh' ty).trans hh)), hR, rfl, rfl, rfl, rfl⟩
  | _ => simp only [CfgRel] at hrel

/-- An exception of the input that escapes a procedure with `throws` is simulated, when its
command is (`CmdGoal`). -/
private theorem throws_goal (hc : ProgRel Γ Γ') {cfg : CFG Label IBlock} {t : Label} {c : IRCmd}
    {cs : List IRCmd} {tr : TransferCmd Label Core.Expression} {s s' : CState} {v : SemValue}
    {evs : Trace Core.Expression} {ty : LMonoTy} {th : TypeName} {blk : IBlock}
    (hx : s'.exn = some v) (hdt : semDynTy Γ s.env.factory v = some ty)
    (hl : List.lookup t cfg.blocks = some blk) (hh : blk.handlerFor? Γ ty = none)
    (hth : blk.throws = some th) (ih : CmdGoal Γ Γ' s c s' evs) :
    CfgGoal Γ Γ' (.inBlock cfg t (c :: cs) tr s) evs (.raised s' v) := by
  intro fr fr' hfr c' hrel
  cases c' with
  | inBlock cfg₁ t₁ cs₁ tr₁ s₁ =>
    obtain ⟨rfl, rfl, rfl, hcs, htr, rfl⟩ := hrel
    cases hcs with
    | cons hcc hcs =>
      obtain ⟨evs', hE, hR⟩ := ih _ hcc
      obtain ⟨blk', hl', -, -, hh', hth'⟩ := block_rel hc hfr hl
      exact ⟨_, evs', step_one (StepCortex.cmd_uncaught_throws hE hx (by rwa [hc.semDynTy_eq]) hl'
        ((hh' ty).trans hh) (hth'.trans hth)), hR, rfl, rfl⟩
  | _ => simp only [CfgRel] at hrel

/-- An exception of the input that escapes a procedure without `throws` is simulated, when its
command is (`CmdGoal`). -/
private theorem nothrows_goal (hc : ProgRel Γ Γ') {cfg : CFG Label IBlock} {t : Label}
    {c : IRCmd} {cs : List IRCmd} {tr : TransferCmd Label Core.Expression} {s s' : CState}
    {v : SemValue} {evs : Trace Core.Expression} {ty : LMonoTy} {blk : IBlock}
    (hx : s'.exn = some v) (hdt : semDynTy Γ s.env.factory v = some ty)
    (hl : List.lookup t cfg.blocks = some blk) (hh : blk.handlerFor? Γ ty = none)
    (hth : blk.throws = none) (ih : CmdGoal Γ Γ' s c s' evs) :
    CfgGoal Γ Γ' (.inBlock cfg t (c :: cs) tr s)
      (evs ++ uncaughtEvents Γ s'.env.factory s'.env.store c)
      (.returned { s' with exn := none }) := by
  intro fr fr' hfr c' hrel
  cases c' with
  | inBlock cfg₁ t₁ cs₁ tr₁ s₁ =>
    obtain ⟨rfl, rfl, rfl, hcs, htr, rfl⟩ := hrel
    cases hcs with
    | cons hcc hcs =>
      obtain ⟨evs', hE, hR⟩ := ih _ hcc
      obtain ⟨blk', hl', -, -, hh', hth'⟩ := block_rel hc hfr hl
      refine ⟨_, _, step_one (StepCortex.cmd_uncaught_nothrows hE hx (by rwa [hc.semDynTy_eq])
        hl' ((hh' ty).trans hh) (hth'.trans hth)), hR.append ?_, rfl⟩
      unfold uncaughtEvents
      rw [hcc.md, hc.raiseSummary_rel hcc]
      exact EvRel.refl _
  | _ => simp only [CfgRel] at hrel

/-- A command related to a call is a call of the same procedure with related arguments. -/
private theorem call_inv {lhs : List Core.Expression.Ident} {n : ProcName} {args : List Expr}
    {md : MD} {c' : IRCmd} (h : CmdRel Γ (.call lhs n args md) c') :
    ∃ args', c' = .call lhs n args' md ∧ List.Rel₂ (ExprRel Γ) args args' := by
  cases c' <;> simp only [CmdRel] at h <;> (try exact h.elim)
  obtain ⟨rfl, rfl, rfl, ha⟩ := h
  exact ⟨_, rfl, ha⟩

/-- An unwrap of a null reference of the input is simulated. -/
private theorem unwrap_goal (hc : ProgRel Γ Γ') {cfg : CFG Label IBlock} {t : Label}
    {lhs : List Core.Expression.Ident} {args : List Expr} {md : MD} {cs : List IRCmd}
    {tr : TransferCmd Label Core.Expression} {s : CState} {p : Procedure} {a : Expr}
    {n : SemValue} {x : Core.Expression.Ident} {ty : Core.Expression.Ty} {pre : Precondition}
    {y : Core.Expression.Ident} {w : SemValue} {σ' : Store}
    (hfp : Γ.findProcedure? nullableValueName = some p) (hpi : p.inputs = [(x, ty)])
    (hargs : args = [a]) (ha : Sem.ceval Γ s.env.factory s.env.store a = some n)
    (hpre : pre ∈ p.requires) (hfail : UnwrapFails Γ s.env.factory x n pre) (hl : lhs = [y])
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store y w)
    (hsafe : SafeRef s.env.factory s.heap w)
    (hu : UpdateState Core.Expression s.env.store y w σ') :
    CfgGoal Γ Γ' (.inBlock cfg t (.call lhs nullableValueName args md :: cs) tr s)
      [unwrapEvent Γ s.env.factory x n pre md]
      (.inBlock cfg t cs tr ⟨{ s.env with store := σ' }, s.heap, none⟩) := by
  intro fr fr' hfr c' hrel
  subst hargs
  obtain ⟨p', hfp', hp⟩ := find_rel hc hfp
  obtain ⟨pre', hpre', hpp⟩ := hp.requires.exists_of_mem_left hpre
  cases c' with
  | inBlock cfg₁ t₁ cs₁ tr₁ s₁ =>
    obtain ⟨rfl, rfl, rfl, hcs, htr, rfl⟩ := hrel
    cases hcs with
    | cons hcc hcs =>
      obtain ⟨_, rfl, ha'⟩ := call_inv hcc
      cases ha' with
      | cons haa hnil =>
        cases hnil
        refine ⟨_, _, step_one (StepCortex.unwrapNull hfp' (hp.same.2.1.trans hpi) rfl ?_ hpre'
          (hc.unwrapFails_rel hpp hfail) hl hst hsafe hu), hc.unwrapEvent_rel hpp _ _ _ _,
          rfl, rfl, rfl, hcs, htr, rfl⟩
        rw [hc.ceval_eq, haa.ceval]
        exact ha
  | _ => simp only [CfgRel] at hrel

/-! ## The simulation -/

/-- **The runs of the input are simulated by the output's in lockstep.** Every run of the input
in the CFG of a frame, through blocks, calls and exceptions, from a configuration related to the
output's in the CFGs of related frames (`CfgRel`, `FrRel`), is matched by a run of the output to a
related configuration, with events that differ only in their conditions, which have the same
values (`EvRel`): by mutual induction over commands, calls, bodies and steps. -/
theorem trace_sim {Γ Γ' : UnorderedProgram} (hc : ProgRel Γ Γ') {c c₂ : CConfig}
    {evs : Trace Core.Expression} (h : ReflTransTrace (StepCortex Γ (EvalIRCmd Γ)) c evs c₂) :
    ∀ fr fr', FrRel Γ fr fr' → ∀ c', CfgRel Γ Γ' fr fr' c c' →
      ∃ c₂' evs', ReflTransTrace (StepCortex Γ' (EvalIRCmd Γ')) c' evs' c₂' ∧
        CopyAssignedInputs.EvRel evs evs' ∧ CfgRel Γ Γ' fr fr' c₂ c₂' := by
  refine EvalIRCmd.rec_1
    (motive_1 := fun s c s₁ evs _ => CmdGoal Γ Γ' s c s₁ evs)
    (motive_2 := fun s lhs n args md s₁ evs _ => CallGoal Γ Γ' s lhs n args md s₁ evs)
    (motive_3 := fun p s₀ evs r _ => BodyGoal Γ Γ' p s₀ evs r)
    (motive_4 := fun c evs c' _ => CfgGoal Γ Γ' c evs c')
    (motive_5 := fun c evs c' _ => CfgGoal Γ Γ' c evs c')
    (motive_6 := fun c evs c' _ => CfgGoal Γ Γ' c evs c')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ h
  · exact fun hev hsafe hr => cmdGoal_base hc hev hsafe hr
  · exact fun hr hev => cmdGoal_check hc hr hev
  · exact fun hcd hn hw hst hu hov => cmdGoal_new hc hcd hn hw hst hu hov
  · exact fun hv ha hfd hrd hst hu => cmdGoal_readField hc hv ha hfd hrd hst hu
  · exact fun hv ha hw hs hfd hty hwr hcc => cmdGoal_writeField hc hv ha hw hs hfd hty hwr hcc
  · exact fun hm hv htt hst hu => cmdGoal_instanceOf hc hm hv htt hst hu
  · exact fun hm hat hin hl hn hna hst hu => cmdGoal_newArray hc hm hat hin hl hn hna hst hu
  · exact fun ha hal hi hit hm hat hrd hst hu =>
      cmdGoal_readElem hc ha hal hi hit hm hat hrd hst hu
  · exact fun ha hal hi hit hw hs hm hat hwt hwr =>
      cmdGoal_writeElem hc ha hal hi hit hw hs hm hat hwt hwr
  · exact fun ha hal hn hst hu => cmdGoal_arrayLength hc ha hal hn hst hu
  · exact fun hv ha hct hst hu => cmdGoal_instanceOfComponent hc hv ha hct hst hu
  · exact fun hv hs => cmdGoal_throw hc hv hs
  · exact fun _ ih => cmdGoal_call ih
  · exact fun hv hdt _ ih => cmdGoal_vcall hc hv hdt ih
  · exact fun hfp habs hcf hss hnu _ hnd hrd hgb hrel hup ih =>
      callGoal_normal hc hfp habs hcf hss hnu hnd hrd hgb hrel hup ih
  · exact fun hfp habs hcf hss hnu _ hnd hgb ih =>
      callGoal_raised hc hfp habs hcf hss hnu hnd hgb ih
  · exact fun hfp habs hcf hss hhav hht hgr hss₁ hnd hrd hgb hrel hup =>
      callGoal_abstract hc hfp habs hcf hss hhav hht hgr hss₁ hnd hrd hgb hrel hup
  · exact fun hb _ ih => bodyGoal_returned hc hb ih
  · exact fun hb _ ih => bodyGoal_raised hc hb ih
  · exact fun c => CfgGoal.refl c
  · exact fun _ _ _ _ _ _ _ ih ih' => CfgGoal.trans ih ih'
  · exact fun _ ih => ih
  · exact fun _ hx hdt hl hh ih => caught_goal hc hx hdt hl hh ih
  · exact fun _ hx hdt hl hh hth ih => throws_goal hc hx hdt hl hh hth ih
  · exact fun _ hx hdt hl hh hth ih => nothrows_goal hc hx hdt hl hh hth ih
  · exact fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => unwrap_goal hc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  · exact fun hl => fetch_goal hc hl rfl
  · exact fun _ ih => stepCmd_goal rfl rfl ih
  · exact fun hcond => goto_goal hc (v := true) hcond rfl rfl
  · exact fun hcond => goto_goal hc (v := false) hcond rfl rfl
  · exact nondet_goal true rfl rfl
  · exact nondet_goal false rfl rfl
  · exact finish_goal rfl

/-- **The configurations at the entry of a block are related**: in the CFGs of related frames,
the configuration that runs related checks before a jump to the block `t` is related to the
output's in the same state. -/
theorem entry_cfgRel {Γ Γ' : UnorderedProgram} {fr fr' : Fr} {t : Label}
    {cs cs' : List (Cmd Core.Expression)} (h : List.Rel₂ (BaseRel Γ) cs cs') (s : CState) :
    CfgRel Γ Γ' fr fr' (.inBlock (fr.cfg Γ) t (cs.map .cmd) (.jump t) s)
      (.inBlock (fr'.cfg Γ') t (cs'.map .cmd) (.jump t) s) :=
  ⟨rfl, rfl, rfl, BaseRel.map_cmd h, ⟨rfl, rfl, rfl, ExprRel.refl _ _⟩, rfl⟩

end -- public section

end Cortex.TypeCheck
