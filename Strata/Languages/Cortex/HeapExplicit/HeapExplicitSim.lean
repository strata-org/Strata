/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicit.HeapExplicitProps
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.SafeRefsProps
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicit
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitProps
import all Strata.DL.Lambda.IntBoolFactory

/-! # The lowered local commands simulate the input's

A command of the input that stays in its block (`LocalCmd`) runs, in the relation, as the
first command of its constraint-checked form (`checkedCmd`). The output runs the command's
lowering, each lowered command constraint-checked: a prefix that simulates the input's first
command, then the input's remaining checks, then the assumptions that hold after them.

## Key results

- `evalIRCmd_congr`, `runsNormally_congr`: a base command, field reads and writes included, runs
  the same way in two programs with the same composites and constrained types, as a program
  and the part of it the relation reads (`Program.ctx`).
- `runsNormally_keepsTy`: base commands keep the type of the value of each variable.
- `eraseMono_congr`: the erasure reads only the composites and the constrained types.
- `eval_entryAllocated`, `eraseExpr_entryAllocated`: the safety fact of a safe value holds, and
  the erasure keeps it.
- `lowered_simulates`: the prefix of a lowered local command's checked form runs from a state
  related to the input's and reaches one related to the input's after the command; the
  inserted assumptions after the input's checks hold.
-/

namespace Cortex.HeapExplicit

open Imperative Lambda Cortex.Sem

public section

variable {T : Stamps}

/-! ## The relation runs a program as its context

The relation runs a program as the part it reads (`Program.ctx`), with the composites and the
constrained types of the program: a base command, field reads and writes included, runs in the
context as in the program. -/

/-- The erasure reads only the composites and the constrained types. -/
theorem eraseMono_congr {Γ₁ Γ₂ : UnorderedProgram} (hc : Γ₁.composites = Γ₂.composites)
    (hk : Γ₁.constrained = Γ₂.constrained) : eraseMono Γ₁ = eraseMono Γ₂ := by
  funext t; simp only [eraseMono, hk, eraseRefs_congr hc]

/-- The lookup of fields reads only the composites. -/
theorem findField_congr {Γ₁ Γ₂ : UnorderedProgram} (hc : Γ₁.composites = Γ₂.composites)
    (r : FieldRef) : Γ₁.findField? r = Γ₂.findField? r := by
  simp only [UnorderedProgram.findField?, UnorderedProgram.findComposite?, hc]

/-- The erasure of expressions reads only the composites, the constrained types and the
state-reading functions. -/
theorem eraseExpr_congr {Γ₁ Γ₂ : UnorderedProgram} (hc : Γ₁.composites = Γ₂.composites)
    (hk : Γ₁.constrained = Γ₂.constrained) (hs : Γ₁.stateFunctions = Γ₂.stateFunctions) :
    eraseExpr Γ₁ = eraseExpr Γ₂ :=
  funext (LocExpr.lower_congr (eraseMono_congr hc hk) (findField_congr hc) hs hc)

/-- A base command, a field read or a field write runs the same way in two programs with the
same composites, constrained types and state-reading functions. -/
theorem evalIRCmd_congr {Γ₁ Γ₂ : UnorderedProgram} (hc : Γ₁.composites = Γ₂.composites)
    (hk : Γ₁.constrained = Γ₂.constrained) (hs : Γ₁.stateFunctions = Γ₂.stateFunctions)
    {s s' : CState} {c : IRCmd}
    {evs : Trace Core.Expression} (h : EvalIRCmd Γ₁ s c s' evs)
    (hl : (∃ b, c = .cmd b) ∨ ∃ e r w md, c = .writeField e r w md) :
    EvalIRCmd Γ₂ s c s' evs := by
  have hm := eraseMono_congr hc hk
  have hf : Γ₁.findField? = Γ₂.findField? := funext (findField_congr hc)
  have he : eraseExpr Γ₁ = eraseExpr Γ₂ := eraseExpr_congr hc hk hs
  have hce : ceval Γ₁ = ceval Γ₂ := by funext f σ e; simp only [ceval, he]
  have hfm : fieldMonoTy Γ₁ = fieldMonoTy Γ₂ := by funext d; simp only [fieldMonoTy, hm]
  have hcc : CheckedConstraint Γ₁ = CheckedConstraint Γ₂ := by
    funext f t w; simp only [CheckedConstraint, hk, he]
  have hb (b : Cmd CortexExpression) : eraseCmd Γ₁ b = eraseCmd Γ₂ b :=
    eraseCmd_congr hm (fun r => congrFun hf r) hs hc b
  have hrs := UnorderedProgram.sfReads_congr hs (binderTags_congr hm hc)
  cases h with
  | @baseState _ b _ _ hbs hs hrh hn hr =>
    exact .baseState (hb b ▸ hbs) hs (hb b ▸ hrh) hn (hrs ▸ hr)
  | @check _ b _ _ hr hev => exact .check (hb b ▸ hr) (hb b ▸ hev)
  | @baseHeap _ b _ _ h1 h2 c d e g => exact .baseHeap (hrs ▸ h1) h2 (hb b ▸ c) d e (hb b ▸ g)
  | setLoc hn hset => exact .setLoc hn (EvalCLoc.congr hce hf hfm hcc hn hset)
  | _ => rcases hl with ⟨_, ⟨⟩⟩ | ⟨_, _, _, _, ⟨⟩⟩

/-- Base commands that run normally run the same way in two programs with the same composites,
constrained types and state-reading functions. -/
theorem runsNormally_congr {Γ₁ Γ₂ : UnorderedProgram} (hc : Γ₁.composites = Γ₂.composites)
    (hk : Γ₁.constrained = Γ₂.constrained) (hs : Γ₁.stateFunctions = Γ₂.stateFunctions)
    {s s' : CState} {cs : List IRCmd}
    {evs : Trace Core.Expression}
    (h : RunsNormally Γ₁ s cs s' evs) (hb : ∀ c ∈ cs, ∃ b, c = .cmd b) :
    RunsNormally Γ₂ s cs s' evs := by
  induction h with
  | nil => exact .nil
  | cons h₁ hn _ ih =>
    exact .cons (evalIRCmd_congr hc hk hs h₁ (.inl (hb _ (.head _)))) hn
      (ih fun c h => hb c (.tail _ h))

/-- A base command keeps the type of the value of each variable. -/
private theorem evalCmdE_keepsTy {f : Fac} {σ σ' : Store} {c : Cmd Core.Expression}
    {evs : Trace Core.Expression} (h : EvalCmdE Core.Expression f σ c σ' evs)
    {y : Core.Expression.Ident} {u : SemValue} {t : LMonoTy} (hy : σ y = some u)
    (ht : IsOfTy f u t) : ∃ u', σ' y = some u' ∧ IsOfTy f u' t := by
  cases h with
  | eval_init _ hi | eval_init_unconstrained hi =>
    cases hi with
    | init hnone _ hrest =>
      by_cases hyy : σ' y = σ y
      · exact ⟨u, hyy.trans hy, ht⟩
      · obtain rfl := Classical.byContradiction fun hne => hyy (hrest y hne)
        simp_all
  | eval_set _ hu hty | eval_set_nondet hu hty =>
    cases hu with
    | update hold hsome hrest =>
      by_cases hyy : σ' y = σ y
      · exact ⟨u, hyy.trans hy, ht⟩
      · obtain rfl := Classical.byContradiction fun hne => hyy (hrest y hne)
        obtain ⟨prev, ty, hp, h1, h2⟩ := hty
        cases hp.symm.trans hy
        exact ⟨_, hsome, h2.1, ht.2.trans (h1.2.symm.trans h2.2)⟩
  | eval_assert | eval_assume | eval_cover => exact ⟨u, hy, ht⟩

/-- A base command that reads a location, run in the view of a state, keeps the type of the value
of each variable the state binds. -/
theorem baseHeap_keepsTy {Γ : UnorderedProgram} {s : CState} {c : Cmd CortexExpression}
    {σ' : Store} {evs : Trace Core.Expression} (hnone : s.env.store heapIdent = none)
    (hev : EvalCmdE Core.Expression s.env.factory s.view (eraseCmd Γ c) σ' evs) :
    ∀ y u t, s.env.store y = some u → IsOfTy s.env.factory u t →
      ∃ u', s.unview σ' y = some u' ∧ IsOfTy s.env.factory u' t := by
  intro y u t hy ht
  have hy' : y ≠ heapIdent := fun h => by rw [h, hnone] at hy; cases hy
  have hv : s.view y = some u := by simp [CState.view, hy', hy]
  obtain ⟨u', hu', ht'⟩ := evalCmdE_keepsTy hev hv ht
  exact ⟨u', by simpa [CState.unview, hy'] using hu', ht'⟩

/-- Base commands that run normally keep the factory and the type of the value of each
variable. -/
theorem runsNormally_keepsTy {Γ : UnorderedProgram} {s s' : CState} {cs : List IRCmd}
    {evs : Trace Core.Expression} (h : RunsNormally Γ s cs s' evs)
    (hb : ∀ c ∈ cs, ∃ b, c = .cmd b) :
    s'.env.factory = s.env.factory ∧ ∀ y u t, s.env.store y = some u →
      IsOfTy s.env.factory u t → ∃ u', s'.env.store y = some u' ∧ IsOfTy s.env.factory u' t := by
  induction h with
  | nil => exact ⟨rfl, fun _ u _ hy ht => ⟨u, hy, ht⟩⟩
  | cons h₁ _ _ ih =>
    obtain ⟨b, rfl⟩ := hb _ (.head _)
    obtain ⟨hf, hk⟩ := ih fun c h => hb c (.tail _ h)
    cases h₁ with
    | baseState hbs _ _ =>
      obtain ⟨_, hb₁, rfl⟩ := evalCState_iff.1 hbs
      refine ⟨hf, fun y u t hy ht => ?_⟩
      obtain ⟨u', hu', ht'⟩ := evalCmdE_keepsTy hb₁ hy ht
      exact hk y u' t hu' ht'
    | check => exact ⟨hf, hk⟩
    | baseHeap _ hnone hev _ =>
      refine ⟨hf, fun y u t hy ht => ?_⟩
      obtain ⟨u', hu', ht'⟩ := baseHeap_keepsTy hnone hev y u t hy ht
      exact hk y u' t hu' ht'
    | setLoc _ hset =>
      rcases EvalCLoc.state_eq hset with rfl | ⟨_, rfl⟩ <;>
        exact ⟨hf, fun y u t hy ht => hk y u t hy ht⟩

/-! ## The inserted assumptions hold -/

/-- The renaming of the API variables `$h` and `$o` to `$heap` and `x`. -/
private def entryRename (x : Core.Expression.Ident) : Core.Expression.Ident → Option CExpr :=
  fun y => if y.name == "$h" then some (apiVar heapVar)
    else if y.name == "$o" then some (apiVar x.name) else none

/-- The safety fact of `x` at `t` in `$heap` is the API's, renamed by `entryRename`. -/
private theorem entryAllocatedT_lowered (x : Core.Expression.Ident) (t : LMonoTy) :
    safeT t (apiVar heapVar) (apiVar x.name) =
      (safeT t (apiVar "$h") (apiVar "$o")).substFvarsBy (entryRename x) := by
  unfold safeT
  split <;>
  simp [orT, isNullT, nullableValueT, allocatedT, apiCall, LExpr.mkApp, apiVar, entryRename,
    LExpr.replaceMetadata1, WFLFunc.opExprL, LFuncG.opExprL, LFuncG.opExpr, LFuncDefined.opExpr]

/-- A value of type `bool` is a Boolean. -/
private theorem isOfTy_bool {f : Fac} {v : SemValue} (hv : IsOfTy f v .bool) :
    ∃ b, v = SemValue.ofBool f.model.tcInterp b := by
  obtain ⟨tc, s, x⟩ := v
  obtain ⟨rfl, rfl⟩ := (isOfTy_iff (M := f) rfl).1 hv
  exact ⟨x, rfl⟩

/-- In a lawful heap API model, the safety fact (`safeT`) of a safe value `v` of a type `t` with
one (`hasSafeT`) holds in the heap `h`, for API terms `H` and `O` with the values `h` and `v`. -/
private theorem api_safeT {Γ : UnorderedProgram} {f : Fac} (hm : HeapApiModel Γ f)
    {bs : List (String × SemValue)} {H O : CExpr} {h v : SemValue} {t : LMonoTy}
    (hH : apiEval f bs H = some h) (hO : apiEval f bs O = some v) (ht : hasSafeT t = true)
    (hht : IsOfTy f h heapTy) (hv : IsOfTy f v t) (hs : SafeRef f h v) :
    apiHolds f bs (safeT t H O) := by
  have hg : ∀ u ∈ [t], u.IsGround := fun _ hu => List.mem_singleton.1 hu ▸ isGround_of_isOfTy hv
  have hgr : ∀ u ∈ [heapTy, compositeTy], u.IsGround := by
    intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> rfl
  unfold safeT
  split
  · rename_i hn
    obtain ⟨vn, hvn, hvnt⟩ := apiCall_typed (f := f) (bs := bs) (n := s!"{nullableName}..isNull")
      (res := .bool) (.cons ⟨v, hO, hv⟩ .nil) rfl
    obtain ⟨o', ho', ho't⟩ := apiCall_typed (f := f) (bs := bs)
      (n := s!"{nullableName}..value!") (res := compositeTy) (.cons ⟨v, hO, hv⟩ .nil) rfl
    obtain ⟨vb, hb, hbt⟩ := apiCall_typed (f := f) (bs := bs) (n := "Heap.allocated")
      (res := .bool) (es := [H, nullableValueT t O])
      (.cons ⟨h, hH, hht⟩ (.cons ⟨o', ho', ho't⟩ .nil)) rfl
    obtain ⟨b₁, rfl⟩ := isOfTy_bool hvnt
    obtain ⟨b₂, rfl⟩ := isOfTy_bool hbt
    have hor := eval_orT hm hvn hb
    rcases hs.nullable hn hv with h1 | ⟨o, hoe, ha⟩
    · have h1' := apiCall_of (bs' := bs) (es' := [O]) h1 hg rfl (.cons (var_from hO rfl) .nil)
      cases SemValue.ofBool_injective (Option.some.inj (hvn.symm.trans h1'))
      exact hor
    · have hoe' := apiCall_of (bs' := bs) (es' := [O]) hoe hg rfl (.cons (var_from hO rfl) .nil)
      have ha' := apiCall_of (bs' := bs) (es' := [H, nullableValueT t O]) ha hgr rfl
        (.cons (var_from hH rfl) (.cons (var_from hoe' rfl) .nil))
      cases SemValue.ofBool_injective (Option.some.inj (hb.symm.trans ha'))
      rw [Bool.or_true] at hor
      exact hor
  · rename_i hn
    simp only [hasSafeT, hn, Bool.or_false, beq_iff_eq] at ht
    subst ht
    exact apiCall_of (bs' := bs) (es' := [H, O]) (hs.obj hv) hgr rfl
      (.cons (var_from hH rfl) (.cons (var_from hO rfl) .nil))

/-- In a store whose `$heap` holds a heap `h` and whose `x` holds a safe value `v` of a type `t`
with a safety fact (`hasSafeT`), the safety fact of `x` in `$heap` holds. -/
theorem eval_entryAllocated {Γ : UnorderedProgram} {f : Fac} (hm : HeapApiModel Γ f) {σ : Store}
    {x : Core.Expression.Ident} {t : LMonoTy} {h v : SemValue} (hh : σ (ident heapVar) = some h)
    (hx : σ x = some v) (ht : hasSafeT t = true) (hht : IsOfTy f h heapTy) (hv : IsOfTy f v t)
    (hs : SafeRef f h v) :
    Core.Expression.eval f σ (safeT t (apiVar heapVar) (apiVar x.name)) =
      some (HasBool.ttVal (P := Core.Expression) f) := by
  have hfv : ∀ y ty, (y, ty) ∈ (safeT t (apiVar "$h") (apiVar "$o")).freeVars →
      y.name = "$h" ∨ y.name = "$o" := by
    intro y ty hy
    unfold safeT at hy
    split at hy <;>
    simp only [orT, isNullT, nullableValueT, WFLFunc.opExprL, LFuncG.opExprL, LFuncG.opExpr,
      LFuncDefined.opExpr, allocatedT, apiCall, LExpr.mkApp, List.foldr_cons, List.foldr_nil,
      apiVar, LExpr.freeVars_read_identifier, LExpr.freeVars_app, LExpr.freeVars_op,
      List.nil_append, List.cons_append, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at hy <;>
    grind
  have hσ : Core.Expression.eval f σ (safeT t (apiVar heapVar) (apiVar x.name)) =
      apiEval f [("$h", h), ("$o", v)] (safeT t (apiVar "$h") (apiVar "$o")) := by
    rw [entryAllocatedT_lowered]
    refine LExpr.denoteEval_substFvarsBy (T := Core.CoreLParams) (M := f) _ _
      (fun y ty r hy hl => .inl ?_) (fun y ty hy hl => ?_)
    · rcases hfv y ty hy with hn | hn <;>
        simp only [entryRename, hn, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, BEq.rfl,
          Option.some.injEq] at hl <;> subst hl <;> refine ⟨_, _, _, rfl, ?_⟩ <;>
        simp only [bindStore, hn, List.lookup]
      · exact hh
      · exact hx
    · rcases hfv y ty hy with hn | hn <;>
        simp only [entryRename, hn, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, BEq.rfl,
          reduceCtorEq] at hl
  rw [hσ]
  exact api_safeT hm (apiEval_var.2 ⟨rfl, hht.1⟩) (apiEval_var.2 ⟨rfl, hv.1⟩) ht hht hv hs

/-- The erasure takes the safety fact of `x` at `t` (`entryAllocatedT`) to that fact in `$heap`
when it keeps `Heap`, `$Composite`, `bool` and `t`. Its state-reading functions have plain names. -/
theorem eraseExpr_entryAllocated {Γ : UnorderedProgram}
    (hS : Γ.sfNamesPlain = true) (hH : eraseMono Γ heapTy = heapTy)
    (hR : eraseMono Γ compositeTy = compositeTy) (hB : eraseMono Γ .bool = .bool) {t : LMonoTy}
    (ht : eraseMono Γ t = t) (x : Core.Expression.Ident) :
    eraseExpr Γ (entryAllocatedT x t) = safeT t (apiVar heapVar) (apiVar x.name) := by
  have hop : ∀ {L : Type}, (boolOrFunc (T := Core.CoreLParams)).opExprL (L := L) =
      .op default ⟨"Bool.Or", default⟩ (some (LMonoTy.arrow .bool (.arrow .bool .bool))) :=
    fun {_} => rfl
  unfold entryAllocatedT safeT
  split <;>
  simp [UnorderedProgram.findStateFunc?_eq_none_of_not_plain hS, plainName, eraseExpr,
      Γ.findStateFunc?_append_dot hS (toString nullableName) (toString "..isNull"),
      Γ.findStateFunc?_append_dot hS (toString nullableName) (toString "..value!"),
      LocExpr.lower, Location.lower, orT,
      hop, isNullT, nullableValueT, allocatedT,
    apiCall, LExpr.mkApp, apiVar, mkFvar, heapVar, eraseMono_arrow, hR, hH, hB, ht]

/-! ## A command of the input simulated by its copy -/

/-- `isSubtype` reads only the composites. -/
private theorem isSubtype_congr {p q : UnorderedProgram} (hc : p.composites = q.composites) :
    p.isSubtype = q.isSubtype := by
  have hpar : p.parents = q.parents := by
    funext n; simp only [UnorderedProgram.parents, UnorderedProgram.findComposite?, hc]
  have hgo : ∀ sup n l, UnorderedProgram.isSubtype.go p sup n l =
      UnorderedProgram.isSubtype.go q sup n l := by
    intro sup n
    induction n with
    | zero => intro l; rfl
    | succ n ih => intro l; cases l <;> simp only [UnorderedProgram.isSubtype.go, ih, hpar]
  funext a b; simp only [UnorderedProgram.isSubtype, hgo, hc]

/-- `isSubtypeTy` reads only the composites, the constrained types and the subtyping of
arrays. -/
private theorem isSubtypeTy_congr {p q : UnorderedProgram} (hc : p.composites = q.composites)
    (hk : p.constrained = q.constrained) (ha : p.covariantArrays = q.covariantArrays)
    (hp : p.arrayParents = q.arrayParents) : ∀ a b, p.isSubtypeTy a b = q.isSubtypeTy a b := by
  have hcomp : p.component? = q.component? := by
    funext t; simp only [UnorderedProgram.component?, hk]
  have hgo : ∀ n a b, UnorderedProgram.isSubtypeTy.go p n a b =
      UnorderedProgram.isSubtypeTy.go q n a b := by
    intro n a b
    fun_induction UnorderedProgram.isSubtypeTy.go p n a b <;>
      simp_all [UnorderedProgram.isSubtypeTy.go, isSubtype_congr hc]
  intro a b
  simp only [UnorderedProgram.isSubtypeTy, hgo, hk]

/-- The expressions of a base command that writes no location that is not a variable and reads
no location that is not a variable read none. -/
private theorem exprs_hasRead_false {b : Cmd CortexExpression} {rd : ReadsOf} (hn : NoLocWrite b)
    (h : cmdHasRead b rd = false) : ∀ e ∈ (IRCmd.cmd b).exprs, e.hasRead .current rd = false := by
  intro e he
  cases b with
  | init x ty r md =>
    cases r with
    | det e' =>
      simp only [IRCmd.exprs, List.mem_singleton] at he
      subst he
      simpa [cmdHasRead, rhsHasRead] using h
    | nondet => simp [IRCmd.exprs] at he
  | set l r md =>
    obtain ⟨x, rfl⟩ := hn.set_var
    cases r with
    | det e' =>
      simp only [IRCmd.exprs, Location.exprs, List.nil_append, List.mem_singleton] at he
      subst he
      simpa [cmdHasRead, rhsHasRead] using h
    | nondet => simp [IRCmd.exprs, Location.exprs] at he
  | assert l e' md | assume l e' md | cover l e' md =>
    simp only [IRCmd.exprs, List.mem_singleton] at he
    subst he
    simpa [cmdHasRead] using h

/-- A base command that names no variable with the prefix `$heap` and reads no location that is
not a variable names none once erased. -/
private theorem cmdOffHeap_of {Γ : UnorderedProgram} {b : Cmd CortexExpression}
    (h : CmdOff Γ (.cmd b)) (hn : NoLocWrite b) (hr : cmdHasRead b Γ.sfReads = false) :
    CmdOffHeap (eraseCmd Γ b) := by
  have he : ∀ e ∈ (IRCmd.cmd b).exprs, ExprOffHeap (eraseExpr Γ e) := fun e hm =>
    have h' := exprs_hasRead_false hn hr e hm
    exprOff_of_fvs (LocExpr.noCalls_of_not_hasRead h') (h.vars e hm) (LocExpr.hasRead_noReads_of h')
  have hx := h.assigned
  cases b with
  | init x t e md =>
    cases e <;> simp_all [CmdOffHeap, eraseCmd, eraseRhs, IRCmd.exprs, assignedNames]
  | set l e md =>
    obtain ⟨x, rfl⟩ := hn.set_var
    cases e <;> simp_all [CmdOffHeap, eraseCmd, eraseRhs, IRCmd.exprs, assignedNames,
      Location.exprs, Location.assigned]
  | assert l b md | assume l b md | cover l b md => simp_all [CmdOffHeap, eraseCmd, IRCmd.exprs]

/-- A base command that names no variable with the prefix `$heap` names none once erased but the
heap variable. -/
private theorem cmdHeapOK_of {Γ : UnorderedProgram} {b : Cmd CortexExpression}
    (h : CmdOff Γ (.cmd b)) (hn : NoLocWrite b) : CmdHeapOK (eraseCmd Γ b) := by
  have he : ∀ e ∈ (IRCmd.cmd b).exprs, ExprHeapOK (eraseExpr Γ e) := fun e hm => h.exprHeapOK hm
  have hx := h.assigned
  cases b with
  | init x t e md =>
    cases e <;> simp_all [CmdHeapOK, eraseCmd, eraseRhs, IRCmd.exprs, assignedNames]
  | set l e md =>
    obtain ⟨x, rfl⟩ := hn.set_var
    cases e <;> simp_all [CmdHeapOK, eraseCmd, eraseRhs, IRCmd.exprs, assignedNames,
      Location.exprs, Location.assigned]
  | assert l b md | assume l b md | cover l b md => simp_all [CmdHeapOK, eraseCmd, IRCmd.exprs]

/-- The checked form of a base command consists of base commands. -/
private theorem checkedCmd_cmd_allBase {Γ : UnorderedProgram} {vars : List (String × String)}
    (b : Cmd CortexExpression) : ∀ c' ∈ checkedCmd Γ vars (.cmd b), ∃ b', c' = .cmd b' := by
  intro c' hc'
  unfold checkedCmd at hc'
  split at hc' <;> (try split at hc') <;>
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hc' <;>
    grind

/-- The checked forms of a base command and of a cast are base commands. -/
private theorem checkedCmd_allBase {Γ : UnorderedProgram} {vars : List (String × String)}
    {c : IRCmd} (hc : (∃ b, c = .cmd b) ∨ ∃ x t e m md, c = .cast x t e m md) :
    ∀ c' ∈ checkedCmd Γ vars c, ∃ b, c' = .cmd b := by
  rcases hc with ⟨b, rfl⟩ | ⟨x, t, e, m, md, rfl⟩
  · exact checkedCmd_cmd_allBase b
  · intro c' hc'
    simp only [checkedCmd, List.mem_map, List.mem_cons] at hc'
    rcases hc' with rfl | ⟨b', -, rfl⟩ <;> exact ⟨_, rfl⟩

/-- The checked form of a base command starts with the command. -/
private theorem checkedCmd_cmd_head (Γ : UnorderedProgram) (vars : List (String × String))
    {b : Cmd CortexExpression} (hn : NoLocWrite b) :
    ∃ rest, checkedCmd Γ vars (.cmd b) = .cmd b :: rest := by
  cases b with
  | init x t e md => cases e <;> exact ⟨_, rfl⟩
  | set l e md =>
    obtain ⟨x, rfl⟩ := hn.set_var
    cases e with
    | nondet => exact ⟨_, rfl⟩
    | det p =>
      cases p <;> try exact ⟨_, rfl⟩
      rename_i m loc ty
      cases loc <;> try exact ⟨_, rfl⟩
      simp only [checkedCmd]
      split <;> exact ⟨_, rfl⟩
  | _ => exact ⟨_, rfl⟩

/-- `StateRel` after a command: the stores agree off the heap's names, the exception is kept,
`$heap` holds the input's heap, the temporaries keep the types of their values, and the output's
heap component allocates what the input's heap does. -/
private theorem StateRel.after {Γ : UnorderedProgram} {ts : List (String × LMonoTy)}
    {s s₁ : CState} {σ' σ₁' : Store} {hp : SemValue}
    (hs : StateRel Γ ts s ⟨⟨σ', s.env.factory⟩, hp, s.exn, T⟩) (hf : s₁.env.factory = s.env.factory)
    (hx : s₁.exn = s.exn) (ht : s₁.times = s.times) (hσ : OffHeap s₁.env.store σ₁')
    (hh : σ₁' (ident heapVar) = some s₁.heap)
    (hk : ∀ p ∈ ts, ∀ u t, σ' (ident p.1) = some u → IsOfTy s.env.factory u t →
      ∃ u', σ₁' (ident p.1) = some u' ∧ IsOfTy s.env.factory u' t)
    (ha : ∀ o, IsOfTy s.env.factory o compositeTy →
      (apiHolds s.env.factory [("$h", s₁.heap), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o"))
          ↔
        apiHolds s.env.factory [("$h", s.heap), ("$o", o)] (allocatedT (apiVar "$h") (apiVar
            "$o")))) :
    StateRel Γ ts s₁ ⟨⟨σ₁', s.env.factory⟩, hp, s.exn, T⟩ where
  factory := hf.symm
  exn := hx.symm
  offHeap := hσ
  heap := hh
  temps p hp' := by
    rw [hf]
    obtain ⟨u, hu, ht⟩ := hs.temps p hp'
    exact hk p hp' u _ hu ht
  times := ht ▸ hs.times
  outHeap := hf ▸ hs.outHeap
  outAlloc o ho := by
    rw [hf] at ho ⊢
    exact (hs.outAlloc o ho).trans (ha o ho).symm

/-- A base command of the input that writes no location that is not a variable and names no
variable with the prefix `$heap`, from a state whose store does not bind `$heap`, is simulated by
itself in the output. -/
private theorem base_head {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {ts : List (String × LMonoTy)} (hpfx : ∀ p ∈ ts, pfx.isPrefixOf p.1)
    {b : Cmd CortexExpression} (hcoff : CmdOff Γ (.cmd b)) (hnw : NoLocWrite b) {s s₁ : CState}
    {evs : Trace Core.Expression} {σ' : Store} {hp : SemValue}
    (h : EvalIRCmd (Program.unordered Γ).ctx s (.cmd b) s₁ evs)
    (hn : s.env.store (ident heapVar) = none)
    (hs : StateRel Γ ts s ⟨⟨σ', s.env.factory⟩, hp, s.exn, T⟩) :
    s₁.exn = s.exn ∧ s₁.env.factory = s.env.factory ∧ s₁.heap = s.heap ∧ ∃ σ₁' evs',
      RunsNormally (Program.unordered Γ').ctx ⟨⟨σ', s.env.factory⟩, hp, s.exn, T⟩ [.cmd b]
        ⟨⟨σ₁', s.env.factory⟩, hp, s.exn, T⟩ evs' ∧
      HTrace evs evs' ∧
      StateRel Γ ts s₁ ⟨⟨σ₁', s.env.factory⟩, hp, s.exn, T⟩ := by
  have hg : AllocGrows s.env.factory s.heap hp := fun o ho ha => (hs.outAlloc o ho).mpr ha
  have h' := evalIRCmd_congr (Γ₁ := (Program.unordered Γ).ctx) (Γ₂ := Γ) rfl rfl rfl h
    (.inl ⟨b, rfl⟩)
  obtain ⟨σ₁', evs', hE, ht, ho, hf, hh, hσ, hkeep⟩ :
      ∃ σ₁' evs', EvalIRCmd Γ' ⟨{ s.env with store := σ' }, hp, s.exn, T⟩ (.cmd b)
          ⟨{ s.env with store := σ₁' }, hp, s.exn, T⟩ evs' ∧
        HTrace evs evs' ∧ s₁.exn = s.exn ∧
        s₁.env.factory = s.env.factory ∧ s₁.heap = s.heap ∧ OffHeap s₁.env.store σ₁' ∧
        ∀ y : Core.Expression.Ident, pfx.isPrefixOf y.name → σ₁' y = σ' y := by
    by_cases hr : cmdHasRead b Γ.sfReads = false
    · exact base_simulates hrun h' (cmdOffHeap_of hcoff hnw hr) ⟨hr, hnw⟩ hs.offHeap hg
        (heapIdent_eq ▸ hn) hs.heap hs.times hcoff.stampNames
    · exact base_simulates_heap hrun h' (cmdHeapOK_of hcoff hnw) hnw (by simpa using hr)
        (heapIdent_eq ▸ hn) hs.offHeap hs.heap hg hs.times hcoff.stampNames
  refine ⟨ho, hf, hh, σ₁', evs' ++ [],
    .cons (evalIRCmd_congr (Γ₁ := Γ') (Γ₂ := (Program.unordered Γ').ctx) rfl rfl rfl hE
      (.inl ⟨b, rfl⟩)) rfl .nil,
    by simpa using ht,
    hs.after hf ho (EvalIRCmd.times_cmd h) hσ ?_
      (fun p hp' u t hu ht => ⟨u, (hkeep _ (hpfx p hp')).trans hu, ht⟩)
      (fun o _ => by rw [hh])⟩
  rw [hh]
  exact (hkeep _ pfx_heapVar).trans hs.heap

/-- A type test of the input that names no variable with the prefix `$heap` is simulated by
itself in the output. -/
private theorem instanceOf_head {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {ts : List (String × LMonoTy)} (hpfx : ∀ p ∈ ts, pfx.isPrefixOf p.1)
    {x : Core.Expression.Ident} {e : Expr} {t : Core.Expression.Ty} {md : MD}
    (hcoff : CmdOff Γ (.instanceOf x e t md)) {s s₁ : CState}
    {evs : Trace Core.Expression} {σ' : Store} {hp : SemValue}
    (h : EvalIRCmd (Program.unordered Γ).ctx s (.instanceOf x e t md) s₁ evs)
    (hs : StateRel Γ ts s ⟨⟨σ', s.env.factory⟩, hp, s.exn, T⟩) :
    s₁.exn = s.exn ∧ evs = [] ∧ ∃ σ₁',
      RunsNormally (Program.unordered Γ').ctx ⟨⟨σ', s.env.factory⟩, hp, s.exn, T⟩
        [.instanceOf x e t md]
        ⟨⟨σ₁', s.env.factory⟩, hp, s.exn, T⟩ [] ∧
      StateRel Γ ts s₁ ⟨⟨σ₁', s.env.factory⟩, hp, s.exn, T⟩ := by
  obtain ⟨hc, hk⟩ := run_keeps hrun
  have hx : ¬ pfx.isPrefixOf x.name := hcoff.assigned _ (by simp [assignedNames])
  have he : ExprOffHeap (eraseExpr Γ e) :=
    hcoff.exprOff (by simp [ReadsOK]) (by simp [IRCmd.exprs])
  cases h with
  | instanceOf hm hv hd hty hup =>
  cases hup with
  | update hold hsome hrest =>
  have hst : (Program.unordered Γ').ctx.isSubtypeTy = (Program.unordered Γ).ctx.isSubtypeTy := by
    funext a b
    exact isSubtypeTy_congr (p := (Program.unordered Γ').ctx) (q := (Program.unordered Γ).ctx) hc
      hk rfl rfl a b
  have hce : ceval (Program.unordered Γ').ctx s.env.factory σ' e =
      ceval (Program.unordered Γ).ctx s.env.factory s.env.store e := by
    simp only [ceval]
    rw [eraseExpr_congr (Γ₁ := (Program.unordered Γ').ctx) (Γ₂ := Γ) hc hk
        (run_stateFunctions (Γ' := Γ') hrun),
      eraseExpr_congr (Γ₁ := (Program.unordered Γ).ctx) (Γ₂ := Γ) rfl rfl rfl]
    exact eval_offHeap he hs.offHeap
  have htt : TypeTest (Program.unordered Γ').ctx = TypeTest (Program.unordered Γ).ctx := by
    funext f v t b; simp only [TypeTest, semDynTy_lowered hrun, hst]
  obtain ⟨prev, ty, hpv, hpt, hwt⟩ := hty
  refine ⟨rfl, rfl, _, .cons (evs := []) (.instanceOf hm (hce.trans hv) (htt ▸ hd)
      ⟨prev, ty, (hs.offHeap _ hx).trans hpv, hpt, hwt⟩ (by
      exact .update ((hs.offHeap _ hx).trans hold) (by simp [bind]) fun y hy => by
        simp [bind, Ne.symm hy])) (by rfl) .nil,
    hs.after rfl rfl rfl (offHeap_bind hs.offHeap hsome hrest) ?_ (fun p hp' u t hu ht => ⟨u, ?_,
      ht⟩)
      fun _ _ => .rfl⟩
  · simpa [bind, Ne.symm (ne_heapVar hx)] using hs.heap
  · have hne : ident p.1 ≠ x := fun h => hx (by rw [← h]; exact hpfx p hp')
    simp [bind, hne, hu]

/-- The erasure in the context of a program is the program's. -/
private theorem ctx_eraseMono (Γ : UnorderedProgram) :
    eraseMono (Program.unordered Γ).ctx = eraseMono Γ := eraseMono_congr rfl rfl

/-- The read sets of the operators and binders in the context of a program are the program's. -/
theorem ctx_sfReads (Γ : UnorderedProgram) : (Program.unordered Γ).ctx.sfReads = Γ.sfReads :=
  UnorderedProgram.sfReads_congr rfl (binderTags_congr (eraseMono_congr rfl rfl) rfl)

/-- The erasure of expressions in the context of a program is the program's. -/
theorem ctx_eraseExpr (Γ : UnorderedProgram) :
    eraseExpr (Program.unordered Γ).ctx = eraseExpr Γ := eraseExpr_congr rfl rfl rfl

/-- The erased type of a field in the context of a program is the program's. -/
private theorem ctx_fieldMonoTy (Γ : UnorderedProgram) :
    fieldMonoTy (Program.unordered Γ).ctx = fieldMonoTy Γ := by
  funext d; simp only [fieldMonoTy, ctx_eraseMono]

/-- The erased element types in the context of a program are the program's. -/
private theorem ctx_elemTys (Γ : UnorderedProgram) :
    elemTys (Program.unordered Γ).ctx = elemTys Γ := by
  simp only [elemTys, ctx_eraseMono]
  rfl

/-- The safety fact of `x` at `t`, assumed in the output, runs in a store whose `$heap` holds a
heap `h` and whose `x` holds a safe value of `t` in `h`, a type with a safety fact, and holds. -/
private theorem assumeSafe_runs {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {vars : List (String × String)} {x : Core.Expression.Ident} {t : LMonoTy} {md : MD} {f : Fac}
    (hm : HeapApiModel (Program.unordered Γ).ctx f) {σ : Store} {hp h v : SemValue}
    {ex : Option SemValue} (ht : hasSafeT t = true)
    (hh : σ (ident heapVar) = some h) (hx : σ x = some v) (hxo : ∀ z, x ≠ oldIdent z)
    (hht : IsOfTy f h heapTy) (hv : IsOfTy f v t) (hs : SafeRef f h v) :
    ∃ evp, RunsNormally (Program.unordered Γ').ctx ⟨⟨σ, f⟩, hp, ex, T⟩
        (checkedCmd (Program.unordered Γ').ctx vars (assumeSafe t x md)) ⟨⟨σ, f⟩, hp, ex, T⟩ evp ∧
      HTrace [] evp := by
  obtain ⟨hc, hk⟩ := run_keeps hrun
  have hm' : eraseMono (Program.unordered Γ').ctx = eraseMono Γ :=
    eraseMono_congr (Γ₁ := (Program.unordered Γ').ctx) (Γ₂ := Γ) hc hk
  have he := eraseExpr_entryAllocated (Γ := (Program.unordered Γ').ctx)
    (hS := run_sfNamesPlain' (Γ' := Γ') hrun)
    (hm' ▸ run_eraseMono_heapTy hrun) (hm' ▸ run_eraseMono_compositeTy hrun)
    (hm' ▸ run_eraseMono_bool hrun) (hm' ▸ run_eraseMono_safe hrun ht) x
  have hst := EvalIRCmd.check (Γ := (Program.unordered Γ').ctx) (s := ⟨⟨σ, f⟩, hp, ex, T⟩)
    (c := .assume "allocated" (entryAllocatedT x t) md) (readsHeap_safeT _ t _ md) .eval_assume
  rw [heapStore_bound hh] at hst
  refine ⟨_, .cons hst rfl .nil, ?_⟩
  simp only [List.append_nil]
  have hh' : T.bind σ (ident heapVar) = some h := by
    rw [← heapIdent_eq, Stamps.bind_heap, heapIdent_eq]; exact hh
  exact .assume (by
    rw [he]; exact eval_entryAllocated hm hh' ((Stamps.bind_of_ne hxo).trans hx) ht hht hv hs) .nil

/-- An assertion whose erased condition names no `old` name runs in a state whose store binds
`$heap`, with an event whose condition has its value in that store. -/
theorem assert_noOld {Γ : UnorderedProgram} {ρ : Imperative.Env Core.Expression}
    {hp h : SemValue} {ex : Option SemValue} {T : Stamps} (hh : ρ.store (ident heapVar) = some h)
    {l : String} {e : Expr} {md : MD}
    (hv : ∀ x ty, (x, ty) ∈ LExpr.freeVars (eraseExpr Γ e) → ∀ z, x ≠ oldIdent z) :
    ∃ σc, Core.Expression.eval ρ.factory σc (eraseExpr Γ e) =
        Core.Expression.eval ρ.factory ρ.store (eraseExpr Γ e) ∧
      RunsNormally Γ ⟨ρ, hp, ex, T⟩ [.cmd (.assert l e md)] ⟨ρ, hp, ex, T⟩
        [.assert { factory := ρ.factory, store := σc, label := l, expr := (eraseExpr Γ e),
                   metadata := MetaData.toCore md }] := by
  cases hr : (eraseCmd Γ (Cmd.assert l e md)).readsHeap
  · exact ⟨ρ.store, rfl, .cons (evs' := []) (EvalIRCmd.base (Γ := Γ) (s := ⟨ρ, hp, ex, T⟩)
      (c := .assert l e md) .eval_assert (fun _ _ h1 h2 => absurd h1 h2) (fun _ _ _ h => nomatch h)
      hr (.inr (heapIdent_ne_none hh))) rfl .nil⟩
  · have hc := EvalIRCmd.check (Γ := Γ) (s := ⟨ρ, hp, ex, T⟩) (c := .assert l e md) hr .eval_assert
    rw [heapStore_bound hh] at hc
    exact ⟨T.bind ρ.store, Stamps.eval_bind hv, .cons (evs' := []) hc rfl .nil⟩

/-- An assumption whose erased condition names no `old` name runs in a state whose store binds
`$heap`, with an event whose condition has its value in that store. -/
theorem assume_noOld {Γ : UnorderedProgram} {ρ : Imperative.Env Core.Expression}
    {hp h : SemValue} {ex : Option SemValue} {T : Stamps} (hh : ρ.store (ident heapVar) = some h)
    {l : String} {e : Expr} {md : MD}
    (hv : ∀ x ty, (x, ty) ∈ LExpr.freeVars (eraseExpr Γ e) → ∀ z, x ≠ oldIdent z) :
    ∃ σc, Core.Expression.eval ρ.factory σc (eraseExpr Γ e) =
        Core.Expression.eval ρ.factory ρ.store (eraseExpr Γ e) ∧
      RunsNormally Γ ⟨ρ, hp, ex, T⟩ [.cmd (.assume l e md)] ⟨ρ, hp, ex, T⟩
        [.assume { factory := ρ.factory, store := σc, label := l, expr := (eraseExpr Γ e),
                   metadata := MetaData.toCore md }] := by
  cases hr : (eraseCmd Γ (Cmd.assume l e md)).readsHeap
  · exact ⟨ρ.store, rfl, .cons (evs' := []) (EvalIRCmd.base (Γ := Γ) (s := ⟨ρ, hp, ex, T⟩)
      (c := .assume l e md) .eval_assume (fun _ _ h1 h2 => absurd h1 h2) (fun _ _ _ h => nomatch h)
      hr (.inr (heapIdent_ne_none hh))) rfl .nil⟩
  · have hc := EvalIRCmd.check (Γ := Γ) (s := ⟨ρ, hp, ex, T⟩) (c := .assume l e md) hr .eval_assume
    rw [heapStore_bound hh] at hc
    exact ⟨T.bind ρ.store, Stamps.eval_bind hv, .cons (evs' := []) hc rfl .nil⟩

/-- The variables of the safety fact of an element read are those of the array, of the index and
the heap variable. -/
theorem fvs_safeT_elemAt {t t' : LMonoTy} {a ie : Expr} {x : Core.CoreIdent}
    (hx : x ∈ LocExpr.fvs (safeT t (mkFvar heapVar) (elemAtT t' (mkFvar heapVar) a ie))) :
    x ∈ LocExpr.fvs a ∨ x ∈ LocExpr.fvs ie ∨ x = ident heapVar := by
  unfold safeT at hx
  split at hx <;> simp [orT, isNullT, allocatedT, nullableValueT, elemAtT, selectT, readT, apiCall,
    LExpr.mkApp, mkFvar, elemsField, WFLFunc.opExprL, LFuncG.opExprL, LFuncG.opExpr,
    LFuncDefined.opExpr, boolOrFunc] at hx <;> unfold ident <;> grind

/-- The variables of a bounds check are those of the array and of the index. -/
theorem fvs_inBoundsT {a ie : Expr} {x : Core.CoreIdent}
    (hx : x ∈ LocExpr.fvs (inBoundsT a ie)) : x ∈ LocExpr.fvs a ∨ x ∈ LocExpr.fvs ie := by
  simp [inBoundsT, andT, intLeT, intLtT, intLitT, lengthT, apiCall, LExpr.mkApp,
    WFLFunc.opExprL, LFuncG.opExprL, LFuncG.opExpr, LFuncDefined.opExpr, boolAndFunc] at hx
  grind

/-- The heap variable is no `old` name. -/
theorem heapVar_noOld : ∀ z, ident heapVar ≠ oldIdent z := by
  rw [← heapIdent_eq]; exact ne_oldIdent_of_oldOf rfl

/-! ## The cases of a local command -/

/-- A base command of the input that writes no location that is not a variable, followed by the
assumption that a value it chooses of a type with a safety fact is safe. -/
private theorem cmd_case {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {vars vars' : List (String × String)} (hv : VarsAgree vars' vars)
    {ts : List (String × LMonoTy)} (hpfx : ∀ p ∈ ts, pfx.isPrefixOf p.1)
    {b : Cmd CortexExpression} {c : IRCmd} {tail : List IRCmd} (hoff : CmdOff Γ (.cmd b))
    (hnw : NoLocWrite b) {rv : List (String × LMonoTy)}
    (hck : checkedCmd (Program.unordered Γ).ctx vars (.cmd b) = c :: tail)
    {s s₁ : CState} {evs : Trace Core.Expression} {σ' : Store} {hp : SemValue}
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs)
    (hha : HeapApiModel (Program.unordered Γ).ctx s.env.factory)
    (hrv : ∀ y t, rv.lookup y = some t → hasSafeT t = true ∧
      ∀ v, s.env.store (ident y) = some v → IsOfTy s.env.factory v t)
    (hss : StoreSafe s.env.factory s.heap s.env.store)
    (hhp : IsOfTy s.env.factory s.heap heapTy)
    (hn : s.env.store (ident heapVar) = none)
    (hs : StateRel Γ ts s ⟨⟨σ', s.env.factory⟩, hp, s.exn, T⟩) :
    s₁.exn = s.exn ∧ ∃ pre post s₁' evs' evp,
      (IRCmd.cmd b :: nondetAssume Γ rv b).flatMap (checkedCmd (Program.unordered Γ').ctx vars') =
        pre ++ tail ++ post ∧
      RunsNormally (Program.unordered Γ').ctx ⟨⟨σ', s.env.factory⟩, hp, s.exn, T⟩ pre s₁' evs' ∧
      HTrace evs evs' ∧ StateRel Γ ts s₁ s₁' ∧
      RunsNormally (Program.unordered Γ').ctx s₁' post s₁' evp ∧
      HTrace [] evp := by
  obtain ⟨hc, hk⟩ := run_keeps hrun
  obtain ⟨rest, hr⟩ := checkedCmd_cmd_head (Program.unordered Γ).ctx vars hnw
  rw [hr] at hck
  obtain ⟨rfl, rfl⟩ := List.cons.inj hck
  have hsame := checkedCmd_base (Γ := (Program.unordered Γ).ctx)
    (Γ' := (Program.unordered Γ').ctx) hc hk hv hoff.assigned
  obtain ⟨ho, hf, hh, σ₁', evs', hr₁, ht₁, hs₁⟩ := base_head hrun hpfx hoff hnw h hn hs
  have hh₁ : σ₁' (ident heapVar) = some s.heap := hs₁.heap.trans (by rw [hh])
  have hval : ∀ x : Core.Expression.Ident, ¬ pfx.isPrefixOf x.name → σ₁' x = s₁.env.store x :=
    fun x hx => hs₁.offHeap x hx
  have hpost : ∃ evp, RunsNormally (Program.unordered Γ').ctx ⟨⟨σ₁', s.env.factory⟩, hp, s.exn, T⟩
      ((nondetAssume Γ rv b).flatMap (checkedCmd (Program.unordered Γ').ctx vars'))
      ⟨⟨σ₁', s.env.factory⟩, hp, s.exn, T⟩ evp ∧ HTrace [] evp := by
    have hx : ∀ x : Core.Expression.Ident, (∃ ty e md, b = .init x ty e md) ∨
        (∃ e md, b = .set (.var x) e md) → ¬ pfx.isPrefixOf x.name := by
      rintro x (⟨ty, e, md, rfl⟩ | ⟨e, md, rfl⟩) <;>
        exact hoff.assigned _ (by simp [assignedNames, Location.assigned])
    cases b with
    | init x ty e md =>
      cases e with
      | det e => exact ⟨[], .nil, .nil⟩
      | nondet =>
        simp only [nondetAssume]
        split
        · rename_i t hsm
          split
          · exact ⟨[], .nil, .nil⟩
          · obtain ⟨hm, hst⟩ := safeMono?_some hsm
            cases h with
            | check hr => simp [eraseCmd, Imperative.Cmd.readsHeap] at hr
            | baseHeap hr _ _ _ => exact absurd hr (by simp [cmdHasRead, rhsHasRead])
            | baseState hbs hsafe =>
            obtain ⟨_, hb, rfl⟩ := evalCState_iff.1 hbs
            simp only [eraseCmd, eraseRhs] at hb
            obtain ⟨_, hty, hnone, hsome, -, -⟩ := EvalCmdE.init_nondet_inv hb
            rw [show eraseTy (Program.unordered Γ).ctx ty = eraseTy Γ ty by
              cases ty; simp only [eraseTy, ctx_eraseMono], hm] at hty
            obtain ⟨evp, hr, ht⟩ := assumeSafe_runs (vars := vars') (md := md) (ex := s.exn) hrun
              hha hst hh₁ ((hval x (hx x (.inl ⟨_, _, _, rfl⟩))).trans hsome)
              (ne_oldIdent_of_noOld (hoff.oldAssigned _ (by simp [assignedNames]))) hhp hty
              (hsafe x _ hsome (by rw [hnone]; exact nofun))
            exact ⟨evp, by simpa using hr, ht⟩
        · exact ⟨[], .nil, .nil⟩
    | set l e md =>
      obtain ⟨x, rfl⟩ := hnw.set_var
      cases e with
      | det e => exact ⟨[], .nil, .nil⟩
      | nondet =>
        simp only [nondetAssume]
        split
        · rename_i t hl
          obtain ⟨hst, hrt⟩ := hrv x.name t hl
          cases h with
          | check hr => simp [eraseCmd, Imperative.Cmd.readsHeap] at hr
          | setLoc hn _ => simp [CortexExpression, Location.toIdent?] at hn
          | baseHeap hr _ _ _ => exact absurd hr (by simp [cmdHasRead, rhsHasRead])
          | baseState hbs hsafe =>
          obtain ⟨_, hb, rfl⟩ := evalCState_iff.1 hbs
          simp only [eraseCmd, eraseRhs] at hb
          have hb' := hb
          obtain ⟨_, hup, -⟩ := EvalCmdE.set_nondet_upd hb
          obtain ⟨⟨_, hold⟩, hsome, -⟩ := UpdateState.inv _ hup
          obtain ⟨u, hu, hut⟩ := evalCmdE_keepsTy hb' hold (hrt _ hold)
          have hsr : SafeRef s.env.factory s.heap u := by
            by_cases hold' : s.env.store x = some u
            · exact hss x u hold'
            · exact hsafe x u hu hold'
          obtain ⟨evp, hr, ht⟩ := assumeSafe_runs (vars := vars') (md := md) (ex := s.exn) hrun
            hha hst hh₁ ((hval x (hx x (.inr ⟨_, _, rfl⟩))).trans hu)
            (ne_oldIdent_of_noOld (hoff.oldAssigned _ (by simp [assignedNames, Location.assigned])))
            hhp hut hsr
          exact ⟨evp, by simpa using hr, ht⟩
        · exact ⟨[], .nil, .nil⟩
    | _ => exact ⟨[], .nil, .nil⟩
  obtain ⟨evp, hrp, htp⟩ := hpost
  exact ⟨ho, [.cmd b], _, _, evs', evp, by simp [hsame, hr], hr₁, ht₁, hs₁, hrp, htp⟩

/-- A field read `x := o.f` of the input, lowered to a cast of the read whose checked form is the
read's: its first command simulates itself. -/
private theorem read_case {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {vars vars' : List (String × String)} (hv : VarsAgree vars' vars)
    {ts : List (String × LMonoTy)} (hpfx : ∀ p ∈ ts, pfx.isPrefixOf p.1)
    {x : Core.Expression.Ident} {m : Core.ExpressionMetadata} {o : Expr} {r : FieldRef}
    {ty : Option LMonoTy} {md : MD} {c : IRCmd} {tail cs : List IRCmd}
    (hoff : CmdOff Γ (.cmd (.set (.var x) (.det (.read m (.field o r) ty)) md)))
    {rv : List (String × LMonoTy)}
    (hcs : lowerCmd Γ rv (.cmd (.set (.var x) (.det (.read m (.field o r) ty)) md)) = .ok cs)
    (hck : checkedCmd (Program.unordered Γ).ctx vars
      (.cmd (.set (.var x) (.det (.read m (.field o r) ty)) md)) = c :: tail)
    {s s₁ : CState} {evs : Trace Core.Expression} {σ' : Store} {hp : SemValue}
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs)
    (hn : s.env.store (ident heapVar) = none)
    (hs : StateRel Γ ts s ⟨⟨σ', s.env.factory⟩, hp, s.exn, T⟩) :
    s₁.exn = s.exn ∧ ∃ pre post s₁' evs' evp,
      cs.flatMap (checkedCmd (Program.unordered Γ').ctx vars') = pre ++ tail ++ post ∧
      RunsNormally (Program.unordered Γ').ctx ⟨⟨σ', s.env.factory⟩, hp, s.exn, T⟩ pre s₁' evs' ∧
      HTrace evs evs' ∧ StateRel Γ ts s₁ s₁' ∧
      RunsNormally (Program.unordered Γ').ctx s₁' post s₁' evp ∧
      HTrace [] evp := by
  obtain ⟨hc, hk⟩ := run_keeps hrun
  obtain ⟨d, hd, rfl⟩ := lowerCmd_readField hcs
  have hx : ¬ pfx.isPrefixOf x.name := hoff.assigned _ (by simp [assignedNames, Location.assigned])
  have hcast := checkedCmd_cast_read (Γ := (Program.unordered Γ).ctx)
    (Γ' := (Program.unordered Γ').ctx) (vars := vars) (vars' := vars') (m := m) (o := o) (ty := ty)
    (md := md) hc hk hd (hv x.name hx)
  obtain ⟨rest, hr⟩ := checkedCmd_cmd_head (Program.unordered Γ).ctx vars
    (NoLocWrite.setVar x (.det (.read m (.field o r) ty)) md)
  rw [hr] at hck
  obtain ⟨rfl, rfl⟩ := List.cons.inj hck
  obtain ⟨ho, -, -, σ₁', evs', hr₁, ht₁, hs₁⟩ :=
    base_head hrun hpfx hoff (NoLocWrite.setVar _ _ _) h hn hs
  exact ⟨ho, _, [], _, evs', [], by simp [hcast, hr], hr₁, ht₁, hs₁, .nil, .nil⟩

/-- A cast of the input, kept by the pass: its assignment simulates itself. -/
private theorem cast_case {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {vars vars' : List (String × String)} (hv : VarsAgree vars' vars)
    {ts : List (String × LMonoTy)} (hpfx : ∀ p ∈ ts, pfx.isPrefixOf p.1)
    {x : Core.Expression.Ident} {t : TypeName} {e : Expr} {m : CastMode} {md : MD} {c : IRCmd}
    {tail : List IRCmd} (hoff : CmdOff Γ (.cast x t e m md)) (hcoff : CmdOff Γ c)
    (hck : checkedCmd (Program.unordered Γ).ctx vars (.cast x t e m md) = c :: tail)
    {s s₁ : CState} {evs : Trace Core.Expression} {σ' : Store} {hp : SemValue}
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs)
    (hn : s.env.store (ident heapVar) = none)
    (hs : StateRel Γ ts s ⟨⟨σ', s.env.factory⟩, hp, s.exn, T⟩) :
    s₁.exn = s.exn ∧ ∃ pre post s₁' evs' evp,
      [IRCmd.cast x t e m md].flatMap (checkedCmd (Program.unordered Γ').ctx vars') =
        pre ++ tail ++ post ∧
      RunsNormally (Program.unordered Γ').ctx ⟨⟨σ', s.env.factory⟩, hp, s.exn, T⟩ pre s₁' evs' ∧
      HTrace evs evs' ∧ StateRel Γ ts s₁ s₁' ∧
      RunsNormally (Program.unordered Γ').ctx s₁' post s₁' evp ∧
      HTrace [] evp := by
  obtain ⟨hc, hk⟩ := run_keeps hrun
  have hx : ¬ pfx.isPrefixOf x.name := hoff.assigned _ (by simp [assignedNames])
  have hsame : checkedCmd (Program.unordered Γ').ctx vars' (.cast x t e m md) =
      checkedCmd (Program.unordered Γ).ctx vars (.cast x t e m md) := by
    simp only [checkedCmd, checkOf_congr (Γ := (Program.unordered Γ).ctx)
      (Γ' := (Program.unordered Γ').ctx) hc hk, checkVar_congr (Γ := (Program.unordered Γ).ctx)
      (Γ' := (Program.unordered Γ').ctx) hc hk hv hx, hv x.name hx]
  have hck' := hck
  simp only [checkedCmd] at hck'
  obtain ⟨rfl, -⟩ := List.cons.inj hck'
  obtain ⟨ho, -, -, σ₁', evs', hr₁, ht₁, hs₁⟩ :=
    base_head hrun hpfx hcoff (NoLocWrite.setVar _ _ _) h hn hs
  exact ⟨ho, _, [], _, evs', [], by simp [hsame, hck], hr₁, ht₁, hs₁, .nil, .nil⟩

/-- A type test of the input, kept by the pass: the assignment of its constraint test, or the
test itself, simulates itself. -/
private theorem instanceOf_case {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {vars vars' : List (String × String)} (hv : VarsAgree vars' vars)
    {ts : List (String × LMonoTy)} (hpfx : ∀ p ∈ ts, pfx.isPrefixOf p.1)
    {x : Core.Expression.Ident} {e : Expr} {t : Core.Expression.Ty} {md : MD} {c : IRCmd}
    {tail : List IRCmd} (hoff : CmdOff Γ (.instanceOf x e t md)) (hcoff : CmdOff Γ c)
    (hck : checkedCmd (Program.unordered Γ).ctx vars (.instanceOf x e t md) = c :: tail)
    {s s₁ : CState} {evs : Trace Core.Expression} {σ' : Store} {hp : SemValue}
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs)
    (hn : s.env.store (ident heapVar) = none)
    (hs : StateRel Γ ts s ⟨⟨σ', s.env.factory⟩, hp, s.exn, T⟩) :
    s₁.exn = s.exn ∧ ∃ pre post s₁' evs' evp,
      [IRCmd.instanceOf x e t md].flatMap (checkedCmd (Program.unordered Γ').ctx vars') =
        pre ++ tail ++ post ∧
      RunsNormally (Program.unordered Γ').ctx ⟨⟨σ', s.env.factory⟩, hp, s.exn, T⟩ pre s₁' evs' ∧
      HTrace evs evs' ∧ StateRel Γ ts s₁ s₁' ∧
      RunsNormally (Program.unordered Γ').ctx s₁' post s₁' evp ∧
      HTrace [] evp := by
  obtain ⟨hc, hk⟩ := run_keeps hrun
  have hx : ¬ pfx.isPrefixOf x.name := hoff.assigned _ (by simp [assignedNames])
  have hsame : checkedCmd (Program.unordered Γ').ctx vars' (.instanceOf x e t md) =
      checkedCmd (Program.unordered Γ).ctx vars (.instanceOf x e t md) := by
    simp only [checkedCmd, show (Program.unordered Γ').ctx.constrained =
      (Program.unordered Γ).ctx.constrained from hk, checkVar_congr (Γ := (Program.unordered Γ).ctx)
      (Γ' := (Program.unordered Γ').ctx) hc hk hv hx,
      show (Program.unordered Γ').ctx.findComposite? =
      (Program.unordered Γ).ctx.findComposite? from by
        funext n; simp only [UnorderedProgram.findComposite?, Program.ctx, hc]]
  have hck' := hck
  simp only [checkedCmd] at hck'
  split at hck'
  · obtain ⟨rfl, -⟩ := List.cons.inj hck'
    obtain ⟨ho, -, -, σ₁', evs', hr₁, ht₁, hs₁⟩ :=
      base_head hrun hpfx hcoff (NoLocWrite.setVar _ _ _) h hn hs
    exact ⟨ho, _, [], _, evs', [], by simp [hsame, hck], hr₁, ht₁, hs₁, .nil, .nil⟩
  · obtain ⟨rfl, rfl⟩ := List.cons.inj hck'
    obtain ⟨ho, rfl, σ₁', hr₁, hs₁⟩ := instanceOf_head hrun hpfx hoff h hs
    exact ⟨ho, _, [], _, [], [], by simp [hsame, hck], hr₁, .nil, hs₁, .nil, .nil⟩

/-- A snapshot of the input, kept by the pass, is simulated by itself: it records the stores of
the two states, which agree off the heap's names, the output's binding `$heap` to the input's
heap. -/
private theorem snapshot_case {Γ Γ' : UnorderedProgram} {vars vars' : List (String × String)}
    {ts : List (String × LMonoTy)} {l : String} {md : MD} {c : IRCmd} {tail : List IRCmd}
    (hck : checkedCmd (Program.unordered Γ).ctx vars (.snapshot l md) = c :: tail)
    {s s₁ s' : CState} {evs : Trace Core.Expression}
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs)
    (hn : s.env.store (ident heapVar) = none) (hs : StateRel Γ ts s s') :
    s₁.exn = s.exn ∧ ∃ pre post s₁' evs' evp,
      [IRCmd.snapshot l md].flatMap (checkedCmd (Program.unordered Γ').ctx vars') =
        pre ++ tail ++ post ∧
      RunsNormally (Program.unordered Γ').ctx s' pre s₁' evs' ∧
      HTrace evs evs' ∧ StateRel Γ ts s₁ s₁' ∧
      RunsNormally (Program.unordered Γ').ctx s₁' post s₁' evp ∧
      HTrace [] evp := by
  obtain ⟨rfl, rfl⟩ := List.cons.inj hck
  cases h
  refine ⟨rfl, [.snapshot l md], [], _, [], [], by simp [checkedCmd],
    .cons .snapshot rfl .nil, .nil, ?_, .nil, .nil⟩
  have hn' : s.env.store heapIdent = none := heapIdent_eq ▸ hn
  have hh : s'.env.store heapIdent = some s.heap := heapIdent_eq ▸ hs.heap
  exact { hs with times := StampsOff.record hs.times l hs.offHeap hn' hh }

/-- A field write of the input, after its checks, is simulated by the write of its lowering onto
`$heap` (`writeSet`), with its checks. -/
theorem writeField_case {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {vars' : List (String × String)} {ts : List (String × LMonoTy)} {e w : Expr} {r : FieldRef}
    {md : MD} {d : FieldDecl} (hoff : CmdOff Γ (.writeField e r w md))
    (hd : Γ.findField? r = some d)
    {s s₁ : CState} {evs : Trace Core.Expression} {σ' : Store} {hp : SemValue}
    (h : EvalIRCmd (Program.unordered Γ).ctx s (.writeField e r w md) s₁ evs)
    (hwf : WellFormedSemanticEvalVar (P := Core.Expression) s.env.factory)
    (hha : HeapApiModel (Program.unordered Γ).ctx s.env.factory)
    (hs : StateRel Γ ts s ⟨⟨σ', s.env.factory⟩, hp, s.exn, T⟩) :
    s₁.exn = s.exn ∧ ∃ s₁' evs', RunsNormally (Program.unordered Γ').ctx
        ⟨⟨σ', s.env.factory⟩, hp, s.exn, T⟩
        (checkedCmd (Program.unordered Γ').ctx vars' (writeSet Γ r d e w md)) s₁' evs' ∧
      HTrace evs evs' ∧ StateRel Γ ts s₁ s₁' := by
  have he : ExprOffHeap (eraseExpr Γ e) :=
    hoff.exprOff (by simp [ReadsOK]) (by simp [IRCmd.exprs, Location.exprs])
  have hw : ExprOffHeap (eraseExpr Γ w) :=
    hoff.exprOff (by simp [ReadsOK]) (by simp [IRCmd.exprs, Location.exprs])
  have hΓ := evalIRCmd_congr (Γ₁ := (Program.unordered Γ).ctx) (Γ₂ := Γ) rfl rfl rfl h
    (.inl ⟨_, rfl⟩)
  obtain ⟨σ₁', evs', hr, ht, hf, hσ, hh⟩ := writeField_simulates hrun vars' hΓ hd hwf hs.offHeap
    hs.heap he hw
  obtain ⟨v, w', d', h', -, ha, -, -, hd', hty, hwr, -, rfl, rfl⟩ := EvalIRCmd.writeField_inv h
  have hb : ∀ c ∈ checkedCmd Γ' vars' (writeSet Γ r d e w md), ∃ b, c = .cmd b :=
    checkedCmd_allBase (.inl ⟨_, rfl⟩)
  obtain ⟨-, hkt⟩ := runsNormally_keepsTy hr hb
  obtain ⟨hvr, hht⟩ := allocated_isRef ha
  refine ⟨rfl, _, evs', runsNormally_congr (Γ₁ := Γ') (Γ₂ := (Program.unordered Γ').ctx) rfl rfl rfl
    hr hb, ht, hs.after (by rw [hf]) rfl rfl hσ hh (fun p _ u t hu ht => hkt _ u t hu ht)
    fun p hp' => ?_⟩
  have hka := hha.writeKeepsAllocated r _ (findField?_mem hd') _ _ _ _ p hht hvr hty hp' hwr
  simp only [apiHolds, apiEval] at hka ⊢
  rw [hka]

/-! ## Array commands -/

/-- The erasure keeps an element read over `$heap` at an erasure-stable element type, and erases
its array and index. Its state-reading functions have plain names. -/
private theorem eraseExpr_elemAtT {Γ : UnorderedProgram}
    (hS : Γ.sfNamesPlain = true) {t : LMonoTy}
    (hH : eraseMono Γ heapTy = heapTy) (hR : eraseMono Γ compositeTy = compositeTy)
    (hI : eraseMono Γ .int = .int) (ht : eraseMono Γ t = t) (o i : Expr) :
    eraseExpr Γ (elemAtT t (mkFvar heapVar) o i) =
      elemAtT t (apiVar heapVar) (eraseExpr Γ o) (eraseExpr Γ i) := by
  simp [UnorderedProgram.findStateFunc?_eq_none_of_not_plain hS, plainName, eraseExpr,
      UnorderedProgram.findStateFunc?_elemsName hS,
      LocExpr.lower, Location.lower,
      elemAtT, selectT, readT, elemsField, apiCall,
    LExpr.mkApp, apiVar, mkFvar, eraseMono_arrow, eraseMono_elemMapTy hI ht,
    eraseMono_fieldTy (eraseMono_elemMapTy hI ht), hR, hH, hI, ht]

/-- The erasure keeps an element write over `$heap` at an erasure-stable element type, and
erases its array, index and value. Its state-reading functions have plain names. -/
private theorem eraseExpr_elemPutT {Γ : UnorderedProgram}
    (hS : Γ.sfNamesPlain = true) {t : LMonoTy}
    (hH : eraseMono Γ heapTy = heapTy) (hR : eraseMono Γ compositeTy = compositeTy)
    (hI : eraseMono Γ .int = .int) (ht : eraseMono Γ t = t) (o i v : Expr) :
    eraseExpr Γ (elemPutT t (mkFvar heapVar) o i v) =
      elemPutT t (apiVar heapVar) (eraseExpr Γ o) (eraseExpr Γ i) (eraseExpr Γ v) := by
  simp [UnorderedProgram.findStateFunc?_eq_none_of_not_plain hS, plainName, eraseExpr,
      UnorderedProgram.findStateFunc?_elemsName hS,
      LocExpr.lower, Location.lower,
      elemPutT, updateT, writeT, readT, elemsField,
    apiCall, LExpr.mkApp, apiVar, mkFvar, eraseMono_arrow, eraseMono_elemMapTy hI ht,
    eraseMono_fieldTy (eraseMono_elemMapTy hI ht), hR, hH, hI, ht]

/-- The erasure keeps the safety fact of an element read over `$heap` at an erasure-stable
element type, and erases its array and index. Its state-reading functions have plain names. -/
private theorem eraseExpr_elemSafe {Γ : UnorderedProgram}
    (hS : Γ.sfNamesPlain = true) {t : LMonoTy}
    (hH : eraseMono Γ heapTy = heapTy) (hR : eraseMono Γ compositeTy = compositeTy)
    (hI : eraseMono Γ .int = .int) (hB : eraseMono Γ .bool = .bool) (ht : eraseMono Γ t = t)
    (o i : Expr) :
    eraseExpr Γ (safeT t (mkFvar heapVar) (elemAtT t (mkFvar heapVar) o i)) =
      safeT t (apiVar heapVar) (elemAtT t (apiVar heapVar) (eraseExpr Γ o) (eraseExpr Γ i)) := by
  have hop : ∀ {L : Type}, (boolOrFunc (T := Core.CoreLParams)).opExprL (L := L) =
      .op default ⟨"Bool.Or", default⟩ (some (LMonoTy.arrow .bool (.arrow .bool .bool))) :=
    fun {_} => rfl
  unfold safeT
  split <;>
  simp [UnorderedProgram.findStateFunc?_eq_none_of_not_plain hS, plainName, eraseExpr,
      UnorderedProgram.findStateFunc?_elemsName hS,
      Γ.findStateFunc?_append_dot hS (toString nullableName) (toString "..isNull"),
      Γ.findStateFunc?_append_dot hS (toString nullableName) (toString "..value!"),
      LocExpr.lower, Location.lower, orT,
      hop, isNullT, nullableValueT, allocatedT,
    elemAtT, selectT, readT, elemsField, apiCall, LExpr.mkApp, apiVar, mkFvar, eraseMono_arrow,
    eraseMono_elemMapTy hI ht, eraseMono_fieldTy (eraseMono_elemMapTy hI ht), hR, hH, hI, hB, ht]

/-- The erasure keeps the length of an array, and erases the array. Its state-reading
functions have plain names. -/
private theorem eraseExpr_lengthT {Γ : UnorderedProgram}
    (hS : Γ.sfNamesPlain = true)
    (hR : eraseMono Γ compositeTy = compositeTy) (hI : eraseMono Γ .int = .int) (o : Expr) :
    eraseExpr Γ (lengthT o) = lengthT (eraseExpr Γ o) := by
  simp [UnorderedProgram.findStateFunc?_eq_none_of_not_plain hS, plainName, lengthName, eraseExpr,
      LocExpr.lower, lengthT, apiCall,
      LExpr.mkApp, eraseMono_arrow, hR, hI]

/-- `true` erases to the constant `true`. -/
private theorem eraseExpr_trueT (Γ : UnorderedProgram) :
    eraseExpr Γ trueT = .const Core.coreLoc (.boolConst true) := by
  simp [eraseExpr, trueT, LocExpr.lower]

/-- An expression without a time binder whose erasure names no variable with the prefix `$heap` has
no free variable with that prefix. -/
private theorem offHeap_of_mem {Γ : UnorderedProgram} {e : Expr} (he : ExprOffHeap (eraseExpr Γ e))
    (ho : e.timePure = true) {x : Core.Expression.Ident} {ty : Option LMonoTy}
    (hx : (x, ty) ∈ e.freeVars) : ¬ pfx.isPrefixOf x.name :=
  let ⟨_, h⟩ := LocExpr.hfvs_freeVars_lower Γ e x
    (LocExpr.hfvs_noReads_sub _ e _ _ (LocExpr.mem_hfvs_of_freeVars e (x, ty) ho hx))
  he x _ h

/-- The heap at a stamp `s` is the heap or the name of the heap at a stamp other than
`current`. -/
private theorem heap_or_state {s : StateLabel} {x : Core.CoreIdent} {P : Prop}
    (h : x = s.ident heapIdent) :
    x = heapIdent ∨ P ∨ ∃ (t : StateLabel) (y : Core.CoreIdent), t ≠ .current ∧ x = t.ident y := by
  by_cases hs : s = .current
  · exact .inl (by simpa [hs] using h)
  · exact .inr (.inr ⟨s, _, hs, h⟩)

mutual
/-- A variable the erasure of an expression at a stamp reads is the heap, a free variable of it, or
the name `t.ident y` of a variable at a stamp `t` other than `current`. -/
theorem LocExpr.freeVars_of_mem_hfvs : ∀ (e : Expr) {s : StateLabel} (x : Core.CoreIdent),
    x ∈ LocExpr.hfvs e s →
    x = heapIdent ∨ (∃ ty, (x, ty) ∈ e.freeVars) ∨
      ∃ (t : StateLabel) (y : Core.CoreIdent), t ≠ .current ∧ x = t.ident y
  | .const _ _, _, x, h => by simp [LocExpr.hfvs] at h
  | .op _ _ _, _, x, h => by simp [LocExpr.hfvs] at h
  | .bvar _ _, _, x, h => by simp [LocExpr.hfvs] at h
  | .read m l ty, _, x, h =>
    Location.freeVars_of_mem_hfvs m ty l x (by simpa [LocExpr.hfvs] using h)
  | .abs _ _ _ b, _, x, h => by
    simpa using LocExpr.freeVars_of_mem_hfvs b x (by simpa [LocExpr.hfvs] using h)
  | .quant _ _ _ _ tr b, _, x, h => by
    simp only [LocExpr.hfvs, List.mem_append, Cortex.noReads_apply, List.map_nil,
        List.append_nil] at h
    rcases h with h | h
    · rcases LocExpr.freeVars_of_mem_hfvs tr x h with h | ⟨t, ht⟩ | h
      · exact .inl h
      · exact .inr (.inl ⟨t, by simp [ht]⟩)
      · exact .inr (.inr h)
    · rcases LocExpr.freeVars_of_mem_hfvs b x h with h | ⟨t, ht⟩ | h
      · exact .inl h
      · exact .inr (.inl ⟨t, by simp [ht]⟩)
      · exact .inr (.inr h)
  | .app _ a b, _, x, h => by
    simp only [LocExpr.hfvs, List.mem_append] at h
    rcases h with h | h
    · rcases LocExpr.freeVars_of_mem_hfvs a x h with h | ⟨t, ht⟩ | h
      · exact .inl h
      · exact .inr (.inl ⟨t, by simp [ht]⟩)
      · exact .inr (.inr h)
    · rcases LocExpr.freeVars_of_mem_hfvs b x h with h | ⟨t, ht⟩ | h
      · exact .inl h
      · exact .inr (.inl ⟨t, by simp [ht]⟩)
      · exact .inr (.inr h)
  | .ite _ c t e, _, x, h => by
    simp only [LocExpr.hfvs, List.mem_append] at h
    rcases h with (h | h) | h
    · rcases LocExpr.freeVars_of_mem_hfvs c x h with h | ⟨u, hu⟩ | h
      · exact .inl h
      · exact .inr (.inl ⟨u, by simp [hu]⟩)
      · exact .inr (.inr h)
    · rcases LocExpr.freeVars_of_mem_hfvs t x h with h | ⟨u, hu⟩ | h
      · exact .inl h
      · exact .inr (.inl ⟨u, by simp [hu]⟩)
      · exact .inr (.inr h)
    · rcases LocExpr.freeVars_of_mem_hfvs e x h with h | ⟨u, hu⟩ | h
      · exact .inl h
      · exact .inr (.inl ⟨u, by simp [hu]⟩)
      · exact .inr (.inr h)
  | .eq _ a b, _, x, h => by
    simp only [LocExpr.hfvs, List.mem_append] at h
    rcases h with h | h
    · rcases LocExpr.freeVars_of_mem_hfvs a x h with h | ⟨t, ht⟩ | h
      · exact .inl h
      · exact .inr (.inl ⟨t, by simp [ht]⟩)
      · exact .inr (.inr h)
    · rcases LocExpr.freeVars_of_mem_hfvs b x h with h | ⟨t, ht⟩ | h
      · exact .inl h
      · exact .inr (.inl ⟨t, by simp [ht]⟩)
      · exact .inr (.inr h)
/-- A variable the erasure of the read of a location at a stamp reads is the heap, a free variable
of the read, or the name `t.ident y` of a variable at a stamp `t` other than `current`. -/
theorem Location.freeVars_of_mem_hfvs (m : Core.ExpressionMetadata) (ty : Option LMonoTy) :
    ∀ (l : Location) {s : StateLabel} (x : Core.CoreIdent), x ∈ Location.hfvs l s →
      x = heapIdent ∨ (∃ t, (x, t) ∈ (LExpr.read m l ty : Expr).freeVars) ∨
        ∃ (t : StateLabel) (y : Core.CoreIdent), t ≠ .current ∧ x = t.ident y
  | .var y, s, x, h => by
    simp only [Location.hfvs, List.mem_singleton] at h
    subst h
    by_cases hs : s = .current
    · subst hs
      exact .inr (.inl ⟨ty, by rw [LocExpr.freeVars_read_var]; exact List.mem_singleton_self _⟩)
    · exact .inr (.inr ⟨s, y, hs, rfl⟩)
  | .field r _, s, x, h => by
    simp only [Location.hfvs, List.mem_cons] at h
    rcases h with h | h
    · exact heap_or_state h
    · simpa only [LocExpr.freeVars_read_field] using LocExpr.freeVars_of_mem_hfvs r x h
  | .elem a i, s, x, h => by
    simp only [Location.hfvs, List.mem_cons, List.mem_append] at h
    rcases h with h | h | h
    · exact heap_or_state h
    · rcases LocExpr.freeVars_of_mem_hfvs a x h with h | ⟨t, ht⟩ | h
      · exact .inl h
      · exact .inr (.inl ⟨t, by rw [LocExpr.freeVars_read_elem]; exact List.mem_append_left _ ht⟩)
      · exact .inr (.inr h)
    · rcases LocExpr.freeVars_of_mem_hfvs i x h with h | ⟨t, ht⟩ | h
      · exact .inl h
      · exact .inr (.inl ⟨t, by rw [LocExpr.freeVars_read_elem]; exact List.mem_append_right _ ht⟩)
      · exact .inr (.inr h)
  | .stateAt e _, _, x, h => by
    simpa only [LocExpr.freeVars_read_stateAt] using
      LocExpr.freeVars_of_mem_hfvs e x (by simpa only [Location.hfvs] using h)
end

/-- A free variable of the erasure of an expression is `$heap`, a free variable of the
expression, or the name `t.ident y` of a variable at a stamp `t` other than `current`. The program
has none with the prefix `$heap` that a call of a state-reading function reads, but the heap. -/
private theorem mem_freeVars_erase {Γ : UnorderedProgram}
    (hsf : SfReadsOK Γ) {e : Expr} {x : Core.Expression.Ident}
    {ty : Option LMonoTy} (hx : (x, ty) ∈ (eraseExpr Γ e).freeVars) :
    x = ident heapVar ∨ (∃ ty', (x, ty') ∈ e.freeVars) ∨
      (∃ (t : StateLabel) (y : Core.CoreIdent), t ≠ .current ∧ x = t.ident y) ∨
      ¬ pfx.isPrefixOf x.name := by
  rcases LocExpr.hfvs_rd_sub _ e _ x (LocExpr.freeVars_lower Γ e x ty hx) with h | h
  · rcases LocExpr.freeVars_of_mem_hfvs e x h with h | h | h
    · exact .inl (h.trans heapIdent_eq)
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
  · exact (hsf.callRead h).elim (.inr ∘ .inr ∘ .inr) .inl

/-- The erased bounds check of an array and an index without a time binder whose erasures name no
variable with the prefix `$heap` names, of the names with that prefix, only `$heap`. The
state-reading functions read the heap and no other variable with that prefix. -/
private theorem inBoundsT_offHeap {Γ : UnorderedProgram} {a i : Expr} (hsf : SfReadsOK Γ)
    (ha : ExprOffHeap (eraseExpr Γ a)) (hi : ExprOffHeap (eraseExpr Γ i)) (hao : a.timePure = true)
    (hio : i.timePure = true) :
    ∀ x ty, (x, ty) ∈ (eraseExpr Γ (inBoundsT a i)).freeVars →
      x = ident heapVar ∨ ¬ pfx.isPrefixOf x.name := fun _ _ hx =>
  (mem_freeVars_erase hsf hx).imp_right fun h => h.elim
    (fun ⟨_, hx⟩ => (freeVars_inBoundsT hx).elim (offHeap_of_mem ha hao) (offHeap_of_mem hi hio))
    fun h => h.elim (fun ⟨_, y, ht, hy⟩ => hy ▸ not_pfx_stateIdent ht y) id

/-- A length read of the input is simulated by its lowering, the write of the length of the
receiver, followed by the input's checks. -/
private theorem arrayLength_case {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {vars vars' : List (String × String)} (hv : VarsAgree vars' vars)
    {ts : List (String × LMonoTy)} {x : Core.Expression.Ident} {a : Expr}
    {md : MD} {c : IRCmd} {tail cs : List IRCmd} (hoff : CmdOff Γ (.arrayLength x a md))
    {rv : List (String × LMonoTy)} (hcs : lowerCmd Γ rv (.arrayLength x a md) = .ok cs)
    (hck : checkedCmd (Program.unordered Γ).ctx vars (.arrayLength x a md) = c :: tail)
    {s s₁ : CState} {evs : Trace Core.Expression} {σ' : Store} {hp : SemValue}
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs)
    (hwf : WellFormedSemanticEvalVar (P := Core.Expression) s.env.factory)
    (hs : StateRel Γ ts s ⟨⟨σ', s.env.factory⟩, hp, s.exn, T⟩) :
    s₁.exn = s.exn ∧ ∃ pre post s₁' evs' evp,
      cs.flatMap (checkedCmd (Program.unordered Γ').ctx vars') = pre ++ tail ++ post ∧
      RunsNormally (Program.unordered Γ').ctx ⟨⟨σ', s.env.factory⟩, hp, s.exn, T⟩ pre s₁' evs' ∧
      HTrace evs evs' ∧ StateRel Γ ts s₁ s₁' ∧
      RunsNormally (Program.unordered Γ').ctx s₁' post s₁' evp ∧
      HTrace [] evp := by
  obtain ⟨hc, hk⟩ := run_keeps hrun
  obtain ⟨hm, hex, -⟩ := run_erase hrun
  have hce : eraseExpr (Program.unordered Γ).ctx = eraseExpr Γ := ctx_eraseExpr Γ
  have hce' : eraseExpr (Program.unordered Γ').ctx = eraseExpr Γ := (ctx_eraseExpr Γ').trans hex
  rw [lowerCmd_arrayLength hcs]
  obtain ⟨rfl, rfl⟩ := List.cons.inj hck
  cases h with
  | @arrayLength _ _ _ _ r n σₛ hva hal hn hst hup =>
  refine ⟨rfl, ?_⟩
  have hva' : ceval Γ s.env.factory s.env.store a = some r := by rw [← hva, ceval, ceval, hce]
  have hx : ¬ pfx.isPrefixOf x.name := hoff.assigned _ (by simp [assignedNames])
  have he : ExprOffHeap (eraseExpr Γ a) :=
    hoff.exprOff (by simp [ReadsOK]) (by simp [IRCmd.exprs])
  have hxh : x ≠ ident heapVar := ne_heapVar hx
  obtain ⟨prev, ty, hprev, hpt, hnt⟩ := hst
  have hnI := (apiCall_inv hn (fun _ h => (List.mem_singleton.1 h) ▸ rfl) rfl).2
  have hlenE : Core.Expression.eval s.env.factory σ' (lengthT (eraseExpr Γ a)) = some n :=
    ApiTo.length (bs := [("$h", s.heap), ("$o", r)]) (.var rfl
      ((eval_offHeap he hs.offHeap).trans hva')) n hn
  have h₂ : EvalCmdE Core.Expression s.env.factory σ'
      (.set x (.det (lengthT (eraseExpr Γ a))) (MetaData.toCore md)) (bind σ' x n) [] :=
    set_runs hwf hlenE ((hs.offHeap x hx).trans hprev) hpt hnt
  have hR := run_eraseMono_compositeTy hrun
  have hI := run_eraseMono_int hrun
  have r₂ : RunsNormally (Program.unordered Γ').ctx ⟨{ s.env with store := σ' }, hp, s.exn, T⟩
      [.cmd (.set (.var x) (.det (lengthT a)) md)]
      ⟨{ s.env with store := bind σ' x n }, hp, s.exn, T⟩ [] :=
    .cons (evs := []) (evs' := []) (EvalIRCmd.base (Γ := (Program.unordered Γ').ctx)
      (s := ⟨{ s.env with store := σ' }, hp, s.exn, T⟩) (c := .set (.var x) (.det (lengthT a)) md)
      (by simpa [eraseCmd, eraseRhs, hce', eraseExpr_lengthT
            (hS := run_sfNamesPlain hrun) hR hI] using h₂)
      (bind_safe (safeRef_of_isOfTy hnI (by decide) (by decide) (by decide)))
      (NoLocWrite.setVar _ _ _) rfl (.inr (heapIdent_ne_none hs.heap))) rfl .nil
  obtain ⟨-, hkt⟩ := runsNormally_keepsTy r₂ fun c hc => ⟨_, List.mem_singleton.1 hc⟩
  cases hup with
  | update _ hsx hrest =>
  refine ⟨_, [], _, _, [], ?_, r₂, .nil,
    hs.after (s₁ := ⟨{ s.env with store := σₛ }, s.heap, s.exn, s.times⟩) rfl rfl rfl
      (fun y hy => ?_)
      (by simp only [bind, Ne.symm hxh, ↓reduceIte]; exact hs.heap)
      (fun p _ u t hu ht => hkt _ u t hu ht) (fun _ _ => Iff.rfl), .nil, .nil⟩
  · have e1 : checkedCmd (Program.unordered Γ').ctx vars'
        (.cmd (.set (.var x) (.det (lengthT a)) md)) =
        .cmd (.set (.var x) (.det (lengthT a)) md) ::
          (checkVar (Program.unordered Γ).ctx vars true x md).map .cmd := by
      rw [checkedCmd_cmd_of_fieldRead_none rfl (NoLocWrite.setVar _ _ _)]
      simp [checkedBaseCmd, checkVar_congr (Γ := (Program.unordered Γ).ctx)
        (Γ' := (Program.unordered Γ').ctx) hc hk hv hx]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, e1, List.cons_append,
      List.nil_append]
  · by_cases hyx : y = x
    · subst hyx; simp [bind, hsx]
    · simp only [bind, hyx, ↓reduceIte]
      exact (hs.offHeap y hy).trans (hrest y (Ne.symm hyx)).symm

/-- An element read of the input is simulated by its lowering up to the cast's assignment: the
marker assumption, the bounds assertion, the assumption that a value read with a safety fact is
safe, and the assignment of the value read. -/
private theorem readElem_case {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {vars vars' : List (String × String)} (hv : VarsAgree vars' vars)
    {ts : List (String × LMonoTy)} {x : Core.Expression.Ident} {a ie : Expr}
    {ety : Core.Expression.Ty} {md : MD} {c : IRCmd} {tail cs : List IRCmd}
    (hoff : CmdOff Γ (.readElem x a ie ety md))
    {rv : List (String × LMonoTy)} (hcs : lowerCmd Γ rv (.readElem x a ie ety md) = .ok cs)
    (hck : checkedCmd (Program.unordered Γ).ctx vars (.readElem x a ie ety md) = c :: tail)
    {s s₁ : CState} {evs : Trace Core.Expression} {σ' : Store} {hp : SemValue}
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs)
    (hwf : WellFormedSemanticEvalVar (P := Core.Expression) s.env.factory)
    (hha : HeapApiModel (Program.unordered Γ).ctx s.env.factory)
    (hcl : HeapClosed (Program.unordered Γ).ctx s.env.factory s.heap)
    (hn : s.env.store (ident heapVar) = none)
    (hs : StateRel Γ ts s ⟨⟨σ', s.env.factory⟩, hp, s.exn, T⟩) :
    s₁.exn = s.exn ∧ ∃ pre post s₁' evs' evp,
      cs.flatMap (checkedCmd (Program.unordered Γ').ctx vars') = pre ++ tail ++ post ∧
      RunsNormally (Program.unordered Γ').ctx ⟨⟨σ', s.env.factory⟩, hp, s.exn, T⟩ pre s₁' evs' ∧
      HTrace evs evs' ∧ StateRel Γ ts s₁ s₁' ∧
      RunsNormally (Program.unordered Γ').ctx s₁' post s₁' evp ∧
      HTrace [] evp := by
  obtain ⟨hc, hk⟩ := run_keeps hrun
  obtain ⟨hm, hex, -⟩ := run_erase hrun
  have hce : eraseExpr (Program.unordered Γ).ctx = eraseExpr Γ := ctx_eraseExpr Γ
  have hce' : eraseExpr (Program.unordered Γ').ctx = eraseExpr Γ := (ctx_eraseExpr Γ').trans hex
  have hH := run_eraseMono_heapTy hrun
  have hR := run_eraseMono_compositeTy hrun
  have hI := run_eraseMono_int hrun
  have hB := run_eraseMono_bool hrun
  obtain ⟨m, rfl, rfl⟩ := lowerCmd_readElem hcs
  obtain ⟨rfl, rfl⟩ := List.cons.inj hck
  cases h with
  | @readElem _ _ _ _ _ _ r i t w σₛ hva hal hiv hit hty hat hrd hst hup =>
  refine ⟨rfl, ?_⟩
  obtain rfl : t = m := by simpa [LTy.toMonoType?] using hty.symm
  have hva' : ceval Γ s.env.factory s.env.store a = some r := by rw [← hva, ceval, ceval, hce]
  have hiv' : ceval Γ s.env.factory s.env.store ie = some i := by rw [← hiv, ceval, ceval, hce]
  have hx : ¬ pfx.isPrefixOf x.name := hoff.assigned _ (by simp [assignedNames])
  have he : ExprOffHeap (eraseExpr Γ a) :=
    hoff.exprOff (by simp [ReadsOK]) (by simp [IRCmd.exprs])
  have hie : ExprOffHeap (eraseExpr Γ ie) :=
    hoff.exprOff (by simp [ReadsOK]) (by simp [IRCmd.exprs])
  have hmt : eraseMono Γ t ∈ elemTys Γ := by
    have := mem_elemTys hat; rwa [ctx_elemTys, ctx_eraseMono] at this
  have ht := run_eraseMono_elem hrun hmt
  rw [ctx_eraseMono] at hrd
  have hcl' : HeapClosed Γ s.env.factory s.heap := by
    unfold HeapClosed at hcl ⊢
    rw [ctx_fieldMonoTy, ctx_elemTys] at hcl
    exact hcl
  obtain ⟨hvr, hht⟩ := allocated_isRef hal
  have hwt := elemRead_typed hrd
  have hg : AllocGrows s.env.factory s.heap hp := fun o ho ha => (hs.outAlloc o ho).mpr ha
  have hsw : SafeRef s.env.factory s.heap w := hcl'.2 _ hmt r i w hvr hit hrd
  have hxh : x ≠ ident heapVar := ne_heapVar hx
  have hgt := isGround_of_isOfTy hwt
  have hhE : Core.Expression.eval s.env.factory σ' (apiVar heapVar) = some s.heap :=
    LExpr.denoteEval_fvar hs.heap hht.1
  have hRD : ApiTo s.env.factory [("$h", s.heap), ("$o", r), ("$i", i)] σ'
      (elemReadT (eraseMono Γ t))
      (elemAtT (eraseMono Γ t) (apiVar heapVar) (eraseExpr Γ a) (eraseExpr Γ ie)) :=
    ApiTo.elemAt hgt (.var rfl hhE) (.var rfl ((eval_offHeap he hs.offHeap).trans hva'))
      (.var rfl ((eval_offHeap hie hs.offHeap).trans hiv'))
  have hre := hRD w hrd
  obtain ⟨prev, ty, hprev, hpt, hwty⟩ := hst
  have h₄ : EvalCmdE Core.Expression s.env.factory σ' (.set x (.det (elemAtT (eraseMono Γ t)
      (apiVar heapVar) (eraseExpr Γ a) (eraseExpr Γ ie))) (MetaData.toCore md))
      (bind σ' x w) [] :=
    set_runs hwf hre ((hs.offHeap x hx).trans hprev) hpt hwty
  let RD := elemAtT (eraseMono Γ t) (mkFvar heapVar) a ie
  have hao : a.timePure = true := hoff.timePure id _ (by simp [IRCmd.exprs])
  have hio : ie.timePure = true := hoff.timePure id _ (by simp [IRCmd.exprs])
  have hib : (IRCmd.cmd (.assert "index-out-of-range" (inBoundsT a ie) md)).exprs.all
      (·.timePure) = true := by
    simp [IRCmd.exprs, inBoundsT, andT, intLeT, intLtT, intLitT, lengthT, apiCall, LExpr.mkApp,
      LocExpr.timePure, timePure_boolAndOp, hao, hio]
  have hRDp : LocExpr.timePure RD = true := by
    simp [RD, elemAtT, selectT, readT, apiCall, LExpr.mkApp, LocExpr.timePure, Location.timePure,
      mkFvar, elemsField,
      hao, hio]
  let ρ : Imperative.Env Core.Expression := s.env
  have hhn : σ' heapIdent ≠ none := heapIdent_ne_none hs.heap
  have r₂ : RunsNormally (Program.unordered Γ').ctx ⟨{ ρ with store := σ' }, hp, s.exn, T⟩
      [.cmd (.assume (elemLabel t) trueT md)] ⟨{ ρ with store := σ' }, hp, s.exn, T⟩
      [.assume
        { factory := s.env.factory, store := σ', label := elemLabel t,
          expr := eraseExpr (Program.unordered Γ').ctx trueT,
          metadata := MetaData.toCore md }] :=
    .cons (evs' := []) (EvalIRCmd.base (Γ := (Program.unordered Γ').ctx)
      (s := ⟨{ ρ with store := σ' }, hp, s.exn, T⟩) (c := .assume (elemLabel t) trueT md)
      .eval_assume (fun _ _ h1 h2 => absurd h1 h2) (fun _ _ _ h => nomatch h)
      (by simp [eraseCmd, eraseExpr_trueT, Imperative.Cmd.readsHeap, HasFvars.getFvars])
      (.inr hhn)) rfl .nil
  have hnA : ∀ y ∈ LocExpr.fvs a, ∀ z, y ≠ oldIdent z := fun y hy =>
    ne_oldIdent_of_noOld (hoff.oldExprs (by simp [ReadsOK]) a (by simp [IRCmd.exprs]) y hy)
  have hnI : ∀ y ∈ LocExpr.fvs ie, ∀ z, y ≠ oldIdent z := fun y hy =>
    ne_oldIdent_of_noOld (hoff.oldExprs (by simp [ReadsOK]) ie (by simp [IRCmd.exprs]) y hy)
  obtain ⟨σ₄, hσ₄, r₄⟩ := assert_noOld (Γ := (Program.unordered Γ').ctx)
    (ρ := { ρ with store := σ' }) (hp := hp) (ex := s.exn) (T := T) hs.heap
    (l := "index-out-of-range") (e := inBoundsT a ie) (md := md) (by
      rw [hce']
      refine erase_noOld (run_sfReadsNoOld hrun) (by simpa [IRCmd.exprs] using hib) fun y hy => ?_
      rcases fvs_inBoundsT hy with h | h
      · exact hnA y h
      · exact hnI y h)
  obtain ⟨evo, r₅, t₅, hb₅⟩ : ∃ evo, RunsNormally (Program.unordered Γ').ctx
      ⟨{ ρ with store := σ' }, hp, s.exn, T⟩
      ((if hasSafeT (eraseMono Γ t) then [IRCmd.cmd (.assume "allocated"
        (safeT (eraseMono Γ t) (mkFvar heapVar) RD) md)] else []).flatMap
        (checkedCmd (Program.unordered Γ').ctx vars')) ⟨{ ρ with store := σ' }, hp, s.exn, T⟩ evo ∧
      HTrace [] evo ∧
      ∀ c ∈ (if hasSafeT (eraseMono Γ t) then [IRCmd.cmd (.assume "allocated"
        (safeT (eraseMono Γ t) (mkFvar heapVar) RD) md)] else []).flatMap
        (checkedCmd (Program.unordered Γ').ctx vars'), ∃ b, c = .cmd b := by
    by_cases hT : hasSafeT (eraseMono Γ t) = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd hT h)]
      obtain ⟨σ₅, hσ₅, r₅⟩ := assume_noOld (Γ := (Program.unordered Γ').ctx)
        (ρ := { ρ with store := σ' }) (hp := hp) (ex := s.exn) (T := T) hs.heap
        (l := "allocated") (e := safeT (eraseMono Γ t) (mkFvar heapVar) RD) (md := md) (by
          rw [hce']
          refine erase_noOld (run_sfReadsNoOld hrun) (safeT_timePure (t := eraseMono Γ t) rfl hRDp)
            fun y hy => ?_
          rcases fvs_safeT_elemAt hy with h | h | rfl
          · exact hnA y h
          · exact hnI y h
          · exact heapVar_noOld)
      have hev : Core.Expression.eval s.env.factory σ' (eraseExpr (Program.unordered Γ').ctx
          (safeT (eraseMono Γ t) (mkFvar heapVar) RD)) =
          some (HasBool.ttVal (P := Core.Expression) s.env.factory) := by
        rw [hce', eraseExpr_elemSafe (hS := run_sfNamesPlain hrun) hH hR hI hB ht]
        exact ApiTo.safe hgt (.var rfl hhE) hRD _
          (api_safeT (bs := [("$h", s.heap), ("$o", r), ("$i", i)]) (H := apiVar "$h") hha
            (apiEval_var.2 ⟨rfl, hht.1⟩) hrd hT hht hwt hsw)
      exact ⟨_, r₅, .assume (hσ₅.trans hev) .nil, fun c hc =>
        checkedCmd_allBase (.inl ⟨_, rfl⟩) c (by simpa using hc)⟩
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hT)]
      exact ⟨[], .nil, .nil, fun c hc => by simp at hc⟩
  have r₆ : RunsNormally (Program.unordered Γ').ctx ⟨{ ρ with store := σ' }, hp, s.exn, T⟩
      [.cmd (.set (.var x) (.det RD) md)] ⟨{ ρ with store := bind σ' x w }, hp, s.exn, T⟩ [] :=
    .cons (evs := []) (evs' := []) (EvalIRCmd.base (Γ := (Program.unordered Γ').ctx)
      (s := ⟨{ ρ with store := σ' }, hp, s.exn, T⟩) (c := .set (.var x) (.det RD) md)
      (by simp only [eraseCmd, eraseRhs, RD, hce', eraseExpr_elemAtT
            (hS := run_sfNamesPlain hrun) hH hR hI ht]
          exact h₄)
      (bind_safe (hsw.mono hg)) (NoLocWrite.setVar _ _ _) rfl (.inr hhn)) rfl .nil
  have e1 : checkedCmd (Program.unordered Γ').ctx vars'
      (.cast x (mangle t) (elemAtT (eraseMono Γ t) (mkFvar heapVar) a ie) .assume md) =
      .cmd (.set (.var x) (.det RD) md) ::
        (checkOf (Program.unordered Γ).ctx false (mangle t) (mkFvar x.name) md ++
          (if vars.lookup x.name == some (mangle t) then [] else
            checkVar (Program.unordered Γ).ctx vars true x md)).map .cmd := by
    simp [checkedCmd, RD, checkOf_congr (Γ := (Program.unordered Γ).ctx)
      (Γ' := (Program.unordered Γ').ctx) hc hk, checkVar_congr (Γ := (Program.unordered Γ).ctx)
      (Γ' := (Program.unordered Γ').ctx) hc hk hv hx, hv x.name hx,
      show (CastMode.assume == CastMode.check) = false from rfl]
  have hb : ∀ c ∈ [IRCmd.cmd (.assume (elemLabel t) trueT md)] ++
      ([IRCmd.cmd (.assert "index-out-of-range" (inBoundsT a ie) md)] ++
      ((if hasSafeT (eraseMono Γ t) then [IRCmd.cmd (.assume "allocated"
        (safeT (eraseMono Γ t) (mkFvar heapVar) RD) md)] else []).flatMap
        (checkedCmd (Program.unordered Γ').ctx vars') ++
      [IRCmd.cmd (.set (.var x) (.det RD) md)])), ∃ b, c = .cmd b := by
    intro c hc
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with rfl | rfl | hc | rfl
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact hb₅ c hc
    · exact ⟨_, rfl⟩
  have run := r₂.append (r₄.append (r₅.append r₆))
  obtain ⟨-, hkt⟩ := runsNormally_keepsTy run hb
  have hlab : Core.Expression.eval s.env.factory σ'
      (eraseExpr (Program.unordered Γ').ctx trueT) =
      some (HasBool.ttVal (P := Core.Expression) s.env.factory) := by
    rw [hce', eraseExpr_trueT]; exact Lambda.LExpr.denoteEval_boolConst
  cases hup with
  | update _ hsx hrest =>
  refine ⟨_, [], _, _, [], ?_, run, ?_,
    hs.after (s₁ := ⟨{ s.env with store := σₛ }, s.heap, s.exn, s.times⟩) rfl rfl rfl
      (fun y hy => ?_)
      (by simp only [bind, Ne.symm hxh, ↓reduceIte]; exact hs.heap)
      (fun p _ u t hu ht => hkt _ u t hu ht) (fun _ _ => Iff.rfl), .nil, .nil⟩
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append, e1,
      List.append_assoc, List.cons_append, List.nil_append]
    rfl
  · have sv : Event.SameValue (fun _ => True)
        (.assert
          { factory := s.env.factory, store := heapStore s.env.store s.heap,
            label := "index-out-of-range",
            expr := eraseExpr (Program.unordered Γ).ctx (inBoundsT a ie),
            metadata := MetaData.toCore md })
        (.assert
          { factory := s.env.factory, store := σ₄, label := "index-out-of-range",
            expr := eraseExpr (Program.unordered Γ').ctx (inBoundsT a ie),
            metadata := MetaData.toCore md }) :=
      ⟨rfl, rfl, trivial, rfl, by rw [hce, hce'], by
        refine hσ₄.trans ?_
        rw [hce, hce']; exact eval_heapStore hs.offHeap hs.heap hn (inBoundsT_offHeap
            (run_sfReadsOK hrun) he hie
          (hoff.timePure id _ (by simp [IRCmd.exprs]))
          (hoff.timePure id _ (by simp [IRCmd.exprs])))⟩
    simpa [boundsEvents] using HTrace.assume hlab (.keep sv t₅)
  · by_cases hyx : y = x
    · subst hyx; simp [bind, hsx]
    · simp only [bind, hyx, ↓reduceIte]
      exact (hs.offHeap y hy).trans (hrest y (Ne.symm hyx)).symm

/-- The checks of the constraint of a constrained type on a value expression `v` without a time
binder whose erasure names no variable with the prefix `$heap`, in a program whose constraints are
closed, are assertions whose erased expressions name, of the names with that prefix, only `$heap`.
Its state-reading functions have plain names. -/
private theorem elemChecks_fvars {Γ Γ₁ : UnorderedProgram} (hsf : SfReadsOK Γ)
    (hclosed : ConstraintsClosed Γ)
    (hE : eraseExpr Γ₁ = eraseExpr Γ) {n : String} {md : MD} {v : Expr}
    (hv : ExprOffHeap (eraseExpr Γ v)) (hvo : v.timePure = true) :
    ∀ c ∈ checkOf Γ true n v md, ∃ l e m, c = .assert l e m ∧
      ∀ x ty, (x, ty) ∈ (eraseExpr Γ₁ e).freeVars →
        x = ident heapVar ∨ ¬ pfx.isPrefixOf x.name := by
  intro c hc
  simp only [checkOf] at hc
  split at hc
  · simp at hc
  · rename_i p hp
    simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
    refine ⟨_, _, _, hc, fun x ty hx => ?_⟩
    rw [hE] at hx
    rcases mem_freeVars_erase hsf hx with h | ⟨ty', hx⟩ | ⟨_, y, ht, rfl⟩ | h
    · exact .inl h
    · rcases semPred_freeVars hclosed hp _ hx with h | h
      · exact .inr (offHeap_of_mem hv hvo h)
      · exact .inl h
    · exact .inr (not_pfx_stateIdent ht y)
    · exact .inr h

/-- A free variable of an expression without a time binder whose variables are no `old` names is
none. -/
theorem noOld_of_freeVars {e : Expr} (ho : e.timePure = true)
    (he : ∀ y ∈ LocExpr.fvs e, ∀ z, y ≠ oldIdent z) {x : Core.Expression.Ident}
    {ty : Option LMonoTy} (hx : (x, ty) ∈ e.freeVars) : ∀ z, x ≠ oldIdent z :=
  (LocExpr.hfvs_sub e x ho (LocExpr.mem_hfvs_of_freeVars e (x, ty) ho hx)).elim (he x)
    fun h => h ▸ ne_oldIdent_of_oldOf rfl

/-- The checks of the constraint of a constrained type on a value expression `v` without a time
binder whose variables are no `old` names, in a program whose constraints are closed, are
assertions whose erased expressions name no `old` name, when the state-reading functions read
none. -/
private theorem elemChecks_noOld {Γ Γ₁ : UnorderedProgram}
    (hsf : ∀ n, ∀ y ∈ Γ.sfReads n, ∀ z, y ≠ oldIdent z) (hclosed : ConstraintsClosed Γ)
    (hE : eraseExpr Γ₁ = eraseExpr Γ) {n : String} {md : MD} {v : Expr}
    (hv : ∀ y ∈ LocExpr.fvs v, ∀ z, y ≠ oldIdent z) (hvo : v.timePure = true) :
    ∀ c ∈ checkOf Γ true n v md, ∃ l e m, c = .assert l e m ∧
      ∀ x ty, (x, ty) ∈ (eraseExpr Γ₁ e).freeVars → ∀ z, x ≠ oldIdent z := by
  intro c hc
  simp only [checkOf] at hc
  split at hc
  · simp at hc
  · rename_i p hp
    simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
    refine ⟨_, _, _, hc, ?_⟩
    rw [hE]
    refine erase_noOld hsf (pred_timePure (fun _ h => timePure_semConstrained hclosed h) hp hvo)
      fun y hy => ?_
    obtain ⟨ty, hy⟩ := LocExpr.freeVars_of_mem_fvs _ hy
    rcases semPred_freeVars hclosed hp _ hy with h | h
    · exact noOld_of_freeVars hvo hv h
    · simp only at h; exact h ▸ heapVar_noOld

/-- The constraint checks of an expression without a time binder, in a program whose constraints
are closed, are assertions without a time binder. -/
private theorem checkOf_assert_pure {Γ : UnorderedProgram} (hclosed : ConstraintsClosed Γ)
    {t : String} {e : Expr} {md : MD} (he : e.timePure = true) :
    ∀ c ∈ checkOf Γ true t e md, ∃ l e m, c = .assert l e m ∧ e.timePure := by
  intro c hc
  simp only [checkOf] at hc
  split at hc
  · simp at hc
  · rename_i p hp
    simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
    exact ⟨_, _, _, hc, pred_timePure (fun _ h => timePure_semConstrained hclosed h) hp he⟩

/-- Assertions whose erased conditions name, of the names with the prefix `$heap`, only `$heap`,
and no `old` name, run with their constraint checks, which are themselves, in a store `ρ.store`
that binds `$heap` to `h` and agrees with `σ` off the heap's names, which does not bind `$heap`,
with events of the values of the input's checks in `σ` with `$heap` bound to `h`. -/
private theorem valChecks_sim {Γ₁ Γ' : UnorderedProgram} (he : eraseExpr Γ' = eraseExpr Γ₁)
    {vars' : List (String × String)} {ρ : Imperative.Env Core.Expression} {hp h : SemValue}
    {ex : Option SemValue} {σ : Store} (hσ : OffHeap σ ρ.store)
    (hh : ρ.store (ident heapVar) = some h) (hn : σ (ident heapVar) = none) :
    ∀ cs : List (Cmd CortexExpression), (∀ c ∈ cs, ∃ l e m, c = .assert l e m ∧
        (∀ x ty, (x, ty) ∈ (eraseExpr Γ₁ e).freeVars →
          x = ident heapVar ∨ ¬ pfx.isPrefixOf x.name) ∧
        ∀ x ty, (x, ty) ∈ (eraseExpr Γ₁ e).freeVars → ∀ z, x ≠ oldIdent z) →
      ∃ evs, RunsNormally Γ' ⟨ρ, hp, ex, T⟩ ((cs.map .cmd).flatMap (checkedCmd Γ' vars'))
        ⟨ρ, hp, ex, T⟩ evs ∧ HTrace (checkEvents Γ₁ cs ρ.factory (heapStore σ h)) evs
  | [], _ => ⟨[], .nil, .nil⟩
  | c :: cs, ha => by
    obtain ⟨l, e, m, rfl, hv, hno⟩ := ha c (List.mem_cons_self ..)
    obtain ⟨evs, ihr, iht⟩ := valChecks_sim (vars' := vars') (hp := hp) (ex := ex) he hσ hh hn cs
      (fun c hc => ha c (List.mem_cons_of_mem _ hc))
    obtain ⟨σc, hσc, r⟩ := assert_noOld (Γ := Γ') (ρ := ρ) (hp := hp) (ex := ex) (T := T) hh
      (l := l) (e := e) (md := m) (he ▸ hno)
    refine ⟨_, r.append ihr, ?_⟩
    have hev : Core.Expression.eval ρ.factory σc (eraseExpr Γ' e) =
        Core.Expression.eval ρ.factory (heapStore σ h) (eraseExpr Γ₁ e) := by
      rw [hσc, he]; exact eval_heapStore hσ hh hn hv
    simp only [checkEvents, List.flatMap_cons, eraseCmd, Cmd.emittedEvents, List.cons_append,
      List.nil_append] at iht ⊢
    exact .keep ⟨rfl, rfl, trivial, rfl, by rw [he], hev⟩ iht


/-- The events of checks whose erased expressions name, of the names with the prefix `$heap`,
only `$heap` have the same values in a store `σ'` that agrees with `σ` off the heap's names and
whose `$heap` holds `h` as in `σ`, which does not bind `$heap`, with `$heap` bound to `h`
(`heapStore`). -/
private theorem valChecks_htrace {Γ₁ Γ₂ : UnorderedProgram} (he : eraseExpr Γ₂ = eraseExpr Γ₁)
    {f : Fac} {σ σ' : Store} {h : SemValue} (hσ : OffHeap σ σ')
    (hh : σ' (ident heapVar) = some h) (hn : σ (ident heapVar) = none) :
    ∀ cs : List (Cmd CortexExpression), (∀ c ∈ cs, ∃ l e m, c = .assert l e m ∧
        ∀ x ty, (x, ty) ∈ (eraseExpr Γ₁ e).freeVars →
          x = ident heapVar ∨ ¬ pfx.isPrefixOf x.name) →
      HTrace (checkEvents Γ₁ cs f (heapStore σ h)) (checkEvents Γ₂ cs f σ')
  | [], _ => .nil
  | c :: cs, hc => by
    obtain ⟨l, e, m, rfl, hv⟩ := hc c (List.mem_cons_self ..)
    have ih := valChecks_htrace (f := f) he hσ hh hn cs fun c h => hc c (List.mem_cons_of_mem _ h)
    have hev : Core.Expression.eval f σ' (eraseExpr Γ₂ e) =
        Core.Expression.eval f (heapStore σ h) (eraseExpr Γ₁ e) := by
      rw [he]; exact eval_heapStore hσ hh hn hv
    simp only [checkEvents, List.flatMap_cons, eraseCmd, Cmd.emittedEvents, List.cons_append,
      List.nil_append] at ih ⊢
    exact .keep ⟨rfl, rfl, trivial, rfl, by rw [he], hev⟩ ih

/-- An element write of the input is simulated by its lowering: the marker assumption, the
bounds assertion, the constraint checks of the value, and the heap's assignment. -/
private theorem writeElem_case {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {vars vars' : List (String × String)}
    {ts : List (String × LMonoTy)} {a ie v : Expr}
    {ety : Core.Expression.Ty} {md : MD} {c : IRCmd} {tail cs : List IRCmd}
    (hoff : CmdOff Γ (.writeElem a ie v ety md))
    {rv : List (String × LMonoTy)} (hcs : lowerCmd Γ rv (.writeElem a ie v ety md) = .ok cs)
    (hck : checkedCmd (Program.unordered Γ).ctx vars (.writeElem a ie v ety md) = c :: tail)
    {s s₁ : CState} {evs : Trace Core.Expression} {σ' : Store} {hp : SemValue}
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs)
    (hwf : WellFormedSemanticEvalVar (P := Core.Expression) s.env.factory)
    (hha : HeapApiModel (Program.unordered Γ).ctx s.env.factory)
    (hn : s.env.store (ident heapVar) = none)
    (hs : StateRel Γ ts s ⟨⟨σ', s.env.factory⟩, hp, s.exn, T⟩) :
    s₁.exn = s.exn ∧ ∃ pre post s₁' evs' evp,
      cs.flatMap (checkedCmd (Program.unordered Γ').ctx vars') = pre ++ tail ++ post ∧
      RunsNormally (Program.unordered Γ').ctx ⟨⟨σ', s.env.factory⟩, hp, s.exn, T⟩ pre s₁' evs' ∧
      HTrace evs evs' ∧ StateRel Γ ts s₁ s₁' ∧
      RunsNormally (Program.unordered Γ').ctx s₁' post s₁' evp ∧
      HTrace [] evp := by
  obtain ⟨hm, hex, -⟩ := run_erase hrun
  have hce : eraseExpr (Program.unordered Γ).ctx = eraseExpr Γ := ctx_eraseExpr Γ
  have hce' : eraseExpr (Program.unordered Γ').ctx = eraseExpr Γ := (ctx_eraseExpr Γ').trans hex
  have hH := run_eraseMono_heapTy hrun
  have hR := run_eraseMono_compositeTy hrun
  have hI := run_eraseMono_int hrun
  obtain ⟨m, rfl, rfl⟩ := lowerCmd_writeElem hcs
  obtain ⟨rfl, rfl⟩ := List.cons.inj hck
  cases h with
  | @writeElem _ _ _ _ _ _ r i w t h' hva hal hiv hit hwv _ hty hat hwt hwr =>
  refine ⟨rfl, ?_⟩
  obtain rfl : t = m := by simpa [LTy.toMonoType?] using hty.symm
  have hva' : ceval Γ s.env.factory s.env.store a = some r := by rw [← hva, ceval, ceval, hce]
  have hiv' : ceval Γ s.env.factory s.env.store ie = some i := by rw [← hiv, ceval, ceval, hce]
  have hwv' : ceval Γ s.env.factory s.env.store v = some w := by rw [← hwv, ceval, ceval, hce]
  have he : ExprOffHeap (eraseExpr Γ a) :=
    hoff.exprOff (by simp [ReadsOK]) (by simp [IRCmd.exprs])
  have hie : ExprOffHeap (eraseExpr Γ ie) :=
    hoff.exprOff (by simp [ReadsOK]) (by simp [IRCmd.exprs])
  have hve : ExprOffHeap (eraseExpr Γ v) :=
    hoff.exprOff (by simp [ReadsOK]) (by simp [IRCmd.exprs])
  have hmt : eraseMono Γ t ∈ elemTys Γ := by
    have := mem_elemTys hat; rwa [ctx_elemTys, ctx_eraseMono] at this
  have ht := run_eraseMono_elem hrun hmt
  rw [ctx_eraseMono] at hwr hwt
  obtain ⟨hvr, hht⟩ := allocated_isRef hal
  have hwe : Core.Expression.eval s.env.factory σ' (elemPutT (eraseMono Γ t) (apiVar heapVar)
      (eraseExpr Γ a) (eraseExpr Γ ie) (eraseExpr Γ v)) = some h' :=
    ApiTo.elemPut (isGround_of_isOfTy hwt) (.var rfl (LExpr.denoteEval_fvar hs.heap hht.1))
      (.var rfl ((eval_offHeap he hs.offHeap).trans hva'))
      (.var rfl ((eval_offHeap hie hs.offHeap).trans hiv'))
      (.var rfl ((eval_offHeap hve hs.offHeap).trans hwv')) _ hwr
  have hh't := writeElem_isHeap hwt hwr
  have h₄ : EvalCmdE Core.Expression s.env.factory σ' (.set (ident heapVar) (.det (elemPutT
      (eraseMono Γ t) (apiVar heapVar) (eraseExpr Γ a) (eraseExpr Γ ie) (eraseExpr Γ v)))
      (MetaData.toCore md)) (bind σ' (ident heapVar) h') [] :=
    set_runs hwf hwe hs.heap hht hh't
  let ρ : Imperative.Env Core.Expression := s.env
  have hao : a.timePure = true := hoff.timePure id _ (by simp [IRCmd.exprs])
  have hio : ie.timePure = true := hoff.timePure id _ (by simp [IRCmd.exprs])
  have hib : (IRCmd.cmd (.assert "index-out-of-range" (inBoundsT a ie) md)).exprs.all
      (·.timePure) = true := by
    simp [IRCmd.exprs, inBoundsT, andT, intLeT, intLtT, intLitT, lengthT, apiCall, LExpr.mkApp,
      LocExpr.timePure, timePure_boolAndOp, hao, hio]
  have hhn : σ' heapIdent ≠ none := heapIdent_ne_none hs.heap
  have r₂ : RunsNormally (Program.unordered Γ').ctx ⟨{ ρ with store := σ' }, hp, s.exn, T⟩
      [.cmd (.assume (elemLabel t) trueT md)] ⟨{ ρ with store := σ' }, hp, s.exn, T⟩
      [.assume
        { factory := s.env.factory, store := σ', label := elemLabel t,
          expr := eraseExpr (Program.unordered Γ').ctx trueT,
          metadata := MetaData.toCore md }] :=
    .cons (evs' := []) (EvalIRCmd.base (Γ := (Program.unordered Γ').ctx)
      (s := ⟨{ ρ with store := σ' }, hp, s.exn, T⟩) (c := .assume (elemLabel t) trueT md)
      .eval_assume (fun _ _ h1 h2 => absurd h1 h2) (fun _ _ _ h => nomatch h)
      (by simp [eraseCmd, eraseExpr_trueT, Imperative.Cmd.readsHeap, HasFvars.getFvars])
      (.inr hhn)) rfl .nil
  have hnA : ∀ y ∈ LocExpr.fvs a, ∀ z, y ≠ oldIdent z := fun y hy =>
    ne_oldIdent_of_noOld (hoff.oldExprs (by simp [ReadsOK]) a (by simp [IRCmd.exprs]) y hy)
  have hnI : ∀ y ∈ LocExpr.fvs ie, ∀ z, y ≠ oldIdent z := fun y hy =>
    ne_oldIdent_of_noOld (hoff.oldExprs (by simp [ReadsOK]) ie (by simp [IRCmd.exprs]) y hy)
  obtain ⟨σ₄, hσ₄, r₄⟩ := assert_noOld (Γ := (Program.unordered Γ').ctx)
    (ρ := { ρ with store := σ' }) (hp := hp) (ex := s.exn) (T := T) hs.heap
    (l := "index-out-of-range") (e := inBoundsT a ie) (md := md) (by
      rw [hce']
      refine erase_noOld (run_sfReadsNoOld hrun) (by simpa [IRCmd.exprs] using hib) fun y hy => ?_
      rcases fvs_inBoundsT hy with h | h
      · exact hnA y h
      · exact hnI y h)
  have hnV : ∀ y ∈ LocExpr.fvs v, ∀ z, y ≠ oldIdent z := fun y hy =>
    ne_oldIdent_of_noOld (hoff.oldExprs (by simp [ReadsOK]) v (by simp [IRCmd.exprs]) y hy)
  obtain ⟨ev₆, r₆, tc⟩ := valChecks_sim (Γ₁ := (Program.unordered Γ).ctx)
    (Γ' := (Program.unordered Γ').ctx) (hce'.trans hce.symm) (vars' := vars')
    (ρ := { ρ with store := σ' }) (hp := hp) (ex := s.exn) (T := T) hs.offHeap hs.heap hn
    (checkOf Γ true (mangle t) v md) fun c hc => by
      obtain ⟨l, e, m, rfl, h1⟩ := elemChecks_fvars (run_sfReadsOK hrun)
        (run_constraintsClosed hrun) hce hve (hoff.timePure id _ (by simp [IRCmd.exprs])) c hc
      obtain ⟨l', e', m', h', h2⟩ := elemChecks_noOld (run_sfReadsNoOld hrun)
        (run_constraintsClosed hrun) hce hnV (hoff.timePure id _ (by simp [IRCmd.exprs])) _ hc
      cases h'
      exact ⟨l, e, m, rfl, h1, h2⟩
  obtain ⟨ev₇, r₇, t₇⟩ := set_checked_runs (Γ := (Program.unordered Γ').ctx)
    (ρ := { ρ with store := σ' }) (hp := hp) (ex := s.exn) (vars := vars')
    (e := elemPutT (eraseMono Γ t) (mkFvar heapVar) a ie v) rfl
    (by rw [hce', eraseExpr_elemPutT (hS := run_sfNamesPlain hrun) hH hR hI ht]; exact h₄)
    (bind_safe (safeRef_of_isOfTy hh't (by decide) (by decide) (by decide))) hhn
    (heapIdent_ne_none (h := h') (by simp [bind]))
  have run := r₂.append (r₄.append (r₆.append r₇))
  have hb : ∀ c ∈ [IRCmd.cmd (.assume (elemLabel t) trueT md)] ++
      ([IRCmd.cmd (.assert "index-out-of-range" (inBoundsT a ie) md)] ++
      (((checkOf Γ true (mangle t) v md).map IRCmd.cmd).flatMap
        (checkedCmd (Program.unordered Γ').ctx vars') ++
      checkedCmd (Program.unordered Γ').ctx vars' (setTo heapVar (elemPutT (eraseMono Γ t)
        (mkFvar heapVar) a ie v) md))),
      ∃ b, c = .cmd b := by
    intro c hc
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with rfl | rfl | hc | hc
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · obtain ⟨c', hc', hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp hc'
      exact checkedCmd_allBase (.inl ⟨_, rfl⟩) c hc
    · exact checkedCmd_allBase (.inl ⟨_, rfl⟩) c hc
  obtain ⟨-, hkt⟩ := runsNormally_keepsTy run hb
  have hlab : Core.Expression.eval s.env.factory σ'
      (eraseExpr (Program.unordered Γ').ctx trueT) =
      some (HasBool.ttVal (P := Core.Expression) s.env.factory) := by
    rw [hce', eraseExpr_trueT]; exact Lambda.LExpr.denoteEval_boolConst
  have hcq : checkOf (Program.unordered Γ).ctx = checkOf Γ := checkOf_congr rfl rfl
  refine ⟨_, [], _, _, [], ?_, run, ?_,
    hs.after (s₁ := ⟨s.env, h', s.exn, s.times⟩) rfl rfl rfl (fun y hy => ?_) (by simp [bind])
      (fun p _ u t hu ht => hkt _ u t hu ht) (fun o ho => ?_), .nil, .nil⟩
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append,
      List.cons_append, List.nil_append]
    rfl
  · have sv : Event.SameValue (fun _ => True)
        (.assert
          { factory := s.env.factory, store := heapStore s.env.store s.heap,
            label := "index-out-of-range",
            expr := eraseExpr (Program.unordered Γ).ctx (inBoundsT a ie),
            metadata := MetaData.toCore md })
        (.assert
          { factory := s.env.factory, store := σ₄, label := "index-out-of-range",
            expr := eraseExpr (Program.unordered Γ').ctx (inBoundsT a ie),
            metadata := MetaData.toCore md }) :=
      ⟨rfl, rfl, trivial, rfl, by rw [hce, hce'], by
        refine hσ₄.trans ?_
        rw [hce, hce']; exact eval_heapStore hs.offHeap hs.heap hn (inBoundsT_offHeap
            (run_sfReadsOK hrun) he hie
          (hoff.timePure id _ (by simp [IRCmd.exprs]))
          (hoff.timePure id _ (by simp [IRCmd.exprs])))⟩
    rw [hcq]
    simpa [boundsEvents, List.flatMap_append] using
      HTrace.assume hlab (.keep sv (tc.append t₇))
  · simp only [bind, ne_heapVar hy, ↓reduceIte]
    exact hs.offHeap y hy
  · have hka := hha.elemWriteKeepsAllocated (eraseMono Γ t) (by rwa [ctx_elemTys]) s.heap r i w
      h' o hht hvr hit hwt ho hwr
    simp only [apiHolds, apiEval] at hka ⊢
    rw [hka]

/-! ## The lowered local commands simulate the input's -/

/-- A local command `c₀` of the input whose checked form starts with the command `c` that the
relation runs, followed by its checks `tail`, both naming no variable with the prefix `$heap`,
is simulated by its lowering `cs` for the variables `rv` with safety facts, each lowered command
with its checks for the output's constrained variables `vars'`. The lowering's checked commands
are a prefix `pre`, then `tail`, then a suffix `post`; `pre` runs from a state related to the
input's, whose temporaries `ts` have the prefix `$heap` and include those of `c₀` and each of
whose variables `rv` lists, at the first type `rv` gives it, one with a safety fact
(`hasSafeT`), holds a value of that type, in a factory that is a lawful model of the heap API,
and reaches a state related to the input's after `c`, with the input's events up to inserted
assertions and assumptions that hold. `post` is empty or the assumption that the value a
nondeterministic `init` or `set` chose is safe (`assumeSafe`): `checkedCmd` puts the constraint
check of the variable right after the command, so the assumption comes after the input's checks.
It runs from the state `pre` reaches, keeps it, and emits assumptions that hold. The relation
runs both programs as the part it reads (`Program.ctx`).

The input's state is one the relation reaches: its heap `s.heap` is a heap, closed (`HeapClosed`);
its store holds safe values (`StoreSafe`) and does not bind `$heap`, so that a command that reads
a field reads the heap the output's store binds to `$heap`, and the events of checks that read the
heap and of bounds checks, over the input's store with `$heap` bound to the heap (`heapStore`),
have the values of the output's. An element read assigns the value read, which the output's
assignment requires to be safe, as closedness gives it; a nondeterministic `set` may keep the
variable's value, which the inserted assumption then requires to be safe, as the store gives it;
and the inserted assumption evaluates `Heap.allocated` on the heap. The relation has no step for
the `opaque` command, so this says nothing about one. -/
theorem lowered_simulates {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {vars vars' : List (String × String)} (hv : VarsAgree vars' vars)
    {ts : List (String × LMonoTy)} (hpfx : ∀ p ∈ ts, pfx.isPrefixOf p.1)
    {c₀ c : IRCmd} {tail cs : List IRCmd} (hk : LocalCmd c₀) (hoff : CmdOff Γ c₀)
    (hcoff : CmdOff Γ c)
    {rv : List (String × LMonoTy)} (hcs : lowerCmd Γ rv c₀ = .ok cs)
    (hck : checkedCmd (Program.unordered Γ).ctx vars c₀ = c :: tail)
    (htc : ∀ p ∈ temps Γ c₀, p ∈ ts)
    {s s₁ s' : CState} {evs : Trace Core.Expression}
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs)
    (hwf : WellFormedSemanticEvalVar (P := Core.Expression) s.env.factory)
    (hha : HeapApiModel (Program.unordered Γ).ctx s.env.factory)
    (hrv : ∀ y t, rv.lookup y = some t → hasSafeT t = true ∧
      ∀ v, s.env.store (ident y) = some v → IsOfTy s.env.factory v t)
    (hhp : IsOfTy s.env.factory s.heap heapTy)
    (hcl : HeapClosed (Program.unordered Γ).ctx s.env.factory s.heap)
    (hss : StoreSafe s.env.factory s.heap s.env.store)
    (hn : s.env.store (ident heapVar) = none)
    (hs : StateRel Γ ts s s') :
    s₁.exn = s.exn ∧ ∃ pre post s₁' evs' evp,
      cs.flatMap (checkedCmd (Program.unordered Γ').ctx vars') = pre ++ tail ++ post ∧
      RunsNormally (Program.unordered Γ').ctx s' pre s₁' evs' ∧
      HTrace evs evs' ∧ StateRel Γ ts s₁ s₁' ∧
      RunsNormally (Program.unordered Γ').ctx s₁' post s₁' evp ∧
      HTrace [] evp := by
  obtain ⟨⟨σ', f'⟩, hp, e', T⟩ := s'
  obtain rfl : f' = s.env.factory := hs.factory
  obtain rfl : e' = s.exn := hs.exn
  cases c₀ with
  | cmd b =>
    rcases lowerCmd_cmd_cases hcs with ⟨o, r, e, md, rfl⟩ | ⟨x, m, o, r, ty, md, rfl⟩ |
      ⟨hnw, -, rfl⟩
    · exact hk.elim
    · exact read_case hrun hv hpfx hoff hcs hck h hn hs
    · exact cmd_case hrun hv hpfx hoff hnw hck h hha hrv hss hhp hn hs
  | cast x t e m md =>
    cases hcs
    exact cast_case hrun hv hpfx hoff hcoff hck h hn hs
  | instanceOf x e t md =>
    cases hcs
    exact instanceOf_case hrun hv hpfx hoff hcoff hck h hn hs
  | new | call | virtualCall | throw | newArray => exact hk.elim
  | readElem x a ie ety md => exact readElem_case hrun hv hoff hcs hck h hwf hha hcl hn hs
  | writeElem a ie v ety md => exact writeElem_case hrun hoff hcs hck h hwf hha hn hs
  | arrayLength x a md => exact arrayLength_case hrun hv hoff hcs hck h hwf hs
  | instanceOfComponent => cases hcs
  | «opaque» =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hck
    cases h
  | snapshot l md =>
    cases hcs
    exact snapshot_case hck h hn hs

end -- public section

end Cortex.HeapExplicit
