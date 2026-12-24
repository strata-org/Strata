/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsMain
public import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsInj
import Strata.Util.ListUtilsProps
import Strata.Languages.Cortex.HeapProps
import Strata.Util.ListUtilsProps
import all Init.Data.String.TakeDrop
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.SafeRefsProps
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicit
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitProps
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitSim
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitNew
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsProc
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsRel
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsStep
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsEvents
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsCall
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsEntry
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsCallSim
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsAbstract
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsCmd
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsFrame
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsSteps
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsBody
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsFrameOK
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsRun
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsMain
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsInj

/-! # The initial environment of the output

The output's initial environment is well formed for the output's gate and the lowered entry
frame.

## Key results

- `output_initWF`: the output's initial environment is well formed.
- `checkHandlers_iff`, `checkHandlers_lowered`, `lowered_used`, `lowered_declared`.
-/

namespace Cortex.HeapExplicit

open Imperative Lambda Strata.Logic Cortex.Sem

public section

/-- A loop whose body never stops early ends normally exactly when every step does. -/
private theorem forIn_ok' {α ε : Type} (s : α → PUnit → Except ε (ForInStep PUnit))
    (hs : ∀ a u b, s a u ≠ .ok (.done b)) :
    ∀ l : List α, (forIn l PUnit.unit s) = .ok PUnit.unit ↔ ∀ a ∈ l, s a PUnit.unit = .ok (.yield PUnit.unit)
  | [] => by simp [forIn, pure, Except.pure]
  | a :: l => by
    have ih := forIn_ok' s hs l
    simp only [List.forIn_cons, List.forall_mem_cons]
    cases h : s a PUnit.unit with
    | error e => simp [Bind.bind, Except.bind]
    | ok r =>
      cases r with
      | done b => exact absurd h (hs a _ b)
      | yield b => simp [Bind.bind, Except.bind, ih]

/-- The checks of a handler table: each handler's target and covered blocks are blocks, and
its caught type is a composite. -/
theorem checkHandlers_iff (p : UnorderedProgram) (b : Body) :
    b.checkHandlers p = .ok () ↔ ∀ h ∈ b.handlers, b.cfg.labels.contains h.target ∧
      (∀ l ∈ h.covered, b.cfg.labels.contains l) ∧
      ∀ t, h.catchType = some t → (p.findComposite? t).isSome := by
  unfold Body.checkHandlers
  simp only [bind_pure_unit]
  have hcov : ∀ (ls : List Label), (forIn ls PUnit.unit fun l (_ : PUnit) =>
      if (Imperative.CFG.labels b.cfg).contains l = true then
        (pure (ForInStep.yield PUnit.unit) : Except String (ForInStep PUnit))
      else do
        throw (toString "exception handler covers unknown block '" ++ toString l ++ toString "'")
        pure (ForInStep.yield PUnit.unit)) = .ok PUnit.unit ↔
      ∀ l ∈ ls, (Imperative.CFG.labels b.cfg).contains l = true := by
    intro ls
    rw [forIn_ok']
    · refine forall₂_congr fun l _ => ?_
      split <;> simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
    · intro l u b
      split <;> simp [pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
  have hcat : ∀ h : Handler, (match h.catchType with
      | some t =>
        if (p.findComposite? t).isSome = true then
          (pure (ForInStep.yield PUnit.unit) : Except String (ForInStep PUnit))
        else do
          throw (toString "exception handler catches unknown type '" ++ toString t ++ toString "'")
          pure (ForInStep.yield PUnit.unit)
      | _ => pure (ForInStep.yield PUnit.unit)) = .ok (.yield PUnit.unit) ↔
      ∀ t, h.catchType = some t → (p.findComposite? t).isSome = true := by
    intro h
    cases h.catchType with
    | none => simp [pure, Except.pure]
    | some t =>
      by_cases ht : (p.findComposite? t).isSome = true
      · simp [ht, pure, Except.pure]
      · simp [ht, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
  rw [forIn_ok']
  · refine forall₂_congr fun h _ => ?_
    by_cases ht : (Imperative.CFG.labels b.cfg).contains h.target = true
    · simp only [ht, ↓reduceIte, true_and]
      cases hc : forIn h.covered PUnit.unit (fun l (_ : PUnit) =>
          if (Imperative.CFG.labels b.cfg).contains l = true then
            (pure (ForInStep.yield PUnit.unit) : Except String (ForInStep PUnit))
          else do
            throw (toString "exception handler covers unknown block '" ++ toString l ++ toString "'")
            pure (ForInStep.yield PUnit.unit)) with
      | error e =>
        refine ⟨fun h' => by simp [Bind.bind, Except.bind] at h', fun h' => ?_⟩
        rw [(hcov _).mpr h'.1] at hc
        cases hc
      | ok u =>
        have hq1 := (hcov h.covered).mp hc
        simp only [Bind.bind, Except.bind]
        exact ⟨fun h' => ⟨hq1, (hcat h).mp h'⟩, fun h' => (hcat h).mpr h'.2⟩
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, false_and, iff_false]
      simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
  · intro h u b
    split
    · simp only [Bind.bind, Except.bind]
      split
      · simp
      · split
        · split <;> simp [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
        · simp [pure, Except.pure]
    · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]

/-- The blocks of a body are blocks of its lowering. -/
theorem labels_lowered {Γ : UnorderedProgram}
    {refIns refPars : List (Core.Expression.Ident × LMonoTy)}
    {b b' : Body} (hl : lowerBody Γ refIns refPars b = .ok b') :
    ∀ l ∈ b.cfg.labels, l ∈ b'.cfg.labels := by
  intro l hlm
  obtain ⟨blocks, hr, -, -, htl, -⟩ := lowerBody_ok hl
  simp only [CFG.labels, List.mem_map] at hlm ⊢
  obtain ⟨lb, hlb, rfl⟩ := hlm
  obtain ⟨lb', hlb', h1, -⟩ := hr.exists_of_mem_left hlb
  exact ⟨lb', List.mem_of_mem_tail (htl ▸ hlb'), h1⟩

/-- A lowered body has a well-formed handler table when its input has one. -/
theorem checkHandlers_lowered {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {refIns refPars : List (Core.Expression.Ident × LMonoTy)} {b b' : Body}
    (hl : lowerBody Γ refIns refPars b = .ok b')
    (h : b.checkHandlers (Program.unordered Γ).ctx = .ok ()) :
    b'.checkHandlers (Program.unordered Γ').ctx = .ok () := by
  have hc := (run_keeps hrun).1
  have hfc : (Program.unordered Γ').ctx.findComposite? = (Program.unordered Γ).ctx.findComposite? := by
    funext n; simp only [UnorderedProgram.findComposite?, Program.ctx, hc]
  rw [checkHandlers_iff] at h ⊢
  rw [(lowered_entry hl).2.1, hfc]
  intro hd hm
  obtain ⟨h1, h2, h3⟩ := h hd hm
  simp only [List.contains_iff_mem] at h1 h2 ⊢
  exact ⟨labels_lowered hl _ h1, fun l hl' => labels_lowered hl _ (h2 l hl'), h3⟩

/-! ## The procedures of the output -/

/-- A procedure of the input with its body lowered, its contract extended and `$heap` added to
its `modifies` clause is its lowering. -/
theorem lowered_of_ob {Γ : UnorderedProgram} {p : Procedure} {ob : Option Body}
    (hob : p.body.mapM (lowerBody Γ (entryRefInputs Γ p) (refParams Γ p)) = .ok ob) :
    LoweredProc Γ p ((addRefContract Γ { p with body := ob }).addModifies [ident heapVar]) := by
  have hb : ∀ b, p.body = some b → ∃ b', ob = some b' ∧
      lowerBody Γ (entryRefInputs Γ p) (refParams Γ p) b = .ok b' := by
    intro b hpb
    rw [hpb] at hob
    simp only [Option.mapM_some, Functor.map, Except.map] at hob
    split at hob
    · cases hob
    · cases hob; exact ⟨_, rfl, ‹_›⟩
  have hn : p.body = none → ob = none := by
    intro hpb; rw [hpb] at hob; cases hob; rfl
  have habs : ({ p with body := ob } : Procedure).isAbstract = p.isAbstract := by
    cases hpb' : p.body with
    | none => simp [Procedure.isAbstract, hpb', hn hpb']
    | some b =>
      obtain ⟨b', rfl, hl⟩ := hb b hpb'
      obtain ⟨-, -, -, ho, -⟩ := lowerBody_ok hl
      simp [Procedure.isAbstract, hpb', ho]
  unfold addRefContract
  split <;> rename_i he
  · have he' : LowerGlobals.isEntry p = true := he
    exact ⟨rfl, rfl, rfl, rfl, rfl, habs, rfl, by simp [Procedure.addModifies, he'],
      by simp [Procedure.addModifies, he'], hn, hb⟩
  · have he' : LowerGlobals.isEntry p = false := Bool.eq_false_iff.2 he
    exact ⟨rfl, rfl, rfl, rfl, rfl, habs, rfl, by simp [Procedure.addModifies, he']; rfl,
      by simp [Procedure.addModifies, he']; rfl, hn, hb⟩

/-- A procedure of the output is `Heap.new` or the lowering of a procedure of the input. -/
theorem run_procs_mem {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    ∀ p' ∈ Γ'.procedures, p' = heapNew ∨ p' ∈ arrayProcs Γ ∨
      ∃ p ∈ Γ.procedures, LoweredProc Γ p p' := by
  obtain ⟨procs, hm, rfl⟩ := run_ok hrun
  have hr := rel₂_map (fun p => (addRefContract Γ p).addModifies [ident heapVar])
    ((mapM_except_rel₂ _ _ _ hm).imp
    fun {p q} hq => by
      obtain ⟨ob, hob, hq⟩ := (Except.bind_is_ok _ _ _).mp hq
      simp only [pure, Except.pure, Except.ok.injEq] at hq
      exact (⟨ob, hob, hq.symm⟩ : ∃ ob, p.body.mapM (lowerBody Γ (entryRefInputs Γ p)
        (refParams Γ p)) = .ok ob ∧ q = { p with body := ob }))
  intro p' hp'
  rcases List.mem_append.mp hp' with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨p, hp, q, ⟨ob, hob, rfl⟩, rfl⟩ := hr.exists_of_mem_right h
      exact .inr (.inr ⟨p, hp, lowered_of_ob hob⟩)
    · exact .inr (.inl h)
  · exact .inl (List.mem_singleton.mp h)

/-- The procedures the pass adds for arrays have no body. -/
private theorem arrayProcs_body {Γ : UnorderedProgram} {q : Procedure} (hq : q ∈ arrayProcs Γ) :
    q.body = none := by
  unfold arrayProcs at hq
  split at hq <;> simp_all [arrayTypesProc]

/-! ## The variables a lowered body reads -/

/-- The variables the erasure of an application reads are those of the function and of the
arguments. -/
theorem mkApp_hfvs : ∀ (es : List Expr) (g : Expr),
    LocExpr.hfvs (mkApp g es) = LocExpr.hfvs g ++ es.flatMap LocExpr.hfvs
  | [], g => by simp [mkApp]
  | e :: es, g => by
    have hq2 := mkApp_hfvs es (.app Core.coreLoc g e)
    simp only [mkApp, List.foldl_cons] at hq2 ⊢
    rw [hq2]; simp [LocExpr.hfvs]

/-- The predicate of a constrained type of the relation (`semConstrained`) on `e`, the constraints
of `Γ` closed, reads only what `e` reads and `$heap`. -/
theorem semPred_hfvs {Γ : UnorderedProgram} (hclosed : ConstraintsClosed Γ) {n : String}
    {e p : Expr} {b : Bool} (h : pred (semConstrained Γ) n e b = some p) :
    ∀ x ∈ LocExpr.hfvs p, x ∈ LocExpr.hfvs e ∨ x = ident heapVar := by
  intro x hx
  have hheap : x = heapIdent → x = ident heapVar := fun h =>
    h.trans (by simp [heapIdent, ident, heapVar, readHeapVar])
  obtain ⟨a, ha, hxa⟩ := conjoin_hfvs rfl _ h x hx
  obtain ⟨⟨fr, ae⟩, ha', rfl⟩ := List.mem_map.mp ha
  obtain ⟨c, hc, hae⟩ := atomsFuel_mem _ e _ n _ (List.mem_filter.mp ha').1
  simp only at hae
  subst hae
  rcases substFvars_hfvs' _ _ (timePure_semConstrained hclosed hc) x hxa
    with ⟨hm, hl⟩ | ⟨q, hq, hx'⟩
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    have hcl : x ∈ LocExpr.hfvs c₀.constraint → x.name = c₀.binder.name ∨ x = heapIdent :=
      fun h => (hclosed c₀ hc₀).1 x (LocExpr.hfvs_noReads_sub _ _ _ _ h)
    rcases hl with hl | hl
    · exact .inr (hheap hl)
    split at hm
    · rename_i hk
      rcases hfvs_classAlloc _ _ _ _ hm with h | h | h
      · rcases hcl h with h' | h'
        · simp [hk, List.lookup, h'] at hl
        · exact .inr (hheap h')
      · exact .inr h
      · simp [hk, List.lookup, h] at hl
    · rename_i hk
      rcases hcl hm with h' | h'
      · simp [hk, List.lookup, h'] at hl
      · exact .inr (hheap h')
  · simp only [List.mem_singleton] at hq
    subst hq
    exact .inl hx'

/-- The variables a command reads or updates, as `Body.used` collects them. -/
@[expose] def cmdReads (c : IRCmd) : List Core.Expression.Ident :=
  c.usedVars ++ c.updated

/-- The variables the erasure of an application reads are those of the function and of the
arguments. -/
theorem lmkApp_hfvs (m : Core.ExpressionMetadata) : ∀ (es : List Expr) (g : Expr),
    LocExpr.hfvs (LExpr.mkApp m g es) = LocExpr.hfvs g ++ es.flatMap LocExpr.hfvs
  | [], g => by simp [LExpr.mkApp]
  | e :: es, g => by simp [LExpr.mkApp, lmkApp_hfvs m es, LocExpr.hfvs]

/-- The variables the erasure of an API call reads are those of its arguments. -/
theorem apiCall_hfvs {n : String} {args : List LMonoTy} {res : LMonoTy} {es : List Expr} :
    LocExpr.hfvs (apiCall n args res es) = es.flatMap LocExpr.hfvs := by
  simp [apiCall, lmkApp_hfvs, LocExpr.hfvs]

/-- The operators of `and` and `or` read no variable. -/
private theorem hfvs_andOrOp :
    LocExpr.hfvs ((Lambda.boolAndFunc (T := Core.CoreLParams)).opExprL (L := Location)) = [] ∧
      LocExpr.hfvs ((Lambda.boolOrFunc (T := Core.CoreLParams)).opExprL (L := Location)) = [] :=
  ⟨rfl, rfl⟩

/-- The variables the erasure of the safety fact of `e` in `h` reads are those of `h` and of
`e`. -/
theorem safeT_hfvs {t : LMonoTy} {h e : Expr} {z : Core.Expression.Ident}
    (hz : z ∈ LocExpr.hfvs (safeT t h e)) : z ∈ LocExpr.hfvs h ∨ z ∈ LocExpr.hfvs e := by
  unfold safeT at hz
  split at hz <;> simp [orT, isNullT, allocatedT, nullableValueT, lmkApp_hfvs, apiCall_hfvs,
    hfvs_andOrOp.2] at hz <;> grind

/-- The value a list of initializers gives a field is one of its values. -/
private theorem lookup_mem_snd {a : FieldRef} {b : Expr} :
    ∀ {l : List (FieldRef × Expr)}, l.lookup a = some b → b ∈ l.map Prod.snd
  | [], h => nomatch h
  | (a', b') :: l, h => by
    simp only [List.lookup] at h
    split at h
    · cases h
      exact .head _
    · exact .tail _ (lookup_mem_snd h)

/-- The reads of a command without a time binder satisfy `P` when the variables the erasures of its
expressions read and the variables it updates do. -/
private theorem reads_of {y : IRCmd} {P : Core.Expression.Ident → Prop}
    (he : ∀ e ∈ y.exprs, ∀ z ∈ LocExpr.hfvs e, P z) (hu : ∀ z ∈ y.updated, P z)
    (ho : ∀ e ∈ y.exprs, e.timePure = true) : ∀ z ∈ cmdReads y, P z := by
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · unfold IRCmd.usedVars at hz
    split at hz <;> obtain ⟨e, he', hz⟩ := List.mem_flatMap.mp hz
    all_goals first
      | exact he e he' z hz
      | exact he e he' z (LocExpr.fvs_sub_hfvs e z (ho e he') hz)
  · exact hu z hz

/-- The checks of the constraint of `e` read what `e` reads and `$heap`, its constraints
closed. -/
private theorem checkOf_reads {Γ : UnorderedProgram} (hclosed : ConstraintsClosed Γ) {a : Bool}
    {n : String} {e : Expr} {md : MD} {P : Core.Expression.Ident → Prop}
    (he : ∀ z ∈ LocExpr.hfvs e, P z) (heo : e.timePure = true) (hh : P (ident heapVar)) :
    ∀ y ∈ (checkOf Γ a n e md).map IRCmd.cmd, ∀ z ∈ cmdReads y, P z := by
  intro y hy
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
  unfold checkOf at hc
  split at hc
  · cases hc
  · rename_i q hq
    have hq' : ∀ z ∈ LocExpr.hfvs q, P z := fun z hz =>
      (semPred_hfvs hclosed hq z hz).elim (he z) fun h => h ▸ hh
    have hqo := pred_timePure (fun c hc => timePure_semConstrained hclosed hc) hq heo
    split at hc <;> obtain rfl := List.mem_singleton.mp hc <;>
      exact reads_of (by simpa [IRCmd.exprs] using hq') (by simp [IRCmd.updated])
        (by simpa [IRCmd.exprs] using hqo)

/-- The safety fact of `e` in `h` reads what `h` and `e` read. -/
private theorem safe_reads {t : LMonoTy} {h e : Expr} {P : Core.Expression.Ident → Prop}
    (hh : ∀ z ∈ LocExpr.hfvs h, P z) (he : ∀ z ∈ LocExpr.hfvs e, P z) :
    ∀ z ∈ LocExpr.hfvs (safeT t h e), P z :=
  fun z hz => (safeT_hfvs hz).elim (hh z) (he z)

set_option hygiene false in
/-- Closes the goals that a variable of an expression or command the lowering builds satisfies
`P`, from the hypotheses `hPh`, `hP0`, `hPu`, `hPd` and `hPt` of `lowered_reads_of`. -/
local macro "fv_close" : tactic => `(tactic| (
  try simp only [readT, writeT, elemAtT, elemPutT, selectT, updateT, lengthT, inBoundsT, andT,
    intLeT, intLtT, intLitT, trueT, closedT, nonNegT, elemsField, fieldConst, tagConst, arrayTagT,
    apiCall_hfvs, mkApp_hfvs, lmkApp_hfvs, mkFvar, LocExpr.hfvs, Location.hfvs, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.mem_append, or_imp, forall_and,
    hfvs_andOrOp.1, hfvs_andOrOp.2, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, false_implies, implies_true, and_true, true_and, IRCmd.exprs,
    IRCmd.updated, setTo, Location.exprs, Location.assigned, Cortex.noReads_apply, List.map_nil]
  all_goals (repeat' apply And.intro)
  all_goals first
    | exact hPh
    | exact hP0 _ List.mem_cons_self
    | exact hP0 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    | exact hP0 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    | exact hPu x (List.mem_singleton_self _)
    | exact hE
    | trivial))

set_option hygiene false in
/-- Closes the goals that an expression of a command the lowering builds has no time binder,
from the hypothesis `hO1` of `lowered_reads_of` and, for a field value, `hEo`. -/
local macro "of_close" : tactic => `(tactic| (
  try simp only [IRCmd.exprs, Location.exprs, setTo, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.mem_append, or_imp, forall_and, false_implies, implies_true,
    and_true, true_and]
  all_goals (repeat' apply And.intro)
  all_goals first
    | simp [readT, writeT, elemAtT, elemPutT, selectT, updateT, lengthT, inBoundsT, andT, intLeT,
        intLtT, intLitT, trueT, closedT, nonNegT, elemsField, fieldConst, tagConst, arrayTagT,
        apiCall, LExpr.mkApp, mkFvar, LocExpr.timePure, Location.timePure, timePure_boolAndOp,
        hO1]; done
    | simp [readT, writeT, elemAtT, elemPutT, selectT, updateT, lengthT, inBoundsT, andT, intLeT,
        intLtT, intLitT, trueT, closedT, nonNegT, elemsField, fieldConst, tagConst, arrayTagT,
        apiCall, LExpr.mkApp, mkFvar, LocExpr.timePure, Location.timePure, timePure_boolAndOp,
        hO1, hEo]))

/-- A lowered command reads what its command reads or declares, `$heap`, or temporaries: the
reads of the lowering satisfy every `P` that these satisfy. -/
private theorem lowered_reads_of {Γ : UnorderedProgram} (hclosed : ConstraintsClosed Γ)
    {rv : List (String × LMonoTy)} {c₀ : IRCmd} {l : List IRCmd} (h : lowerCmd Γ rv c₀ = .ok l)
    {P : Core.Expression.Ident → Prop} (hP0 : ∀ e ∈ c₀.exprs, ∀ z ∈ LocExpr.hfvs e, P z)
    (hPu : ∀ z ∈ c₀.updated, P z) (hPd : ∀ z ∈ c₀.declared, P z) (hPh : P (ident heapVar))
    (hPt : ∀ q ∈ temps Γ c₀, P (ident q.1)) (hO0 : ∀ e ∈ c₀.exprs, e.timePure = true) :
    ∀ y ∈ l, ∀ z ∈ cmdReads y, P z := by
  intro y hy
  rcases lower_shape h with ⟨b, rfl, rfl⟩ | ⟨x, m, o, r, ty, md, d, rfl, -, rfl⟩ |
    ⟨o, r, e, md, d, rfl, -, rfl⟩ | ⟨x, k, inits, md, tl, rfl, -⟩ | ⟨x, a, i, m, md, rfl, rfl⟩ |
    ⟨a, i, v, m, md, rfl, rfl⟩ | ⟨x, a, md, rfl, rfl⟩ | ⟨x, m, n, md, rfl, rfl⟩ | ⟨rfl, -⟩
  all_goals have hO1 := hO0
  all_goals try simp only [IRCmd.exprs, Location.exprs, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at hO1
  · rcases List.mem_cons.mp hy with rfl | hy
    · exact reads_of hP0 hPu hO0
    · have hx : ∀ t (x : Core.Expression.Ident) md, P x → y = assumeSafe t x md →
          ∀ z ∈ cmdReads y, P z := by
        rintro t x md hE rfl
        refine reads_of ?_ (by simp [assumeSafe, IRCmd.updated]) ?_
        all_goals simp only [assumeSafe, entryAllocatedT, IRCmd.exprs, List.mem_singleton,
          forall_eq]
        · exact safe_reads (by fv_close) (by fv_close)
        · exact safeT_timePure rfl rfl
      cases b with
      | init x ty e md' =>
        cases e <;> simp only [nondetAssume] at hy
        · cases hy
        · split at hy
          · split at hy
            · cases hy
            · exact hx _ x md' (hPd x (by simp [IRCmd.declared])) (List.mem_singleton.mp hy)
          · cases hy
      | set x e md' =>
        cases x <;> cases e <;> simp only [nondetAssume, List.not_mem_nil] at hy
        split at hy
        · exact hx _ _ md' (hPu _ (by simp [IRCmd.updated, Location.assigned]))
            (List.mem_singleton.mp hy)
        · cases hy
      | _ => simp only [nondetAssume] at hy; cases hy
  · -- a field read
    obtain rfl := List.mem_singleton.mp hy
    exact reads_of (fun e he => hP0 e (by simpa [IRCmd.exprs, Location.exprs] using he))
      (fun z hz => hPu z (by simpa [IRCmd.updated, Location.assigned] using hz))
      (fun e he => hO0 e (by simpa [IRCmd.exprs, Location.exprs] using he))
  · -- a field write
    simp only [writeCmds, writeSet, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact checkOf_reads hclosed (hP0 e (by simp [IRCmd.exprs, Location.exprs]))
        (hO0 e (by simp [IRCmd.exprs, Location.exprs])) hPh y hy
    · exact reads_of (by fv_close) (by fv_close) (by of_close)
  · -- an allocation
    obtain ⟨wss, hw, rfl⟩ := lowerCmd_new h
    simp only [List.mem_append, List.mem_cons] at hy
    rcases hy with hy | rfl | hy
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
      obtain ⟨⟨r, d⟩, -, hb⟩ := List.mem_flatMap.mp hb
      cases he : inits.lookup r with
      | none => simp [he] at hb
      | some e =>
        simp only [he] at hb
        exact checkOf_reads hclosed (hP0 e (lookup_mem_snd he)) (hO0 e (lookup_mem_snd he)) hPh _
          (List.mem_map.mpr ⟨b, hb, rfl⟩)
    · exact reads_of (by fv_close) (by fv_close) (by of_close)
    · obtain ⟨ws, hws, hy⟩ := List.mem_flatten.mp hy
      obtain ⟨rd, -, e, he, rfl⟩ := hw.exists_of_mem_right hws
      obtain rfl := List.mem_singleton.mp hy
      have hE := hP0 e (lookup_mem_snd he)
      have hEo := hO0 e (lookup_mem_snd he)
      rw [writeSet]
      exact reads_of (by fv_close) (by fv_close) (by of_close)
  · -- an element read
    simp only [readElemCmds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with ((rfl | rfl) | hy) | rfl
    · exact reads_of (by fv_close) (by fv_close) (by of_close)
    · exact reads_of (by fv_close) (by fv_close) (by of_close)
    · split at hy <;> simp only [List.mem_singleton, List.not_mem_nil] at hy
      subst hy
      refine reads_of ?_ (by simp [IRCmd.updated]) ?_
      all_goals simp only [IRCmd.exprs, List.mem_singleton, forall_eq]
      · exact safe_reads (by fv_close) (by fv_close)
      · exact safeT_timePure (by of_close) (by of_close)
    · exact reads_of (by fv_close) (by fv_close) (by of_close)
  · -- an element write
    simp only [writeElemCmds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with ((rfl | rfl) | hy) | rfl
    · exact reads_of (by fv_close) (by fv_close) (by of_close)
    · exact reads_of (by fv_close) (by fv_close) (by of_close)
    · exact checkOf_reads hclosed (hP0 v (by simp [IRCmd.exprs])) (hO0 v (by simp [IRCmd.exprs]))
        hPh y hy
    · exact reads_of (by fv_close) (by fv_close) (by of_close)
  · -- a length read
    obtain rfl := List.mem_singleton.mp hy
    exact reads_of (by fv_close) (by fv_close) (by of_close)
  · -- an array allocation
    have hE : P (ident lenVar) := hPt (lenVar, .int) (by simp [temps])
    simp only [newArrayCmds, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;>
      exact reads_of (by fv_close) (by fv_close) (by of_close)
  · -- a command kept
    obtain rfl := List.mem_singleton.mp hy
    exact reads_of hP0 hPu hO0

/-- A lowered command, without a time binder unless it is a check, reads what its command reads or
declares, `$heap`, or temporaries. -/
theorem lowered_reads {Γ : UnorderedProgram} (hclosed : ConstraintsClosed Γ)
    {rv : List (String × LMonoTy)} {c₀ : IRCmd} {l : List IRCmd} (h : lowerCmd Γ rv c₀ = .ok l)
    (ho' : ¬ IsCheck c₀ → ∀ e ∈ c₀.exprs, e.timePure = true) :
    ∀ y ∈ l, ∀ z ∈ cmdReads y, z ∈ cmdReads c₀ ∨ z ∈ c₀.declared ∨ z = ident heapVar ∨
      ∃ q ∈ temps Γ c₀, z = ident q.1 := by
  by_cases hc : IsCheck c₀
  · match c₀, hc, h with
    | .cmd (.assert ..), _, h | .cmd (.check ..), _, h | .cmd (.assume ..), _, h
    | .cmd (.cover ..), _, h =>
      simp only [lowerCmd, nondetAssume, Except.ok.injEq] at h
      subst h
      intro y hy z hz
      exact .inl (List.mem_singleton.mp hy ▸ hz)
  have ho := ho' hc
  exact lowered_reads_of hclosed h
    (fun e he z hz => (LocExpr.hfvs_sub e z (ho e he) hz).elim
      (fun h => .inl (List.mem_append_left _ (IRCmd.fvs_mem_usedVars he (fun _ => ho e he) h)))
      fun h => .inr (.inr (.inl h)))
    (fun _ hz => .inl (List.mem_append_right _ hz)) (fun _ hz => .inr (.inl hz))
    (.inr (.inr (.inl rfl))) (fun q hq => .inr (.inr (.inr ⟨q, hq, rfl⟩))) ho

/-- The variables a lowered body declares: those its input declares, and the temporaries. -/
theorem lowered_declared {Γ : UnorderedProgram}
    {refIns refPars : List (Core.Expression.Ident × LMonoTy)}
    {b b' : Body} (hl : lowerBody Γ refIns refPars b = .ok b') :
    ∀ x ∈ b'.declared, x ∈ b.declared ∨ ∃ q ∈ bodyTemps Γ b, x = ident q.1 := by
  obtain ⟨blocks, hb', hR⟩ := lowered_blocks hl
  intro x hx
  rw [hb'] at hx
  simp only [Body.declared, List.flatMap_cons, List.mem_append, List.mem_flatMap] at hx
  rcases hx with ⟨c, hc, hx⟩ | ⟨lb', hlb', c, hc, hx⟩
  · simp only [entryDecls, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨y, -, rfl⟩ | ⟨q, hq, rfl⟩
    · simp [assumeSafe, IRCmd.declared] at hx
    · simp only [IRCmd.declared, List.mem_singleton] at hx
      exact .inr ⟨q, hq, hx⟩
  · obtain ⟨lb, hlb, -, css, hcss, he⟩ := hR.exists_of_mem_right hlb'
    rw [he] at hc
    obtain ⟨cs, hcs, hc⟩ := List.mem_flatten.mp hc
    obtain ⟨c₀, hc₀, hlow⟩ := hcss.exists_of_mem_right hcs
    refine .inl (List.mem_flatMap.mpr ⟨lb, hlb, List.mem_flatMap.mpr ⟨c₀, hc₀, ?_⟩⟩)
    match c, hx with
    | .cmd (.init y t e md), hx =>
      obtain rfl := lowerCmd_init hlow hc
      exact hx

/-- A lowered body declares what its input declares. -/
theorem declared_lowered {Γ : UnorderedProgram}
    {refIns refPars : List (Core.Expression.Ident × LMonoTy)}
    {b b' : Body} (hl : lowerBody Γ refIns refPars b = .ok b') :
    ∀ x ∈ b.declared, x ∈ b'.declared := by
  obtain ⟨blocks, hb', hR⟩ := lowered_blocks hl
  intro x hx
  rw [hb']
  obtain ⟨lb, hlb, c₀, hc₀, hx⟩ : ∃ lb ∈ b.cfg.blocks, ∃ c₀ ∈ lb.2.cmds, x ∈ c₀.declared := by
    simpa [Body.declared, List.mem_flatMap] using hx
  obtain ⟨lb', hlb', -, css, hcss, he⟩ := hR.exists_of_mem_left hlb
  obtain ⟨cs, hcs, hlow⟩ := hcss.exists_of_mem_left hc₀
  match c₀, hx with
  | .cmd (.init y t e md), hx =>
    rw [lowerCmd_cmd _ _ (c := .init y t e md) rfl (fun _ _ _ h => nomatch h)] at hlow
    cases hlow
    simp only [Body.declared, List.flatMap_cons, List.mem_append, List.mem_flatMap]
    refine .inr ⟨lb', hlb', .cmd (.init y t e md), ?_, hx⟩
    rw [he]
    exact List.mem_flatten.mpr ⟨_, hcs, List.mem_cons_self⟩

/-- The variables a lowered body without a time binder outside its checks reads or updates: those
its input reads, updates or declares, `$heap`, the temporaries, and the reference inputs it
assumes safe. -/
theorem lowered_used {Γ : UnorderedProgram} (hclosed : ConstraintsClosed Γ)
    {refIns refPars : List (Core.Expression.Ident × LMonoTy)} {b b' : Body}
    (hl : lowerBody Γ refIns refPars b = .ok b')
    (ho : ∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, ¬ IsCheck c → ∀ e ∈ c.exprs, e.timePure = true) :
    ∀ x ∈ b'.used, x ∈ b.used ∨ x ∈ b.declared ∨ x = ident heapVar ∨
      (∃ q ∈ bodyTemps Γ b, x = ident q.1) ∨ x ∈ refIns.map Prod.fst := by
  obtain ⟨blocks, hb', hR⟩ := lowered_blocks hl
  intro x hx
  rw [hb'] at hx
  obtain ⟨lb', hlb', hx⟩ := List.mem_flatMap.mp hx
  rcases List.mem_cons.mp hlb' with rfl | hlb'
  · rcases List.mem_append.mp hx with hx | hx
    · -- the entry block's commands
      obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp hx
      simp only [entryDecls, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨⟨y, t⟩, hy, rfl⟩ | ⟨q, -, rfl⟩
      · replace hx : x ∈ cmdReads (assumeSafe t y .empty) := hx
        have hr := reads_of (y := assumeSafe t y .empty) (P := fun z => z = y ∨ z = ident heapVar)
          (fun e he z hz => by
            simp only [assumeSafe, entryAllocatedT, IRCmd.exprs, List.mem_singleton] at he
            subst he
            rcases safeT_hfvs hz with hz | hz <;>
              simp only [mkFvar, LocExpr.hfvs, Location.hfvs, List.mem_singleton] at hz <;> subst hz
            · exact .inr rfl
            · exact .inl rfl)
          (by simp [assumeSafe, IRCmd.updated])
          (by simpa [assumeSafe, entryAllocatedT, IRCmd.exprs] using
            safeT_timePure (t := t) (h := mkFvar readHeapVar) (e := mkFvar y.name) rfl rfl) x hx
        rcases hr with rfl | rfl
        · exact .inr (.inr (.inr (.inr (List.mem_map_of_mem (f := Prod.fst) hy))))
        · exact .inr (.inr (.inl rfl))
      · cases hx
    · -- the entry block's jump
      simp [HasBool.tt, LocExpr.hfvs] at hx
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp hx
      replace hx : x ∈ cmdReads c := hx
      -- a lowered block's commands
      obtain ⟨lb, hlb, -, css, hcss, he⟩ := hR.exists_of_mem_right hlb'
      rw [he] at hc
      obtain ⟨cs, hcs, hc⟩ := List.mem_flatten.mp hc
      obtain ⟨c₀, hc₀, hlow⟩ := hcss.exists_of_mem_right hcs
      rcases lowered_reads hclosed hlow (ho lb hlb c₀ hc₀) c hc x hx with h | h | h | ⟨q, hq, rfl⟩
      · exact .inl (List.mem_flatMap.mpr ⟨lb, hlb, List.mem_append_left _
          (List.mem_flatMap.mpr ⟨c₀, hc₀, h⟩)⟩)
      · exact .inr (.inl (List.mem_flatMap.mpr ⟨lb, hlb, List.mem_flatMap.mpr ⟨c₀, hc₀, h⟩⟩))
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl ⟨q, List.mem_eraseDups.mpr (List.mem_flatMap.mpr
          ⟨lb, hlb, List.mem_flatMap.mpr ⟨c₀, hc₀, hq⟩⟩), rfl⟩)))
    · -- a lowered block's transfer
      obtain ⟨lb, hlb, -, css, hcss, he⟩ := hR.exists_of_mem_right hlb'
      rw [he] at hx
      exact .inl (List.mem_flatMap.mpr ⟨lb, hlb, List.mem_append_right _ hx⟩)

/-- A lowered body declares its temporaries. -/
theorem temps_declared {Γ : UnorderedProgram}
    {refIns refPars : List (Core.Expression.Ident × LMonoTy)}
    {b b' : Body} (hl : lowerBody Γ refIns refPars b = .ok b') :
    ∀ q ∈ bodyTemps Γ b, ident q.1 ∈ b'.declared := by
  obtain ⟨blocks, hb', -⟩ := lowered_blocks hl
  intro q hq
  rw [hb']
  refine List.mem_flatMap.mpr ⟨_, List.mem_cons_self, List.mem_flatMap.mpr
    ⟨.cmd (.init (ident q.1) (mono q.2) .nondet .empty), ?_, List.mem_singleton_self _⟩⟩
  simp only [entryDecls, List.mem_append, List.mem_map]
  exact .inr ⟨q, hq, rfl⟩

/-- An initial store for a gate that reserves `$heap` binds no name with that prefix. -/
theorem pfx_unbound {C : UnorderedProgram} {params : Core.Logic.InitEnvWFParams} {st : Frame}
    {ρ : Imperative.Env Core.Expression} (hwf : CortexInitEnvWF C (params.extend [pfx]) st ρ)
    (y : Core.Expression.Ident) (hy : pfx.isPrefixOf y.name) : ρ.store y = none := by
  cases hv : ρ.store y with
  | none => rfl
  | some v =>
    have hyn : y ≠ entryHeapVar := fun he => entryHeapVar_off (he ▸ hy)
    exact absurd (pfx_toList hy) (hwf.reservedFresh y hyn (by simp [hv]) pfx (.head _))

/-- The reference inputs of the entry frame are bound in the initial store. -/
theorem frameRefInputs_bound {Γ : UnorderedProgram} {params : Core.Logic.InitEnvWFParams}
    {st : Frame} {ρ : Imperative.Env Core.Expression}
    (hwf : CortexInitEnvWF (Program.unordered Γ).ctx params st ρ) :
    ∀ x ∈ frameRefInputs Γ st, (ρ.store x.1).isSome := by
  intro x hx
  cases hfp : frameProc Γ st with
  | some p₀ =>
    obtain ⟨hfp₀, hd⟩ : Γ.findProcedure? st.proc = some p₀ ∧
        p₀.inputs.map Prod.fst = st.inputs := by
      simpa [frameProc, Option.filter_eq_some_iff] using hfp
    simp only [frameRefInputs, hfp, Option.map_some, Option.getD_some] at hx
    obtain ⟨v, hv, -⟩ := hwf.entryRefsBound p₀ hfp₀ hd x (by rwa [refInputs_ctx])
    simp [hv]
  | none => simp [frameRefInputs, hfp] at hx

/-- The pass accepts only a program whose field names have no `.`. -/
theorem run_fieldsDotFree {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') : FieldsDotFree Γ := by
  have h := (run_refChecks hrun).2.2.2.1
  intro r d hd
  simp only [UnorderedProgram.findField?, Option.bind_eq_some_iff] at hd
  obtain ⟨c, hc, hd⟩ := hd
  have hcm : c ∈ Γ.composites := by
    simp only [UnorderedProgram.findComposite?] at hc
    exact List.mem_of_find?_eq_some hc
  have hdn := List.find?_some hd
  simp only [beq_iff_eq] at hdn
  simp only [fieldsDotFree, dottedField?, Option.isNone_iff_eq_none, List.findSome?_eq_none_iff,
    Option.map_eq_none_iff, List.find?_eq_none, Bool.not_eq_true] at h
  rw [← hdn]
  have hq4 := h c hcm d (List.mem_of_find?_eq_some hd)
  have h' : ¬ '.' ∈ d.name.toList := by simpa using hq4
  exact h'


/-- **The output's initial environment is well formed** for the output's gate and the lowered
entry frame. -/
theorem output_initWF {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    (hclosed : ConstraintsClosed Γ) (params : Core.Logic.InitEnvWFParams)
    (hheap : ∀ p ∈ params.prefixIdents, ¬ p.toList.isPrefixOf heapVar.toList)
    {st st' : Frame} (hst : lowerFrame Γ st = some st') (hfr : FramePre Γ st)
    {ρ₀ ρ₀' : Imperative.Env Core.Expression} (hρ : heapRinSafe Γ ρ₀ ρ₀')
    (hwf : CortexInitEnvWF (Program.unordered Γ).ctx (params.extend [pfx]) st ρ₀) :
    CortexInitEnvWF (Program.unordered Γ').ctx params st' ρ₀' := by
  obtain ⟨b', hlow, rfl⟩ : ∃ b', lowerBody Γ (frameRefInputs Γ st) (frameRefParams Γ st) st.body =
      .ok b' ∧ st' = { st with body := b' } := by
    simp only [lowerFrame, Option.map_eq_some_iff] at hst
    obtain ⟨b', hb', rfl⟩ := hst
    cases h : lowerBody Γ (frameRefInputs Γ st) (frameRefParams Γ st) st.body with
    | error => simp [h, Except.toOption] at hb'
    | ok b'' => simp only [h, Except.toOption, Option.some.injEq] at hb'; exact ⟨b'', rfl, hb' ▸ rfl⟩
  have hfresh₀ := hfr.1
  have hoff : ∀ x ∈ st.body.used ++ st.body.declared ++ st.body.handlers.map (·.binder),
      ¬ pfx.isPrefixOf x.name := fun x hx => hfresh₀ x (List.mem_append_left _
        (List.mem_append_left _ hx))
  have hinOff : NamesOff st.inputs := fun x hx => hfresh₀ x (List.mem_append_left _
    (List.mem_append_right _ hx))
  obtain ⟨⟨hf', hσ'⟩, hsafe, -⟩ := hρ
  rcases ρ₀' with ⟨σ', f'⟩
  simp only at hf' hσ'
  subst hf' hσ'
  rcases ρ₀ with ⟨σ₀, f⟩
  have hH := entryHeap_spec hwf
  simp only at hH
  generalize hHdef : entryHeap f σ₀ = H at hH
  have hne : ∀ x : Core.Expression.Ident, ¬ pfx.isPrefixOf x.name → x ≠ ident heapVar :=
    fun x hx he => hx (he ▸ pfx_heapVar)
  have hOff : OffHeap σ₀ (σ₀.update (ident heapVar) H) := fun x hx => by
    simp [SemanticStore.update, hne x hx]
  obtain ⟨hc, hk⟩ := run_keeps hrun
  obtain ⟨-, hte, -⟩ := ctx_erase hrun
  -- the procedure of the frame and its lowering
  obtain ⟨p, hfp, hpst⟩ := hfr.2
  have hp := List.mem_of_find?_eq_some hfp
  obtain ⟨pl, hfpl, hlp⟩ := lowered_proc hrun (n := st.proc) hfp
  have hpm := run_procs_mem hrun
  have hfm : fieldMonoTy (Program.unordered Γ').ctx = fieldMonoTy (Program.unordered Γ).ctx := by
    rw [ctx_fieldMonoTy, ctx_fieldMonoTy]
    funext d; simp only [fieldMonoTy, (run_erase hrun).1]
  obtain ⟨procs, -, rfl⟩ := run_ok hrun
  refine
    { toWellFormedSemanticEval := hwf.toWellFormedSemanticEval
      storeWellDefined := fun x v hv => ?_
      refTag := { hwf.refTag with
        arrayTagsNotClass := fun hne => hwf.refTag.arrayTagsNotClass (ne_of_arrayTys hrun hne) }
      heapApi := { hwf.heapApi with
        declared := fun n hn => hwf.heapApi.declared n ((run_heapApiNames hrun n).1 hn)
        elemFrame := fun t ht => hwf.heapApi.elemFrame t ((run_elemTys hrun t).1 ht)
        elemReadWriteSame := fun t ht => hwf.heapApi.elemReadWriteSame t ((run_elemTys hrun t).1 ht)
        elemReadWriteOther := fun t ht =>
          hwf.heapApi.elemReadWriteOther t ((run_elemTys hrun t).1 ht)
        elemWriteOnlyModifies := fun t ht =>
          hwf.heapApi.elemWriteOnlyModifies t ((run_elemTys hrun t).1 ht)
        elemWriteKeepsAllocated := fun t ht =>
          hwf.heapApi.elemWriteKeepsAllocated t ((run_elemTys hrun t).1 ht)
        elemIdsDistinct := fun t ht t' ht' =>
          hwf.heapApi.elemIdsDistinct t ((run_elemTys hrun t).1 ht) t' ((run_elemTys hrun t').1 ht')
        elemFieldIdsDistinct := by
          rw [hfm]
          exact fun t ht => hwf.heapApi.elemFieldIdsDistinct t ((run_elemTys hrun t).1 ht)
        fieldIdsDistinct := by rw [hfm]; exact hwf.heapApi.fieldIdsDistinct
        frame := by rw [hfm]; exact hwf.heapApi.frame
        readWriteSame := by rw [hfm]; exact hwf.heapApi.readWriteSame
        writeOnlyModifies := by rw [hfm]; exact hwf.heapApi.writeOnlyModifies
        writeKeepsAllocated := by rw [hfm]; exact hwf.heapApi.writeKeepsAllocated
        closed := fun h hh hcl => hwf.heapApi.closed h hh
          (heapClosed_congr (by rfl) (by rfl) (fun t => (run_elemTys hrun t).2) hcl) }
      procsWF := fun p' hp' b hb => ?_
      entryHandlers := checkHandlers_lowered hrun hlow hwf.entryHandlers
      entryReadsDefined := ?_
      entryDeclaredUndefined := ?_
      globalsTyped := ?_
      paramsTyped := ?_
      inputsBound := ?_
      entryHeap := ?_
      entryRefsBound := ?_
      reservedFresh := ?_ }
  · -- the store holds only values
    simp only [SemanticStore.update] at hv
    split at hv
    · cases hv; exact LawfulHasVal.valueOfTy_isVal (P := Core.Expression) _ _ _ hH.1
    · exact hwf.storeWellDefined x v hv
  · -- the procedures' bodies
    rcases hpm p' hp' with rfl | hq | ⟨p, hp, hlp⟩
    · simp [heapNew] at hb
    · simp [arrayProcs_body hq] at hb
    · cases hpb : p.body with
      | none => simp [hlp.bodyNone hpb] at hb
      | some bp =>
        obtain ⟨b'', hb'', hlow'⟩ := hlp.bodySome bp hpb
        rw [hb] at hb''
        cases hb''
        obtain ⟨h1, h2, h3⟩ := hwf.procsWF p hp bp hpb
        rw [hlp.inputs, hlp.outputs]
        exact ⟨h1, h2, checkHandlers_lowered hrun hlow' h3⟩
  · -- the entry body reads only defined variables
    intro x hx hnd
    have hsome : (σ₀ x).isSome → ((σ₀.update (ident heapVar) H) x).isSome := fun h => by
      simp only [SemanticStore.update]; split
      · rfl
      · exact h
    simp only at hx hnd ⊢
    rcases lowered_used hclosed hlow (run_progTimePure hrun (List.mem_of_find?_eq_some hfp) _
        hpst) x hx with
      h | h | rfl | ⟨q, hq, rfl⟩ | h
    · exact hsome (hwf.entryReadsDefined x h fun h' => hnd (declared_lowered hlow x h'))
    · exact absurd (declared_lowered hlow x h) hnd
    · simp [SemanticStore.update]
    · exact absurd (temps_declared hlow q hq) hnd
    · obtain ⟨xt, hxt, rfl⟩ := List.mem_map.mp h
      exact hsome (frameRefInputs_bound hwf xt hxt)
  · -- the entry body declares only undefined variables
    intro x hx
    simp only at hx ⊢
    rcases lowered_declared hlow x hx with h | ⟨q, hq, rfl⟩
    · have hx' : ¬ pfx.isPrefixOf x.name := hoff x (List.mem_append_left _
        (List.mem_append_right _ h))
      rw [hOff x hx']
      exact hwf.entryDeclaredUndefined x h
    · simp only [SemanticStore.update, (bodyTemps_pfx q hq).2, ↓reduceIte]
      exact pfx_unbound hwf _ (bodyTemps_pfx q hq).1
  · -- the globals
    intro xt hxt v hv
    rcases List.mem_append.mp hxt with hg | hg
    · have hx : ¬ pfx.isPrefixOf xt.1.name :=
        run_globalsOff hrun _ (List.mem_map_of_mem (f := Prod.fst) (a := xt) hg)
      simp only at hv
      rw [hOff _ hx] at hv
      rw [hte]
      exact hwf.globalsTyped xt hg v hv
    · obtain rfl := List.mem_singleton.mp hg
      simp only [SemanticStore.update, ↓reduceIte, Option.some.injEq] at hv
      subst hv
      rw [hte]
      show HasVal.valueOfTy (P := Core.Expression) f H (.forAll [] (eraseMono _ heapTy))
      rw [ctx_eraseMono, run_eraseMono_heapTy hrun]
      exact hH.1
  · -- the parameters of the frame's procedure
    intro p' hfp' xt hxt v hv
    obtain rfl := Option.some.inj (hfpl.symm.trans hfp')
    rw [hlp.inputs, hlp.outputs] at hxt
    have hx : ¬ pfx.isPrefixOf xt.1.name := by
      rcases List.mem_append.mp hxt with h | h
      · exact (run_paramsOff hrun hp).1 _ (List.mem_map_of_mem (f := Prod.fst) (a := xt) h)
      · exact (run_paramsOff hrun hp).2.1 _ (List.mem_map_of_mem (f := Prod.fst) (a := xt) h)
    simp only at hv
    rw [hOff _ hx] at hv
    rw [hte]
    exact hwf.paramsTyped p hfp xt hxt v hv
  · -- the inputs of the frame's procedure
    intro xt hxt
    rw [Frame.procOf_some (st := { st with body := b' }) hfpl, hlp.inputs] at hxt
    have hx : ¬ pfx.isPrefixOf xt.1.name :=
      (run_paramsOff hrun hp).1 _ (List.mem_map_of_mem (f := Prod.fst) hxt)
    simp only
    rw [hOff _ hx]
    exact hwf.inputsBound xt
      (by rw [Frame.procOf_some (Γ := (Program.unordered Γ).ctx) hfp]; exact hxt)
  · -- the heap the run starts from
    obtain ⟨h, hv, ht, hwt⟩ := hwf.entryHeap
    refine ⟨h, ?_, ht, hwt⟩
    simp only [SemanticStore.update, hne _ entryHeapVar_off, ↓reduceIte]
    exact hv
  · -- the reference inputs of the entry frame
    intro p' hfp' hin x hx
    obtain rfl := Option.some.inj (hfpl.symm.trans hfp')
    replace hx : x ∈ refInputs (Program.unordered Γ).ctx p := by
      simp only [refInputs, safeMono?, hlp.inputs, hte] at hx ⊢; exact hx
    rw [hlp.inputs] at hin
    obtain ⟨v, hv, hvt⟩ := hwf.entryRefsBound p hfp hin x hx
    have hxi : x.1 ∈ p.inputs.map Prod.fst := by
      obtain ⟨xt, hxt, hx⟩ := List.mem_filterMap.mp hx
      obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.mp hx
      exact List.mem_map_of_mem (f := Prod.fst) hxt
    exact ⟨v, (hOff x.1 ((run_paramsOff hrun hp).1 x.1 hxi)).trans hv, hvt⟩
  · -- the reserved names
    intro n hn hs q hq
    by_cases hnh : n = ident heapVar
    · subst hnh; exact hheap q hq
    · have hq5 : (σ₀.update (ident heapVar) H) n = σ₀ n := by
        simp [SemanticStore.update, hnh]
      simp only at hs
      rw [hq5] at hs
      exact hwf.reservedFresh n hn hs q (List.mem_cons_of_mem _ hq)

end -- public section

end Cortex.HeapExplicit
