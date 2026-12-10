/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicitCallsMain
public import Strata.Languages.Cortex.HeapExplicitCallsInj
import Strata.Util.ListUtilsProps
import Strata.Languages.Cortex.HeapProps
import Strata.Util.ListUtilsProps
import all Init.Data.String.TakeDrop
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.SafeRefsProps
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.HeapExplicit
import all Strata.Languages.Cortex.HeapExplicitProps
import all Strata.Languages.Cortex.HeapExplicitSim
import all Strata.Languages.Cortex.HeapExplicitNew
import all Strata.Languages.Cortex.HeapExplicitCallsProc
import all Strata.Languages.Cortex.HeapExplicitCallsRel
import all Strata.Languages.Cortex.HeapExplicitCallsStep
import all Strata.Languages.Cortex.HeapExplicitCallsEvents
import all Strata.Languages.Cortex.HeapExplicitCallsCall
import all Strata.Languages.Cortex.HeapExplicitCallsEntry
import all Strata.Languages.Cortex.HeapExplicitCallsCallSim
import all Strata.Languages.Cortex.HeapExplicitCallsAbstract
import all Strata.Languages.Cortex.HeapExplicitCallsCmd
import all Strata.Languages.Cortex.HeapExplicitCallsFrame
import all Strata.Languages.Cortex.HeapExplicitCallsSteps
import all Strata.Languages.Cortex.HeapExplicitCallsBody
import all Strata.Languages.Cortex.HeapExplicitCallsFrameOK
import all Strata.Languages.Cortex.HeapExplicitCallsRun
import all Strata.Languages.Cortex.HeapExplicitCallsMain
import all Strata.Languages.Cortex.HeapExplicitCallsInj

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
theorem labels_lowered {Γ : UnorderedProgram} {refIns refPars : List Core.Expression.Ident}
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
    {refIns refPars : List Core.Expression.Ident} {b b' : Body}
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
    ∀ p' ∈ Γ'.procedures, p' = heapNew ∨ ∃ p ∈ Γ.procedures, LoweredProc Γ p p' := by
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
  · obtain ⟨p, hp, q, ⟨ob, hob, rfl⟩, rfl⟩ := hr.exists_of_mem_right h
    exact .inr ⟨p, hp, lowered_of_ob hob⟩
  · exact .inl (List.mem_singleton.mp h)

/-! ## The initial environment -/

/-- The constraints of the constrained types of `Γ` read no variable but their binder. -/
@[expose] def ConstraintsClosed (Γ : UnorderedProgram) : Prop :=
  ∀ c ∈ Γ.constrained, ∀ x ∈ HasFvars.getFvars (P := Core.Expression) c.constraint,
    x.name = c.binder.name

/-- The `new`s of the bodies of a program the pass accepts have canonical initializers. -/
private theorem run_newCanon {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p : Procedure}
    (hp : p ∈ Γ.procedures) {b : Body} (hb : p.body = some b) :
    ∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, newCanon Γ c = true := fun lb hlb c hc =>
  ((inputError_none (run_inputError hrun)).2 p hp b hb c
    (List.mem_flatMap.2 ⟨lb, hlb, hc⟩)).2.2

/-- A body of a procedure of the input whose lowering is a body of a procedure of the output
names the procedure of the input: the lowering of a body is injective. -/
theorem lowered_body_proc {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') (hdot : FieldsDotFree Γ)
    {refIns refPars : List Core.Expression.Ident} {b b' : Body}
    (hl : lowerBody Γ refIns refPars b = .ok b') (hpb : ∃ p ∈ Γ.procedures, p.body = some b)
    {p' : Procedure} (hp' : p' ∈ (Program.unordered Γ').ctx.procedures) (hb' : p'.body = some b') :
    ∃ p ∈ Γ.procedures, LoweredProc Γ p p' ∧ p.body = some b := by
  obtain ⟨p₀, hp₀, hb₀⟩ := hpb
  rcases run_procs_mem hrun p' hp' with rfl | ⟨p, hp, hlp⟩
  · simp [heapNew] at hb'
  · cases hpb : p.body with
    | none => simp [hlp.bodyNone hpb] at hb'
    | some bp =>
      obtain ⟨b'', hb'', hlow⟩ := hlp.bodySome bp hpb
      rw [hb'] at hb''
      cases hb''
      refine ⟨p, hp, hlp, ?_⟩
      rw [hpb, lowerBody_inj hdot hlow hl ((body_off (run_bodyNames hrun hp hpb)).1)
        ((body_off (run_bodyNames hrun hp₀ hb₀)).1) (run_newCanon hrun hp hpb)
        (run_newCanon hrun hp₀ hb₀)]

/-! ## The variables a lowered body reads -/

/-- The free variables of an application are those of the function and of the arguments. -/
theorem mkApp_freeVars : ∀ (es : List Expr) (g : Expr),
    (mkApp g es).freeVars = g.freeVars ++ es.flatMap LExpr.freeVars
  | [], g => by simp [mkApp]
  | e :: es, g => by
    have hq2 := mkApp_freeVars es (.app Core.coreLoc g e)
    simp only [mkApp, List.foldl_cons] at hq2 ⊢
    rw [hq2]; simp [LExpr.freeVars]

/-- The predicate of a constrained type on `e`, its constraints closed, reads only the variables
of `e`. -/
theorem pred_freeVars {Γ : UnorderedProgram} (hclosed : ConstraintsClosed Γ) {n : String}
    {e p : Expr} {b : Bool} (h : pred Γ.constrained n e b = some p) :
    ∀ x ∈ p.freeVars, x ∈ e.freeVars := by
  intro x hx
  obtain ⟨a, ha, hxa⟩ := conjoin_freeVars _ h x hx
  obtain ⟨⟨fr, ae⟩, ha', rfl⟩ := List.mem_map.mp ha
  obtain ⟨c, hc, hae⟩ := atomsFuel_mem Γ.constrained e _ n _ (List.mem_filter.mp ha').1
  simp only at hae
  subst hae
  rcases substFvars_freeVars _ _ _ hxa with ⟨hm, hl⟩ | ⟨q, hq, hx'⟩
  · have hq3 := hclosed c hc x.1 (by
      simp only [HasFvars.getFvars, Lambda.getVars_eq_freeVars_idents, List.mem_map]
      exact ⟨x, hm, rfl⟩)
    simp [List.lookup, hq3] at hl
  · simp only [List.mem_singleton] at hq
    subst hq
    exact hx'

/-- The predicate of a constrained type of the relation (`semConstrained`) on `e` reads only the
variables of `e` and `$heap`, when the constraints of `Γ` are closed. -/
theorem semPred_freeVars {Γ : UnorderedProgram} (hclosed : ConstraintsClosed Γ) {n : String}
    {e p : Expr} {b : Bool} (h : pred (semConstrained Γ) n e b = some p) :
    ∀ x ∈ p.freeVars, x ∈ e.freeVars ∨ x.1 = ident heapVar := by
  intro x hx
  obtain ⟨a, ha, hxa⟩ := conjoin_freeVars _ h x hx
  obtain ⟨⟨fr, ae⟩, ha', rfl⟩ := List.mem_map.mp ha
  obtain ⟨c, hc, hae⟩ := atomsFuel_mem _ e _ n _ (List.mem_filter.mp ha').1
  simp only at hae
  subst hae
  rcases substFvars_freeVars _ _ _ hxa with ⟨hm, hl⟩ | ⟨q, hq, hx'⟩
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    have hcl : x ∈ c₀.constraint.freeVars → x.1.name = c₀.binder.name := fun h =>
      hclosed c₀ hc₀ x.1 (by
        simp only [HasFvars.getFvars, Lambda.getVars_eq_freeVars_idents, List.mem_map]
        exact ⟨x, h, rfl⟩)
    dsimp only at hm hl
    split at hm
    · rename_i hk
      rcases freeVars_classAlloc _ _ _ _ hm with h | h | h
      · simp [hk, List.lookup, hcl h] at hl
      · exact .inr h
      · simp only at h; simp [hk, List.lookup, h] at hl
    · rename_i hk
      simp [hk, List.lookup, hcl hm] at hl
  · simp only [List.mem_singleton] at hq
    subst hq
    exact .inl hx'

/-- The variables a command reads or updates, as `Body.used` collects them. -/
@[expose] def cmdReads (c : IRCmd) : List Core.Expression.Ident :=
  c.exprs.flatMap (HasFvars.getFvars (P := Core.Expression)) ++ c.updated

/-- A variable of an expression is a name of its free variables. -/
theorem mem_getFvars {e : Expr} {z : Core.Expression.Ident} :
    z ∈ HasFvars.getFvars (P := Core.Expression) e ↔ ∃ ty, (z, ty) ∈ e.freeVars := by
  simp only [HasFvars.getFvars, Lambda.getVars_eq_freeVars_idents, List.mem_map]
  exact ⟨fun ⟨⟨a, t⟩, h, he⟩ => ⟨t, he ▸ h⟩, fun ⟨t, h⟩ => ⟨(z, t), h, rfl⟩⟩

/-- The assumption that `x` is safe reads `x` and `$heap`. -/
theorem entryAllocated_fv {x z : Core.Expression.Ident} {ty : Option LMonoTy}
    (h : (z, ty) ∈ (entryAllocatedT x).freeVars) : z = x ∨ z = ident heapVar := by
  simp only [entryAllocatedT, nullOrAllocatedT, orT, WFLFunc.opExpr, LFunc.opExpr,
    LFuncDefined.opExpr, mkFvar, nullRef, allocatedT, apiCall, List.foldr_cons, List.foldr_nil,
    readHeapVar, mkApp_freeVars, LExpr.freeVars, List.flatMap_cons, List.append_nil,
    List.flatMap_nil, List.cons_append, List.nil_append, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact .inl rfl
  · exact .inr rfl
  · exact .inl rfl

/-- The variables of a read of a field of `$heap$obj` in `$heap`. -/
theorem readT_fv {t : LMonoTy} {r : FieldRef} {z : Core.Expression.Ident}
    (h : z ∈ HasFvars.getFvars (P := Core.Expression)
      (readT t (mkFvar heapVar) (mkFvar objVar) (fieldConst r t))) :
    z = ident heapVar ∨ z = ident objVar := by
  obtain ⟨ty, h⟩ := mem_getFvars.mp h
  simp only [readT, apiCall, mkApp_freeVars, mkFvar, fieldConst, LExpr.freeVars, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append, List.mem_cons,
    Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact .inl rfl
  · exact .inr rfl

/-- The variables of the assumption that a field read of a reference type is safe. -/
theorem readAllocated_fv {r : FieldRef} {z : Core.Expression.Ident}
    (h : z ∈ HasFvars.getFvars (P := Core.Expression) (readAllocatedT r)) :
    z = ident heapVar ∨ z = ident objVar := by
  obtain ⟨ty, h⟩ := mem_getFvars.mp h
  simp only [readAllocatedT, nullOrAllocatedT, orT, WFLFunc.opExpr, LFunc.opExpr,
    LFuncDefined.opExpr, allocatedT, readT, apiCall, mkApp_freeVars, mkFvar, fieldConst, nullRef,
    LExpr.freeVars, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
    List.cons_append, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> first
    | exact .inl rfl
    | exact .inr rfl

/-- The variables of a write of `e` to a field of `$heap$obj` in `$heap`. -/
theorem writeT_fv {t : LMonoTy} {r : FieldRef} {e : Expr} {z : Core.Expression.Ident}
    (h : z ∈ HasFvars.getFvars (P := Core.Expression)
      (writeT t (mkFvar heapVar) (mkFvar objVar) (fieldConst r t) e)) :
    z = ident heapVar ∨ z = ident objVar ∨ z ∈ HasFvars.getFvars (P := Core.Expression) e := by
  obtain ⟨ty, h⟩ := mem_getFvars.mp h
  simp only [writeT, apiCall, mkApp_freeVars, mkFvar, fieldConst, LExpr.freeVars, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append, List.mem_cons,
    Prod.mk.injEq] at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | h
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (mem_getFvars.mpr ⟨ty, h⟩))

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

/-- The value a `new` writes into one of its fields reads only what its initializers read. -/
private theorem initExpr_reads {x : Core.Expression.Ident} {k : TypeName}
    {inits : List (FieldRef × Expr)} {md : MD} {r : FieldRef} {e : Expr} (he : inits.lookup r = some e)
    {z : Core.Expression.Ident} (hz : z ∈ HasFvars.getFvars (P := Core.Expression) e) :
    z ∈ cmdReads (.new x k inits md) :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, lookup_mem_snd he, hz⟩)

/-- The commands that write a field with `e` read only `$heap`, `$heap$obj` and the variables of
`e`, its constraints closed. -/
private theorem writeCmds_reads {Γ : UnorderedProgram} (hclosed : ConstraintsClosed Γ)
    {r : FieldRef} {d : FieldDecl} {e : Expr} {md : MD} {y : IRCmd}
    (hy : y ∈ writeCmds Γ r d e md) {z : Core.Expression.Ident} (hz : z ∈ cmdReads y) :
    z ∈ HasFvars.getFvars (P := Core.Expression) e ∨ z = ident heapVar ∨ z = ident objVar := by
  simp only [writeCmds, List.mem_append, List.mem_singleton] at hy
  rcases hy with hy | rfl
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
    simp only [checkOf] at hc
    split at hc
    · cases hc
    · rename_i q hq
      simp only [↓reduceIte, List.mem_singleton] at hc
      subst hc
      change z ∈ HasFvars.getFvars (P := Core.Expression) q ++ [] ++ [] at hz
      rw [List.append_nil, List.append_nil] at hz
      obtain ⟨ty, hty⟩ := mem_getFvars.mp hz
      rcases semPred_freeVars hclosed hq _ hty with h | h
      · exact .inl (mem_getFvars.mpr ⟨ty, h⟩)
      · exact .inr (.inl h)
  · change z ∈ HasFvars.getFvars (P := Core.Expression) (writeT (fieldMonoTy Γ d) (mkFvar heapVar)
      (mkFvar objVar) (fieldConst r (fieldMonoTy Γ d)) e) ++ [] ++ [ident heapVar] at hz
    rw [List.append_nil] at hz
    rcases List.mem_append.mp hz with hz | hz
    · rcases writeT_fv hz with rfl | rfl | hz
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
      · exact .inl hz
    · exact .inr (.inl (List.mem_singleton.mp hz))

/-- A lowered command reads what its command reads or declares, `$heap`, or temporaries. -/
theorem lowered_reads {Γ : UnorderedProgram} (hclosed : ConstraintsClosed Γ) {rv : List String}
    {c₀ : IRCmd} {l : List IRCmd} (h : lowerCmd Γ rv c₀ = .ok l) :
    ∀ y ∈ l, ∀ z ∈ cmdReads y, z ∈ cmdReads c₀ ∨ z ∈ c₀.declared ∨ z = ident heapVar ∨
      ∃ q ∈ temps Γ c₀, z = ident q.1 := by
  intro y hy z hz
  rcases lower_shape h with ⟨b, rfl, rfl⟩ | ⟨x, o, r, md, d, rfl, hd, rfl⟩ |
    ⟨o, r, w, md, d, rfl, hd, rfl⟩ | ⟨x, k, inits, md, tl, rfl, rfl⟩ | ⟨rfl, -⟩
  · rcases List.mem_cons.mp hy with rfl | hy
    · exact .inl hz
    · rcases nondet_cases Γ rv b with hn | ⟨x, md, hn, -⟩
      · rw [hn] at hy; cases hy
      · rw [hn, List.mem_singleton] at hy
        subst hy
        change z ∈ [entryAllocatedT x].flatMap (HasFvars.getFvars (P := Core.Expression)) ++ []
          at hz
        rw [List.flatMap_singleton, List.append_nil, mem_getFvars] at hz
        obtain ⟨ty, hty⟩ := hz
        rcases entryAllocated_fv hty with rfl | rfl
        · have hx : ∀ y m, assumeSafe y m = assumeSafe z md → y = z := fun y m he => by
            simp only [assumeSafe, IRCmd.cmd.injEq, Cmd.assume.injEq] at he
            simp only [entryAllocatedT, nullOrAllocatedT, orT, mkApp, List.foldl, mkFvar] at he
            injection he.2.1 with _ h1 _
            injection h1 with _ _ h2
            injection h2 with _ h3 _
            injection h3 with _ h4 _
          cases b with
          | init y t e m =>
            cases e <;> simp only [nondetAssume] at hn
            · cases hn
            · split at hn
              · obtain rfl := hx y m (List.cons.inj hn).1
                exact .inr (.inl (List.mem_singleton_self _))
              · cases hn
          | set y e m =>
            cases e <;> simp only [nondetAssume] at hn
            · cases hn
            · split at hn
              · obtain rfl := hx y m (List.cons.inj hn).1
                exact .inl (List.mem_append_right _ (List.mem_singleton_self _))
              · cases hn
          | _ => simp only [nondetAssume] at hn; cases hn
        · exact .inr (.inr (.inl rfl))
  · -- a field read
    have hobj : ∃ q ∈ temps Γ (.readField x o r md), ident objVar = ident q.1 :=
      ⟨(objVar, refTy), by simp [temps, hd], rfl⟩
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with (rfl | hy) | rfl
    · change z ∈ HasFvars.getFvars (P := Core.Expression) o ++ [] ++ [ident objVar] at hz
      rw [List.append_nil] at hz
      rcases List.mem_append.mp hz with hz | hz
      · exact .inl (List.mem_append_left _ (by simpa [IRCmd.exprs] using hz))
      · obtain rfl := List.mem_singleton.mp hz; exact .inr (.inr (.inr hobj))
    · split at hy
      · obtain rfl := List.mem_singleton.mp hy
        change z ∈ HasFvars.getFvars (P := Core.Expression) (readAllocatedT r) ++ [] ++ [] at hz
        rw [List.append_nil, List.append_nil] at hz
        rcases readAllocated_fv hz with rfl | rfl
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr hobj))
      · cases hy
    · change z ∈ HasFvars.getFvars (P := Core.Expression) (readT (fieldMonoTy Γ d) (mkFvar heapVar)
        (mkFvar objVar) (fieldConst r (fieldMonoTy Γ d))) ++ [] ++ [x] at hz
      rw [List.append_nil] at hz
      rcases List.mem_append.mp hz with hz | hz
      · rcases readT_fv hz with rfl | rfl
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr hobj))
      · obtain rfl := List.mem_singleton.mp hz
        exact .inl (List.mem_append_right _ (List.mem_singleton_self _))
  · -- a field write
    have hobj : ∃ q ∈ temps Γ (.writeField o r w md), ident objVar = ident q.1 :=
      ⟨(objVar, refTy), by simp [temps, hd], rfl⟩
    have hw : ∀ z ∈ HasFvars.getFvars (P := Core.Expression) w,
        z ∈ cmdReads (.writeField o r w md) := fun z hz =>
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨w, by simp [IRCmd.exprs], hz⟩)
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with (rfl | hy) | rfl
    · change z ∈ HasFvars.getFvars (P := Core.Expression) o ++ [] ++ [ident objVar] at hz
      rw [List.append_nil] at hz
      rcases List.mem_append.mp hz with hz | hz
      · exact .inl (List.mem_append_left _ (List.mem_flatMap.mpr ⟨o, by simp [IRCmd.exprs], hz⟩))
      · obtain rfl := List.mem_singleton.mp hz; exact .inr (.inr (.inr hobj))
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
      simp only [checkOf] at hc
      split at hc
      · cases hc
      · rename_i q hq
        simp only [↓reduceIte, List.mem_singleton] at hc
        subst hc
        change z ∈ HasFvars.getFvars (P := Core.Expression) q ++ [] ++ [] at hz
        rw [List.append_nil, List.append_nil] at hz
        obtain ⟨ty, hty⟩ := mem_getFvars.mp hz
        rcases semPred_freeVars hclosed hq _ hty with h | h
        · exact .inl (hw z (mem_getFvars.mpr ⟨ty, h⟩))
        · exact .inr (.inr (.inl h))
    · change z ∈ HasFvars.getFvars (P := Core.Expression) (writeT (fieldMonoTy Γ d) (mkFvar heapVar)
        (mkFvar objVar) (fieldConst r (fieldMonoTy Γ d)) w) ++ [] ++ [ident heapVar] at hz
      rw [List.append_nil] at hz
      rcases List.mem_append.mp hz with hz | hz
      · rcases writeT_fv hz with rfl | rfl | hz
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr hobj))
        · exact .inl (hw z hz)
      · obtain rfl := List.mem_singleton.mp hz; exact .inr (.inr (.inl rfl))
  · -- an allocation
    have hnew : ∃ q ∈ temps Γ (.new x k inits md), ident newVar = ident q.1 :=
      ⟨(newVar, heapTy), by simp [temps], rfl⟩
    have hobj : ∃ q ∈ temps Γ (.new x k inits md), ident objVar = ident q.1 :=
      ⟨(objVar, refTy), by simp [temps], rfl⟩
    obtain ⟨wss, hw, htl⟩ := lowerCmd_new h
    simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at htl
    subst htl
    simp only [List.mem_cons] at hy
    rcases hy with rfl | rfl | rfl | hy
    · change z ∈ HasFvars.getFvars (P := Core.Expression) (mkFvar heapVar) ++ [] ++ [ident newVar] at hz
      rw [List.append_nil] at hz
      rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨ty, hty⟩ := mem_getFvars.mp hz
        simp only [mkFvar, LExpr.freeVars, List.mem_singleton, Prod.mk.injEq] at hty
        exact .inr (.inr (.inl hty.1))
      · obtain rfl := List.mem_singleton.mp hz; exact .inr (.inr (.inr hnew))
    · change z ∈ ([mkFvar newVar, tagConst k]).flatMap (HasFvars.getFvars (P := Core.Expression)) ++
        [ident newVar, x] at hz
      rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨e, he, hz⟩ := List.mem_flatMap.mp hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        obtain ⟨ty, hty⟩ := mem_getFvars.mp hz
        rcases he with rfl | rfl
        · simp only [mkFvar, LExpr.freeVars, List.mem_singleton, Prod.mk.injEq] at hty
          exact .inr (.inr (.inr (hty.1 ▸ hnew)))
        · simp [tagConst, LExpr.freeVars] at hty
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact .inr (.inr (.inr hnew))
        · exact .inl (List.mem_append_right _ (List.mem_singleton_self _))
    · change z ∈ HasFvars.getFvars (P := Core.Expression) (mkFvar newVar) ++ [] ++ [ident heapVar] at hz
      rw [List.append_nil] at hz
      rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨ty, hty⟩ := mem_getFvars.mp hz
        simp only [mkFvar, LExpr.freeVars, List.mem_singleton, Prod.mk.injEq] at hty
        exact .inr (.inr (.inr (hty.1 ▸ hnew)))
      · obtain rfl := List.mem_singleton.mp hz; exact .inr (.inr (.inl rfl))
    · rcases hy with rfl | hy
      · change z ∈ HasFvars.getFvars (P := Core.Expression) (mkFvar x.name) ++ [] ++
          [ident objVar] at hz
        rw [List.append_nil] at hz
        rcases List.mem_append.mp hz with hz | hz
        · obtain ⟨ty, hty⟩ := mem_getFvars.mp hz
          simp only [mkFvar, LExpr.freeVars, List.mem_singleton, Prod.mk.injEq] at hty
          obtain ⟨rfl, -⟩ := hty
          exact .inl (List.mem_append_right _ (List.mem_singleton_self _))
        · obtain rfl := List.mem_singleton.mp hz; exact .inr (.inr (.inr hobj))
      · obtain ⟨ws, hws, hy⟩ := List.mem_flatten.mp hy
        obtain ⟨rd, -, e, he, rfl⟩ := hw.exists_of_mem_right hws
        rcases writeCmds_reads hclosed hy hz with hz | rfl | rfl
        · exact .inl (initExpr_reads he hz)
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr hobj))
  · -- a command kept
    obtain rfl := List.mem_singleton.mp hy
    exact .inl hz

/-- The variables a lowered body declares: those its input declares, and the temporaries. -/
theorem lowered_declared {Γ : UnorderedProgram} {refIns refPars : List Core.Expression.Ident}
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
theorem declared_lowered {Γ : UnorderedProgram} {refIns refPars : List Core.Expression.Ident}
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
    rw [lowerCmd_cmd] at hlow
    cases hlow
    simp only [Body.declared, List.flatMap_cons, List.mem_append, List.mem_flatMap]
    refine .inr ⟨lb', hlb', .cmd (.init y t e md), ?_, hx⟩
    rw [he]
    exact List.mem_flatten.mpr ⟨_, hcs, List.mem_cons_self⟩

/-- The variables a lowered body reads or updates: those its input reads, updates or declares,
`$heap`, the temporaries, and the reference inputs it assumes safe. -/
theorem lowered_used {Γ : UnorderedProgram} (hclosed : ConstraintsClosed Γ) {refIns refPars : List Core.Expression.Ident} {b b' : Body}
    (hl : lowerBody Γ refIns refPars b = .ok b') :
    ∀ x ∈ b'.used, x ∈ b.used ∨ x ∈ b.declared ∨ x = ident heapVar ∨
      (∃ q ∈ bodyTemps Γ b, x = ident q.1) ∨ x ∈ refIns := by
  obtain ⟨blocks, hb', hR⟩ := lowered_blocks hl
  intro x hx
  rw [hb'] at hx
  obtain ⟨lb', hlb', hx⟩ := List.mem_flatMap.mp hx
  rcases List.mem_cons.mp hlb' with rfl | hlb'
  · rcases List.mem_append.mp hx with hx | hx
    · -- the entry block's commands
      obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp hx
      simp only [entryDecls, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨y, hy, rfl⟩ | ⟨q, -, rfl⟩
      · change x ∈ HasFvars.getFvars (P := Core.Expression) (entryAllocatedT y) ++ [] ++ [] at hx
        rw [List.append_nil, List.append_nil] at hx
        obtain ⟨ty, hty⟩ := mem_getFvars.mp hx
        rcases entryAllocated_fv hty with rfl | rfl
        · exact .inr (.inr (.inr (.inr hy)))
        · exact .inr (.inr (.inl rfl))
      · cases hx
    · -- the entry block's jump
      obtain ⟨ty, hty⟩ := mem_getFvars.mp hx
      simp [HasBool.tt, LExpr.freeVars] at hty
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp hx
      replace hx : x ∈ cmdReads c := hx
      -- a lowered block's commands
      obtain ⟨lb, hlb, -, css, hcss, he⟩ := hR.exists_of_mem_right hlb'
      rw [he] at hc
      obtain ⟨cs, hcs, hc⟩ := List.mem_flatten.mp hc
      obtain ⟨c₀, hc₀, hlow⟩ := hcss.exists_of_mem_right hcs
      rcases lowered_reads hclosed hlow c hc x hx with h | h | h | ⟨q, hq, rfl⟩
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
theorem temps_declared {Γ : UnorderedProgram} {refIns refPars : List Core.Expression.Ident}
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
    ∀ x ∈ frameRefInputs Γ st, (ρ.store x).isSome := by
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

/-- The pass accepts only a program whose constraints read no variable but their binder. -/
theorem run_constraintsClosed {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    ConstraintsClosed Γ := by
  have h := (run_refChecks hrun).2.2.2.2
  intro c hc x hx
  simp only [constraintsClosed, openConstraint?, Option.isNone_iff_eq_none, List.find?_eq_none,
    Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false, List.all_eq_true, beq_iff_eq] at h
  exact h c hc x hx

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
  obtain ⟨p, hfp, -⟩ := hfr.2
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
        arrayTagsNotClass := by rw [run_arrayTys hrun]; exact hwf.refTag.arrayTagsNotClass }
      heapApi := { hwf.heapApi with
        declared := by rw [run_heapApiNames hrun]; exact hwf.heapApi.declared
        elemFrame := by rw [run_elemTys hrun]; exact hwf.heapApi.elemFrame
        elemReadWriteSame := by rw [run_elemTys hrun]; exact hwf.heapApi.elemReadWriteSame
        elemWriteOnlyModifies := by rw [run_elemTys hrun]; exact hwf.heapApi.elemWriteOnlyModifies
        elemWriteKeepsAllocated := by
          rw [run_elemTys hrun]; exact hwf.heapApi.elemWriteKeepsAllocated
        elemIdsDistinct := by rw [run_elemTys hrun]; exact hwf.heapApi.elemIdsDistinct
        elemFieldIdsDistinct := by
          rw [run_elemTys hrun, hfm]; exact hwf.heapApi.elemFieldIdsDistinct
        lengthFrame := by rw [run_arrayTys hrun]; exact hwf.heapApi.lengthFrame
        lengthStable := by rw [run_arrayTys hrun]; exact hwf.heapApi.lengthStable
        lengthIdDistinct := by
          rw [run_arrayTys hrun, run_elemTys hrun, hfm]; exact hwf.heapApi.lengthIdDistinct
        fieldIdsDistinct := by rw [hfm]; exact hwf.heapApi.fieldIdsDistinct
        frame := by rw [hfm]; exact hwf.heapApi.frame
        readWriteSame := by rw [hfm]; exact hwf.heapApi.readWriteSame
        writeOnlyModifies := by rw [hfm]; exact hwf.heapApi.writeOnlyModifies
        writeKeepsAllocated := by rw [hfm]; exact hwf.heapApi.writeKeepsAllocated
        closed := fun h hh => (hwf.heapApi.closed h hh).trans
          ⟨fun hcl => heapClosed_congr (by rfl) (by rfl) (run_elemTys hrun).symm hcl,
            fun hcl => heapClosed_congr (by rfl) (by rfl) (run_elemTys hrun) hcl⟩ }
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
    rcases hpm p' hp' with rfl | ⟨p, hp, hlp⟩
    · simp [heapNew] at hb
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
    rcases lowered_used hclosed hlow x hx with
      h | h | rfl | ⟨q, hq, rfl⟩ | h
    · exact hsome (hwf.entryReadsDefined x h fun h' => hnd (declared_lowered hlow x h'))
    · exact absurd (declared_lowered hlow x h) hnd
    · simp [SemanticStore.update]
    · exact absurd (temps_declared hlow q hq) hnd
    · exact hsome (frameRefInputs_bound hwf x h)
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
      simp only [refInputs, hlp.inputs, hte] at hx ⊢; exact hx
    rw [hlp.inputs] at hin
    obtain ⟨v, hv, hvt⟩ := hwf.entryRefsBound p hfp hin x hx
    have hxi : x ∈ p.inputs.map Prod.fst := by
      simp only [refInputs, List.mem_map, List.mem_filter] at hx ⊢
      obtain ⟨xt, ⟨hxt, -⟩, rfl⟩ := hx
      exact ⟨xt, hxt, rfl⟩
    exact ⟨v, (hOff x ((run_paramsOff hrun hp).1 x hxi)).trans hv, hvt⟩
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
