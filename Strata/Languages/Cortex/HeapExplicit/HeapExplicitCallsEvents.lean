/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsStep
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.SafeRefsProps
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicit
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitProps
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitSim
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitNew
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsProc
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsStep

/-! # The events of a call in the output

A call's checks and the conditions of its contract read no name with the prefix `$heap`, so they
have the same values in the input's entry store and in the output's, which binds `$heap` besides.
The output's free contract of the callee adds assumptions that hold.

## Key results

- `expr_off`: an expression that names no variable with the prefix `$heap` names none once
  erased.
- `checkEvents_htrace`: the events of the same checks in two stores that agree off the heap's
  names.
- `stateCheckEvents_htrace`: the events of the checks the relation runs in a state of the input
  and in a state of the output whose store agrees with it off the heap's names.
- `requiresEvents_htrace`: the precondition events of a call of the input's procedure and of the
  output's.
-/

namespace Cortex.HeapExplicit

open Imperative Lambda Cortex.Sem

public section

/-- An expression whose variables have no prefix `$heap` and that calls no state-reading function
names none once erased. -/
theorem expr_off {Γ : UnorderedProgram} {e : Expr} (hc : e.noCalls Γ.sfReads = true)
    (he : ∀ x ∈ LocExpr.hfvs e, ¬ pfx.isPrefixOf x.name) :
    ExprOffHeap (eraseExpr Γ e) := by
  intro x ty hx
  exact he x (LocExpr.hfvs_of_noCalls e _ hc ▸ LocExpr.freeVars_lower Γ e x ty hx)

/-- An expression whose variables have no prefix `$heap` has the same value, once erased, in two
stores that agree off the heap's names and on the heap variable. The state-reading functions
read the heap and names without that prefix. -/
theorem eval_heapAgree {f : Fac} {σ σ' : Store} {Γ : UnorderedProgram}
    (hsf : SfReadsOK Γ) {e : Expr}
    (he : ∀ x ∈ LocExpr.fvs e, ¬ pfx.isPrefixOf x.name) (hσ : OffHeap σ σ')
    (hh : σ' heapIdent = σ heapIdent) :
    Core.Expression.eval f σ' (eraseExpr Γ e) = Core.Expression.eval f σ (eraseExpr Γ e) :=
  LExpr.denoteEval_congr (T := Core.CoreLParams) (M := f) _ fun x ty hx => by
    rcases LocExpr.hfvs_rd_sub _ e _ x (LocExpr.freeVars_lower Γ e x ty hx) with hx | hx
    rotate_left
    · rcases hsf.callRead hx with h | rfl
      · exact hσ x h
      · rw [← heapIdent_eq]; exact hh
    rcases LocExpr.hfvs_sub_or_old e _ x hx with
      h | h | ⟨t, y, ht, rfl⟩
    · exact hσ x (he x h)
    · subst h; exact hh
    · exact hσ _ (not_pfx_stateIdent ht y)

/-- The contract store of an input's store that does not bind the heap variable, and an output's
store that binds it to the same heap, agree off the heap's names and on the heap variable. -/
theorem bindHeap_agree {σ₀ σ₀' : Store} {h : SemValue} (hσ : OffHeap σ₀ σ₀')
    (hn : σ₀ heapIdent = none) (hh : σ₀' heapIdent = some h) :
    OffHeap (bindHeap σ₀ h) σ₀' ∧ σ₀' heapIdent = bindHeap σ₀ h heapIdent :=
  ⟨fun x hx => by
    have hne : x ≠ heapIdent := fun e => hx (e ▸ heapIdent_eq ▸ pfx_heapVar)
    simp only [bindHeap, hne, ↓reduceIte]
    exact hσ x hx, by rw [bindHeap_of_none hn, hh]⟩

/-- An expression that names, of the names with the prefix `$heap`, only `$heap` has the same
value in two stores that agree off the heap's names and on `$heap`. -/
theorem eval_heapRead {f : Fac} {σ σ' : Store} {e : CExpr} (he : ExprHeapRead e)
    (hσ : OffHeap σ σ') (hh : σ' (ident heapVar) = σ (ident heapVar)) :
    Core.Expression.eval f σ' e = Core.Expression.eval f σ e :=
  LExpr.denoteEval_congr (T := Core.CoreLParams) (M := f) e fun x ty hx =>
    (he x ty hx).elim (hσ x) fun h => h ▸ hh

/-- The events of the same checks in two stores that agree off the heap's names and on `$heap`
have the same values. -/
theorem checkEvents_htrace {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {cs : List (Cmd CortexExpression)} (hc : ∀ c ∈ cs, ChkCmd Γ (.cmd c)) {f : Fac} {σ σ' : Store}
    (hσ : OffHeap σ σ') (hh : σ' (ident heapVar) = σ (ident heapVar)) :
    HTrace (checkEvents (Program.unordered Γ).ctx cs f σ)
      (checkEvents (Program.unordered Γ').ctx cs f σ') := by
  obtain ⟨-, het, hee⟩ := ctx_erase hrun
  have hce : eraseExpr (Program.unordered Γ).ctx = eraseExpr Γ := by
    exact ctx_eraseExpr _
  have hcmd : eraseCmd (Program.unordered Γ').ctx = eraseCmd (Program.unordered Γ).ctx := by
    funext c; simp only [eraseCmd, eraseRhs, hee, het]
  rw [show checkEvents (Program.unordered Γ').ctx = checkEvents (Program.unordered Γ).ctx by
    funext cs f σ; simp only [checkEvents, hcmd]]
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    obtain ⟨l, e, md, hce', he, -⟩ := hc c (.head _)
    have ih' := ih fun c' h' => hc c' (.tail _ h')
    have hev := eval_heapRead (f := f) (hce ▸ he) hσ hh
    simp only [checkEvents, List.flatMap_cons] at ih' ⊢
    simp only [IRCmd.cmd.injEq] at hce'
    rcases hce' with rfl | rfl <;>
      simp only [eraseCmd, Cmd.emittedEvents, List.cons_append, List.nil_append] <;>
      first
        | exact .keep ⟨rfl, rfl, trivial, rfl, rfl, hev⟩ ih'
        | exact .keep ⟨rfl, rfl, trivial, rfl, rfl, hev⟩
            (.keep ⟨rfl, rfl, trivial, rfl, rfl, hev⟩ ih')

/-- The events of a check in two stores that agree off the heap's names have the same values
when the check does not read `$heap` (`Cmd.readsHeap`). -/
private theorem checkEvents_htrace_noHeap {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {c : Cmd CortexExpression} (hc : ChkCmd Γ (.cmd c))
    (hr : (eraseCmd (Program.unordered Γ).ctx c).readsHeap = false) {f : Fac}
    {σ σ' : Store} (hσ : OffHeap σ σ') :
    HTrace (checkEvents (Program.unordered Γ).ctx [c] f σ)
      (checkEvents (Program.unordered Γ').ctx [c] f σ') := by
  obtain ⟨l, e, md, hce', he, -⟩ := hc
  simp only [IRCmd.cmd.injEq] at hce'
  have hce : eraseExpr (Program.unordered Γ).ctx = eraseExpr Γ := ctx_eraseExpr Γ
  have hn : ∀ x ty, (x, ty) ∈ (eraseExpr Γ e).freeVars →
      x.name ≠ readHeapVar := by
    intro x ty hx hxn
    have hmem : x ∈ HasFvars.getFvars (P := Core.Expression)
        (eraseExpr (Program.unordered Γ).ctx e) := by
      rw [hce]
      simp only [HasFvars.getFvars]
      rw [Lambda.getVars_eq_freeVars_idents]
      exact List.mem_map.2 ⟨_, hx, rfl⟩
    rcases hce' with rfl | rfl <;>
      simp only [eraseCmd, Imperative.Cmd.readsHeap, List.any_eq_false] at hr <;>
      exact hr x hmem (by simp [hxn])
  have hev : Core.Expression.eval f σ' (eraseExpr (Program.unordered Γ).ctx e) =
      Core.Expression.eval f σ (eraseExpr (Program.unordered Γ).ctx e) :=
    hce ▸ LExpr.denoteEval_congr (T := Core.CoreLParams) (M := f) _ fun x ty hx =>
      (he x ty hx).elim (hσ x) fun h => absurd (h ▸ rfl) (hn x ty hx)
  obtain ⟨-, het, hee⟩ := ctx_erase hrun
  have hcmd : eraseCmd (Program.unordered Γ').ctx = eraseCmd (Program.unordered Γ).ctx := by
    funext c; simp only [eraseCmd, eraseRhs, hee, het]
  rw [show checkEvents (Program.unordered Γ').ctx = checkEvents (Program.unordered Γ).ctx by
    funext cs f σ; simp only [checkEvents, hcmd]]
  rcases hce' with rfl | rfl <;>
    simp only [checkEvents, eraseCmd, Cmd.emittedEvents,
      List.flatMap_cons, List.flatMap_nil, List.append_nil] <;>
    first
      | exact .keep ⟨rfl, rfl, trivial, rfl, rfl, hev⟩ .nil
      | exact .keep ⟨rfl, rfl, trivial, rfl, rfl, hev⟩
          (.keep ⟨rfl, rfl, trivial, rfl, rfl, hev⟩ .nil)

/-- The events of checks that the relation runs in a state of the input (`stateCheckEvents`)
and in a state of the output whose store agrees with the input's off the heap's names and binds
`$heap` to the input's heap, which the input's store leaves unbound, have the same values. -/
theorem stateCheckEvents_htrace {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {cs : List (Cmd CortexExpression)} (hc : ∀ c ∈ cs, ChkCmd Γ (.cmd c)) {s s' : CState}
    (hf : s'.env.factory = s.env.factory) (hσ : OffHeap s.env.store s'.env.store)
    (hh : s'.env.store (ident heapVar) = some s.heap) (hn : s.env.store (ident heapVar) = none)
    (hT : StampsOff s.times s'.times) :
    HTrace (stateCheckEvents (Program.unordered Γ).ctx cs s)
      (stateCheckEvents (Program.unordered Γ').ctx cs s') := by
  obtain ⟨-, het, hee⟩ := ctx_erase hrun
  have hcmd : eraseCmd (Program.unordered Γ').ctx = eraseCmd (Program.unordered Γ).ctx := by
    funext c; simp only [eraseCmd, eraseRhs, hee, het]
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    simp only [stateCheckEvents, List.flatMap_cons] at ih ⊢
    refine HTrace.append ?_ (ih fun c' h' => hc c' (.tail _ h'))
    rw [hf, hcmd]
    cases hr : (eraseCmd (Program.unordered Γ).ctx c).readsHeap
    · exact checkEvents_htrace_noHeap hrun (hc c (.head _)) hr hσ
    · simp only [ite_true, CState.checkStore, heapStore_bound (h := s'.heap) hh]
      have hoff := offHeap_heapStore (h := s.heap) (h' := s'.heap) hσ
      rw [heapStore_bound hh] at hoff
      obtain ⟨l, e, md, hce', he, hu⟩ := hc c (.head _)
      have hev : Core.Expression.eval s.env.factory (s'.times.bind s'.env.store)
          (eraseExpr (Program.unordered Γ).ctx e) = Core.Expression.eval s.env.factory
            (s.times.bind (heapStore s.env.store s.heap)) (eraseExpr (Program.unordered Γ).ctx e) :=
        LExpr.denoteEval_congr (T := Core.CoreLParams) (M := s.env.factory) _ fun x ty hx => by
          rw [ctx_eraseExpr] at hx
          rcases ChkCmd.reserved he hu x ty hx with h | rfl
          · exact hT.bind hoff h
          · rw [Stamps.bind_heap, Stamps.bind_heap, heapIdent_eq, hh]
            simp only [heapStore, hn, Option.none_or]; simp [heapVar, readHeapVar, ident]
      simp only [IRCmd.cmd.injEq] at hce'
      rcases hce' with rfl | rfl <;>
        simp only [checkEvents, hee, eraseCmd, Cmd.emittedEvents, List.flatMap_cons,
          List.flatMap_nil, List.append_nil] <;>
        exact .keep ⟨rfl, rfl, trivial, rfl, rfl, hev⟩ .nil

/-- The conditions of the contract of a procedure of the input name no variable with the prefix
`$heap`. -/
theorem run_contractOff {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p : Procedure}
    (hp : p ∈ Γ.procedures) :
    (∀ pre ∈ p.requires, ∀ x ∈ LocExpr.fvs pre.cond,
      ¬ pfx.isPrefixOf x.name) ∧
    ∀ post ∈ p.ensures, ∀ x ∈ LocExpr.fvs post.cond,
      reservedName x.name = false := by
  constructor
  · intro pre hpre x hx
    exact run_names_off hrun _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨p, hp, List.mem_append_right _ (List.mem_map.2
        ⟨x, List.mem_append_left _ (List.mem_flatMap.2 ⟨pre, hpre, hx⟩), rfl⟩)⟩)))
  · intro post hpost x hx
    exact run_reserved_off hrun _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨p, hp, List.mem_append_right _ (List.mem_map.2
        ⟨x, List.mem_append_right _ (List.mem_flatMap.2 ⟨post, hpost, hx⟩), rfl⟩)⟩)))

/-- The erasure in the output keeps the inserted safety fact of `x` at a type `t` that has one
(`hasSafeT`). -/
theorem ctx_eraseExpr_entryAllocated {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    (x : Core.Expression.Ident) {t : LMonoTy} (ht : hasSafeT t = true) :
    eraseExpr (Program.unordered Γ').ctx (entryAllocatedT x t) =
      safeT t (apiVar heapVar) (apiVar x.name) := by
  obtain ⟨hm, -, -⟩ := ctx_erase hrun
  have h := ctx_eraseMono Γ
  exact eraseExpr_entryAllocated (Γ := (Program.unordered Γ').ctx)
    (hS := run_sfNamesPlain' (Γ' := Γ') hrun)
    (by rw [hm, h]; exact run_eraseMono_heapTy hrun)
    (by rw [hm, h]; exact run_eraseMono_compositeTy hrun)
    (by rw [hm, h]; exact run_eraseMono_bool hrun) (by rw [hm, h]; exact run_eraseMono_safe hrun ht)
    x

/-- The precondition events of a call of the output's procedure are the input's, followed by the
assumptions of the free preconditions `addRefContract` adds, which hold. -/
theorem requiresEvents_htrace {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p p' : Procedure}
    (hp : p ∈ Γ.procedures) (hl : LoweredProc Γ p p') {md : MD} {f : Fac} {σ₀ σ₀' : Store}
    (hσ : OffHeap σ₀ σ₀') (hh : σ₀' heapIdent = σ₀ heapIdent)
    (hx : LowerGlobals.isEntry p = false → ∀ x t, (x, t) ∈ refInputs Γ p →
      Core.Expression.eval f σ₀' (safeT t (apiVar heapVar) (apiVar x.name)) =
        some (HasBool.ttVal (P := Core.Expression) f)) :
    HTrace (requiresEvents (Program.unordered Γ).ctx p md f σ₀)
      (requiresEvents (Program.unordered Γ').ctx p' md f σ₀') := by
  obtain ⟨-, -, hee⟩ := ctx_erase hrun
  have hce : eraseExpr (Program.unordered Γ).ctx = eraseExpr Γ := by
    exact ctx_eraseExpr _
  have hoff := (run_contractOff hrun hp).1
  have hfree : ∀ qs : List Precondition, (∀ q ∈ qs, q.free = true ∧
      Core.Expression.eval f σ₀' (eraseExpr (Program.unordered Γ').ctx q.cond) =
        some (HasBool.ttVal (P := Core.Expression) f)) →
      HTrace [] (qs.map fun pre => (if pre.free then Event.assume else Event.check)
        { factory := f, store := σ₀', label := s!"requires_{p.name}",
          expr := eraseExpr (Program.unordered Γ').ctx pre.cond,
          metadata := MetaData.toCore (preconditionMd md pre) }) := by
    intro qs hqs
    induction qs with
    | nil => exact .nil
    | cons q qs ih =>
      obtain ⟨hq1, hq2⟩ := hqs q (.head _)
      simp only [List.map_cons, hq1, ↓reduceIte]
      exact .assume hq2 (ih fun q' h => hqs q' (.tail _ h))
  have hext : ∀ {t t' u : Trace Core.Expression}, HTrace t t' → HTrace [] u → HTrace t (t' ++ u) :=
    fun h hu => by simpa using h.append hu
  simp only [requiresEvents, hl.requires, hl.name, List.map_append]
  refine hext ?_ ?_
  · have hkeep : ∀ pres : List Precondition, (∀ pre ∈ pres, pre ∈ p.requires) →
        HTrace (pres.map fun pre => (if pre.free then Event.assume else Event.check)
          { factory := f, store := σ₀, label := s!"requires_{p.name}",
            expr := eraseExpr (Program.unordered Γ).ctx pre.cond,
            metadata := MetaData.toCore (preconditionMd md pre) })
        (pres.map fun pre => (if pre.free then Event.assume else Event.check)
          { factory := f, store := σ₀', label := s!"requires_{p.name}",
            expr := eraseExpr (Program.unordered Γ).ctx pre.cond,
            metadata := MetaData.toCore (preconditionMd md pre) }) := by
      intro pres hpres
      induction pres with
      | nil => exact .nil
      | cons pre pres ih =>
        have hev : Core.Expression.eval f σ₀' (eraseExpr (Program.unordered Γ).ctx pre.cond) =
            Core.Expression.eval f σ₀ (eraseExpr (Program.unordered Γ).ctx pre.cond) := by
          rw [hce]; exact eval_heapAgree (hsf := run_sfReadsOK (Γ := Γ) hrun)
            (hoff pre (hpres pre (.head _))) hσ hh
        simp only [List.map_cons]
        split <;> exact .keep ⟨rfl, rfl, trivial, rfl, rfl, hev⟩
          (ih fun q hq => hpres q (.tail _ hq))
    rw [hee]
    exact hkeep p.requires fun _ h => h
  · split
    · exact .nil
    · rename_i he
      refine hfree _ fun q hq => ?_
      simp only [refRequires, List.mem_map] at hq
      obtain ⟨⟨x, t⟩, hx', rfl⟩ := hq
      refine ⟨rfl, ?_⟩
      obtain ⟨_, -, hst⟩ := mem_refInputs hx'
      rw [ctx_eraseExpr_entryAllocated hrun x (safeMono?_some hst).2]
      exact hx (Bool.eq_false_iff.2 he) x t hx'

/-- The globals of the input have no prefix `$heap`. -/
theorem run_globalsOff {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    NamesOff (Γ.globals.map Prod.fst) := fun x hx => by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  have hres := run_global_reserved hrun (List.mem_map.mpr ⟨y, hy, rfl⟩)
  simp only [reservedName, Bool.or_eq_false_iff] at hres
  simp [hres.1]

/-- The entry values a postcondition of the output reads, at a name without the prefix `$heap`
but `old $heap`, are the input's, from entry stores that agree off the heap's names, for
parameters without that prefix. -/
theorem entryOld_agree {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {ins outs : List Core.Expression.Ident} (hins : NamesOff ins) {σ₀ σ₀' : Store}
    (hσ : OffHeap σ₀ σ₀') {x : Core.Expression.Ident} (hx : ¬ pfx.isPrefixOf x.name)
    (hxo : x ≠ Core.CoreIdent.mkOld heapVar) :
    entryOld (Program.unordered Γ').ctx ins outs σ₀' x =
      entryOld (Program.unordered Γ).ctx ins outs σ₀ x := by
  have hglo := run_globalsOff hrun
  obtain ⟨procs, -, rfl⟩ := run_ok hrun
  simp only [entryOld, Program.ctx, List.map_append, List.map_cons, List.map_nil,
    List.append_assoc, List.find?_append]
  have hh : [ident heapVar].find? (fun g => Core.CoreIdent.mkOld g.name == x) = none := by
    simp only [List.find?_cons, List.find?_nil]
    rw [show (Core.CoreIdent.mkOld (ident heapVar).name == x) = false from
      beq_false_of_ne (Ne.symm hxo)]
  cases hg : (Γ.globals.map Prod.fst).find? (fun g => Core.CoreIdent.mkOld g.name == x) with
  | some g =>
    simp only [Option.some_or]
    exact hσ g (hglo g (List.mem_of_find?_eq_some hg))
  | none =>
    simp only [Option.none_or, hh]
    cases hi : (ins.filter (· ∈ outs)).find? (fun g => Core.CoreIdent.mkOld g.name == x) with
    | some g =>
      exact hσ g (hins g (List.mem_filter.mp (List.mem_of_find?_eq_some hi)).1)
    | none =>
      simp only
      split
      · exact hσ x hx
      · rfl

/-- A condition whose erasure reads only `stampName`s (`LocExpr.hfvs`) has the same value in two
stores that agree at those names. -/
theorem eval_stamped {f : Fac} {σ σ' : Store} (Γ : UnorderedProgram) {e : Expr}
    (he : ∀ x ∈ LocExpr.hfvs e .current Γ.sfReads, stampName x.name = true)
    (hσ : ∀ x : Core.Expression.Ident, stampName x.name = true → σ' x = σ x) :
    Core.Expression.eval f σ' (eraseExpr Γ e) = Core.Expression.eval f σ (eraseExpr Γ e) :=
  LExpr.denoteEval_congr (T := Core.CoreLParams) (M := f) _ fun x ty hx =>
    hσ x (he x (LocExpr.freeVars_lower Γ e x ty hx))

/-- A name that is no `old` name of another, and no input but an output, is undefined in the
entry values a postcondition reads. -/
theorem entryOld_none {Γ : UnorderedProgram} {ins outs : List Core.Expression.Ident} {σ₀ : Store}
    {x : Core.Expression.Ident} (hx : ∀ g : String, Core.CoreIdent.mkOld g ≠ x)
    (hin : x ∉ ins ∨ x ∈ outs) : entryOld Γ ins outs σ₀ x = none := by
  simp only [entryOld]
  rw [List.find?_eq_none.mpr fun g _ => by simpa using hx g.name]
  simp only
  split
  · rename_i h; rcases hin with hin | hin <;> simp_all
  · rfl

/-- In the output, a postcondition reads `old $heap` as the entry value of `$heap`. -/
theorem entryOld_oldHeap {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    (ins outs : List Core.Expression.Ident) (σ₀ : Store) :
    entryOld (Program.unordered Γ').ctx ins outs σ₀ (Core.CoreIdent.mkOld heapVar) =
      σ₀ (ident heapVar) := by
  have hglo := run_globalsOff hrun
  obtain ⟨procs, -, rfl⟩ := run_ok hrun
  simp only [entryOld, Program.ctx, List.map_append, List.map_cons, List.map_nil,
    List.append_assoc, List.find?_append]
  have hg : (Γ.globals.map Prod.fst).find?
      (fun g => Core.CoreIdent.mkOld g.name == Core.CoreIdent.mkOld heapVar) = none := by
    refine List.find?_eq_none.mpr fun g hg he => ?_
    have hn : g.name = heapVar := by
      simp only [beq_iff_eq, Core.CoreIdent.mkOld, Identifier.mk.injEq, and_true] at he
      exact (String.append_right_inj _).mp he
    exact hglo g hg (by rw [hn]; exact pfx_heapVar)
  have hb : (Core.CoreIdent.mkOld (ident heapVar).name == Core.CoreIdent.mkOld heapVar) = true :=
    beq_self_eq_true _
  simp only [hg, Option.none_or, List.find?_cons, hb, Option.some_or]

/-- In the input, a postcondition reads no entry value at `old $heap`, for parameters without the
prefix `$heap` and not named `old $heap`. -/
theorem entryOld_oldHeap_none {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {ins outs : List Core.Expression.Ident} (hins : NamesOff ins)
    (hino : ∀ x ∈ ins, x ≠ Core.CoreIdent.mkOld heapVar) (σ₀ : Store) :
    entryOld (Program.unordered Γ).ctx ins outs σ₀ (Core.CoreIdent.mkOld heapVar) = none := by
  have hglo := run_globalsOff hrun
  have hne : ∀ g : Core.Expression.Ident, ¬ pfx.isPrefixOf g.name →
      (Core.CoreIdent.mkOld g.name == Core.CoreIdent.mkOld heapVar) = false := fun g hg =>
    beq_false_of_ne fun he => hg (by
      have : g.name = heapVar := by
        simpa [Core.CoreIdent.mkOld, Core.CoreIdent.oldStr] using congrArg (·.name) he
      rw [this]; exact pfx_heapVar)
  have hg : (Γ.globals.map Prod.fst).find?
      (fun g => Core.CoreIdent.mkOld g.name == Core.CoreIdent.mkOld heapVar) = none :=
    List.find?_eq_none.2 fun g hg' => by simp [hne g (hglo g hg')]
  have hi : (ins.filter (· ∈ outs)).find?
      (fun g => Core.CoreIdent.mkOld g.name == Core.CoreIdent.mkOld heapVar) = none :=
    List.find?_eq_none.2 fun g hg' => by
      simp [hne g (hins g (List.mem_filter.mp hg').1)]
  have hn : ¬ (Core.CoreIdent.mkOld heapVar ∈ ins ∧ Core.CoreIdent.mkOld heapVar ∉ outs) :=
    fun h => hino _ h.1 rfl
  simp only [entryOld, Program.ctx, List.find?_append, hg, hi, Option.none_or, hn, ite_false]

/-- The stamped store at `old $heap` is the value of the recorded entry heap, for a recorded entry
store that binds no `$heap`. -/
theorem Stamps.bind_oldHeap {T : Stamps} {σ : Store} (hn : T.entry.store heapIdent = none) :
    T.bind σ (Core.CoreIdent.mkOld heapVar) = some T.entry.heap := by
  have : T.bind σ (Core.CoreIdent.mkOld heapVar) = T.entry.read σ heapIdent := by
    unfold Stamps.bind; rfl
  rw [this]
  simp [EntryVals.read, hn]

/-- **The stores that postconditions of the input and of the output read agree at a `stampName`**,
from entry stores that agree off the heap's names, the output's binding `$heap` to the recorded
entry heap, with stamps that agree off those names (`StampsOff`), and current stores that agree off
those names and at `$heap`, for parameters without the prefix `$heap` and not named `old $heap`. -/
theorem postStore_stamp {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {ins outs : List Core.Expression.Ident} (hins : NamesOff ins)
    (hino : ∀ x ∈ ins, x ≠ Core.CoreIdent.mkOld heapVar) {σ₀ σ₀' : Store} (hσ₀ : OffHeap σ₀ σ₀')
    {T T' : Stamps} (hT : StampsOff T T') (hE : σ₀' heapIdent = some T.entry.heap)
    {σ σ' : Store} (hσ : OffHeap σ σ') (hh : σ' heapIdent = σ heapIdent)
    {x : Core.Expression.Ident} (hx : stampName x.name = true) :
    postStore (entryOld (Program.unordered Γ').ctx ins outs σ₀') (T'.bind σ') x =
      postStore (entryOld (Program.unordered Γ).ctx ins outs σ₀) (T.bind σ) x := by
  have hnm : ∀ g : String, Core.CoreIdent.mkOld g ≠ heapIdent := fun g e =>
    mkOld_ne_heapVar g (congrArg (·.name) (e.trans heapIdent_eq))
  have hin : heapIdent ∉ ins ∨ heapIdent ∈ outs := .inl (heapIdent_eq ▸ heapVar_not_mem hins)
  by_cases h1 : x = heapIdent
  · subst h1
    simp only [postStore, entryOld_none (Γ := (Program.unordered Γ').ctx) hnm hin,
      entryOld_none (Γ := (Program.unordered Γ).ctx) hnm hin, Option.none_or, Stamps.bind_heap, hh]
  by_cases h2 : x = Core.CoreIdent.mkOld heapVar
  · subst h2
    simp only [postStore, entryOld_oldHeap hrun ins outs σ₀', ← heapIdent_eq, hE,
      entryOld_oldHeap_none hrun hins hino σ₀, Option.some_or, Option.none_or,
      Stamps.bind_oldHeap hT.1.2.1]
  have hxp : ¬ pfx.isPrefixOf x.name :=
    (stampName_off hx).resolve_left fun e => h1 (eq_heapIdent_of_name e)
  simp only [postStore, entryOld_agree hrun hins hσ₀ hxp h2, hT.bind_stamp hσ hh hx]

/-- Assumptions of conditions whose erasures read only `stampName`s, captured in two stores that
agree at those names, have the same values. -/
theorem assumes_keep {Γ : UnorderedProgram} {f : Fac} {P P' : Store}
    (hP : ∀ x : Core.Expression.Ident, stampName x.name = true → P' x = P x)
    (posts : List Postcondition)
    (hst : ∀ q ∈ posts, ∀ x ∈ LocExpr.hfvs q.cond .current Γ.sfReads, stampName x.name = true) :
    HTrace (posts.map fun post => .assume ⟨f, P, post.label, eraseExpr Γ post.cond, MetaData.toCore post.md⟩)
      (posts.map fun post => .assume ⟨f, P', post.label, eraseExpr Γ post.cond, MetaData.toCore post.md⟩) := by
  induction posts with
  | nil => exact .nil
  | cons q qs ih =>
    simp only [List.map_cons]
    exact .keep ⟨rfl, rfl, trivial, rfl, rfl, eval_stamped Γ (hst q (.head _)) hP⟩
      (ih fun q' h => hst q' (.tail _ h))

/-- The postcondition events of a call of the output's abstract procedure are the input's,
followed by the assumptions of the free postconditions `addRefContract` adds, which hold. -/
theorem assumeEnsures_htrace {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p p' : Procedure}
    (hp : p ∈ Γ.procedures) (hl : LoweredProc Γ p p') {f : Fac} {σ₀ σ₀' σ₁ σ₁' : Store}
    {h₀ h₀' : SemValue}
    (hσ₀ : OffHeap σ₀ σ₀') (hn₀ : σ₀ heapIdent = none) (hh₀ : σ₀' heapIdent = some h₀)
    (hσ₁ : OffHeap σ₁ σ₁') (hh₁ : σ₁' heapIdent = σ₁ heapIdent)
    (hx : LowerGlobals.isEntry p = false → ∀ q ∈ refEnsures Γ p,
      Core.Expression.eval f (postStore (entryOld (Program.unordered Γ').ctx
        (p.inputs.map Prod.fst) (p.outputs.map Prod.fst) σ₀') ((Stamps.init σ₀' h₀').bind σ₁'))
        (eraseExpr (Program.unordered Γ').ctx q.cond) =
          some (HasBool.ttVal (P := Core.Expression) f)) :
    HTrace (assumeEnsuresEvents (Program.unordered Γ).ctx p f σ₀ h₀ σ₁)
      (assumeEnsuresEvents (Program.unordered Γ').ctx p' f σ₀' h₀' σ₁') := by
  obtain ⟨-, -, hee⟩ := ctx_erase hrun
  rw [assumeEnsuresEvents, assumeEnsuresEvents]
  unfold postEventsAt
  have hins := (run_paramsOff hrun hp).1
  have hino : ∀ x ∈ p.inputs.map Prod.fst, x ≠ Core.CoreIdent.mkOld heapVar := fun x hx he => by
    obtain ⟨xt, hxt, rfl⟩ := List.mem_map.mp hx
    have h := (reservedName_eq_false (run_paramsReserved hrun hp xt
      (List.mem_append_left _ hxt))).2.1
    exact h (congrArg (·.name) he)
  have hT : StampsOff (Stamps.init σ₀ h₀) (Stamps.init σ₀' h₀') := StampsOff.init hσ₀ hn₀ hh₀
  have hpost : ∀ x : Core.Expression.Ident, stampName x.name = true →
      postStore (entryOld (Program.unordered Γ').ctx (p.inputs.map Prod.fst)
        (p.outputs.map Prod.fst) σ₀') ((Stamps.init σ₀' h₀').bind σ₁') x =
      postStore (entryOld (Program.unordered Γ).ctx (p.inputs.map Prod.fst)
        (p.outputs.map Prod.fst) σ₀) ((Stamps.init σ₀ h₀).bind σ₁) x := fun x hx =>
    postStore_stamp hrun hins hino hσ₀ hT hh₀ hσ₁ hh₁ hx
  have hfree : ∀ qs : List Postcondition, (∀ q ∈ qs,
      Core.Expression.eval f (postStore (entryOld (Program.unordered Γ').ctx
        (p.inputs.map Prod.fst) (p.outputs.map Prod.fst) σ₀') ((Stamps.init σ₀' h₀').bind σ₁'))
        (eraseExpr (Program.unordered Γ').ctx q.cond) =
          some (HasBool.ttVal (P := Core.Expression) f)) →
      HTrace [] (qs.map fun post => Event.assume
        { factory := f,
          store := postStore (entryOld (Program.unordered Γ').ctx (p.inputs.map Prod.fst)
            (p.outputs.map Prod.fst) σ₀') ((Stamps.init σ₀' h₀').bind σ₁'),
          label := post.label, expr := eraseExpr (Program.unordered Γ').ctx post.cond,
          metadata := MetaData.toCore post.md }) := by
    intro qs hqs
    induction qs with
    | nil => exact .nil
    | cons q qs ih =>
      simp only [List.map_cons]
      exact .assume (hqs q (.head _)) (ih fun q' h => hqs q' (.tail _ h))
  have hext : ∀ {t t' u : Trace Core.Expression}, HTrace t t' → HTrace [] u → HTrace t (t' ++ u) :=
    fun h hu => by simpa using h.append hu
  simp only [hl.ensures, hl.inputs, hl.outputs, List.map_append]
  refine hext ?_ ?_
  · rw [hee]
    exact assumes_keep (Γ := (Program.unordered Γ).ctx) hpost p.ensures
      fun q hq => ctx_sfReads Γ ▸ run_stampNames_post hrun hp hq
  · split
    · exact .nil
    · rename_i he
      exact hfree _ (hx (Bool.eq_false_iff.2 he))

/-- `Heap.grows(old $heap, $heap)` holds in a store whose `old $heap` holds a heap `h` and whose
`$heap` holds a heap `h'` that allocates what `h` allocates. -/
theorem eval_growsT {Γ : UnorderedProgram} {f : Fac} (hm : HeapApiModel Γ f) {P : Store}
    {h h' : SemValue} (hP0 : P (Core.CoreIdent.mkOld heapVar) = some h)
    (hP1 : P (ident heapVar) = some h') (hh : IsOfTy f h heapTy) (hh' : IsOfTy f h' heapTy)
    (hg : ∀ o, IsOfTy f o compositeTy →
      apiHolds f [("$h", h), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")) →
      apiHolds f [("$h", h'), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o"))) :
    Core.Expression.eval f P (growsT (apiVar (Core.CoreIdent.mkOld heapVar).name) (apiVar heapVar)) =
      some (HasBool.ttVal (P := Core.Expression) f) := by
  have he : growsT (apiVar (Core.CoreIdent.mkOld heapVar).name) (apiVar heapVar) =
      (growsT (apiVar "$h") (apiVar "$h'")).substFvarsBy
        (apiRenameTo [("$h", (Core.CoreIdent.mkOld heapVar).name), ("$h'", heapVar)]) := by
    simp only [growsT, apiCall, LExpr.mkApp, List.foldr_cons, List.foldr_nil, apiVar,
      LExpr.substFvarsBy_app, LExpr.substFvarsBy_op, LExpr.substFvarsBy_read_identifier,
      apiRenameTo, List.lookup, String.reduceBEq, Option.map]
    first | rfl | simp [LExpr.replaceMetadata1]
  rw [he, eval_apiRenameTo (bs := [("$h", h), ("$h'", h')])]
  · exact (hm.grows h h' hh hh').mpr hg
  · intro x ty hx
    simp only [growsT, apiCall, freeVars_mkApp_cexpr, List.flatMap_cons, List.flatMap_nil, apiVar,
      LExpr.freeVars_read_identifier, LExpr.freeVars_op, List.append_nil, List.nil_append, List.cons_append,
      List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨_, rfl, hP0⟩
    · exact ⟨_, rfl, hP1⟩

/-- `$Heap.closed($heap)` holds in a store whose `$heap` holds a closed heap. -/
theorem eval_closedT {Γ : UnorderedProgram} {f : Fac} (hm : HeapApiModel Γ f) {P : Store}
    {h : SemValue} (hP : P (ident heapVar) = some h) (hh : IsOfTy f h heapTy)
    (hc : HeapClosed Γ f h) :
    Core.Expression.eval f P (closedT (apiVar heapVar)) =
      some (HasBool.ttVal (P := Core.Expression) f) := by
  have he : closedT (apiVar heapVar) =
      (closedT (apiVar "$h")).substFvarsBy (apiRenameTo [("$h", heapVar)]) := by
    simp only [closedT, apiCall, LExpr.mkApp, List.foldr_cons, List.foldr_nil, apiVar,
      LExpr.substFvarsBy_app, LExpr.substFvarsBy_op, LExpr.substFvarsBy_read_identifier,
      apiRenameTo, List.lookup, String.reduceBEq, Option.map]
    first | rfl | simp [LExpr.replaceMetadata1]
  rw [he, eval_apiRenameTo (bs := [("$h", h)])]
  · exact hm.closed h hh hc
  · intro x ty hx
    simp only [closedT, apiCall, freeVars_mkApp_cexpr, List.flatMap_cons, List.flatMap_nil, apiVar,
      LExpr.freeVars_read_identifier, LExpr.freeVars_op, List.append_nil, List.nil_append, List.mem_cons,
      Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    obtain ⟨rfl, -⟩ := hx
    exact ⟨_, rfl, hP⟩

/-- The erasure in the output keeps the inserted conditions `Heap.grows` and `Heap.closed`. -/
theorem ctx_eraseExpr_growsClosed {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') (a b : String) :
    eraseExpr (Program.unordered Γ').ctx (growsT (mkFvar a) (mkFvar b)) =
        growsT (apiVar a) (apiVar b) ∧
      eraseExpr (Program.unordered Γ').ctx (closedT (mkFvar b)) = closedT (apiVar b) := by
  obtain ⟨hm, -, -⟩ := ctx_erase hrun
  have hH : eraseMono (Program.unordered Γ').ctx heapTy = heapTy := by
    rw [hm, ctx_eraseMono]; exact run_eraseMono_heapTy hrun
  have hB : eraseMono (Program.unordered Γ').ctx .bool = .bool := by
    rw [hm, ctx_eraseMono]; exact run_eraseMono_bool hrun
  constructor <;>
    simp [UnorderedProgram.findStateFunc?_eq_none_of_not_plain (Γ := (Program.unordered Γ').ctx)
        (run_sfNamesPlain' (Γ' := Γ') hrun), plainName, closedName,
        eraseExpr, LocExpr.lower, Location.lower, growsT, closedT,
        apiCall, LExpr.mkApp, apiVar,
      mkFvar, eraseMono_arrow, hH, hB]

/-- The free postconditions `addRefContract` adds to an abstract procedure hold after a call of
it in the output: the results of a reference type hold references safe in the new heap `h'`,
which grows the heap `h` the call entered with, and `h'` is closed. -/
theorem refEnsures_hold {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p : Procedure}
    (hp : p ∈ Γ.procedures) {f : Fac} (hm : HeapApiModel (Program.unordered Γ).ctx f)
    {σ₀' σ₁ σ₁' : Store} {h h' : SemValue}
    (hσ₁ : ∀ y : Core.Expression.Ident, ¬ pfx.isPrefixOf y.name → (∀ z, y ≠ oldIdent z) →
      σ₁' y = σ₁ y)
    (hh0 : σ₀' (ident heapVar) = some h) (hh1 : σ₁' (ident heapVar) = some h')
    (hht : IsOfTy f h heapTy) (hht' : IsOfTy f h' heapTy)
    (hg : ∀ o, IsOfTy f o compositeTy →
      apiHolds f [("$h", h), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")) →
      apiHolds f [("$h", h'), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")))
    (hcl : HeapClosed (Program.unordered Γ).ctx f h') (hss : StoreSafe f h' σ₁)
    (hres : ∀ y t, (y, t) ∈ refResults Γ p → ∃ v, σ₁ y = some v ∧ IsOfTy f v t)
    (hnin : ∀ y t, (y, t) ∈ refResults Γ p →
      y ∉ p.inputs.map Prod.fst ∨ y ∈ p.outputs.map Prod.fst) :
    ∀ q ∈ refEnsures Γ p, Core.Expression.eval f (postStore (entryOld (Program.unordered Γ').ctx
        (p.inputs.map Prod.fst) (p.outputs.map Prod.fst) σ₀') σ₁')
        (eraseExpr (Program.unordered Γ').ctx q.cond) =
      some (HasBool.ttVal (P := Core.Expression) f) := by
  have hins := (run_paramsOff hrun hp).1
  have hP1 : postStore (entryOld (Program.unordered Γ').ctx (p.inputs.map Prod.fst)
      (p.outputs.map Prod.fst) σ₀') σ₁' (ident heapVar) = some h' := by
    simp only [postStore, entryOld_none (fun g => fun e => mkOld_ne_heapVar g (congrArg (·.name) e))
      (.inl (heapVar_not_mem hins)), Option.none_or, hh1]
  intro q hq
  have hc : q.cond ∈ (refEnsures Γ p).map (·.cond) := List.mem_map_of_mem hq
  rw [refEnsures_conds, List.mem_append] at hc
  rcases hc with hc | hc
  · obtain ⟨⟨y, t⟩, hy, hyc⟩ := List.mem_map.mp hc
    obtain ⟨ty, hyt, hst⟩ := mem_refResults hy
    have hts := (safeMono?_some hst).2
    rw [← hyc, ctx_eraseExpr_entryAllocated hrun y hts]
    obtain ⟨v, hv, hvt⟩ := hres y t hy
    have hyp : (∃ p ∈ Γ.procedures, y.name ∈ (p.inputs ++ p.outputs).map (·.1.name)) ∨
        y.name ∈ Γ.globals.map (·.1.name) := by
      rcases List.mem_append.mp hyt with hy' | hy'
      · exact .inl ⟨p, hp, List.mem_map.mpr ⟨(y, ty), List.mem_append_right _ hy', rfl⟩⟩
      · simp only [writtenGlobals, List.mem_filter] at hy'
        exact .inr (List.mem_map.mpr ⟨(y, ty), hy'.1, rfl⟩)
    have hyo : ¬ pfx.isPrefixOf y.name := by
      rcases hyp with ⟨p₁, hp₁, hy₁⟩ | hy₁
      · obtain ⟨⟨z, t⟩, hz, he⟩ := List.mem_map.mp hy₁
        have hz' : (z, t) ∈ p₁.inputs ++ p₁.outputs := hz
        have h₁ := run_paramsOff hrun hp₁
        rw [← he]
        rcases List.mem_append.mp hz' with hz' | hz'
        · exact h₁.1 _ (List.mem_map.mpr ⟨_, hz', rfl⟩)
        · exact h₁.2.1 _ (List.mem_map.mpr ⟨_, hz', rfl⟩)
      · obtain ⟨⟨z, t⟩, hz, he⟩ := List.mem_map.mp hy₁
        rw [← he]; exact run_globalsOff hrun _ (List.mem_map.mpr ⟨_, hz, rfl⟩)
    have hPy : postStore (entryOld (Program.unordered Γ').ctx (p.inputs.map Prod.fst)
        (p.outputs.map Prod.fst) σ₀') σ₁' y = some v := by
      simp only [postStore, entryOld_none (fun g e => run_oldClean hrun hyp g
        (congrArg (·.name) e).symm) (hnin y t hy), Option.none_or,
        hσ₁ y hyo (fun z e => run_oldClean hrun hyp z.name (congrArg (·.name) e)), hv]
    exact eval_entryAllocated hm hP1 hPy hts hht' hvt (hss y v hv)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    obtain ⟨hG, hC⟩ := ctx_eraseExpr_growsClosed hrun (Core.CoreIdent.mkOld heapVar).name heapVar
    rcases hc with hc | hc <;> rw [hc]
    · rw [hG]
      refine eval_growsT hm ?_ hP1 hht hht' hg
      simp only [postStore, entryOld_oldHeap hrun, hh0, Option.some_or]
    · rw [hC]
      exact eval_closedT hm hP1 hht' hcl

end -- public section

end Cortex.HeapExplicit
