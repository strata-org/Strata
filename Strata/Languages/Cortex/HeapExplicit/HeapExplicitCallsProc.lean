/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicit.HeapExplicitNew
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.SafeRefsProps
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicit
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitProps
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitSim
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitNew
import all Strata.Languages.Cortex.LowerGlobals

/-! # The output's procedures and calls

A procedure of the input is, in the output, the procedure with its body lowered, a free contract
added, and `$heap` added to its `modifies` clause. A call of it in the output passes the input's
globals and `$heap`, enters a store that is the input's entry store with the heap in `$heap`, and
copies back the input's globals and `$heap`.

## Key results

- `lowered_proc`: the output's procedure of a name, and how it is the input's.
-/

namespace Cortex.HeapExplicit

open Imperative Lambda Cortex.Sem

public section

/-- The output's procedure `p'` is the input's procedure `p` with its body lowered (an abstract
procedure stays abstract), the free contract of `addRefContract` added and `$heap` added to its
`modifies` clause. -/
structure LoweredProc (Γ : UnorderedProgram) (p p' : Procedure) : Prop where
  name : p'.name = p.name
  inputs : p'.inputs = p.inputs
  outputs : p'.outputs = p.outputs
  throws : p'.throws = p.throws
  md : p'.md = p.md
  isAbstract : p'.isAbstract = p.isAbstract
  modifies : p'.modifies = p.modifies.map (· ++ [ident heapVar])
  requires : p'.requires = p.requires ++ (if LowerGlobals.isEntry p then [] else refRequires Γ p)
  ensures : p'.ensures = p.ensures ++ (if LowerGlobals.isEntry p then [] else refEnsures Γ p)
  bodyNone : p.body = none → p'.body = none
  bodySome : ∀ b, p.body = some b → ∃ b', p'.body = some b' ∧
    lowerBody Γ (entryRefInputs Γ p) (refParams Γ p) b = .ok b'

/-- The output's procedure of a name is the input's, lowered (`LoweredProc`). -/
theorem lowered_proc {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {n : ProcName}
    {p : Procedure} (h : (Program.unordered Γ).ctx.findProcedure? n = some p) :
    ∃ p', (Program.unordered Γ').ctx.findProcedure? n = some p' ∧ LoweredProc Γ p p' := by
  obtain ⟨ob, hob, hf⟩ := run_findProcedure hrun h
  refine ⟨_, hf, ?_⟩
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
    exact ⟨rfl, rfl, rfl, rfl, rfl, habs, rfl,
      by simp only [he', ↓reduceIte, List.append_nil]; rfl,
      by simp only [he', ↓reduceIte, List.append_nil]; rfl, hn, hb⟩
  · have he' : LowerGlobals.isEntry p = false := Bool.eq_false_iff.2 he
    exact ⟨rfl, rfl, rfl, rfl, rfl, habs, rfl,
      by simp only [he', Bool.false_eq_true, ↓reduceIte]; rfl,
      by simp only [he', Bool.false_eq_true, ↓reduceIte]; rfl, hn, hb⟩

/-- The variables of the safety fact of `x` at `t` (`entryAllocatedT`) are `$heap` and `x`. -/
theorem fvars_entryAllocated (x : Core.Expression.Ident) (t : LMonoTy) :
    ∀ y ∈ HasFvars.getFvars (P := CortexExpression) (entryAllocatedT x t),
      y = ident heapVar ∨ y = x := by
  intro y hy
  simp only [entryAllocatedT, safeT] at hy
  split at hy <;>
  simp only [orT, isNullT, nullableValueT, WFLFunc.opExprL, LFuncG.opExprL, LFuncG.opExpr,
    LFuncDefined.opExpr, allocatedT, apiCall, LExpr.mkApp, List.foldr_cons, List.foldr_nil,
    mkFvar, HasFvars.getFvars, LocExpr.fvs, Lambda.LExpr.getVars_op, Lambda.LExpr.getVars_read,
    Lambda.LExpr.getVars_app, Location.vars_var, Location.children_var, List.flatMap_nil,
    List.nil_append, List.cons_append, List.append_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hy <;>
  rcases hy with rfl | rfl | rfl <;> simp [ident, heapVar, readHeapVar]

/-- The variables of `Heap.grows(old $heap, $heap)` are `old $heap` and `$heap`, and that of
`$Heap.closed($heap)` is `$heap`. -/
theorem fvars_growsClosed :
    (∀ y ∈ HasFvars.getFvars (P := CortexExpression)
      (growsT (mkFvar (Core.CoreIdent.mkOld heapVar).name) (mkFvar heapVar)),
      y.name = (Core.CoreIdent.mkOld heapVar).name ∨ y.name = heapVar) ∧
    ∀ y ∈ HasFvars.getFvars (P := CortexExpression) (closedT (mkFvar heapVar)), y.name = heapVar := by
  constructor <;> intro y hy <;>
    simp only [growsT, closedT, apiCall, LExpr.mkApp, List.foldr_cons, List.foldr_nil, mkFvar,
      HasFvars.getFvars, LocExpr.fvs, Lambda.LExpr.getVars_op,
      Lambda.LExpr.getVars_read,
      Lambda.LExpr.getVars_app,
      Location.vars_var, Location.children_var,
      List.flatMap_nil, List.nil_append,
      List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hy
  · rcases hy with rfl | rfl <;> simp
  · rcases hy with rfl; rfl

/-- A name `old g` is not `$heap`. -/
theorem mkOld_ne_heapVar (g : String) : (Core.CoreIdent.mkOld g).name ≠ heapVar := by
  intro h
  have hh := congrArg (fun s : String => s.toList.head?) h
  simp [Core.CoreIdent.mkOld, Core.CoreIdent.oldStr, heapVar, readHeapVar] at hh

/-- The conditions of postconditions appended one by one, each with the condition of its
entry, are the conditions of the start followed by those of the entries. -/
private theorem foldl_conds {α : Type _} (f : List Postcondition → α × Expr → Postcondition)
    (hf : ∀ acc lc, (f acc lc).cond = lc.2) : ∀ (cs : List (α × Expr)) acc,
    (cs.foldl (fun acc lc => acc ++ [f acc lc]) acc).map (·.cond) =
      acc.map (·.cond) ++ cs.map (·.2)
  | [], acc => by simp
  | c :: cs, acc => by simp [foldl_conds f hf cs, hf]

/-- The conditions of the free postconditions `refEnsures` adds. -/
theorem refEnsures_conds (Γ : UnorderedProgram) (p : Procedure) :
    (refEnsures Γ p).map (·.cond) =
      (refResults Γ p).map (fun xt => entryAllocatedT xt.1 xt.2) ++
        [growsT (mkFvar (Core.CoreIdent.mkOld heapVar).name) (mkFvar heapVar),
          closedT (mkFvar heapVar)] := by
  simp only [refEnsures]
  rw [foldl_conds _ (fun _ _ => rfl)]
  simp

/-- The free postconditions `refEnsures` adds have no time binder. -/
theorem refEnsures_timePure (Γ : UnorderedProgram) (p : Procedure) :
    ∀ q ∈ refEnsures Γ p, q.cond.timePure = true := by
  intro q hq
  have hm : q.cond ∈ (refEnsures Γ p).map (·.cond) := List.mem_map_of_mem hq
  rw [refEnsures_conds] at hm
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨xt, -, he⟩ | he | he
  · rw [← he]
    exact safeT_timePure rfl rfl
  · rw [he]
    rfl
  · rw [he]
    rfl

/-- An input of `p` with a safety fact (`refInputs`), at the erased type `t`, is an input of `p`
whose type erases to `t`, which has one (`safeMono?`). -/
theorem mem_refInputs {Γ : UnorderedProgram} {p : Procedure} {x : Core.Expression.Ident}
    {t : LMonoTy} (h : (x, t) ∈ refInputs Γ p) :
    ∃ ty, (x, ty) ∈ p.inputs ∧ safeMono? Γ ty = some t := by
  simp only [refInputs, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨x', ty⟩, hx, t', ht, rfl, rfl⟩ := h
  exact ⟨ty, hx, ht⟩

/-- A result of `p` with a safety fact (`refResults`), at the erased type `t`, is an output or a
global `p` may write whose type erases to `t`, which has one (`safeMono?`). -/
theorem mem_refResults {Γ : UnorderedProgram} {p : Procedure} {x : Core.Expression.Ident}
    {t : LMonoTy} (h : (x, t) ∈ refResults Γ p) :
    ∃ ty, (x, ty) ∈ p.outputs ++ writtenGlobals Γ p ∧ safeMono? Γ ty = some t := by
  simp only [refResults, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨x', ty⟩, hx, t', ht, rfl, rfl⟩ := h
  exact ⟨ty, hx, ht⟩

/-- No parameter of a procedure of the input and no global is named `old g`. -/
theorem run_oldClean {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {x : String}
    (hx : (∃ p ∈ Γ.procedures, x ∈ (p.inputs ++ p.outputs).map (·.1.name)) ∨
      x ∈ Γ.globals.map (·.1.name)) (g : String) :
    x ≠ (Core.CoreIdent.mkOld g).name := by
  have h := (run_refChecks hrun).2.1
  simp only [paramsOldClean, oldParam?, Option.isNone_iff_eq_none, List.find?_eq_none,
    List.mem_append, List.mem_flatMap, Bool.not_eq_true] at h
  intro e
  have hpre : Core.CoreIdent.oldStr.isPrefixOf x = true := by
    rw [e]
    simp only [Core.CoreIdent.mkOld]
    unfold String.isPrefixOf
    rw [String.startsWith_string_iff]
    simp [String.toList_append]
  rcases hx with ⟨p, hp, hx⟩ | hx <;> obtain ⟨⟨x', tx⟩, hx', rfl⟩ := List.mem_map.mp hx
  · exact absurd hpre (by rw [h (x', tx) (.inl ⟨p, hp, List.mem_append.mp hx'⟩)]; decide)
  · exact absurd hpre (by rw [h (x', tx) (.inr hx')]; decide)

/-- A global of the input is neither `$heap` nor `old $heap`, nor has the prefix `$heap`. -/
theorem run_global_reserved {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {g : String}
    (hg : g ∈ Γ.globals.map (·.1.name)) : reservedName g = false :=
  run_reserved_off hrun g (List.mem_append_left _ (List.mem_append_left _ (by
    simp only [programNames, List.mem_append]; exact .inr hg)))

/-- The globals that the output's procedure's contract reads, among the input's, are those that
the input's procedure's contract reads, for a global the procedure does not write. -/
theorem contractReads_lowered {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p p' : Procedure}
    (hp : p ∈ Γ.procedures) (hl : LoweredProc Γ p p') {g : String}
    (hg : g ∈ Γ.globals.map (·.1.name)) (hw : g ∉ (writtenGlobals Γ p).map (·.1.name)) :
    (p'.contractReads ((Γ.globals ++ [(ident heapVar, mono heapTy)]).map (·.1.name))).contains g =
      (p.contractReads (Γ.globals.map (·.1.name))).contains g := by
  have hres := run_global_reserved hrun hg
  obtain ⟨hpfx, hoh, -⟩ := reservedName_eq_false hres
  have hgh : g ≠ heapVar := fun e => by
    subst e
    exact absurd pfx_heapVar (by rw [show (ident heapVar).name = heapVar from rfl, hpfx]; decide)
  have hpar : ∀ x ∈ (p.inputs ++ p.outputs).map (·.1.name), x ≠ (Core.CoreIdent.mkOld g).name :=
    fun x hx => run_oldClean hrun (.inl ⟨p, hp, hx⟩) g
  have hgl : ∀ x ∈ Γ.globals.map (·.1.name), x ≠ (Core.CoreIdent.mkOld g).name :=
    fun x hx => run_oldClean hrun (.inr hx) g
  have hmk : (Core.CoreIdent.mkOld g).name ≠ heapVar := mkOld_ne_heapVar g
  have hmk' : (Core.CoreIdent.mkOld g).name ≠ (Core.CoreIdent.mkOld heapVar).name := fun e =>
    hgh ((String.append_right_inj _).mp e)
  have hx : ∀ e ∈ (if LowerGlobals.isEntry p then [] else refRequires Γ p).map (·.cond) ++
      (if LowerGlobals.isEntry p then [] else refEnsures Γ p).map (·.cond),
      g ∉ (p.inputs ++ p.outputs).map (·.1.name) → ∀ y ∈ HasFvars.getFvars (P := CortexExpression) e,
      y.name ≠ g ∧ y.name ≠ (Core.CoreIdent.mkOld g).name := by
    intro e he hnp y hy
    have hpv : ∀ x : Core.Expression.Ident, x.name ∈ (p.inputs ++ p.outputs).map (·.1.name) →
        y = x → y.name ≠ g ∧ y.name ≠ (Core.CoreIdent.mkOld g).name := fun x hx e' => by
      subst e'
      exact ⟨fun e => hnp (e ▸ hx), hpar _ hx⟩
    have hhv : y = ident heapVar → y.name ≠ g ∧ y.name ≠ (Core.CoreIdent.mkOld g).name :=
      fun e => by subst e; exact ⟨Ne.symm hgh, Ne.symm hmk⟩
    split at he
    · simp at he
    · rw [refEnsures_conds, List.mem_append] at he
      rcases he with he | he
      · simp only [refRequires, List.map_map, List.mem_map, Function.comp_def] at he
        obtain ⟨⟨x, t⟩, hx, rfl⟩ := he
        rcases fvars_entryAllocated x t y hy with h1 | h1
        · exact hhv h1
        · refine hpv x ?_ h1
          simp only [refInputs, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at hx
          obtain ⟨⟨x', ty⟩, hx', -, -, rfl, -⟩ := hx
          exact List.mem_map.mpr ⟨(x', ty), List.mem_append_left _ hx', rfl⟩
      · rw [List.mem_append] at he
        rcases he with he | he
        · obtain ⟨⟨x, t⟩, hx, rfl⟩ := List.mem_map.mp he
          rcases fvars_entryAllocated x t y hy with h1 | h1
          · exact hhv h1
          · subst h1
            simp only [refResults, List.mem_filterMap, List.mem_append, Option.map_eq_some_iff,
              Prod.mk.injEq] at hx
            obtain ⟨⟨x', ty⟩, hx' | hx', -, -, rfl, -⟩ := hx
            · exact hpv _ (List.mem_map.mpr ⟨(x', ty), List.mem_append_right _ hx', rfl⟩) rfl
            · refine ⟨fun e => hw (e ▸ List.mem_map.mpr ⟨(x', ty), hx', rfl⟩), hgl _ ?_⟩
              simp only [writtenGlobals, List.mem_filter] at hx'
              exact List.mem_map.mpr ⟨(x', ty), hx'.1, rfl⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · rcases fvars_growsClosed.1 y hy with h1 | h1 <;> rw [h1]
            · exact ⟨Ne.symm hoh, Ne.symm hmk'⟩
            · exact ⟨Ne.symm hgh, Ne.symm hmk⟩
          · rw [fvars_growsClosed.2 y hy]; exact ⟨Ne.symm hgh, Ne.symm hmk⟩
  unfold Procedure.contractReads
  rw [Bool.eq_iff_iff]
  simp only [hl.requires, hl.ensures, hl.inputs, hl.outputs, List.contains_iff_mem, List.mem_filter,
    List.map_append, List.mem_append, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_true]
  have hext : ∀ e ∈ (if LowerGlobals.isEntry p then [] else refRequires Γ p).map (·.cond) ++
      (if LowerGlobals.isEntry p then [] else refEnsures Γ p).map (·.cond),
      ((p.inputs.map (·.1.name) ++ p.outputs.map (·.1.name)).contains g = false) →
      (g ∈ (HasFvars.getFvars (P := CortexExpression) e).map (·.name) ∨
        (Core.CoreIdent.mkOld g).name ∈ (HasFvars.getFvars (P := CortexExpression) e).map (·.name)) →
      False := by
    intro e he hnp hv
    have hnp' : g ∉ (p.inputs ++ p.outputs).map (·.1.name) := by
      rw [List.map_append]; simpa using hnp
    rcases hv with hv | hv <;> obtain ⟨y, hy, hyn⟩ := List.mem_map.mp hv
    · exact (hx e he hnp' y hy).1 hyn
    · exact (hx e he hnp' y hy).2 hyn
  constructor
  · rintro ⟨-, hnp, e, he, hv⟩
    refine ⟨hg, hnp, e, ?_, hv⟩
    rcases he with (h1 | h2) | (h3 | h4)
    · exact .inl h1
    · exact (hext e (List.mem_append_left _ h2) hnp hv).elim
    · exact .inr h3
    · exact (hext e (List.mem_append_right _ h4) hnp hv).elim
  · rintro ⟨hg, hnp, e, he, hv⟩
    exact ⟨.inl hg, hnp, e, he.elim (fun h => .inl (.inl h)) (fun h => .inr (.inl h)), hv⟩

/-- Adding `$heap` to a `modifies` clause changes which other globals it names in no way. -/
theorem modifiesOf_lowered {Γ : UnorderedProgram} {p p' : Procedure} (hl : LoweredProc Γ p p')
    {g : String} (hg : g ≠ heapVar) : p'.modifiesOf [g] = p.modifiesOf [g] := by
  simp only [Procedure.modifiesOf, hl.modifies]
  cases p.modifies with
  | none => rfl
  | some ms =>
    have h : ((ms ++ [ident heapVar]).any fun m => m.name == g) = ms.any fun m => m.name == g := by
      simp [ident, Ne.symm hg]
    simp only [Option.map_some, List.filter_cons, List.filter_nil, h]

/-- A global of a list is among those of it that a list of names names exactly when its name is
among them. -/
theorem any_filter_name {G : List (Core.Expression.Ident × LTy)} {R : List String}
    {g : Core.Expression.Ident × LTy} (hg : g ∈ G) :
    ((G.filter fun x => R.contains x.1.name).any fun x => x.1 == g.1) = R.contains g.1.name := by
  rw [Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨x, hx, he⟩
    rw [beq_iff_eq] at he
    rw [← he]
    exact (List.mem_filter.mp hx).2
  · intro h
    exact ⟨g, List.mem_filter.mpr ⟨hg, h⟩, beq_self_eq_true _⟩

/-- The globals a call of the output's procedure passes are the input's, and `$heap`. -/
theorem callGlobals_lowered {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p p' : Procedure}
    (hp : p ∈ Γ.procedures) (hl : LoweredProc Γ p p') :
    callGlobals (Program.unordered Γ').ctx p' =
      callGlobals (Program.unordered Γ).ctx p ++ [ident heapVar] := by
  have hbn : p'.body.isNone = p.body.isNone := by
    cases hb : p.body with
    | none => rw [hl.bodyNone hb]
    | some b => obtain ⟨b', hb', -⟩ := hl.bodySome b hb; rw [hb']; rfl
  have hms : p'.modifies.isSome = p.modifies.isSome := by
    rw [hl.modifies]; cases p.modifies <;> rfl
  obtain ⟨procs, -, rfl⟩ := run_ok hrun
  unfold callGlobals
  simp only [Program.ctx, hbn, hms]
  split
  · rw [List.filter_append, List.map_append]
    congr 1
    · congr 1
      refine List.filter_congr fun g hg => ?_
      have hgn : g.1.name ∈ Γ.globals.map (·.1.name) := List.mem_map.mpr ⟨g, hg, rfl⟩
      have hgh : g.1.name ≠ heapVar := fun e => by
        have hres := run_global_reserved hrun hgn
        simp only [reservedName, Bool.or_eq_false_iff] at hres
        exact absurd pfx_heapVar (by rw [show (ident heapVar).name = heapVar from rfl, ← e, hres.1]; decide)
      unfold contractGlobals
      rw [any_filter_name (List.mem_append_left _ hg), any_filter_name hg,
        modifiesOf_lowered hl hgh]
      cases hm : (p.modifiesOf [g.1.name]).contains g.1.name
      · rw [contractReads_lowered hrun hp hl hgn]
        intro hw
        obtain ⟨g', hg', he⟩ := List.mem_map.mp hw
        simp only [writtenGlobals, List.mem_filter] at hg'
        rw [he] at hg'
        rw [hm] at hg'
        exact Bool.false_ne_true hg'.2
      · simp
    · obtain ⟨ms, hms'⟩ : ∃ ms, p.modifies = some ms := Option.isSome_iff_exists.mp (by
        rename_i h; simp only [Bool.and_eq_true] at h; exact h.2)
      simp [Procedure.modifiesOf, hl.modifies, hms', ident]
  · simp

/-- The globals a call of the output's procedure may write are the input's, and `$heap`. -/
theorem writtenGlobals_lowered {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p p' : Procedure}
    (hl : LoweredProc Γ p p') :
    writtenGlobals (Program.unordered Γ').ctx p' =
      writtenGlobals (Program.unordered Γ).ctx p ++ [(ident heapVar, mono heapTy)] := by
  obtain ⟨procs, -, rfl⟩ := run_ok hrun
  unfold writtenGlobals
  simp only [Program.ctx, List.filter_append]
  congr 1
  · refine List.filter_congr fun g hg => ?_
    have hgh : g.1.name ≠ heapVar := fun e => by
      have hres := run_global_reserved hrun (List.mem_map.mpr ⟨g, hg, rfl⟩)
      simp only [reservedName, Bool.or_eq_false_iff] at hres
      exact absurd pfx_heapVar (by rw [show (ident heapVar).name = heapVar from rfl, ← e, hres.1]; decide)
    rw [modifiesOf_lowered hl hgh]
  · cases hm : p.modifies <;> simp [Procedure.modifiesOf, hl.modifies, hm, ident]

/-! ## Stores that agree off the heap's names, through writes of other names -/

/-- The names `xs` have no prefix `$heap`. -/
@[expose] def NamesOff (xs : List Core.Expression.Ident) : Prop :=
  ∀ x ∈ xs, ¬ pfx.isPrefixOf x.name

/-- Initializing a name without the prefix `$heap` in two stores that agree off the heap's names
keeps them agreeing, and keeps the second one's heap names. -/
theorem initState_offHeap {σ σ₁ σ' : Store} {x : Core.Expression.Ident} {v : SemValue}
    (h : InitState Core.Expression σ x v σ₁) (hx : ¬ pfx.isPrefixOf x.name) (hσ : OffHeap σ σ') :
    InitState Core.Expression σ' x v (bind σ' x v) ∧ OffHeap σ₁ (bind σ' x v) ∧
      ∀ y, pfx.isPrefixOf y.name → bind σ' x v y = σ' y := by
  cases h with
  | init hn hs hr =>
  refine ⟨.init ((hσ x hx).trans hn) (by simp [bind]) fun y hy => by simp [bind, Ne.symm hy],
    offHeap_bind hσ hs hr, fun y hy => ?_⟩
  have hyx : y ≠ x := fun e => hx (e ▸ hy)
  simp [bind, hyx]

/-- Updating a name without the prefix `$heap` in two stores that agree off the heap's names
keeps them agreeing, and keeps the second one's heap names. -/
theorem updateState_offHeap {σ σ₁ σ' : Store} {x : Core.Expression.Ident} {v : SemValue}
    (h : UpdateState Core.Expression σ x v σ₁) (hx : ¬ pfx.isPrefixOf x.name) (hσ : OffHeap σ σ') :
    UpdateState Core.Expression σ' x v (bind σ' x v) ∧ OffHeap σ₁ (bind σ' x v) ∧
      ∀ y, pfx.isPrefixOf y.name → bind σ' x v y = σ' y := by
  cases h with
  | update hn hs hr =>
  refine ⟨.update ((hσ x hx).trans hn) (by simp [bind]) fun y hy => by simp [bind, Ne.symm hy],
    offHeap_bind hσ hs hr, fun y hy => ?_⟩
  have hyx : y ≠ x := fun e => hx (e ▸ hy)
  simp [bind, hyx]

/-- `initState_offHeap` for a list of names. -/
theorem initStates_offHeap {σ σ₁ σ' : Store} {xs : List Core.Expression.Ident} {vs : List SemValue}
    (h : InitStates σ xs vs σ₁) (hx : NamesOff xs) (hσ : OffHeap σ σ') :
    ∃ σ₁', InitStates σ' xs vs σ₁' ∧ OffHeap σ₁ σ₁' ∧
      ∀ y, pfx.isPrefixOf y.name → σ₁' y = σ' y := by
  induction h generalizing σ' with
  | init_none => exact ⟨σ', .init_none, hσ, fun _ _ => rfl⟩
  | init_some h₁ _ ih =>
    obtain ⟨h₁', hσ₁, hk₁⟩ := initState_offHeap h₁ (hx _ (.head _)) hσ
    obtain ⟨σ₂, h₂, hσ₂, hk₂⟩ := ih (fun x hx' => hx x (.tail _ hx')) hσ₁
    exact ⟨σ₂, .init_some h₁' h₂, hσ₂, fun y hy => (hk₂ y hy).trans (hk₁ y hy)⟩

/-- `updateState_offHeap` for a list of names. -/
theorem updateStates_offHeap {σ σ₁ σ' : Store} {xs : List Core.Expression.Ident}
    {vs : List SemValue} (h : UpdateStates σ xs vs σ₁) (hx : NamesOff xs) (hσ : OffHeap σ σ') :
    ∃ σ₁', UpdateStates σ' xs vs σ₁' ∧ OffHeap σ₁ σ₁' ∧
      ∀ y, pfx.isPrefixOf y.name → σ₁' y = σ' y := by
  induction h generalizing σ' with
  | update_none => exact ⟨σ', .update_none, hσ, fun _ _ => rfl⟩
  | update_some h₁ _ ih =>
    obtain ⟨h₁', hσ₁, hk₁⟩ := updateState_offHeap h₁ (hx _ (.head _)) hσ
    obtain ⟨σ₂, h₂, hσ₂, hk₂⟩ := ih (fun x hx' => hx x (.tail _ hx')) hσ₁
    exact ⟨σ₂, .update_some h₁' h₂, hσ₂, fun y hy => (hk₂ y hy).trans (hk₁ y hy)⟩

/-- Reading names without the prefix `$heap` reads the same values in two stores that agree off
the heap's names. -/
theorem readValues_offHeap {f : Fac} {σ σ' : Store} {xs : List Core.Expression.Ident}
    {vs : List SemValue} (h : ReadValues f σ xs vs) (hx : NamesOff xs) (hσ : OffHeap σ σ') :
    ReadValues f σ' xs vs := by
  induction h with
  | read_none => exact .read_none
  | read_some h₁ hv _ ih =>
    exact .read_some ((hσ _ (hx _ (.head _))).trans h₁) hv (ih fun x hx' => hx x (.tail _ hx'))

/-- Expressions without free variables of the prefix `$heap` evaluate the same way in two stores
that agree off the heap's names. -/
theorem evalExpressions_offHeap {f : Fac} {σ σ' : Store} {es : List CExpr} {vs : List SemValue}
    (h : EvalExpressions f σ es vs) (he : ∀ e ∈ es, ExprOffHeap e) (hσ : OffHeap σ σ') :
    EvalExpressions f σ' es vs := by
  induction h with
  | eval_none => exact .eval_none
  | eval_some hd hv _ ih =>
    have heo := he _ (List.mem_cons_self ..)
    refine .eval_some (fun y hy => ?_) ((eval_offHeap heo hσ).trans hv)
      (ih (fun e' he' => he e' (List.mem_cons_of_mem _ he')) hσ)
    have hy' : ¬ pfx.isPrefixOf y.name := by
      simp only [HasFvars.getFvars, Core.getVars_core_eq, List.mem_map] at hy
      obtain ⟨⟨y', ty⟩, hy', rfl⟩ := hy
      exact heo y' ty hy'
    rw [hσ y hy']
    exact hd y hy

/-! ## The entry of a call of the output's procedure -/

/-- The relation erases types and expressions the same way in the input and in the output. -/
theorem ctx_erase {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    eraseMono (Program.unordered Γ').ctx = eraseMono (Program.unordered Γ).ctx ∧
      eraseTy (Program.unordered Γ').ctx = eraseTy (Program.unordered Γ).ctx ∧
      eraseExpr (Program.unordered Γ').ctx = eraseExpr (Program.unordered Γ).ctx := by
  obtain ⟨hc, hk⟩ := run_keeps hrun
  have hm : eraseMono (Program.unordered Γ').ctx = eraseMono (Program.unordered Γ).ctx :=
    eraseMono_congr hc hk
  refine ⟨hm, ?_, ?_⟩ <;> funext x
  · cases x; simp only [eraseTy, hm]
  · exact LocExpr.lower_congr hm (fun r => run_findField (Γ := Γ) (Γ' := Γ') hrun r)
      (run_stateFunctions (Γ := Γ) (Γ' := Γ') hrun) hc
      (quantRange_congr hm hc hk (run_stateFunctions (Γ := Γ) (Γ' := Γ') hrun)) x

/-- An initialization of other names keeps the value of `z`. -/
theorem initStates_keep {σ σ₁ : Store} {xs : List Core.Expression.Ident} {vs : List SemValue}
    (h : InitStates σ xs vs σ₁) {z : Core.Expression.Ident} (hz : z ∉ xs) : σ₁ z = σ z := by
  induction h with
  | init_none => rfl
  | init_some h₁ _ ih =>
    cases h₁ with
    | init _ _ hr =>
    rw [ih fun hz' => hz (.tail _ hz'), hr z fun e => hz (e ▸ .head _)]

/-- An initialization of other names commutes with binding `z`. -/
theorem initStates_bind {σ σ₁ : Store} {xs : List Core.Expression.Ident} {vs : List SemValue}
    (h : InitStates σ xs vs σ₁) {z : Core.Expression.Ident} (hz : z ∉ xs) (w : SemValue) :
    InitStates (bind σ z w) xs vs (bind σ₁ z w) := by
  induction h with
  | init_none => exact .init_none
  | init_some h₁ _ ih =>
    have hxz := Ne.symm (List.ne_of_not_mem_cons hz)
    cases h₁ with
    | init hn hs hr =>
    refine .init_some (.init (by simp [bind, hxz, hn]) (by simp [bind, hxz, hs])
      fun y hy => ?_) (ih (List.not_mem_of_not_mem_cons hz))
    simp only [bind]
    split <;> simp_all

/-- `InitStates` of two lists in turn is `InitStates` of their concatenation. -/
theorem initStates_append {σ σ₁ σ₂ : Store} {xs ys : List Core.Expression.Ident}
    {vs ws : List SemValue} (h : InitStates σ xs vs σ₁) (h' : InitStates σ₁ ys ws σ₂) :
    InitStates σ (xs ++ ys) (vs ++ ws) σ₂ := by
  induction h with
  | init_none => exact h'
  | init_some h₁ _ ih => exact .init_some h₁ (ih h')

/-- `ReadValues` of two lists is `ReadValues` of their concatenation. -/
theorem readValues_append {f : Fac} {σ : Store} {xs ys : List Core.Expression.Ident}
    {vs ws : List SemValue} (h : ReadValues f σ xs vs) (h' : ReadValues f σ ys ws) :
    ReadValues f σ (xs ++ ys) (vs ++ ws) := by
  induction h with
  | read_none => exact h'
  | read_some h₁ hv _ ih => exact .read_some h₁ hv ih

/-- `$heap` is none of the names `xs` without the prefix `$heap`. -/
theorem heapVar_not_mem {xs : List Core.Expression.Ident} (hx : NamesOff xs) : ident heapVar ∉ xs :=
  fun h => hx _ h pfx_heapVar

/-- The parameters and the globals of the input have no prefix `$heap`. -/
theorem run_paramsOff {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p : Procedure}
    (hp : p ∈ Γ.procedures) : NamesOff (p.inputs.map Prod.fst) ∧ NamesOff (p.outputs.map Prod.fst) ∧
      NamesOff (Γ.globals.map Prod.fst) := by
  have hpar : ∀ x ∈ p.inputs ++ p.outputs, ¬ pfx.isPrefixOf x.1.name := fun x hx =>
    run_names_off hrun _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
      ⟨p, hp, List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨x, hx, rfl⟩))⟩)))
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hpar y (List.mem_append_left _ hy)
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hpar y (List.mem_append_right _ hy)
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have hres := run_global_reserved hrun (List.mem_map.mpr ⟨y, hy, rfl⟩)
    simp only [reservedName, Bool.or_eq_false_iff] at hres
    simp [hres.1]

/-- An input of a procedure of the input is no `old` name. -/
theorem run_inputs_ne_old {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p : Procedure}
    (hp : p ∈ Γ.procedures) {x : Core.Expression.Ident} (hx : x ∈ p.inputs.map Prod.fst) :
    ∀ z, x ≠ oldIdent z := fun z e =>
  run_oldClean hrun (.inl ⟨p, hp, by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.2 ⟨y, List.mem_append_left _ hy, rfl⟩⟩) z.name (congrArg Identifier.name e)

/-- The parameters of a procedure of the input are not reserved (`reservedName`). -/
theorem run_paramsReserved {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p : Procedure}
    (hp : p ∈ Γ.procedures) : ∀ x ∈ p.inputs ++ p.outputs, reservedName x.1.name = false :=
  fun x hx => run_reserved_off hrun _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨p, hp, List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.2 ⟨x, hx, rfl⟩))⟩)))


/-- The entry store of a call of the output's procedure, from a store that agrees with the
input's off the heap's names and holds the heap `h` in `$heap`, is the input's entry store with
`h` in `$heap`. -/
theorem callFrame_lowered {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p p' : Procedure}
    (hp : p ∈ Γ.procedures) (hl : LoweredProc Γ p p') {f : Fac} {σ σ' σ₀ : Store}
    {args : List Expr} {lhs : List Core.Expression.Ident} {h : SemValue}
    (hcf : CallFrame (Program.unordered Γ).ctx f σ p args lhs σ₀) (hσ : OffHeap σ σ')
    (hh : σ' (ident heapVar) = some h) (hhv : HasVal.value (P := Core.Expression) f h)
    (hargs : ∀ e ∈ args, ExprOffHeap (eraseExpr (Program.unordered Γ).ctx e))
    (hlhs : NamesOff lhs) :
    CallFrame (Program.unordered Γ').ctx f σ' p' args lhs (bind σ₀ (ident heapVar) h) ∧
      ∀ y, pfx.isPrefixOf y.name → σ₀ y = none := by
  obtain ⟨gvals, ins, outs, σG, σI, hrg, hig, hev, hii, hro, hio⟩ := hcf
  obtain ⟨hino, houto, hglo⟩ := run_paramsOff hrun hp
  obtain ⟨-, -, hee⟩ := ctx_erase hrun
  have hG : NamesOff (callGlobals (Program.unordered Γ).ctx p) := by
    intro x hx
    unfold callGlobals at hx
    split at hx <;> obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    · exact hglo _ (List.mem_map.mpr ⟨y, (List.mem_filter.mp hy).1, rfl⟩)
    · exact hglo _ (List.mem_map.mpr ⟨y, hy, rfl⟩)
  have hco : NamesOff ((chosenOutputs p).map Prod.fst) := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact houto _ (List.mem_map.mpr ⟨y, (List.mem_filter.mp hy).1, rfl⟩)
  have hσG : σG (ident heapVar) = none :=
    (initStates_keep hig (heapVar_not_mem hG)).trans rfl
  have hch : chosenOutputs p' = chosenOutputs p := by
    simp only [chosenOutputs, hl.inputs, hl.outputs]
  have hol : outOnlyLhs p' lhs = outOnlyLhs p lhs := by
    simp only [outOnlyLhs, hl.inputs, hl.outputs]
  have holo : NamesOff (outOnlyLhs p lhs) := fun x hx => by
    simp only [outOnlyLhs, List.mem_map, List.mem_filter] at hx
    obtain ⟨⟨y, o⟩, ⟨hyo, -⟩, rfl⟩ := hx
    exact hlhs y (List.of_mem_zip hyo).1
  refine ⟨⟨gvals ++ [h], ins, outs, bind σG (ident heapVar) h, bind σI (ident heapVar) h, ?_, ?_,
    ?_, ?_, ?_, ?_⟩, fun y hy => ?_⟩
  · rw [callGlobals_lowered hrun hp hl]
    exact readValues_append (readValues_offHeap hrg hG hσ) (.read_some hh hhv .read_none)
  · rw [callGlobals_lowered hrun hp hl]
    exact initStates_append hig (.init_some (.init hσG (by simp [bind])
      fun y hy => by simp [bind, Ne.symm hy]) .init_none)
  · rw [hee]
    exact evalExpressions_offHeap hev (fun e he => by
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he; exact hargs e' he') hσ
  · rw [hl.inputs]; exact initStates_bind hii (heapVar_not_mem hino) h
  · rw [hol]; exact readValues_offHeap hro holo hσ
  · rw [hch]; exact initStates_bind hio (heapVar_not_mem hco) h
  · have hy' : y ∉ callGlobals (Program.unordered Γ).ctx p := fun hm => hG y hm hy
    rw [initStates_keep hio (fun hm => hco y hm hy), initStates_keep hii (fun hm => hino y hm hy),
      initStates_keep hig hy']
    rfl

/-- `UpdateStates` of two lists in turn is `UpdateStates` of their concatenation. -/
theorem updateStates_append {σ σ₁ σ₂ : Store} {xs ys : List Core.Expression.Ident}
    {vs ws : List SemValue} (h : UpdateStates σ xs vs σ₁) (h' : UpdateStates σ₁ ys ws σ₂) :
    UpdateStates σ (xs ++ ys) (vs ++ ws) σ₂ := by
  induction h with
  | update_none => exact h'
  | update_some h₁ _ ih => exact .update_some h₁ (ih h')

/-- The copy back of the globals after a call of the output's procedure, from stores that agree
with the input's off the heap's names, is the input's, with the callee's `$heap` copied back. -/
theorem globalsBack_lowered {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p p' : Procedure}
    (hp : p ∈ Γ.procedures) (hl : LoweredProc Γ p p') {f : Fac} {σL σE σ' σL' σE' : Store}
    {hE hL : SemValue} (hgb : GlobalsBack (Program.unordered Γ).ctx f p σL σE σ')
    (hσL : OffHeap σL σL') (hσE : OffHeap σE σE') (hhE : σE' (ident heapVar) = some hE)
    (hhv : HasVal.value (P := Core.Expression) f hE) (hhL : σL' (ident heapVar) = some hL) :
    ∃ σ'', GlobalsBack (Program.unordered Γ').ctx f p' σL' σE' σ'' ∧ OffHeap σ' σ'' ∧
      σ'' (ident heapVar) = some hE ∧
      ∀ y, pfx.isPrefixOf y.name → y ≠ ident heapVar → σ'' y = σL' y := by
  obtain ⟨gvals, hr, hu⟩ := hgb
  have hG : NamesOff (callGlobals (Program.unordered Γ).ctx p) := by
    have hglo := (run_paramsOff hrun hp).2.2
    intro x hx
    unfold callGlobals at hx
    split at hx <;> obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    · exact hglo _ (List.mem_map.mpr ⟨y, (List.mem_filter.mp hy).1, rfl⟩)
    · exact hglo _ (List.mem_map.mpr ⟨y, hy, rfl⟩)
  obtain ⟨σ₁, hu₁, hσ₁, hk₁⟩ := updateStates_offHeap hu hG hσL
  refine ⟨bind σ₁ (ident heapVar) hE, ⟨gvals ++ [hE], ?_, ?_⟩, fun y hy => ?_, by simp [bind],
    fun y hy hyh => ?_⟩
  · rw [callGlobals_lowered hrun hp hl]
    exact readValues_append (readValues_offHeap hr hG hσE) (.read_some hhE hhv .read_none)
  · rw [callGlobals_lowered hrun hp hl]
    exact updateStates_append hu₁ (.update_some (.update ((hk₁ _ pfx_heapVar).trans hhL)
      (by simp [bind]) fun y hy => by simp [bind, Ne.symm hy]) .update_none)
  · have hyh : y ≠ ident heapVar := fun e => hy (e ▸ pfx_heapVar)
    simp [bind, hyh, hσ₁ y hy]
  · simp [bind, hyh, hk₁ y hy]

/-- Lists related element by element, appended, are related element by element. -/
theorem rel₂_append {α β : Type _} {R : α → β → Prop} {as bs : List α} {cs ds : List β}
    (h : List.Rel₂ R as cs) (h' : List.Rel₂ R bs ds) : List.Rel₂ R (as ++ bs) (cs ++ ds) := by
  induction h with
  | nil => exact h'
  | cons hr _ ih => exact .cons hr ih

/-- A havoc of two lists in turn is a havoc of their concatenation, and conversely. -/
theorem havocVars_append {f : Fac} {σ σ'' : Store} {xs ys : List Core.Expression.Ident} :
    Calls.HavocVars (P := Core.Expression) f σ (xs ++ ys) σ'' ↔
      ∃ σ', Calls.HavocVars (P := Core.Expression) f σ xs σ' ∧
        Calls.HavocVars (P := Core.Expression) f σ' ys σ'' := by
  induction xs generalizing σ with
  | nil => exact ⟨fun h => ⟨σ, .update_none, h⟩, fun ⟨_, h1, h2⟩ => by cases h1; exact h2⟩
  | cons x xs ih =>
    constructor
    · intro h
      cases h with
      | update_some hu ht h' =>
      obtain ⟨σ', h1, h2⟩ := ih.mp h'
      exact ⟨σ', .update_some hu ht h1, h2⟩
    · rintro ⟨σ', h1, h2⟩
      cases h1 with
      | update_some hu ht h' => exact .update_some hu ht (ih.mpr ⟨σ', h', h2⟩)

/-- A havoc of names without the prefix `$heap` in two stores that agree off the heap's names
keeps them agreeing, and keeps the second one's heap names. -/
theorem havocVars_offHeap {f : Fac} {σ σ₁ σ' : Store} {xs : List Core.Expression.Ident}
    (h : Calls.HavocVars (P := Core.Expression) f σ xs σ₁) (hx : NamesOff xs)
    (hσ : OffHeap σ σ') :
    ∃ σ₁', Calls.HavocVars (P := Core.Expression) f σ' xs σ₁' ∧ OffHeap σ₁ σ₁' ∧
      ∀ y, pfx.isPrefixOf y.name → σ₁' y = σ' y := by
  induction h generalizing σ' with
  | update_none => exact ⟨σ', .update_none, hσ, fun _ _ => rfl⟩
  | update_some hu ht _ ih =>
    have hx0 := hx _ (.head _)
    obtain ⟨hu', hσa, hka⟩ := updateState_offHeap hu hx0 hσ
    obtain ⟨σ₂, h₂, hσ₂, hk₂⟩ := ih (fun y hy => hx y (.tail _ hy)) hσa
    obtain ⟨prev, ty, hp, h1, h2⟩ := ht
    exact ⟨σ₂, .update_some hu' ⟨prev, ty, (hσ _ hx0).trans hp, h1, h2⟩ h₂, hσ₂,
      fun y hy => (hk₂ y hy).trans (hka y hy)⟩

/-- The havoc of a call of the output's abstract procedure, from an entry store that agrees with
the input's off the heap's names and holds the heap `h` in `$heap`, is the input's, with a new
heap `h'` in `$heap`. -/
theorem havoc_lowered {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p p' : Procedure}
    (hp : p ∈ Γ.procedures) (hl : LoweredProc Γ p p') {f : Fac} {σ₀ σ₁ σ₀' : Store}
    {h h' : SemValue} (hv : Havoc (Program.unordered Γ).ctx f p σ₀ σ₁) (hσ : OffHeap σ₀ σ₀')
    (hh : σ₀' (ident heapVar) = some h) (hht : IsOfTy f h heapTy) (hh' : IsOfTy f h' heapTy) :
    ∃ σ₁', Havoc (Program.unordered Γ').ctx f p' σ₀' σ₁' ∧ OffHeap σ₁ σ₁' ∧
      σ₁' (ident heapVar) = some h' ∧
      ∀ y, pfx.isPrefixOf y.name → y ≠ ident heapVar → σ₁' y = σ₀' y := by
  obtain ⟨-, houto, hglo⟩ := run_paramsOff hrun hp
  have hW : NamesOff ((writtenGlobals (Program.unordered Γ).ctx p).map Prod.fst) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hglo _ (List.mem_map.mpr ⟨y, (List.mem_filter.mp hy).1, rfl⟩)
  obtain ⟨σG, hhw, hho⟩ := havocVars_append.mp hv
  obtain ⟨σ₂, h₂, hσ₂, hk₂⟩ := havocVars_offHeap hhw hW hσ
  have hσ₃ : OffHeap σG (bind σ₂ (ident heapVar) h') := fun y hy => by
    have hyh : y ≠ ident heapVar := fun e => hy (e ▸ pfx_heapVar)
    simp [bind, hyh, hσ₂ y hy]
  obtain ⟨σ₄, h₄, hσ₄, hk₄⟩ := havocVars_offHeap hho houto hσ₃
  refine ⟨σ₄, ?_, hσ₄, ?_, fun y hy hyh => ?_⟩
  · simp only [Havoc, writtenGlobals_lowered hrun hl, List.map_append, List.map_cons,
      List.map_nil, hl.outputs, List.append_assoc, List.singleton_append]
    refine havocVars_append.mpr ⟨σ₂, h₂, .update_some (.update ((hk₂ _ pfx_heapVar).trans hh)
      (by simp [bind]) fun y hy => by simp [bind, Ne.symm hy])
      ⟨h, mono heapTy, (hk₂ _ pfx_heapVar).trans hh, hht, hh'⟩ h₄⟩
  · rw [hk₄ _ pfx_heapVar]; simp [bind]
  · rw [hk₄ y hy]; simp [bind, hyh, hk₂ y hy]

/-! ## Constrained parameters of the output's procedures -/

/-- Lists related element by element by a relation that keeps the name find related procedures
of a name, or none in both. -/
theorem find_rel₂' {R : Procedure → Procedure → Prop} (hR : ∀ {p p'}, R p p' → p'.name = p.name)
    (n : ProcName) : ∀ {l l' : List Procedure}, List.Rel₂ R l l' →
      (l.find? (·.name == n) = none ∧ l'.find? (·.name == n) = none) ∨
      ∃ p p', l.find? (·.name == n) = some p ∧ l'.find? (·.name == n) = some p' ∧ R p p'
  | _, _, .nil => .inl ⟨rfl, rfl⟩
  | a :: _, a' :: _, .cons ha hs => by
    rw [List.find?_cons, List.find?_cons, hR ha]
    split
    · exact .inr ⟨_, _, rfl, rfl, ha⟩
    · exact find_rel₂' hR n hs

/-- The procedures of the input and those of the output but those the pass adds (`arrayProcs`,
`Heap.new`), related: the same name, inputs and outputs. -/
theorem run_procs_rel₂ {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    ∃ ps, (Program.unordered Γ').ctx.procedures = ps ++ arrayProcs Γ ++ [heapNew] ∧
      List.Rel₂ (fun (p p' : Procedure) =>
        p'.name = p.name ∧ p'.inputs = p.inputs ∧ p'.outputs = p.outputs)
        Γ.procedures ps := by
  obtain ⟨procs, hm, rfl⟩ := run_ok hrun
  refine ⟨_, rfl, ?_⟩
  have h1 : List.Rel₂ (fun p q => ∃ ob, q = { p with body := ob }) Γ.procedures procs :=
    (mapM_except_rel₂ _ _ _ hm).imp fun {p q} hq => by
      obtain ⟨ob, -, hq⟩ := (Except.bind_is_ok _ _ _).mp hq
      simp only [pure, Except.pure, Except.ok.injEq] at hq
      exact ⟨_, hq.symm⟩
  refine (rel₂_map (fun p => (addRefContract Γ p).addModifies
    [ident heapVar]) h1).imp fun {p q} ⟨q', ⟨ob, hq'⟩, he⟩ => ?_
  subst he; subst hq'
  unfold addRefContract
  split <;> exact ⟨rfl, rfl, rfl⟩

/-- A name with a constrained type in the output is one with it in the input. -/
theorem constrainedName?_lowered {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    constrainedName? (Program.unordered Γ').ctx = constrainedName? (Program.unordered Γ).ctx := by
  have hc := (run_keeps hrun).2
  funext t; simp [constrainedName?, Program.ctx, hc]

/-- The constrained parameters of a procedure but those the pass adds are the same in the output
as in the input. -/
theorem procConstrained_lowered {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {q : ProcName}
    (hq : q ≠ heapNewName) (hq' : ∀ p ∈ arrayProcs Γ, p.name ≠ q) :
    procConstrained (Program.unordered Γ').ctx q = procConstrained (Program.unordered Γ).ctx q := by
  obtain ⟨ps, hps, hr⟩ := run_procs_rel₂ hrun
  unfold procConstrained
  rw [hps, List.reverse_append, List.find?_append, List.reverse_append, List.find?_append,
    constrainedName?_lowered hrun]
  have hn : [heapNew].reverse.find? (·.name == q) = none := by
    simp [heapNew, Ne.symm hq]
  have hA : (arrayProcs Γ).reverse.find? (·.name == q) = none :=
    List.find?_eq_none.2 fun p hp he => hq' p (List.mem_reverse.1 hp) (by simpa using he)
  rw [hn, hA, Option.none_or, Option.none_or]
  rcases find_rel₂' (fun h => h.1) q hr.reverse with ⟨h1, h2⟩ | ⟨p, p', h1, h2, hp1, hp2, hp3⟩
  · simp only [Program.ctx] at h1 ⊢; rw [h1, h2]
  · simp only [Program.ctx] at h1 ⊢; rw [h1, h2]; simp only [hp2, hp3]

/-- The input declares no procedure `Heap.new`. -/
theorem run_no_heapNew {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    ∀ p ∈ Γ.procedures, p.name ≠ heapNewName := fun p hp he =>
  run_not_declares hrun heapNewName (by simp [declaredNames]) (by
    simp only [programNames, List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨p, hp, he⟩))

/-- The inputs of the procedures the pass adds for arrays have no constrained type in the
output. -/
private theorem arrayProcs_inputs {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    ∀ p ∈ arrayProcs Γ, ∀ xt ∈ p.inputs, constrainedName? (Program.unordered Γ').ctx xt.2 = none := by
  have hc := run_heapNewClean hrun
  have hk := (run_keeps hrun).2
  simp only [heapNewClean, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
    Bool.or_eq_true, beq_iff_eq, not_or] at hc
  intro p hp xt hxt
  unfold arrayProcs at hp
  split at hp
  · cases hp
  · obtain rfl := List.mem_singleton.1 hp
    simp only [arrayTypesProc, List.mem_cons, List.not_mem_nil, or_false] at hxt
    subst hxt
    rcases arrayTys Γ with _ | ⟨a, as⟩
    · simp only [arrayCarrierTy, constrainedName?, conTyName?, mono, Option.filter, Program.ctx,
        hk, List.any_eq_true, beq_iff_eq, ite_eq_right_iff, reduceCtorEq, imp_false, not_exists,
        not_and]
      exact fun c h => (hc.1 c h).2
    · simp [arrayCarrierTy, constrainedName?, conTyName?, mono]

/-- The input declares no procedure with the name of one the pass adds for arrays. -/
theorem run_no_arrayProc {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    ∀ p ∈ Γ.procedures, ∀ a ∈ arrayProcs Γ, a.name ≠ p.name := by
  intro p hp a ha he
  have hd : a.name ∈ declaredNames Γ := by
    unfold declaredNames
    exact List.mem_append_right _ (List.mem_map_of_mem (f := (·.name)) ha)
  refine run_not_declares hrun a.name hd ?_
  simp only [programNames, List.mem_append, List.mem_map]
  exact Or.inl (Or.inr ⟨p, hp, he.symm⟩)

/-- No name of an implementation of a method is the name of a procedure the pass adds for
arrays. -/
theorem implName_not_arrayProc {Γ : UnorderedProgram} (c m : String) :
    ∀ a ∈ arrayProcs Γ, a.name ≠ implName c m := fun a ha he =>
  dollar_not_mem_arrayProcs ha (by
    rw [he]
    simp only [implName, String.toList_append, List.mem_append]
    exact Or.inl (Or.inr (by decide)))

/-- The checks before a call of a procedure whose inputs have no constrained type are none. -/
private theorem callPreChecks_none {Γ : UnorderedProgram} {q : ProcName} {args : List Expr}
    {md : MD} (h : ∀ t ∈ (procConstrained Γ q).1, t = none) : callPreChecks Γ q args md = [] := by
  refine List.flatMap_eq_nil_iff.2 fun ta hta => ?_
  obtain ⟨t?, a⟩ := ta
  rw [h t? (List.of_mem_zip hta).1]

/-- The checks before a call are the same in the output as in the input. -/
theorem callPreChecks_lowered {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') (q : ProcName)
    (args : List Expr) (md : MD) :
    callPreChecks (Program.unordered Γ').ctx q args md =
      callPreChecks (Program.unordered Γ).ctx q args md := by
  by_cases hq : q = heapNewName
  · subst hq
    have hn : (Program.unordered Γ).ctx.procedures.reverse.find? (·.name == heapNewName) = none :=
      List.find?_eq_none.mpr fun p hp he => run_no_heapNew hrun p (List.mem_reverse.mp hp)
        (by simpa using he)
    have h0 : procConstrained (Program.unordered Γ).ctx heapNewName = ([], []) := by
      simp only [procConstrained, hn]
    simp only [callPreChecks, procConstrained_heapNew hrun, h0]
    match args with
    | [] => rfl
    | [_] => rfl
    | _ :: _ :: as => simp
  by_cases hA : ∃ a ∈ arrayProcs Γ, a.name = q
  · obtain ⟨a, ha, rfl⟩ := hA
    have hn : (Program.unordered Γ).ctx.procedures.reverse.find? (·.name == a.name) = none :=
      List.find?_eq_none.mpr fun p hp he => run_no_arrayProc hrun p (List.mem_reverse.mp hp) a ha
        (beq_iff_eq.1 he).symm
    have h0 : procConstrained (Program.unordered Γ).ctx a.name = ([], []) := by
      simp only [procConstrained, hn]
    obtain ⟨ps, hps, -⟩ := run_procs_rel₂ hrun
    have hf : ∃ p ∈ arrayProcs Γ, (Program.unordered Γ').ctx.procedures.reverse.find?
        (·.name == a.name) = some p := by
      rw [hps, List.reverse_append, List.find?_append, List.reverse_append, List.find?_append]
      have hh : [heapNew].reverse.find? (·.name == a.name) = none := by
        simp [heapNew, Ne.symm (arrayProcs_ne_heapNew ha)]
      have hs : ((arrayProcs Γ).reverse.find? (·.name == a.name)).isSome :=
        List.find?_isSome.2 ⟨a, List.mem_reverse.2 ha, by simp⟩
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hs
      exact ⟨p, List.mem_reverse.1 (List.mem_of_find?_eq_some hp), by rw [hh, hp]; rfl⟩
    obtain ⟨p, hp, hfp⟩ := hf
    rw [callPreChecks_none (fun t ht => ?_), callPreChecks, h0]
    · rfl
    · simp only [procConstrained, hfp, List.mem_map] at ht
      obtain ⟨xt, hxt, rfl⟩ := ht
      exact arrayProcs_inputs hrun p hp xt hxt
  · simp only [callPreChecks, procConstrained_lowered hrun hq (fun a ha he => hA ⟨a, ha, he⟩),
      checkOf_congr (Γ := (Program.unordered Γ).ctx) (Γ' := (Program.unordered Γ').ctx)
        (run_keeps hrun).1 (run_keeps hrun).2]

/-- `flatMap` of two functions that agree on the list. -/
theorem flatMap_congr_mem {α β : Type _} {l : List α} {g h : α → List β}
    (hgh : ∀ x ∈ l, g x = h x) : l.flatMap g = l.flatMap h := by
  simp only [List.flatMap_def]; rw [List.map_congr_left hgh]

/-- The checks after a call of a procedure but `Heap.new`, into variables without the prefix
`$heap`, are the same in the output as in the input, for constrained variables that agree off the
heap's names. -/
theorem callPostChecks_lowered {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {q : ProcName}
    (hq : q ≠ heapNewName) (hq' : ∀ a ∈ arrayProcs Γ, a.name ≠ q)
    {vars vars' : List (String × String)} (hv : VarsAgree vars' vars)
    {lhs : List Core.Expression.Ident} (hl : NamesOff lhs) (md : MD) :
    callPostChecks (Program.unordered Γ').ctx vars' lhs q md =
      callPostChecks (Program.unordered Γ).ctx vars lhs q md := by
  obtain ⟨hk, hc⟩ := run_keeps hrun
  simp only [callPostChecks, procConstrained_lowered hrun hq hq']
  have hpost := flatMap_congr_mem (l := (procConstrained (Program.unordered Γ).ctx q).2.zip lhs)
      (g := fun tx => (match tx.1 with
        | some t => checkOf (Program.unordered Γ').ctx false t (mkFvar tx.2.name) md
        | none => []) ++ if vars'.lookup tx.2.name == tx.1 then [] else
        checkVar (Program.unordered Γ').ctx vars' true tx.2 md)
      (h := fun tx => (match tx.1 with
        | some t => checkOf (Program.unordered Γ).ctx false t (mkFvar tx.2.name) md
        | none => []) ++ if vars.lookup tx.2.name == tx.1 then [] else
        checkVar (Program.unordered Γ).ctx vars true tx.2 md) fun tx htx => by
      have hx := hl _ (List.of_mem_zip htx).2
      simp only [checkOf_congr (Γ := (Program.unordered Γ).ctx)
        (Γ' := (Program.unordered Γ').ctx) hk hc, hv tx.2.name hx,
        checkVar_congr (Γ := (Program.unordered Γ).ctx) (Γ' := (Program.unordered Γ').ctx) hk hc
          hv hx]
  split
  · exact congrArg (List.map _) hpost
  · exact hpost

/-- No name of an implementation of a method is `Heap.new`. -/
theorem implName_ne_heapNew (c m : String) : implName c m ≠ heapNewName := by
  intro h
  have hh := congrArg (fun s : String => '$' ∈ s.toList) h
  simp only [implName, String.toList_append, List.append_assoc, List.mem_append, heapNewName,
    String.reduceToList, List.mem_cons, Char.reduceEq, List.not_mem_nil, or_self, eq_iff_iff,
    iff_false, not_or] at hh
  exact hh.2.1 (by decide)

/-- A name but `Heap.new` names a procedure of the output exactly when it names one of the
input. -/
theorem findProcedure_isSome_lowered {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {n : ProcName} (hn : n ≠ heapNewName) (hn' : ∀ a ∈ arrayProcs Γ, a.name ≠ n) :
    ((Program.unordered Γ').ctx.findProcedure? n).isSome =
      ((Program.unordered Γ).ctx.findProcedure? n).isSome := by
  obtain ⟨ps, hps, hr⟩ := run_procs_rel₂ hrun
  have hA : (arrayProcs Γ).find? (·.name == n) = none :=
    List.find?_eq_none.2 fun p hp he => hn' p hp (by simpa using he)
  simp only [UnorderedProgram.findProcedure?, hps, List.find?_append, hA, Option.or_none]
  have hh : [heapNew].find? (·.name == n) = none := by simp [heapNew, Ne.symm hn]
  rcases find_rel₂' (fun h => h.1) n hr with ⟨h1, h2⟩ | ⟨p, p', h1, h2, -⟩
  · simp only [Program.ctx] at h1 ⊢; rw [h1, h2, hh]; rfl
  · simp only [Program.ctx] at h1 ⊢; rw [h1, h2]; rfl

/-- Virtual calls dispatch the same way in the output as in the input. -/
theorem dispatch_lowered {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    (Program.unordered Γ').ctx.dispatch = (Program.unordered Γ).ctx.dispatch := by
  have hc := (run_keeps hrun).1
  have hpar : (Program.unordered Γ').ctx.parents = (Program.unordered Γ).ctx.parents := by
    funext n; simp only [UnorderedProgram.parents, UnorderedProgram.findComposite?, Program.ctx, hc]
  have hanc : (Program.unordered Γ').ctx.ancestors = (Program.unordered Γ).ctx.ancestors := by
    funext n
    simp only [UnorderedProgram.ancestors, hpar, show (Program.unordered Γ').ctx.composites =
      (Program.unordered Γ).ctx.composites from hc]
    have hgo : ∀ k fr sn, UnorderedProgram.ancestors.go (Program.unordered Γ').ctx k fr sn =
        UnorderedProgram.ancestors.go (Program.unordered Γ).ctx k fr sn := by
      intro k
      induction k with
      | zero => intro fr sn; rfl
      | succ k ih => intro fr sn; cases fr <;> simp only [UnorderedProgram.ancestors.go, ih, hpar]
    rw [hgo]
  have hst : (Program.unordered Γ').ctx.isSubtypeTy = (Program.unordered Γ).ctx.isSubtypeTy := by
    funext a b
    exact isSubtypeTy_congr (p := (Program.unordered Γ').ctx) (q := (Program.unordered Γ).ctx) hc
      (run_keeps hrun).2 rfl rfl a b
  funext o m ty
  have hov : (Program.unordered Γ').ctx.overriders o m = (Program.unordered Γ).ctx.overriders o m := by
    simp only [UnorderedProgram.overriders, hanc,
      findProcedure_isSome_lowered hrun (implName_ne_heapNew _ m) (implName_not_arrayProc _ m),
      show (Program.unordered Γ').ctx.composites = (Program.unordered Γ).ctx.composites from hc]
  have hdt : (Program.unordered Γ').ctx.dispatchTargets o m = (Program.unordered Γ).ctx.dispatchTargets o m := by
    simp only [UnorderedProgram.dispatchTargets, hov, hanc,
      isSubtype_congr (p := (Program.unordered Γ').ctx) (q := (Program.unordered Γ).ctx) hc,
      show (Program.unordered Γ').ctx.composites = (Program.unordered Γ).ctx.composites from hc]
  simp only [UnorderedProgram.dispatch, hdt, hst]

end -- public section

end Cortex.HeapExplicit
