/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicitProps
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.SafeRefsProps
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.HeapExplicit
import all Strata.Languages.Cortex.HeapExplicitProps
import all Strata.DL.Lambda.IntBoolFactory

/-! # The lowered local commands simulate the input's

A command of the input that stays in its block (`LocalCmd`) runs, in the relation, as the
first command of its constraint-checked form (`checkedCmd`). The output runs the command's
lowering, each lowered command constraint-checked: a prefix that simulates the input's first
command, then the input's remaining checks, then the assumptions that hold after them.

## Key results

- `evalIRCmd_congr`, `runsNormally_congr`: a base command, a field read and a field write run
  the same way in two programs with the same composites and constrained types, as a program
  and the part of it the relation reads (`Program.ctx`).
- `runsNormally_keepsTy`: base commands keep the type of the value of each variable.
- `eraseMono_congr`: the erasure reads only the composites and the constrained types.
- `eval_entryAllocated`, `eraseExpr_entryAllocated`: the assumption that a safe reference is null
  or allocated holds, and the erasure keeps it.
- `lowered_simulates`: the prefix of a lowered local command's checked form runs from a state
  related to the input's and reaches one related to the input's after the command; the
  inserted assumptions after the input's checks hold.
-/

namespace Cortex.HeapExplicit

open Imperative Lambda Cortex.Sem

public section

/-! ## The relation runs a program as its context

The relation runs a program as the part it reads (`Program.ctx`), with the composites and the
constrained types of the program: a base command, a field read and a field write run in the
context as in the program. -/

/-- The erasure reads only the composites and the constrained types. -/
theorem eraseMono_congr {Γ₁ Γ₂ : UnorderedProgram} (hc : Γ₁.composites = Γ₂.composites)
    (hk : Γ₁.constrained = Γ₂.constrained) : eraseMono Γ₁ = eraseMono Γ₂ := by
  funext t; simp only [eraseMono, hk, eraseRefs_congr hc]

/-- A base command, a field read or a field write runs the same way in two programs with the
same composites and constrained types. -/
theorem evalIRCmd_congr {Γ₁ Γ₂ : UnorderedProgram} (hc : Γ₁.composites = Γ₂.composites)
    (hk : Γ₁.constrained = Γ₂.constrained) {s s' : CState} {c : IRCmd}
    {evs : Trace Core.Expression} (h : EvalIRCmd Γ₁ s c s' evs)
    (hl : (∃ b, c = .cmd b) ∨ (∃ x e r md, c = .readField x e r md) ∨
      ∃ e r w md, c = .writeField e r w md) : EvalIRCmd Γ₂ s c s' evs := by
  have hm := eraseMono_congr hc hk
  have he : eraseExpr Γ₁ = eraseExpr Γ₂ := by funext e; unfold eraseExpr; rw [hm]
  have ht : eraseTy Γ₁ = eraseTy Γ₂ := by funext t; cases t; simp only [eraseTy, hm]
  have hce : ceval Γ₁ = ceval Γ₂ := by funext f σ e; simp only [ceval, he]
  have hf : Γ₁.findField? = Γ₂.findField? := by
    funext r; simp only [UnorderedProgram.findField?, UnorderedProgram.findComposite?, hc]
  have hfm : fieldMonoTy Γ₁ = fieldMonoTy Γ₂ := by funext d; simp only [fieldMonoTy, hm]
  cases h with
  | @baseState _ b _ _ hbs hs hr =>
    have hb : eraseCmd Γ₁ b = eraseCmd Γ₂ b := by simp only [eraseCmd, he, ht]
    exact .baseState (hb ▸ hbs) hs hr
  | @check _ b _ _ hr hev =>
    have hb : eraseCmd Γ₁ b = eraseCmd Γ₂ b := by simp only [eraseCmd, he, ht]
    exact .check hr (hb ▸ hev)
  | readField a b c d e f g =>
    have hr : readEvents Γ₁ = readEvents Γ₂ := by
      funext; simp only [readEvents, hfm, he]
    rw [hce] at a; rw [hf] at d; rw [hfm] at e
    exact hr ▸ .readField a b c d e f g
  | writeField a b c d e f g h =>
    rw [hce] at a d; rw [hf] at f; rw [hfm] at g h
    exact .writeField a b c d e f g h
  | _ => rcases hl with ⟨_, ⟨⟩⟩ | ⟨_, _, _, _, ⟨⟩⟩ | ⟨_, _, _, _, ⟨⟩⟩

/-- Base commands that run normally run the same way in two programs with the same composites
and constrained types. -/
theorem runsNormally_congr {Γ₁ Γ₂ : UnorderedProgram} (hc : Γ₁.composites = Γ₂.composites)
    (hk : Γ₁.constrained = Γ₂.constrained) {s s' : CState} {cs : List IRCmd}
    {evs : Trace Core.Expression}
    (h : RunsNormally Γ₁ s cs s' evs) (hb : ∀ c ∈ cs, ∃ b, c = .cmd b) :
    RunsNormally Γ₂ s cs s' evs := by
  induction h with
  | nil => exact .nil
  | cons h₁ hn _ ih =>
    exact .cons (evalIRCmd_congr hc hk h₁ (.inl (hb _ (.head _)))) hn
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

/-! ## The inserted assumptions hold -/

/-- The renaming of the API variables `$h` and `$o` to `$heap` and `x`. -/
private def entryRename (x : Core.Expression.Ident) : Core.Expression.Ident → Option Expr := fun y
    =>
  if y.name == "$h" then some (mkFvar heapVar) else if y.name == "$o" then some (mkFvar x.name)
  else none

/-- The assumption that `x` is null or allocated is the API's, renamed by `entryRename`. -/
private theorem entryAllocatedT_lowered (x : Core.Expression.Ident) :
    entryAllocatedT x =
      (nullOrAllocatedT (apiVar "$h") (apiVar "$o")).substFvarsBy (entryRename x) := (rfl)

/-- A value of type `bool` is a Boolean. -/
private theorem isOfTy_bool {f : Fac} {v : SemValue} (hv : IsOfTy f v .bool) :
    ∃ b, v = SemValue.ofBool f.model.tcInterp b := by
  obtain ⟨tc, s, x⟩ := v
  obtain ⟨rfl, rfl⟩ := (isOfTy_iff (M := f) rfl).1 hv
  exact ⟨x, rfl⟩

/-- In a store whose `$heap` holds a heap `h` and whose `x` holds a safe reference of `h`, the
assumption that `x` is null or allocated holds. -/
theorem eval_entryAllocated {Γ : UnorderedProgram} {f : Fac} (hm : HeapApiModel Γ f) {σ : Store}
    {x : Core.Expression.Ident} {h v : SemValue} (hh : σ (ident heapVar) = some h)
    (hx : σ x = some v) (hht : IsOfTy f h heapTy) (hv : IsOfTy f v refTy) (hs : SafeRef f h v) :
    Core.Expression.eval f σ (entryAllocatedT x) = some (HasBool.ttVal (P := Core.Expression) f) :=
        by
  have hfv : ∀ y ty, (y, ty) ∈ (nullOrAllocatedT (apiVar "$h") (apiVar "$o")).freeVars →
      y.name = "$h" ∨ y.name = "$o" := by
    intro y ty hy
    simp only [nullOrAllocatedT, orT, WFLFunc.opExpr, LFunc.opExpr, LFuncDefined.opExpr,
      allocatedT, apiCall, mkApp, List.foldr_cons, List.foldr_nil, apiVar, mkFvar, nullRef,
      List.foldl_cons, List.foldl_nil, LExpr.freeVars, List.nil_append, List.cons_append,
      List.append_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hy
    rcases hy with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  have hσ : Core.Expression.eval f σ (entryAllocatedT x) =
      apiEval f [("$h", h), ("$o", v)] (nullOrAllocatedT (apiVar "$h") (apiVar "$o")) := by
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
  have hvar : ∀ n w, [("$h", h), ("$o", v)].lookup n = some w → w.tc = f.model.tcInterp →
      apiEval f [("$h", h), ("$o", v)] (apiVar n) = some w := fun _ _ hl ht => apiEval_var.2 ⟨hl,
          ht⟩
  obtain ⟨vb, hb, hbt⟩ := apiCall_typed (f := f) (bs := [("$h", h), ("$o", v)])
    (n := "Heap.allocated") (res := .bool)
    (.cons ⟨h, hvar "$h" h rfl hht.1, hht⟩ (.cons ⟨v, hvar "$o" v rfl hv.1, hv⟩ .nil)) rfl
  obtain ⟨b₂, rfl⟩ := isOfTy_bool hbt
  obtain ⟨n, hn, hne⟩ := apiEval_op (f := f) (n := "Null") (ty := refTy) rfl
  have ho := hvar "$o" v rfl hv.1
  obtain ⟨b₁, ha⟩ : ∃ b₁, apiEval f [("$h", h), ("$o", v)]
      (.eq Core.coreLoc (apiVar "$o") nullRef) = some (SemValue.ofBool f.model.tcInterp b₁) := by
    by_cases hvn : v = n
    · subst hvn; exact ⟨true, LExpr.denoteEval_eq_true ho (hne _)⟩
    · exact ⟨false, LExpr.denoteEval_eq_false ho (hne _)
        (((isOfTy_iff rfl).1 hv).2.trans ((isOfTy_iff rfl).1 hn).2.symm) hvn⟩
  have hor := eval_orT hm ha hb
  rcases hs.self hv with h1 | h2
  · have h1' : apiEval f [("$h", h), ("$o", v)] (.eq Core.coreLoc (apiVar "$o") nullRef) =
        some (HasBool.ttVal (P := Core.Expression) f) := by
      refine (LExpr.denoteEval_congr (T := Core.CoreLParams) (M := f) _ fun y ty hy => ?_).trans h1
      simp only [apiVar, mkFvar, nullRef, LExpr.freeVars, List.cons_append, List.nil_append,
        List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hy
      obtain ⟨rfl, -⟩ := hy
      rfl
    cases SemValue.ofBool_injective (Option.some.inj (ha.symm.trans h1'))
    exact hor
  · cases SemValue.ofBool_injective (Option.some.inj (hb.symm.trans h2))
    rw [Bool.or_true] at hor
    exact hor

/-- The erasure keeps the assumption that `x` is null or allocated when it keeps `Heap`, `Ref`
and `bool`. -/
theorem eraseExpr_entryAllocated {Γ : UnorderedProgram} (hH : eraseMono Γ heapTy = heapTy)
    (hR : eraseMono Γ refTy = refTy) (hB : eraseMono Γ .bool = .bool) (x : Core.Expression.Ident) :
    eraseExpr Γ (entryAllocatedT x) = entryAllocatedT x := by
  have hop : (boolOrFunc (T := Core.CoreLParams)).opExpr =
      .op default ⟨"Bool.Or", default⟩ (some (LMonoTy.arrow .bool (.arrow .bool .bool))) := rfl
  simp [eraseExpr, entryAllocatedT, nullOrAllocatedT, orT, hop, allocatedT, apiCall, mkApp,
    LExpr.replaceUserProvidedType, mkFvar, nullRef, eraseMono_arrow, hR, hH, hB]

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

/-- A base command that names no variable with the prefix `$heap` names none once erased. -/
private theorem cmdOffHeap_of {Γ : UnorderedProgram} {b : Cmd Core.Expression}
    (h : CmdOff Γ (.cmd b)) : CmdOffHeap (eraseCmd Γ b) := by
  obtain ⟨he, hx⟩ := h
  cases b with
  | init x t e md =>
    cases e <;> simp_all [CmdOffHeap, eraseCmd, mapBaseCmd, mapExprOrNondet, IRCmd.exprs,
      assignedNames]
  | set x e md =>
    cases e <;> simp_all [CmdOffHeap, eraseCmd, mapBaseCmd, mapExprOrNondet, IRCmd.exprs,
      assignedNames]
  | _ => simp_all [CmdOffHeap, eraseCmd, mapBaseCmd, IRCmd.exprs]

/-- The checked forms of a base command and of a cast are base commands. -/
private theorem checkedCmd_allBase {Γ : UnorderedProgram} {vars : List (String × String)}
    {c : IRCmd} (hc : (∃ b, c = .cmd b) ∨ ∃ x t e m md, c = .cast x t e m md) :
    ∀ c' ∈ checkedCmd Γ vars c, ∃ b, c' = .cmd b := by
  rcases hc with ⟨b, rfl⟩ | ⟨x, t, e, m, md, rfl⟩ <;> intro c' hc' <;>
    simp only [checkedCmd, List.mem_map, List.mem_cons] at hc'
  · obtain ⟨b', -, rfl⟩ := hc'; exact ⟨b', rfl⟩
  · rcases hc' with rfl | ⟨b', -, rfl⟩ <;> exact ⟨_, rfl⟩

/-- The checked form of a base command starts with the command. -/
private theorem checkedCmd_cmd_head (Γ : UnorderedProgram) (vars : List (String × String))
    (b : Cmd Core.Expression) : ∃ rest, checkedCmd Γ vars (.cmd b) = .cmd b :: rest := by
  cases b with
  | init x t e md => cases e <;> exact ⟨_, rfl⟩
  | set x e md => cases e <;> exact ⟨_, rfl⟩
  | _ => exact ⟨_, rfl⟩

/-- `StateRel` after a command: the stores agree off the heap's names, the exception is kept,
`$heap` holds the input's heap, the temporaries keep the types of their values, and the output's
heap component allocates what the input's heap does. -/
private theorem StateRel.after {Γ : UnorderedProgram} {ts : List (String × LMonoTy)}
    {s s₁ : CState} {σ' σ₁' : Store} {hp : SemValue}
    (hs : StateRel Γ ts s ⟨⟨σ', s.env.factory⟩, hp, s.exn⟩) (hf : s₁.env.factory = s.env.factory)
    (hx : s₁.exn = s.exn) (hσ : OffHeap s₁.env.store σ₁') (hh : σ₁' (ident heapVar) = some s₁.heap)
    (hk : ∀ p ∈ ts, ∀ u t, σ' (ident p.1) = some u → IsOfTy s.env.factory u t →
      ∃ u', σ₁' (ident p.1) = some u' ∧ IsOfTy s.env.factory u' t)
    (ha : ∀ o, IsOfTy s.env.factory o refTy →
      (apiHolds s.env.factory [("$h", s₁.heap), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o"))
          ↔
        apiHolds s.env.factory [("$h", s.heap), ("$o", o)] (allocatedT (apiVar "$h") (apiVar
            "$o")))) :
    StateRel Γ ts s₁ ⟨⟨σ₁', s.env.factory⟩, hp, s.exn⟩ where
  factory := hf.symm
  exn := hx.symm
  offHeap := hσ
  heap := hh
  temps p hp' := by
    rw [hf]
    obtain ⟨u, hu, ht⟩ := hs.temps p hp'
    exact hk p hp' u _ hu ht
  outHeap := hf ▸ hs.outHeap
  outAlloc o ho := by
    rw [hf] at ho ⊢
    exact (hs.outAlloc o ho).trans (ha o ho).symm

/-- `$heap` has the prefix `$heap`. -/
private theorem pfx_heapVar : pfx.isPrefixOf (ident heapVar).name := pfx_isPrefixOf ""

/-- A base command of the input that names no variable with the prefix `$heap` is simulated
by itself in the output. -/
private theorem base_head {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {ts : List (String × LMonoTy)} (hpfx : ∀ p ∈ ts, pfx.isPrefixOf p.1)
    {b : Cmd Core.Expression} (hcoff : CmdOff Γ (.cmd b)) {s s₁ : CState}
    {evs : Trace Core.Expression} {σ' : Store} {hp : SemValue}
    (h : EvalIRCmd (Program.unordered Γ).ctx s (.cmd b) s₁ evs)
    (hs : StateRel Γ ts s ⟨⟨σ', s.env.factory⟩, hp, s.exn⟩) :
    s₁.exn = s.exn ∧ s₁.env.factory = s.env.factory ∧ s₁.heap = s.heap ∧ ∃ σ₁' evs',
      RunsNormally (Program.unordered Γ').ctx ⟨⟨σ', s.env.factory⟩, hp, s.exn⟩ [.cmd b]
        ⟨⟨σ₁', s.env.factory⟩, hp, s.exn⟩ evs' ∧
      HTrace evs evs' ∧
      StateRel Γ ts s₁ ⟨⟨σ₁', s.env.factory⟩, hp, s.exn⟩ := by
  obtain ⟨hc, hk⟩ := run_keeps hrun
  have hg : AllocGrows s.env.factory s.heap hp := fun o ho ha => (hs.outAlloc o ho).mpr ha
  obtain ⟨σ₁', evs', hE, ht, ho, hf, hh, hσ, hkeep⟩ :=
    base_simulates hrun (evalIRCmd_congr (Γ₁ := (Program.unordered Γ).ctx) (Γ₂ := Γ) rfl rfl h
        (.inl ⟨b, rfl⟩))
      (cmdOffHeap_of hcoff) hs.offHeap hg
  refine ⟨ho, hf, hh, σ₁', evs' ++ [],
    .cons (evalIRCmd_congr (Γ₁ := Γ') (Γ₂ := (Program.unordered Γ').ctx) rfl rfl hE (.inl ⟨b,
        rfl⟩)) rfl .nil,
    by simpa using ht,
    hs.after hf ho hσ ?_ (fun p hp' u t hu ht => ⟨u, (hkeep _ (hpfx p hp')).trans hu, ht⟩)
      (fun o _ => by rw [hh])⟩
  rw [hkeep _ pfx_heapVar, hs.heap, hh]

/-- A type test of the input that names no variable with the prefix `$heap` is simulated by
itself in the output. -/
private theorem instanceOf_head {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {ts : List (String × LMonoTy)} (hpfx : ∀ p ∈ ts, pfx.isPrefixOf p.1)
    {x : Core.Expression.Ident} {e : Expr} {t : Core.Expression.Ty} {md : MD}
    (hcoff : CmdOff Γ (.instanceOf x e t md)) {s s₁ : CState}
    {evs : Trace Core.Expression} {σ' : Store} {hp : SemValue}
    (h : EvalIRCmd (Program.unordered Γ).ctx s (.instanceOf x e t md) s₁ evs)
    (hs : StateRel Γ ts s ⟨⟨σ', s.env.factory⟩, hp, s.exn⟩) :
    s₁.exn = s.exn ∧ evs = [] ∧ ∃ σ₁',
      RunsNormally (Program.unordered Γ').ctx ⟨⟨σ', s.env.factory⟩, hp, s.exn⟩
        [.instanceOf x e t md]
        ⟨⟨σ₁', s.env.factory⟩, hp, s.exn⟩ [] ∧
      StateRel Γ ts s₁ ⟨⟨σ₁', s.env.factory⟩, hp, s.exn⟩ := by
  obtain ⟨hc, hk⟩ := run_keeps hrun
  obtain ⟨he, hx⟩ := hcoff
  have hx : ¬ pfx.isPrefixOf x.name := hx _ (by simp [assignedNames])
  have he : ExprOffHeap (eraseExpr Γ e) := he _ (by simp [IRCmd.exprs])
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
    rw [show eraseExpr (Program.unordered Γ').ctx = eraseExpr Γ from
      by funext e; unfold eraseExpr; rw [eraseMono_congr (Γ₁ := (Program.unordered Γ').ctx) (Γ₂ :=
          Γ) hc hk],
      show eraseExpr (Program.unordered Γ).ctx = eraseExpr Γ from
      by funext e; unfold eraseExpr; rw [eraseMono_congr (Γ₁ := (Program.unordered Γ).ctx) (Γ₂ :=
          Γ) rfl rfl]]
    exact eval_offHeap he hs.offHeap
  have htt : TypeTest (Program.unordered Γ').ctx = TypeTest (Program.unordered Γ).ctx := by
    funext f v t b; simp only [TypeTest, semDynTy_lowered hrun, hst]
  obtain ⟨prev, ty, hpv, hpt, hwt⟩ := hty
  refine ⟨rfl, rfl, _, .cons (evs := []) (.instanceOf hm (hce.trans hv) (htt ▸ hd)
      ⟨prev, ty, (hs.offHeap _ hx).trans hpv, hpt, hwt⟩ (by
      exact .update ((hs.offHeap _ hx).trans hold) (by simp [bind]) fun y hy => by
        simp [bind, Ne.symm hy])) (by rfl) .nil,
    hs.after rfl rfl (offHeap_bind hs.offHeap hsome hrest) ?_ (fun p hp' u t hu ht => ⟨u, ?_, ht⟩)
      fun _ _ => .rfl⟩
  · simpa [bind, Ne.symm (ne_heapVar hx)] using hs.heap
  · have hne : ident p.1 ≠ x := fun h => hx (by rw [← h]; exact hpfx p hp')
    simp [bind, hne, hu]

/-- The erasure in the context of a program is the program's. -/
private theorem ctx_eraseMono (Γ : UnorderedProgram) :
    eraseMono (Program.unordered Γ).ctx = eraseMono Γ := eraseMono_congr rfl rfl

/-- The erased type of a field in the context of a program is the program's. -/
private theorem ctx_fieldMonoTy (Γ : UnorderedProgram) :
    fieldMonoTy (Program.unordered Γ).ctx = fieldMonoTy Γ := by
  funext d; simp only [fieldMonoTy, ctx_eraseMono]

/-- The erased element types in the context of a program are the program's. -/
private theorem ctx_elemTys (Γ : UnorderedProgram) :
    elemTys (Program.unordered Γ).ctx = elemTys Γ := by
  simp only [elemTys, ctx_eraseMono]
  rfl

/-- A check of the condition that `x` is null or allocated reads `$heap`. -/
theorem readsHeap_entryAllocated (l : String) (x : Core.Expression.Ident) (md : MD) :
    (Cmd.assume l (entryAllocatedT x) md).readsHeap = true := by
  simp [Imperative.Cmd.readsHeap, entryAllocatedT, nullOrAllocatedT, orT, WFLFunc.opExpr,
    LFunc.opExpr, LFuncDefined.opExpr, allocatedT, apiCall, mkApp, mkFvar, nullRef,
    HasFvars.getFvars, LExpr.LExpr.getVars, readHeapVar]

/-- The assumption that `x` is null or allocated, inserted in the output, runs in a store whose
`$heap` holds a heap `h` and whose `x` holds a safe reference of `h`, and holds. -/
private theorem assumeSafe_runs {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {vars : List (String × String)} {x : Core.Expression.Ident} {md : MD} {f : Fac}
    (hm : HeapApiModel (Program.unordered Γ).ctx f) {σ : Store} {hp h v : SemValue}
    {ex : Option SemValue}
    (hh : σ (ident heapVar) = some h) (hx : σ x = some v) (hht : IsOfTy f h heapTy)
    (hv : IsOfTy f v refTy) (hs : SafeRef f h v) :
    ∃ evp, RunsNormally (Program.unordered Γ').ctx ⟨⟨σ, f⟩, hp, ex⟩
        (checkedCmd (Program.unordered Γ').ctx vars (assumeSafe x md)) ⟨⟨σ, f⟩, hp, ex⟩ evp ∧
      HTrace [] evp := by
  obtain ⟨hc, hk⟩ := run_keeps hrun
  have hm' : eraseMono (Program.unordered Γ').ctx = eraseMono Γ :=
    eraseMono_congr (Γ₁ := (Program.unordered Γ').ctx) (Γ₂ := Γ) hc hk
  have he := eraseExpr_entryAllocated (Γ := (Program.unordered Γ').ctx)
    (hm' ▸ run_eraseMono_heapTy hrun) (hm' ▸ run_eraseMono_refTy hrun)
    (hm' ▸ run_eraseMono_bool hrun) x
  have hst := EvalIRCmd.check (Γ := (Program.unordered Γ').ctx) (s := ⟨⟨σ, f⟩, hp, ex⟩)
    (c := .assume "allocated" (entryAllocatedT x) md) (readsHeap_entryAllocated _ x md)
    .eval_assume
  rw [heapStore_bound hh] at hst
  refine ⟨_, .cons hst rfl .nil, ?_⟩
  simp only [List.append_nil]
  exact .assume (by rw [he]; exact eval_entryAllocated hm hh hx hht hv hs) .nil

/-! ## The cases of a local command -/

/-- A base command of the input, followed by the assumption that a reference it chooses is
null or allocated. -/
private theorem cmd_case {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {vars vars' : List (String × String)} (hv : VarsAgree vars' vars)
    {ts : List (String × LMonoTy)} (hpfx : ∀ p ∈ ts, pfx.isPrefixOf p.1)
    {b : Cmd Core.Expression} {c : IRCmd} {tail : List IRCmd} (hoff : CmdOff Γ (.cmd b))
    {rv : List String} (hck : checkedCmd (Program.unordered Γ).ctx vars (.cmd b) = c :: tail)
    {s s₁ : CState} {evs : Trace Core.Expression} {σ' : Store} {hp : SemValue}
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs)
    (hha : HeapApiModel (Program.unordered Γ).ctx s.env.factory)
    (hrv : ∀ y ∈ rv, ∀ v, s.env.store (ident y) = some v → IsOfTy s.env.factory v refTy)
    (hss : StoreSafeComposite s.env.factory s.heap s.env.store)
    (hhp : IsOfTy s.env.factory s.heap heapTy)
    (hs : StateRel Γ ts s ⟨⟨σ', s.env.factory⟩, hp, s.exn⟩) :
    s₁.exn = s.exn ∧ ∃ pre post s₁' evs' evp,
      (IRCmd.cmd b :: nondetAssume Γ rv b).flatMap (checkedCmd (Program.unordered Γ').ctx vars') =
        pre ++ tail ++ post ∧
      RunsNormally (Program.unordered Γ').ctx ⟨⟨σ', s.env.factory⟩, hp, s.exn⟩ pre s₁' evs' ∧
      HTrace evs evs' ∧ StateRel Γ ts s₁ s₁' ∧
      RunsNormally (Program.unordered Γ').ctx s₁' post s₁' evp ∧
      HTrace [] evp := by
  obtain ⟨hc, hk⟩ := run_keeps hrun
  obtain ⟨rest, hr⟩ := checkedCmd_cmd_head (Program.unordered Γ).ctx vars b
  rw [hr] at hck
  obtain ⟨rfl, rfl⟩ := List.cons.inj hck
  have hsame := checkedCmd_base (Γ := (Program.unordered Γ).ctx)
    (Γ' := (Program.unordered Γ').ctx) hc hk hv hoff.2
  obtain ⟨ho, hf, hh, σ₁', evs', hr₁, ht₁, hs₁⟩ := base_head hrun hpfx hoff h hs
  have hh₁ : σ₁' (ident heapVar) = some s.heap := hs₁.heap.trans (by rw [hh])
  have hval : ∀ x : Core.Expression.Ident, ¬ pfx.isPrefixOf x.name → σ₁' x = s₁.env.store x :=
    fun x hx => hs₁.offHeap x hx
  have hpost : ∃ evp, RunsNormally (Program.unordered Γ').ctx ⟨⟨σ₁', s.env.factory⟩, hp, s.exn⟩
      ((nondetAssume Γ rv b).flatMap (checkedCmd (Program.unordered Γ').ctx vars'))
      ⟨⟨σ₁', s.env.factory⟩, hp, s.exn⟩ evp ∧ HTrace [] evp := by
    have hx : ∀ x : Core.Expression.Ident, (∃ ty e md, b = .init x ty e md) ∨
        (∃ e md, b = .set x e md) → ¬ pfx.isPrefixOf x.name := by
      rintro x (⟨ty, e, md, rfl⟩ | ⟨e, md, rfl⟩) <;> exact hoff.2 _ (by simp [assignedNames])
    cases b with
    | init x ty e md =>
      cases e with
      | det e => exact ⟨[], .nil, .nil⟩
      | nondet =>
        simp only [nondetAssume]
        split
        · rename_i href
          obtain ⟨href, -⟩ := Bool.and_eq_true_iff.1 href
          cases h with
          | check hr => nomatch hr
          | baseState hbs hsafe _ =>
          obtain ⟨_, hb, rfl⟩ := evalCState_iff.1 hbs
          simp only [eraseCmd, mapBaseCmd, mapExprOrNondet] at hb
          cases hb with
          | eval_init_unconstrained hi hty _ =>
          cases hi with
          | init hnone hsome _ =>
          simp only [isRefTy] at href
          split at href
          · rename_i m hm
            simp only [beq_iff_eq] at href
            subst href
            rw [show eraseTy (Program.unordered Γ).ctx ty = eraseTy Γ ty by
              cases ty; simp only [eraseTy, ctx_eraseMono], hm] at hty
            obtain ⟨evp, hr, ht⟩ := assumeSafe_runs (vars := vars') (md := md) (ex := s.exn) hrun
              hha hh₁
              ((hval x (hx x (.inl ⟨_, _, _, rfl⟩))).trans hsome) hhp hty
              (WriteSafe.ref (hsafe x _ hsome (by rw [hnone]; exact nofun)) hty)
            exact ⟨evp, by simpa using hr, ht⟩
          · cases href
        · exact ⟨[], .nil, .nil⟩
    | set x e md =>
      cases e with
      | det e => exact ⟨[], .nil, .nil⟩
      | nondet =>
        simp only [nondetAssume]
        split
        · rename_i hmem
          cases h with
          | check hr => nomatch hr
          | baseState hbs hsafe _ =>
          obtain ⟨_, hb, rfl⟩ := evalCState_iff.1 hbs
          simp only [eraseCmd, mapBaseCmd, mapExprOrNondet] at hb
          have hb' := hb
          cases hb with
          | eval_set_nondet hu _ _ =>
          cases hu with
          | update hold hsome _ =>
          obtain ⟨u, hu, hut⟩ := evalCmdE_keepsTy hb' hold
            (hrv x.name (List.contains_iff_mem.mp hmem) _ hold)
          have hsr : SafeRef s.env.factory s.heap u := by
            by_cases hold' : s.env.store x = some u
            · exact (hss x u hold').ref hut
            · exact WriteSafe.ref (hsafe x u hu hold') hut
          obtain ⟨evp, hr, ht⟩ := assumeSafe_runs (vars := vars') (md := md) (ex := s.exn) hrun
            hha hh₁
            ((hval x (hx x (.inr ⟨_, _, rfl⟩))).trans hu) hhp hut hsr
          exact ⟨evp, by simpa using hr, ht⟩
        · exact ⟨[], .nil, .nil⟩
    | _ => exact ⟨[], .nil, .nil⟩
  obtain ⟨evp, hrp, htp⟩ := hpost
  exact ⟨ho, [.cmd b], _, _, evs', evp, by simp [hsame, hr], hr₁, ht₁, hs₁, hrp, htp⟩

/-- A cast of the input, kept by the pass: its assignment simulates itself. -/
private theorem cast_case {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {vars vars' : List (String × String)} (hv : VarsAgree vars' vars)
    {ts : List (String × LMonoTy)} (hpfx : ∀ p ∈ ts, pfx.isPrefixOf p.1)
    {x : Core.Expression.Ident} {t : TypeName} {e : Expr} {m : CastMode} {md : MD} {c : IRCmd}
    {tail : List IRCmd} (hoff : CmdOff Γ (.cast x t e m md)) (hcoff : CmdOff Γ c)
    (hck : checkedCmd (Program.unordered Γ).ctx vars (.cast x t e m md) = c :: tail)
    {s s₁ : CState} {evs : Trace Core.Expression} {σ' : Store} {hp : SemValue}
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs)
    (hs : StateRel Γ ts s ⟨⟨σ', s.env.factory⟩, hp, s.exn⟩) :
    s₁.exn = s.exn ∧ ∃ pre post s₁' evs' evp,
      [IRCmd.cast x t e m md].flatMap (checkedCmd (Program.unordered Γ').ctx vars') =
        pre ++ tail ++ post ∧
      RunsNormally (Program.unordered Γ').ctx ⟨⟨σ', s.env.factory⟩, hp, s.exn⟩ pre s₁' evs' ∧
      HTrace evs evs' ∧ StateRel Γ ts s₁ s₁' ∧
      RunsNormally (Program.unordered Γ').ctx s₁' post s₁' evp ∧
      HTrace [] evp := by
  obtain ⟨hc, hk⟩ := run_keeps hrun
  have hx : ¬ pfx.isPrefixOf x.name := hoff.2 _ (by simp [assignedNames])
  have hsame : checkedCmd (Program.unordered Γ').ctx vars' (.cast x t e m md) =
      checkedCmd (Program.unordered Γ).ctx vars (.cast x t e m md) := by
    simp only [checkedCmd, checkOf_congr (Γ := (Program.unordered Γ).ctx)
      (Γ' := (Program.unordered Γ').ctx) hc hk, checkVar_congr (Γ := (Program.unordered Γ).ctx)
      (Γ' := (Program.unordered Γ').ctx) hc hk hv hx, hv x.name hx]
  have hck' := hck
  simp only [checkedCmd] at hck'
  obtain ⟨rfl, -⟩ := List.cons.inj hck'
  obtain ⟨ho, -, -, σ₁', evs', hr₁, ht₁, hs₁⟩ := base_head hrun hpfx hcoff h hs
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
    (hs : StateRel Γ ts s ⟨⟨σ', s.env.factory⟩, hp, s.exn⟩) :
    s₁.exn = s.exn ∧ ∃ pre post s₁' evs' evp,
      [IRCmd.instanceOf x e t md].flatMap (checkedCmd (Program.unordered Γ').ctx vars') =
        pre ++ tail ++ post ∧
      RunsNormally (Program.unordered Γ').ctx ⟨⟨σ', s.env.factory⟩, hp, s.exn⟩ pre s₁' evs' ∧
      HTrace evs evs' ∧ StateRel Γ ts s₁ s₁' ∧
      RunsNormally (Program.unordered Γ').ctx s₁' post s₁' evp ∧
      HTrace [] evp := by
  obtain ⟨hc, hk⟩ := run_keeps hrun
  have hx : ¬ pfx.isPrefixOf x.name := hoff.2 _ (by simp [assignedNames])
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
    obtain ⟨ho, -, -, σ₁', evs', hr₁, ht₁, hs₁⟩ := base_head hrun hpfx hcoff h hs
    exact ⟨ho, _, [], _, evs', [], by simp [hsame, hck], hr₁, ht₁, hs₁, .nil, .nil⟩
  · obtain ⟨rfl, rfl⟩ := List.cons.inj hck'
    obtain ⟨ho, rfl, σ₁', hr₁, hs₁⟩ := instanceOf_head hrun hpfx hoff h hs
    exact ⟨ho, _, [], _, [], [], by simp [hsame, hck], hr₁, .nil, hs₁, .nil, .nil⟩

/-- A field read of the input, simulated by its lowered commands up to the cast's assignment,
whose checks are the input's. -/
private theorem readField_case {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {vars vars' : List (String × String)} (hv : VarsAgree vars' vars)
    {ts : List (String × LMonoTy)} {x : Core.Expression.Ident} {e : Expr} {r : FieldRef}
    {md : MD} {c : IRCmd} {tail cs : List IRCmd} (hoff : CmdOff Γ (.readField x e r md))
    {rv : List String} (hcs : lowerCmd Γ rv (.readField x e r md) = .ok cs)
    (hck : checkedCmd (Program.unordered Γ).ctx vars (.readField x e r md) = c :: tail)
    (htc : ∀ p ∈ temps Γ (.readField x e r md), p ∈ ts)
    {s s₁ : CState} {evs : Trace Core.Expression} {σ' : Store} {hp : SemValue}
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs)
    (hwf : WellFormedSemanticEvalVar (P := Core.Expression) s.env.factory)
    (hcl : HeapClosed (Program.unordered Γ).ctx s.env.factory s.heap)
    (hs : StateRel Γ ts s ⟨⟨σ', s.env.factory⟩, hp, s.exn⟩)
    (hrecv : RecvRef Γ s.env.factory s.env.store e) (hno : FieldsNoComposite Γ) :
    s₁.exn = s.exn ∧ ∃ pre post s₁' evs' evp,
      cs.flatMap (checkedCmd (Program.unordered Γ').ctx vars') = pre ++ tail ++ post ∧
      RunsNormally (Program.unordered Γ').ctx ⟨⟨σ', s.env.factory⟩, hp, s.exn⟩ pre s₁' evs' ∧
      HTrace evs evs' ∧ StateRel Γ ts s₁ s₁' ∧
      RunsNormally (Program.unordered Γ').ctx s₁' post s₁' evp ∧
      HTrace [] evp := by
  obtain ⟨hc, hk⟩ := run_keeps hrun
  obtain ⟨d, hd, rfl⟩ := lowerCmd_readField hcs
  have hck' : checkedCmd (Program.unordered Γ).ctx vars (.readField x e r md) =
      .readField x e r md :: (checkedCmd (Program.unordered Γ).ctx vars (.readField x e r md)).tail
          := by
    simp only [checkedCmd, show (Program.unordered Γ).ctx.findField? r = some d from hd,
      List.tail_cons]
  rw [hck'] at hck
  obtain ⟨rfl, rfl⟩ := List.cons.inj hck
  have ho : s₁.exn = s.exn := by cases h; rfl
  have hx : ¬ pfx.isPrefixOf x.name := hoff.2 _ (by simp [assignedNames])
  have he : ExprOffHeap (eraseExpr Γ e) := hoff.1 _ (by simp [IRCmd.exprs])
  have hobj : ∃ u, σ' (ident objVar) = some u ∧ IsOfTy s.env.factory u refTy := by
    obtain ⟨u, hu, ht⟩ := hs.temps (objVar, refTy) (htc _ (by simp [temps, hd]))
    exact ⟨u, hu, by rwa [run_eraseMono_refTy hrun] at ht⟩
  have hg : AllocGrows s.env.factory s.heap hp := fun o ho ha => (hs.outAlloc o ho).mpr ha
  have hcl' : HeapClosed Γ s.env.factory s.heap := by
    unfold HeapClosed at hcl ⊢
    rw [ctx_fieldMonoTy, ctx_elemTys] at hcl
    exact hcl
  obtain ⟨σ₁', evs', hr, ht, hf, hh, hσ, hh', -⟩ := readField_simulates hrun vars'
    (evalIRCmd_congr (Γ₁ := (Program.unordered Γ).ctx) (Γ₂ := Γ) rfl rfl h
      (.inr (.inl ⟨_, _, _, _, rfl⟩))) hd hwf hs.offHeap hs.heap he hx hobj hg hcl' hrecv
      (hno r d hd)
  have hb : ∀ c ∈ checkedCmd Γ' vars' (setTo objVar e md) ++
      ((if fieldMonoTy Γ d = refTy then [IRCmd.cmd (.assume "allocated" (readAllocatedT r) md)]
        else []).flatMap (checkedCmd Γ' vars')) ++
      [.cmd (.set x (.det (readT (fieldMonoTy Γ d) (mkFvar heapVar) (mkFvar objVar)
        (fieldConst r (fieldMonoTy Γ d)))) md)], ∃ b, c = .cmd b := by
    intro c hc
    simp only [List.mem_append, List.mem_flatMap, List.mem_singleton] at hc
    rcases hc with (hc | ⟨a, ha, hc⟩) | rfl
    · exact checkedCmd_allBase (.inl ⟨_, rfl⟩) c hc
    · split at ha
      · obtain rfl := List.mem_singleton.mp ha
        exact checkedCmd_allBase (.inl ⟨_, rfl⟩) c hc
      · cases ha
    · exact ⟨_, rfl⟩
  obtain ⟨-, hkt⟩ := runsNormally_keepsTy hr hb
  have hcast := checkedCmd_cast_read (Γ := (Program.unordered Γ).ctx)
    (Γ' := (Program.unordered Γ').ctx) (vars := vars) (vars' := vars') (o := e) (md := md)
    (e := readT (fieldMonoTy Γ d) (mkFvar heapVar) (mkFvar objVar) (fieldConst r (fieldMonoTy Γ d)))
    hc hk hd (hv x.name hx)
  refine ⟨ho, _, [], _, evs', [], ?_,
    runsNormally_congr (Γ₁ := Γ') (Γ₂ := (Program.unordered Γ').ctx) rfl rfl hr hb, ht,
    hs.after hf ho hσ (by rw [hh', hh]) (fun p _ u t hu ht => hkt _ u t hu ht)
      (fun _ _ => by rw [hh]),
    .nil, .nil⟩
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hcast,
    List.append_assoc, List.singleton_append]
  rfl

/-- A field write of the input, simulated by its lowered commands; it has no checks. -/
private theorem writeField_case {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {vars' : List (String × String)} {ts : List (String × LMonoTy)} {e w : Expr} {r : FieldRef}
    {md : MD} {cs : List IRCmd} (hoff : CmdOff Γ (.writeField e r w md))
    {rv : List String} (hcs : lowerCmd Γ rv (.writeField e r w md) = .ok cs)
    (htc : ∀ p ∈ temps Γ (.writeField e r w md), p ∈ ts)
    {s s₁ : CState} {evs : Trace Core.Expression} {σ' : Store} {hp : SemValue}
    (h : EvalIRCmd (Program.unordered Γ).ctx s (.writeField e r w md) s₁ evs)
    (hwf : WellFormedSemanticEvalVar (P := Core.Expression) s.env.factory)
    (hha : HeapApiModel (Program.unordered Γ).ctx s.env.factory)
    (hs : StateRel Γ ts s ⟨⟨σ', s.env.factory⟩, hp, s.exn⟩)
    (hrecv : RecvRef Γ s.env.factory s.env.store e) :
    s₁.exn = s.exn ∧ ∃ pre post s₁' evs' evp,
      cs.flatMap (checkedCmd (Program.unordered Γ').ctx vars') = pre ++ [] ++ post ∧
      RunsNormally (Program.unordered Γ').ctx ⟨⟨σ', s.env.factory⟩, hp, s.exn⟩ pre s₁' evs' ∧
      HTrace evs evs' ∧ StateRel Γ ts s₁ s₁' ∧
      RunsNormally (Program.unordered Γ').ctx s₁' post s₁' evp ∧
      HTrace [] evp := by
  have he : ExprOffHeap (eraseExpr Γ e) := hoff.1 _ (by simp [IRCmd.exprs])
  have hw : ExprOffHeap (eraseExpr Γ w) := hoff.1 _ (by simp [IRCmd.exprs])
  have hg : AllocGrows s.env.factory s.heap hp := fun o ho ha => (hs.outAlloc o ho).mpr ha
  obtain ⟨d, hd, hcs'⟩ := lowerCmd_writeField hcs
  have hobj : ∃ u, σ' (ident objVar) = some u ∧ IsOfTy s.env.factory u refTy := by
    obtain ⟨u, hu, ht⟩ := hs.temps (objVar, refTy) (htc _ (by simp [temps, hd]))
    exact ⟨u, hu, by rwa [run_eraseMono_refTy hrun] at ht⟩
  cases h with
  | writeField hv hro ha hw' hsw hd' hty hwr =>
  obtain ⟨σ₁', evs', hr, ht, hf, hσ, hh, -⟩ := writeField_simulates hrun vars'
    (evalIRCmd_congr (Γ₁ := (Program.unordered Γ).ctx) (Γ₂ := Γ) rfl rfl
      (.writeField hv hro ha hw' hsw hd' hty hwr) (.inr (.inr ⟨_, _, _, _, rfl⟩)))
    hcs hwf hs.offHeap hs.heap he hw hobj hg hrecv
  have hb : ∀ c ∈ cs.flatMap (checkedCmd Γ' vars'), ∃ b, c = .cmd b := by
    intro c hc
    obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
    rw [hcs'] at ha
    simp only [List.mem_append, List.mem_singleton, List.mem_map] at ha
    rcases ha with (rfl | ⟨_, -, rfl⟩) | rfl <;> exact checkedCmd_allBase (.inl ⟨_, rfl⟩) c hc
  obtain ⟨-, hkt⟩ := runsNormally_keepsTy hr hb
  obtain ⟨hvr, hht⟩ := allocated_isRef ha
  refine ⟨rfl, _, [], _, evs', [], by simp; rfl, runsNormally_congr (Γ₁ := Γ')
      (Γ₂ := (Program.unordered Γ').ctx) rfl rfl hr hb, ht,
    hs.after (by rw [hf]) rfl hσ hh (fun p _ u t hu ht => hkt _ u t hu ht) fun p hp' => ?_, .nil,
    .nil⟩
  have hka := hha.writeKeepsAllocated r _ (findField?_mem hd') _ _ _ _ p hht hvr hty hp' hwr
  simp only [apiHolds, apiEval] at hka ⊢
  rw [hka]

/-! ## The lowered local commands simulate the input's -/

/-- A local command `c₀` of the input whose checked form starts with the command `c` that the
relation runs, followed by its checks `tail`, both naming no variable with the prefix `$heap`,
is simulated by its lowering `cs` for the reference variables `rv`, each lowered command with
its checks for the output's constrained variables `vars'`. The lowering's checked commands are
a prefix `pre`, then `tail`, then a suffix `post`; `pre` runs from a state related to the
input's, whose temporaries `ts` have the prefix `$heap` and include those of `c₀` and whose
variables `rv` hold references, in a factory that is a lawful model of the heap API, and
reaches a state related to the input's after `c`, with the input's events up to inserted
assertions and assumptions that hold. `post` is empty or the assumption that the reference a
nondeterministic `init` or `set` chose is null or allocated (`assumeSafe`): `checkedCmd` puts
the constraint check of the variable right after the command, so the assumption comes after
the input's checks. It runs from the state `pre` reaches, keeps it, and emits assumptions that
hold. The relation runs both programs as the part it reads (`Program.ctx`).

The input's state is one the relation reaches: its heap `s.heap` is a heap, closed (`HeapClosed`),
and its store holds safe values or objects (`StoreSafeComposite`). A field read assigns the value
read, which the output's assignment requires to be a safe reference, as closedness gives it; a
nondeterministic `set` may keep the variable's value, which the inserted assumption then requires to
be a safe reference, as the store gives it for a reference; and the inserted assumption evaluates
`Heap.allocated` on the heap. The relation has no step for the `opaque` command, so this says
nothing about one. -/
theorem lowered_simulates {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {vars vars' : List (String × String)} (hv : VarsAgree vars' vars)
    {ts : List (String × LMonoTy)} (hpfx : ∀ p ∈ ts, pfx.isPrefixOf p.1)
    {c₀ c : IRCmd} {tail cs : List IRCmd} (hk : LocalCmd c₀) (hoff : CmdOff Γ c₀)
    (hcoff : CmdOff Γ c)
    {rv : List String} (hcs : lowerCmd Γ rv c₀ = .ok cs)
    (hck : checkedCmd (Program.unordered Γ).ctx vars c₀ = c :: tail)
    (htc : ∀ p ∈ temps Γ c₀, p ∈ ts)
    {s s₁ s' : CState} {evs : Trace Core.Expression}
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs)
    (hwf : WellFormedSemanticEvalVar (P := Core.Expression) s.env.factory)
    (hha : HeapApiModel (Program.unordered Γ).ctx s.env.factory)
    (hrv : ∀ y ∈ rv, ∀ v, s.env.store (ident y) = some v → IsOfTy s.env.factory v refTy)
    (hhp : IsOfTy s.env.factory s.heap heapTy)
    (hcl : HeapClosed (Program.unordered Γ).ctx s.env.factory s.heap)
    (hss : StoreSafeComposite s.env.factory s.heap s.env.store)
    (hs : StateRel Γ ts s s') (hrecv : CmdRecvRef Γ s.env.factory s.env.store c₀)
    (hno : FieldsNoComposite Γ) :
    s₁.exn = s.exn ∧ ∃ pre post s₁' evs' evp,
      cs.flatMap (checkedCmd (Program.unordered Γ').ctx vars') = pre ++ tail ++ post ∧
      RunsNormally (Program.unordered Γ').ctx s' pre s₁' evs' ∧
      HTrace evs evs' ∧ StateRel Γ ts s₁ s₁' ∧
      RunsNormally (Program.unordered Γ').ctx s₁' post s₁' evp ∧
      HTrace [] evp := by
  obtain ⟨⟨σ', f'⟩, hp, e'⟩ := s'
  obtain rfl : f' = s.env.factory := hs.factory
  obtain rfl : e' = s.exn := hs.exn
  cases c₀ with
  | cmd b =>
    cases hcs
    exact cmd_case hrun hv hpfx hoff hck h hha hrv hss hhp hs
  | cast x t e m md =>
    cases hcs
    exact cast_case hrun hv hpfx hoff hcoff hck h hs
  | instanceOf x e t md =>
    cases hcs
    exact instanceOf_case hrun hv hpfx hoff hcoff hck h hs
  | readField x e r md => exact readField_case hrun hv hoff hcs hck htc h hwf hcl hs hrecv hno
  | writeField e r w md =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hck
    exact writeField_case hrun hoff hcs htc h hwf hha hs hrecv
  | new | call | virtualCall | throw => exact hk.elim
  | newArray | readElem | writeElem | arrayLength | instanceOfComponent => cases hcs
  | «opaque» =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hck
    cases h

end -- public section

end Cortex.HeapExplicit
