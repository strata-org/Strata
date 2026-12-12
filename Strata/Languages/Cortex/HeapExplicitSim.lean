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
  obtain ⟨n, hn, hne⟩ := apiEval_op (f := f) (n := "Ref.null") (ty := refTy) rfl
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

/-! ## Array commands -/

/-- The renaming of the variables of the API terms of an element access onto the
lowering's temporaries: `$h`, `$o`, `$i`, `$w` to `$heap`, `$heap$obj`, `$heap$idx`, `$heap$val`. -/
private def arrRename : Core.Expression.Ident → Option Expr := fun x =>
  if x.name == "$h" then some (mkFvar heapVar) else if x.name == "$o" then some (mkFvar objVar)
  else if x.name == "$i" then some (mkFvar idxVar)
  else if x.name == "$w" then some (mkFvar elemValVar) else none

/-- An API term renamed onto the temporaries (`arrRename`) has, in a store whose temporaries hold
the values `bs` gives its variables, the value of the term under `bs`. -/
private theorem eval_arrRename {f : Fac} {σ : Store} {e : Expr} {bs : List (String × SemValue)}
    (hfv : ∀ x ty, (x, ty) ∈ e.freeVars →
      ∃ n, arrRename x = some (mkFvar n) ∧ σ (ident n) = bs.lookup x.name) :
    Core.Expression.eval f σ (e.substFvarsBy arrRename) = apiEval f bs e := by
  refine LExpr.denoteEval_substFvarsBy (T := Core.CoreLParams) (M := f) _ e
    (fun x ty r hx hl => .inl ?_) (fun x ty hx hl => ?_)
  · obtain ⟨n, hn, hσ⟩ := hfv x ty hx
    rw [hn] at hl
    cases hl
    exact ⟨_, _, _, rfl, hσ⟩
  · obtain ⟨n, hn, -⟩ := hfv x ty hx
    rw [hn] at hl
    cases hl


/-- A safe reference of a heap, read from it, is null or allocated in it. -/
private theorem api_nullOrAllocated {Γ : UnorderedProgram} {f : Fac} (hm : HeapApiModel Γ f)
    {bs : List (String × SemValue)} {H O : Expr} {h v : SemValue}
    (hH : apiEval f bs H = some h) (hO : apiEval f bs O = some v) (hht : IsOfTy f h heapTy)
    (hv : IsOfTy f v refTy) (hs : SafeRef f h v) : apiHolds f bs (nullOrAllocatedT H O) := by
  obtain ⟨vb, hb, hbt⟩ := apiCall_typed (f := f) (bs := bs) (n := "Heap.allocated") (res := .bool)
    (.cons ⟨h, hH, hht⟩ (.cons ⟨v, hO, hv⟩ .nil)) rfl
  obtain ⟨b₂, rfl⟩ := isOfTy_bool hbt
  obtain ⟨n, hn, hne⟩ := apiEval_op (f := f) (n := "Ref.null") (ty := refTy) rfl
  have hsort : ∀ w, IsOfTy f w refTy → w.sort = n.sort := fun w hw =>
    ((isOfTy_iff rfl).1 hw).2.trans ((isOfTy_iff rfl).1 hn).2.symm
  obtain ⟨b₁, ha, hb₁⟩ : ∃ b₁, apiEval f bs (.eq Core.coreLoc O nullRef) =
      some (SemValue.ofBool f.model.tcInterp b₁) ∧ (b₁ = true ↔ v = n) := by
    by_cases hvn : v = n
    · subst hvn; exact ⟨true, LExpr.denoteEval_eq_true hO (hne _), by simp⟩
    · exact ⟨false, LExpr.denoteEval_eq_false hO (hne _) (hsort v hv) hvn, by simp [hvn]⟩
  have hor := eval_orT hm ha hb
  have hgr : ∀ t ∈ [heapTy, refTy], t.IsGround := by
    intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> rfl
  rcases hs.self hv with h1 | h2
  · have hvn : v = n := by
      refine Classical.byContradiction fun hvn => ?_
      have := LExpr.denoteEval_eq_false (T := Core.CoreLParams) (M := f) (m := Core.coreLoc)
        (σ := bindStore [("$o", v)]) (a := apiVar "$o") (b := nullRef)
        (apiEval_var.2 ⟨rfl, hv.1⟩) (hne _) (hsort v hv) hvn
      exact absurd (SemValue.ofBool_injective (Option.some.inj (this.symm.trans h1))) (by simp)
    rw [hb₁.2 hvn, Bool.true_or] at hor
    exact hor
  · have h2' := apiCall_of (bs' := bs) (es' := [H, O]) h2 hgr rfl
      (.cons (fun w hw => (apiEval_var.1 hw).1 ▸ hH) (.cons (fun w hw => by
        obtain ⟨hl, -⟩ := apiEval_var.1 hw
        simp only [List.lookup, String.reduceBEq] at hl
        exact (Option.some.inj hl) ▸ hO) .nil))
    cases SemValue.ofBool_injective (Option.some.inj (hb.symm.trans h2'))
    rw [Bool.or_true] at hor
    exact hor

/-- An element read at an erasure-stable element type is erasure-stable. -/
private theorem eraseExpr_elemRead {Γ : UnorderedProgram} {t : LMonoTy}
    (hH : eraseMono Γ heapTy = heapTy) (hR : eraseMono Γ refTy = refTy)
    (hI : eraseMono Γ .int = .int) (ht : eraseMono Γ t = t) :
    eraseExpr Γ (elemAtT t (mkFvar heapVar) (mkFvar objVar) (mkFvar idxVar)) =
      elemAtT t (mkFvar heapVar) (mkFvar objVar) (mkFvar idxVar) := by
  simp [eraseExpr, elemAtT, selectT, readT, elemsField, apiCall, mkApp,
    LExpr.replaceUserProvidedType, mkFvar, eraseMono_arrow, eraseMono_elemMapTy hI ht,
    eraseMono_fieldTy (eraseMono_elemMapTy hI ht), hR, hH, hI, ht]

/-- An element write at an erasure-stable element type is erasure-stable. -/
private theorem eraseExpr_elemWrite {Γ : UnorderedProgram} {t : LMonoTy}
    (hH : eraseMono Γ heapTy = heapTy) (hR : eraseMono Γ refTy = refTy)
    (hI : eraseMono Γ .int = .int) (ht : eraseMono Γ t = t) :
    eraseExpr Γ (elemPutT t (mkFvar heapVar) (mkFvar objVar) (mkFvar idxVar)
      (mkFvar elemValVar)) =
      elemPutT t (mkFvar heapVar) (mkFvar objVar) (mkFvar idxVar) (mkFvar elemValVar) := by
  simp [eraseExpr, elemPutT, updateT, writeT, readT, elemsField, apiCall, mkApp,
    LExpr.replaceUserProvidedType, mkFvar, eraseMono_arrow, eraseMono_elemMapTy hI ht,
    eraseMono_fieldTy (eraseMono_elemMapTy hI ht), hR, hH, hI, ht]

/-- The assumption that an element read is null or allocated is erasure-stable. -/
private theorem eraseExpr_elemAllocated {Γ : UnorderedProgram} {t : LMonoTy}
    (hH : eraseMono Γ heapTy = heapTy) (hR : eraseMono Γ refTy = refTy)
    (hI : eraseMono Γ .int = .int) (hB : eraseMono Γ .bool = .bool) (ht : eraseMono Γ t = t) :
    eraseExpr Γ (nullOrAllocatedT (mkFvar heapVar)
      (elemAtT t (mkFvar heapVar) (mkFvar objVar) (mkFvar idxVar))) =
      nullOrAllocatedT (mkFvar heapVar)
        (elemAtT t (mkFvar heapVar) (mkFvar objVar) (mkFvar idxVar)) := by
  have hop : (boolOrFunc (T := Core.CoreLParams)).opExpr =
      .op default ⟨"Bool.Or", default⟩ (some (LMonoTy.arrow .bool (.arrow .bool .bool))) := rfl
  simp [eraseExpr, nullOrAllocatedT, orT, hop, allocatedT, elemAtT, selectT, readT, elemsField,
    apiCall, mkApp, LExpr.replaceUserProvidedType, mkFvar, nullRef, eraseMono_arrow,
    eraseMono_elemMapTy hI ht, eraseMono_fieldTy (eraseMono_elemMapTy hI ht), hR, hH, hI, hB, ht]

/-- The length of the array `$heap$obj` is erasure-stable. -/
private theorem eraseExpr_lengthT {Γ : UnorderedProgram} (hR : eraseMono Γ refTy = refTy)
    (hI : eraseMono Γ .int = .int) :
    eraseExpr Γ (lengthT (mkFvar objVar)) = lengthT (mkFvar objVar) := by
  simp [eraseExpr, lengthT, apiCall, mkApp, LExpr.replaceUserProvidedType, mkFvar,
    eraseMono_arrow, hR, hI]

/-- `true` is erasure-stable. -/
private theorem eraseExpr_trueT (Γ : UnorderedProgram) : eraseExpr Γ trueT = trueT := by
  simp [eraseExpr, trueT, LExpr.replaceUserProvidedType]

/-- The bounds check has the same value in a store whose temporaries hold a heap, a reference and
an index as in the store of the relation's bounds event. -/
private theorem eval_inBounds {Γ : UnorderedProgram} {f : Fac} {σ : Store} {h r i : SemValue}
    (ho : σ (ident objVar) = some r)
    (hi : σ (ident idxVar) = some i) :
    Core.Expression.eval f σ (eraseExpr Γ inBoundsT) =
      Core.Expression.eval f (bindStore [(readHeapVar, h), (readObjVar, r), (idxVar, i)])
        (eraseExpr Γ inBoundsT) :=
  LExpr.denoteEval_congr (T := Core.CoreLParams) (M := f) _ fun x ty hx => by
    simp only [eraseExpr, LExpr.freeVars_replaceUserProvidedType, List.mem_map, Prod.mk.injEq] at hx
    obtain ⟨⟨y, ty'⟩, hy, rfl, -⟩ := hx
    simp only [inBoundsT, andT, intLeT, intLtT, intLitT, lengthT, apiCall, mkApp,
      mkFvar, List.foldl, LExpr.freeVars, List.nil_append, List.cons_append, List.append_nil,
      List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, WFLFunc.opExpr, LFunc.opExpr,
      LFuncDefined.opExpr] at hy
    rcases hy with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      simp_all [bindStore, ident, objVar, readObjVar, readHeapVar, idxVar, List.lookup]

/-- A length read of the input is simulated by its lowering: the receiver's assignment and the
write of its length, followed by the input's checks. -/
private theorem arrayLength_case {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {vars vars' : List (String × String)} (hv : VarsAgree vars' vars)
    {ts : List (String × LMonoTy)} {x : Core.Expression.Ident} {a : Expr}
    {md : MD} {c : IRCmd} {tail cs : List IRCmd} (hoff : CmdOff Γ (.arrayLength x a md))
    {rv : List String} (hcs : lowerCmd Γ rv (.arrayLength x a md) = .ok cs)
    (hck : checkedCmd (Program.unordered Γ).ctx vars (.arrayLength x a md) = c :: tail)
    (htc : ∀ p ∈ temps Γ (.arrayLength x a md), p ∈ ts)
    {s s₁ : CState} {evs : Trace Core.Expression} {σ' : Store} {hp : SemValue}
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs)
    (hwf : WellFormedSemanticEvalVar (P := Core.Expression) s.env.factory)
    (hs : StateRel Γ ts s ⟨⟨σ', s.env.factory⟩, hp, s.exn⟩)
    (hrecv : RecvRef Γ s.env.factory s.env.store a) :
    s₁.exn = s.exn ∧ ∃ pre post s₁' evs' evp,
      cs.flatMap (checkedCmd (Program.unordered Γ').ctx vars') = pre ++ tail ++ post ∧
      RunsNormally (Program.unordered Γ').ctx ⟨⟨σ', s.env.factory⟩, hp, s.exn⟩ pre s₁' evs' ∧
      HTrace evs evs' ∧ StateRel Γ ts s₁ s₁' ∧
      RunsNormally (Program.unordered Γ').ctx s₁' post s₁' evp ∧
      HTrace [] evp := by
  obtain ⟨hc, hk⟩ := run_keeps hrun
  obtain ⟨hm, hex, -⟩ := run_erase hrun
  have hce : eraseExpr (Program.unordered Γ).ctx = eraseExpr Γ := by
    funext e; unfold eraseExpr; rw [ctx_eraseMono]
  have hce' : eraseExpr (Program.unordered Γ').ctx = eraseExpr Γ := by
    funext e; unfold eraseExpr; rw [ctx_eraseMono, hm]
  simp only [lowerCmd, Except.ok.injEq] at hcs
  subst hcs
  obtain ⟨rfl, rfl⟩ := List.cons.inj hck
  cases h with
  | @arrayLength _ _ _ _ v r n σₛ hva hro hal hn hst hup =>
  refine ⟨rfl, ?_⟩
  have hva' : ceval Γ s.env.factory s.env.store a = some v := by rw [← hva, ceval, ceval, hce]
  have hrr := refOf_ref hro (hrecv _ hva')
  subst hrr
  have hx : ¬ pfx.isPrefixOf x.name := hoff.2 _ (by simp [assignedNames])
  have he : ExprOffHeap (eraseExpr Γ a) := hoff.1 _ (by simp [IRCmd.exprs])
  obtain ⟨u, hu, hut⟩ : ∃ u, σ' (ident objVar) = some u ∧ IsOfTy s.env.factory u refTy := by
    obtain ⟨u, hu, ht⟩ := hs.temps (objVar, refTy) (htc _ (by simp [temps]))
    exact ⟨u, hu, by rwa [run_eraseMono_refTy hrun] at ht⟩
  obtain ⟨hvr, hht⟩ := allocated_isRef hal
  have hoh := objVar_ne_heapVar
  have hxo : x ≠ ident objVar := ne_objVar hx
  have hxh : x ≠ ident heapVar := ne_heapVar hx
  let σ₁ := bind σ' (ident objVar) r
  let σ₂ := bind σ₁ x n
  obtain ⟨prev, ty, hprev, hpt, hnt⟩ := hst
  have h₁ : EvalCmdE Core.Expression s.env.factory σ'
      (.set (ident objVar) (.det (eraseExpr Γ a)) md) σ₁ [] :=
    set_runs hwf ((eval_offHeap he hs.offHeap).trans hva') hu hut hvr
  have hσ₁x : σ₁ x = some prev := by
    simp only [σ₁, bind, hxo, ↓reduceIte]; exact (hs.offHeap x hx).trans hprev
  have hσ₁o : σ₁ (ident objVar) = some r := by simp [σ₁, bind]
  have hnI := (apiCall_inv hn (fun _ h => (List.mem_singleton.1 h) ▸ rfl) rfl).2
  have hlenE : Core.Expression.eval s.env.factory σ₁ (lengthT (mkFvar objVar)) = some n := by
    rw [show lengthT (mkFvar objVar) = lengthReadT.substFvarsBy arrRename from rfl,
      eval_arrRename (bs := [("$h", s.heap), ("$o", r)])]
    · exact hn
    · intro y ty hy
      simp only [lengthReadT, lengthT, apiCall, mkApp, List.foldl, apiVar, mkFvar,
        LExpr.freeVars, List.nil_append, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
        or_false] at hy
      obtain ⟨rfl, -⟩ := hy
      exact ⟨objVar, rfl, hσ₁o⟩
  have h₂ : EvalCmdE Core.Expression s.env.factory σ₁
      (.set x (.det (lengthT (mkFvar objVar))) md) σ₂ [] :=
    set_runs hwf hlenE hσ₁x hpt hnt
  have hσ₂h : σ₂ (ident heapVar) = some s.heap := by
    simp only [σ₂, σ₁, bind, Ne.symm hxh, Ne.symm hoh, ↓reduceIte]; exact hs.heap
  have hR := run_eraseMono_refTy hrun
  have hI := run_eraseMono_int hrun
  -- the receiver's assignment with its checks, then the write of the length
  obtain ⟨ev₁, r₁, t₁⟩ := set_checked_runs (Γ := (Program.unordered Γ').ctx)
    (ρ := { s.env with store := σ' }) (hp := hp) (ex := s.exn) (vars := vars')
    (e := a) (by rw [hce']; exact h₁)
    (bind_safe (SafeRef.mono (fun o ho ha => (hs.outAlloc o ho).mpr ha)
      (safeRef_of_ref hvr (.inr hal))))
  have r₂ : RunsNormally (Program.unordered Γ').ctx ⟨{ s.env with store := σ₁ }, hp, s.exn⟩
      [.cmd (.set x (.det (lengthT (mkFvar objVar))) md)]
      ⟨{ s.env with store := σ₂ }, hp, s.exn⟩ [] :=
    .cons (evs := []) (evs' := []) (EvalIRCmd.base (Γ := (Program.unordered Γ').ctx)
      (s := ⟨{ s.env with store := σ₁ }, hp, s.exn⟩) (c := .set x (.det _) md)
      (by simpa [eraseCmd, mapBaseCmd, mapExprOrNondet, hce', eraseExpr_lengthT hR hI] using h₂)
      (bind_safe (safeRef_of_isOfTy hnI (by decide) (by decide) (by decide)))
      rfl) rfl .nil
  have hb : ∀ c ∈ checkedCmd (Program.unordered Γ').ctx vars' (setTo objVar a md) ++
      [IRCmd.cmd (.set x (.det (lengthT (mkFvar objVar))) md)], ∃ b, c = .cmd b := by
    intro c hc
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact checkedCmd_allBase (.inl ⟨_, rfl⟩) c hc
    · exact ⟨_, rfl⟩
  obtain ⟨-, hkt⟩ := runsNormally_keepsTy (r₁.append r₂) hb
  cases hup with
  | update _ hsx hrest =>
  refine ⟨_, [], _, _, [], ?_, r₁.append r₂, ?_,
    hs.after (s₁ := ⟨{ s.env with store := σₛ }, s.heap, s.exn⟩) rfl rfl (fun y hy => ?_) hσ₂h
      (fun p _ u t hu ht => hkt _ u t hu ht) (fun _ _ => Iff.rfl), .nil, .nil⟩
  · have e1 : checkedCmd (Program.unordered Γ').ctx vars'
        (.cmd (.set x (.det (lengthT (mkFvar objVar))) md)) =
        .cmd (.set x (.det (lengthT (mkFvar objVar))) md) ::
          (checkVar (Program.unordered Γ).ctx vars true x md).map .cmd := by
      simp [checkedCmd, checkedBaseCmd, checkVar_congr (Γ := (Program.unordered Γ).ctx)
        (Γ' := (Program.unordered Γ').ctx) hc hk hv hx]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, e1, List.append_assoc,
      List.cons_append, List.nil_append]
    rfl
  · simpa using t₁
  · by_cases hyx : y = x
    · subst hyx; simp [σ₂, bind, hsx]
    · simp only [σ₂, σ₁, bind, hyx, ne_objVar hy, ↓reduceIte]
      exact (hs.offHeap y hy).trans (hrest y (Ne.symm hyx)).symm

/-- An element read of the input is simulated by its lowering up to the cast's assignment: the
receiver's and the index's assignments, the marker assumption, the bounds assertion, the
assumption that a reference read is null or allocated, and the assignment of the value read. -/
private theorem readElem_case {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {vars vars' : List (String × String)} (hv : VarsAgree vars' vars)
    {ts : List (String × LMonoTy)} {x : Core.Expression.Ident} {a ie : Expr}
    {ety : Core.Expression.Ty} {md : MD} {c : IRCmd} {tail cs : List IRCmd}
    (hoff : CmdOff Γ (.readElem x a ie ety md))
    {rv : List String} (hcs : lowerCmd Γ rv (.readElem x a ie ety md) = .ok cs)
    (hck : checkedCmd (Program.unordered Γ).ctx vars (.readElem x a ie ety md) = c :: tail)
    (htc : ∀ p ∈ temps Γ (.readElem x a ie ety md), p ∈ ts)
    {s s₁ : CState} {evs : Trace Core.Expression} {σ' : Store} {hp : SemValue}
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs)
    (hwf : WellFormedSemanticEvalVar (P := Core.Expression) s.env.factory)
    (hha : HeapApiModel (Program.unordered Γ).ctx s.env.factory)
    (hcl : HeapClosed (Program.unordered Γ).ctx s.env.factory s.heap)
    (hs : StateRel Γ ts s ⟨⟨σ', s.env.factory⟩, hp, s.exn⟩)
    (hrecv : RecvRef Γ s.env.factory s.env.store a) :
    s₁.exn = s.exn ∧ ∃ pre post s₁' evs' evp,
      cs.flatMap (checkedCmd (Program.unordered Γ').ctx vars') = pre ++ tail ++ post ∧
      RunsNormally (Program.unordered Γ').ctx ⟨⟨σ', s.env.factory⟩, hp, s.exn⟩ pre s₁' evs' ∧
      HTrace evs evs' ∧ StateRel Γ ts s₁ s₁' ∧
      RunsNormally (Program.unordered Γ').ctx s₁' post s₁' evp ∧
      HTrace [] evp := by
  obtain ⟨hc, hk⟩ := run_keeps hrun
  obtain ⟨hm, hex, -⟩ := run_erase hrun
  have hce : eraseExpr (Program.unordered Γ).ctx = eraseExpr Γ := by
    funext e; unfold eraseExpr; rw [ctx_eraseMono]
  have hce' : eraseExpr (Program.unordered Γ').ctx = eraseExpr Γ := by
    funext e; unfold eraseExpr; rw [ctx_eraseMono, hm]
  have hH := run_eraseMono_heapTy hrun
  have hR := run_eraseMono_refTy hrun
  have hI := run_eraseMono_int hrun
  have hB := run_eraseMono_bool hrun
  obtain ⟨m, rfl, rfl⟩ := lowerCmd_readElem hcs
  obtain ⟨rfl, rfl⟩ := List.cons.inj hck
  cases h with
  | @readElem _ _ _ _ _ _ v r i t w σₛ hva hro hal hiv hit hty hat hrd hst hup =>
  refine ⟨rfl, ?_⟩
  obtain rfl : t = m := by simpa [LTy.toMonoType?] using hty.symm
  have hva' : ceval Γ s.env.factory s.env.store a = some v := by rw [← hva, ceval, ceval, hce]
  have hiv' : ceval Γ s.env.factory s.env.store ie = some i := by rw [← hiv, ceval, ceval, hce]
  have hrr := refOf_ref hro (hrecv _ hva')
  subst hrr
  have hx : ¬ pfx.isPrefixOf x.name := hoff.2 _ (by simp [assignedNames])
  have he : ExprOffHeap (eraseExpr Γ a) := hoff.1 _ (by simp [IRCmd.exprs])
  have hie : ExprOffHeap (eraseExpr Γ ie) := hoff.1 _ (by simp [IRCmd.exprs])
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
  obtain ⟨u, hu, hut⟩ : ∃ u, σ' (ident objVar) = some u ∧ IsOfTy s.env.factory u refTy := by
    obtain ⟨u, hu, ht⟩ := hs.temps (objVar, refTy) (htc _ (by simp [temps]))
    exact ⟨u, hu, by rwa [hR] at ht⟩
  obtain ⟨k, hk', hkt⟩ : ∃ k, σ' (ident idxVar) = some k ∧ IsOfTy s.env.factory k .int := by
    obtain ⟨k, hk', ht⟩ := hs.temps (idxVar, .int) (htc _ (by simp [temps]))
    exact ⟨k, hk', by rwa [hI] at ht⟩
  have hoh := objVar_ne_heapVar
  have hio : ident idxVar ≠ ident objVar := by simp [ident, idxVar, objVar, readObjVar]
  have hih : ident idxVar ≠ ident heapVar := by simp [ident, idxVar, heapVar, readHeapVar]
  have hxo : x ≠ ident objVar := ne_objVar hx
  have hxh : x ≠ ident heapVar := ne_heapVar hx
  have hxi : x ≠ ident idxVar := ne_of_pfx hx "$idx"
  let σ₁ := bind σ' (ident objVar) r
  let σ₂ := bind σ₁ (ident idxVar) i
  let σ₃ := bind σ₂ x w
  have hσ₁ : OffHeap s.env.store σ₁ := fun y hy => by
    simp only [σ₁, bind, ne_objVar hy, ↓reduceIte]; exact hs.offHeap y hy
  have h₁ : EvalCmdE Core.Expression s.env.factory σ'
      (.set (ident objVar) (.det (eraseExpr Γ a)) md) σ₁ [] :=
    set_runs hwf ((eval_offHeap he hs.offHeap).trans hva') hu hut hvr
  have h₂ : EvalCmdE Core.Expression s.env.factory σ₁
      (.set (ident idxVar) (.det (eraseExpr Γ ie)) md) σ₂ [] :=
    set_runs hwf ((eval_offHeap hie hσ₁).trans hiv') (by simp [σ₁, bind, hio, hk']) hkt hit
  have hσ₂h : σ₂ (ident heapVar) = some s.heap := by
    simp only [σ₂, σ₁, bind, Ne.symm hih, Ne.symm hoh, ↓reduceIte]; exact hs.heap
  have hσ₂o : σ₂ (ident objVar) = some r := by simp [σ₂, σ₁, bind, Ne.symm hio]
  have hσ₂i : σ₂ (ident idxVar) = some i := by simp [σ₂, bind]
  have hre : Core.Expression.eval s.env.factory σ₂ (elemAtT (eraseMono Γ t) (mkFvar heapVar)
      (mkFvar objVar) (mkFvar idxVar)) = some w := by
    rw [show elemAtT (eraseMono Γ t) (mkFvar heapVar) (mkFvar objVar) (mkFvar idxVar) =
      (elemReadT (eraseMono Γ t)).substFvarsBy arrRename from rfl,
      eval_arrRename (bs := [("$h", s.heap), ("$o", r), ("$i", i)])]
    · exact hrd
    · intro y ty hy
      simp only [elemReadT, elemAtT, selectT, readT, elemsField, apiCall, mkApp, List.foldl, apiVar,
        mkFvar,
        LExpr.freeVars, List.nil_append, List.cons_append, List.mem_cons,
        Prod.mk.injEq, List.not_mem_nil, or_false] at hy
      rcases hy with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨heapVar, rfl, hσ₂h⟩
      · exact ⟨objVar, rfl, hσ₂o⟩
      · exact ⟨idxVar, rfl, hσ₂i⟩
  obtain ⟨prev, ty, hprev, hpt, hwty⟩ := hst
  have hσ₂x : σ₂ x = some prev := by
    simp only [σ₂, σ₁, bind, hxi, hxo, ↓reduceIte]; exact (hs.offHeap x hx).trans hprev
  have h₄ : EvalCmdE Core.Expression s.env.factory σ₂ (.set x (.det (elemAtT (eraseMono Γ t)
      (mkFvar heapVar) (mkFvar objVar) (mkFvar idxVar))) md) σ₃ [] :=
    set_runs hwf hre hσ₂x hpt hwty
  -- the runs of the lowered commands
  let RD := elemAtT (eraseMono Γ t) (mkFvar heapVar) (mkFvar objVar) (mkFvar idxVar)
  let ρ : Imperative.Env Core.Expression := s.env
  obtain ⟨ev₁, r₁, t₁⟩ := set_checked_runs (Γ := (Program.unordered Γ').ctx)
    (ρ := { ρ with store := σ' }) (hp := hp) (ex := s.exn) (vars := vars')
    (e := a) (by rw [hce']; exact h₁)
    (bind_safe ((safeRef_of_ref hvr (.inr hal)).mono hg))
  have r₂ : RunsNormally (Program.unordered Γ').ctx ⟨{ ρ with store := σ₁ }, hp, s.exn⟩
      [.cmd (.assume (elemLabel t) trueT md)] ⟨{ ρ with store := σ₁ }, hp, s.exn⟩
      [.assume
        { factory := s.env.factory, store := σ₁, label := elemLabel t,
          expr := eraseExpr (Program.unordered Γ').ctx trueT, metadata := md }] :=
    .cons (evs' := []) (EvalIRCmd.base (Γ := (Program.unordered Γ').ctx)
      (s := ⟨{ ρ with store := σ₁ }, hp, s.exn⟩) (c := .assume (elemLabel t) trueT md) .eval_assume
      (fun _ _ h1 h2 => absurd h1 h2) rfl) rfl .nil
  obtain ⟨ev₃, r₃, t₃⟩ := set_checked_runs (Γ := (Program.unordered Γ').ctx)
    (ρ := { ρ with store := σ₁ }) (hp := hp) (ex := s.exn) (vars := vars')
    (e := ie) (by rw [hce']; exact h₂)
    (bind_safe (safeRef_of_isOfTy hit (by decide) (by decide) (by decide)))
  have r₄ : RunsNormally (Program.unordered Γ').ctx ⟨{ ρ with store := σ₂ }, hp, s.exn⟩
      [.cmd (.assert "index-out-of-range" inBoundsT md)] ⟨{ ρ with store := σ₂ }, hp, s.exn⟩
      [.assert
        { factory := s.env.factory, store := σ₂, label := "index-out-of-range",
          expr := eraseExpr (Program.unordered Γ').ctx inBoundsT, metadata := md }] :=
    .cons (evs' := []) (by
      cases hr : (Cmd.assert "index-out-of-range" inBoundsT md).readsHeap
      · exact EvalIRCmd.base (Γ := (Program.unordered Γ').ctx)
          (s := ⟨{ ρ with store := σ₂ }, hp, s.exn⟩) .eval_assert (fun _ _ h hne => absurd h hne) hr
      · have hc := EvalIRCmd.check (Γ := (Program.unordered Γ').ctx)
          (s := ⟨{ ρ with store := σ₂ }, hp, s.exn⟩) hr .eval_assert
        rwa [heapStore_bound hσ₂h] at hc) rfl .nil
  obtain ⟨evo, r₅, t₅, hb₅⟩ : ∃ evo, RunsNormally (Program.unordered Γ').ctx
      ⟨{ ρ with store := σ₂ }, hp, s.exn⟩
      ((if eraseMono Γ t = refTy then [IRCmd.cmd (.assume "allocated"
        (nullOrAllocatedT (mkFvar heapVar) RD) md)] else []).flatMap
        (checkedCmd (Program.unordered Γ').ctx vars')) ⟨{ ρ with store := σ₂ }, hp, s.exn⟩ evo ∧
      HTrace [] evo ∧
      ∀ c ∈ (if eraseMono Γ t = refTy then [IRCmd.cmd (.assume "allocated"
        (nullOrAllocatedT (mkFvar heapVar) RD) md)] else []).flatMap
        (checkedCmd (Program.unordered Γ').ctx vars'), ∃ b, c = .cmd b := by
    by_cases hT : eraseMono Γ t = refTy
    · rw [ite_eq_left_iff.mpr (fun h => absurd hT h)]
      have r₅ : RunsNormally (Program.unordered Γ').ctx ⟨{ ρ with store := σ₂ }, hp, s.exn⟩
          [.cmd (.assume "allocated" (nullOrAllocatedT (mkFvar heapVar) RD) md)]
          ⟨{ ρ with store := σ₂ }, hp, s.exn⟩
          [.assume
            { factory := s.env.factory, store := σ₂, label := "allocated",
              expr := eraseExpr (Program.unordered Γ').ctx
                (nullOrAllocatedT (mkFvar heapVar) RD), metadata := md }] :=
        .cons (evs' := []) (by
          have := EvalIRCmd.check (Γ := (Program.unordered Γ').ctx)
            (s := ⟨{ ρ with store := σ₂ }, hp, s.exn⟩)
            (c := .assume "allocated" (nullOrAllocatedT (mkFvar heapVar) RD) md)
            (by simp [Imperative.Cmd.readsHeap, nullOrAllocatedT, orT, allocatedT, apiCall, mkApp,
              mkFvar, HasFvars.getFvars, Lambda.getVars_eq_freeVars_idents, LExpr.freeVars,
              readHeapVar, heapVar]) .eval_assume
          rwa [heapStore_bound hσ₂h] at this) rfl .nil
      have hev : Core.Expression.eval s.env.factory σ₂ (eraseExpr (Program.unordered Γ').ctx
          (nullOrAllocatedT (mkFvar heapVar) RD)) =
          some (HasBool.ttVal (P := Core.Expression) s.env.factory) := by
        rw [hce', eraseExpr_elemAllocated hH hR hI hB ht]
        rw [show nullOrAllocatedT (mkFvar heapVar) RD =
            (nullOrAllocatedT (apiVar "$h") (elemReadT (eraseMono Γ t))).substFvarsBy arrRename
            from rfl, eval_arrRename (bs := [("$h", s.heap), ("$o", r), ("$i", i)])]
        · exact api_nullOrAllocated hha (apiEval_var.2 ⟨rfl, hht.1⟩) hrd hht (hT ▸ hwt) hsw
        · intro y ty hy
          simp only [nullOrAllocatedT, orT, allocatedT, nullRef, elemReadT, elemAtT, selectT, readT,
            elemsField,
            apiCall, mkApp, List.foldl, apiVar, mkFvar, LExpr.freeVars, List.nil_append,
            List.cons_append, List.append_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
            or_false, WFLFunc.opExpr, LFunc.opExpr, LFuncDefined.opExpr] at hy
          rcases hy with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
            ⟨rfl, -⟩ <;>
            first
            | exact ⟨heapVar, rfl, hσ₂h⟩
            | exact ⟨objVar, rfl, hσ₂o⟩
            | exact ⟨idxVar, rfl, hσ₂i⟩
      exact ⟨_, r₅, .assume hev .nil, fun c hc =>
        checkedCmd_allBase (.inl ⟨_, rfl⟩) c (by simpa using hc)⟩
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hT)]
      exact ⟨[], .nil, .nil, fun c hc => by simp at hc⟩
  have r₆ : RunsNormally (Program.unordered Γ').ctx ⟨{ ρ with store := σ₂ }, hp, s.exn⟩
      [.cmd (.set x (.det RD) md)] ⟨{ ρ with store := σ₃ }, hp, s.exn⟩ [] :=
    .cons (evs := []) (evs' := []) (EvalIRCmd.base (Γ := (Program.unordered Γ').ctx)
      (s := ⟨{ ρ with store := σ₂ }, hp, s.exn⟩) (c := .set x (.det RD) md)
      (by simp only [eraseCmd, mapBaseCmd, mapExprOrNondet, RD, hce', eraseExpr_elemRead hH hR hI ht]
          exact h₄)
      (bind_safe (hsw.mono hg)) rfl) rfl .nil
  have e1 : checkedCmd (Program.unordered Γ').ctx vars' (.cast x (mangle t)
      (elemAtT (eraseMono Γ t) (mkFvar heapVar) (mkFvar objVar) (mkFvar idxVar))
      .assume md) =
      .cmd (.set x (.det RD) md) ::
        (checkOf (Program.unordered Γ).ctx false (mangle t) (mkFvar x.name) md ++
          (if vars.lookup x.name == some (mangle t) then [] else
            checkVar (Program.unordered Γ).ctx vars true x md)).map .cmd := by
    simp [checkedCmd, RD, checkOf_congr (Γ := (Program.unordered Γ).ctx)
      (Γ' := (Program.unordered Γ').ctx) hc hk, checkVar_congr (Γ := (Program.unordered Γ).ctx)
      (Γ' := (Program.unordered Γ').ctx) hc hk hv hx, hv x.name hx,
      show (CastMode.assume == CastMode.check) = false from rfl]
  have hb : ∀ c ∈ checkedCmd (Program.unordered Γ').ctx vars' (setTo objVar a md) ++
      ([IRCmd.cmd (.assume (elemLabel t) trueT md)] ++
      (checkedCmd (Program.unordered Γ').ctx vars' (setTo idxVar ie md) ++
      ([IRCmd.cmd (.assert "index-out-of-range" inBoundsT md)] ++
      ((if eraseMono Γ t = refTy then [IRCmd.cmd (.assume "allocated"
        (nullOrAllocatedT (mkFvar heapVar) RD) md)] else []).flatMap
        (checkedCmd (Program.unordered Γ').ctx vars') ++
      [IRCmd.cmd (.set x (.det RD) md)])))), ∃ b, c = .cmd b := by
    intro c hc
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl | hc | rfl | hc | rfl
    · exact checkedCmd_allBase (.inl ⟨_, rfl⟩) c hc
    · exact ⟨_, rfl⟩
    · exact checkedCmd_allBase (.inl ⟨_, rfl⟩) c hc
    · exact ⟨_, rfl⟩
    · exact hb₅ c hc
    · exact ⟨_, rfl⟩
  have run := r₁.append (r₂.append (r₃.append (r₄.append (r₅.append r₆))))
  obtain ⟨-, hkt⟩ := runsNormally_keepsTy run hb
  have hlab : Core.Expression.eval s.env.factory σ₁
      (eraseExpr (Program.unordered Γ').ctx trueT) =
      some (HasBool.ttVal (P := Core.Expression) s.env.factory) := by
    rw [hce', eraseExpr_trueT]; exact Lambda.LExpr.denoteEval_boolConst
  cases hup with
  | update _ hsx hrest =>
  refine ⟨_, [], _, _, [], ?_, run, ?_,
    hs.after (s₁ := ⟨{ s.env with store := σₛ }, s.heap, s.exn⟩) rfl rfl (fun y hy => ?_)
      (by simp only [σ₃, bind, Ne.symm hxh, ↓reduceIte]; exact hσ₂h)
      (fun p _ u t hu ht => hkt _ u t hu ht) (fun _ _ => Iff.rfl), .nil, .nil⟩
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append, e1,
      List.append_assoc, List.cons_append, List.nil_append]
    rfl
  · have sv : Event.SameValue (fun _ => True)
        (.assert
          { factory := s.env.factory,
            store := bindStore [(readHeapVar, s.heap), (readObjVar, r), (idxVar, i)],
            label := "index-out-of-range", expr := eraseExpr (Program.unordered Γ).ctx inBoundsT,
            metadata := md })
        (.assert
          { factory := s.env.factory, store := σ₂, label := "index-out-of-range",
            expr := eraseExpr (Program.unordered Γ').ctx inBoundsT, metadata := md }) :=
      ⟨rfl, rfl, trivial, rfl, by rw [hce, hce'],
        by rw [hce, hce']; exact eval_inBounds hσ₂o hσ₂i⟩
    simpa [boundsEvents, List.flatMap_append] using
      t₁.append (.assume hlab (t₃.append (.keep sv t₅)))
  · by_cases hyx : y = x
    · subst hyx; simp [σ₃, bind, hsx]
    · simp only [σ₃, σ₂, σ₁, bind, hyx, ne_objVar hy, ↓reduceIte]
      have hyi : y ≠ ident idxVar := ne_of_pfx hy "$idx"
      rw [ite_eq_right_iff.mpr (fun h => absurd h hyi)]
      exact (hs.offHeap y hy).trans (hrest y (Ne.symm hyx)).symm

/-- The checks of the constraint of a constrained type on `$heap$val`, in a program whose
constraints are closed, are assertions that name only `$heap$val` and `$heap`. -/
private theorem elemChecks_fvars {Γ : UnorderedProgram} (hclosed : ConstraintsClosed Γ)
    {n : String} {md : MD} :
    ∀ c ∈ checkOf Γ true n (mkFvar elemValVar) md, ∃ l e m, c = .assert l e m ∧
      ∀ x ∈ e.freeVars, x.1 = ident elemValVar ∨ x.1 = ident heapVar := by
  intro c hc
  simp only [checkOf] at hc
  split at hc
  · simp at hc
  · rename_i p hp
    simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
    refine ⟨_, _, _, hc, fun x hx => ?_⟩
    rcases semPred_freeVars hclosed hp x hx with h | h
    · simp only [mkFvar, LExpr.freeVars, List.mem_singleton] at h
      exact .inl (by rw [h]; rfl)
    · exact .inr h

/-- Assertions run with their constraint checks, which are themselves, in a store that binds
`$heap`, and emit their own events. -/
private theorem valChecks_runs {Γ' : UnorderedProgram} {vars' : List (String × String)}
    {ρ : Imperative.Env Core.Expression} {hp h : SemValue} {ex : Option SemValue}
    (hh : ρ.store (ident heapVar) = some h) :
    ∀ cs : List (Cmd Core.Expression), (∀ c ∈ cs, ∃ l e m, c = .assert l e m) →
      RunsNormally Γ' ⟨ρ, hp, ex⟩ ((cs.map .cmd).flatMap (checkedCmd Γ' vars')) ⟨ρ, hp, ex⟩
        (checkEvents Γ' cs ρ.factory ρ.store)
  | [], _ => .nil
  | c :: cs, ha => by
    obtain ⟨l, e, m, rfl⟩ := ha c (List.mem_cons_self ..)
    have ih := valChecks_runs (Γ' := Γ') (vars' := vars') (hp := hp) (ex := ex) hh cs
      (fun c hc => ha c (List.mem_cons_of_mem _ hc))
    cases hr : (Cmd.assert l e m).readsHeap
    · exact .cons (EvalIRCmd.base (Γ := Γ') (s := ⟨ρ, hp, ex⟩) (c := .assert l e m) .eval_assert
        (fun _ _ h1 h2 => absurd h1 h2) hr) rfl ih
    · refine .cons ?_ rfl ih
      have := EvalIRCmd.check (Γ := Γ') (s := ⟨ρ, hp, ex⟩) (c := .assert l e m) hr .eval_assert
      rwa [heapStore_bound hh] at this

/-- The events of checks that name only `$heap$val` and `$heap` have the same values in a store
whose `$heap$val` holds `w` and whose `$heap` holds `h` as in the store binding only
`$heap$val` to `w`, with `$heap` bound to `h` (`heapStore`). -/
private theorem valChecks_htrace {Γ₁ Γ₂ : UnorderedProgram} (he : eraseExpr Γ₂ = eraseExpr Γ₁)
    {f : Fac} {σ : Store} {w h : SemValue} (hw : σ (ident elemValVar) = some w)
    (hh : σ (ident heapVar) = some h) :
    ∀ cs : List (Cmd Core.Expression), (∀ c ∈ cs, ∃ l e m, c = .assert l e m ∧
        ∀ x ∈ e.freeVars, x.1 = ident elemValVar ∨ x.1 = ident heapVar) →
      HTrace (checkEvents Γ₁ cs f (heapStore (bindStore [(elemValVar, w)]) h))
        (checkEvents Γ₂ cs f σ)
  | [], _ => .nil
  | c :: cs, hc => by
    obtain ⟨l, e, m, rfl, hv⟩ := hc c (List.mem_cons_self ..)
    have ih := valChecks_htrace (f := f) he hw hh cs (fun c h => hc c (List.mem_cons_of_mem _ h))
    have hev : Core.Expression.eval f σ (eraseExpr Γ₂ e) =
        Core.Expression.eval f (heapStore (bindStore [(elemValVar, w)]) h) (eraseExpr Γ₁ e) := by
      rw [he]
      refine LExpr.denoteEval_congr (T := Core.CoreLParams) (M := f) _ fun x ty hx => ?_
      simp only [eraseExpr, LExpr.freeVars_replaceUserProvidedType, List.mem_map,
        Prod.mk.injEq] at hx
      obtain ⟨⟨y, ty'⟩, hy, rfl, -⟩ := hx
      rcases hv _ hy with rfl | rfl
      · rw [hw]; simp [heapStore, bindStore, List.lookup, ident]
      · rw [hh]; simp [heapStore, bindStore, List.lookup, ident, elemValVar, heapVar, readHeapVar]
    simp only [checkEvents, List.flatMap_cons, eraseCmd, mapBaseCmd,
      Cmd.emittedEvents, List.cons_append, List.nil_append] at ih ⊢
    exact .keep ⟨rfl, rfl, trivial, rfl, by rw [he], hev⟩ ih

/-- An element write of the input is simulated by its lowering: the receiver's, the index's and
the value's assignments, the marker assumption, the bounds assertion, the value's constraint
checks, and the heap's assignment. -/
private theorem writeElem_case {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {vars vars' : List (String × String)}
    {ts : List (String × LMonoTy)} {a ie v : Expr}
    {ety : Core.Expression.Ty} {md : MD} {c : IRCmd} {tail cs : List IRCmd}
    (hoff : CmdOff Γ (.writeElem a ie v ety md))
    {rv : List String} (hcs : lowerCmd Γ rv (.writeElem a ie v ety md) = .ok cs)
    (hck : checkedCmd (Program.unordered Γ).ctx vars (.writeElem a ie v ety md) = c :: tail)
    (htc : ∀ p ∈ temps Γ (.writeElem a ie v ety md), p ∈ ts)
    {s s₁ : CState} {evs : Trace Core.Expression} {σ' : Store} {hp : SemValue}
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs)
    (hwf : WellFormedSemanticEvalVar (P := Core.Expression) s.env.factory)
    (hha : HeapApiModel (Program.unordered Γ).ctx s.env.factory)
    (hs : StateRel Γ ts s ⟨⟨σ', s.env.factory⟩, hp, s.exn⟩)
    (hrecv : RecvRef Γ s.env.factory s.env.store a) :
    s₁.exn = s.exn ∧ ∃ pre post s₁' evs' evp,
      cs.flatMap (checkedCmd (Program.unordered Γ').ctx vars') = pre ++ tail ++ post ∧
      RunsNormally (Program.unordered Γ').ctx ⟨⟨σ', s.env.factory⟩, hp, s.exn⟩ pre s₁' evs' ∧
      HTrace evs evs' ∧ StateRel Γ ts s₁ s₁' ∧
      RunsNormally (Program.unordered Γ').ctx s₁' post s₁' evp ∧
      HTrace [] evp := by
  obtain ⟨hm, hex, -⟩ := run_erase hrun
  have hce : eraseExpr (Program.unordered Γ).ctx = eraseExpr Γ := by
    funext e; unfold eraseExpr; rw [ctx_eraseMono]
  have hce' : eraseExpr (Program.unordered Γ').ctx = eraseExpr Γ := by
    funext e; unfold eraseExpr; rw [ctx_eraseMono, hm]
  have hH := run_eraseMono_heapTy hrun
  have hR := run_eraseMono_refTy hrun
  have hI := run_eraseMono_int hrun
  obtain ⟨m, rfl, hvt, rfl⟩ := lowerCmd_writeElem hcs
  obtain ⟨rfl, rfl⟩ := List.cons.inj hck
  cases h with
  | @writeElem _ _ _ _ _ _ va r i w t h' hva hro hal hiv hit hwv hsw hty hat hwt hwr =>
  refine ⟨rfl, ?_⟩
  obtain rfl : t = m := by simpa [LTy.toMonoType?] using hty.symm
  have hva' : ceval Γ s.env.factory s.env.store a = some va := by rw [← hva, ceval, ceval, hce]
  have hiv' : ceval Γ s.env.factory s.env.store ie = some i := by rw [← hiv, ceval, ceval, hce]
  have hwv' : ceval Γ s.env.factory s.env.store v = some w := by rw [← hwv, ceval, ceval, hce]
  have hrr := refOf_ref hro (hrecv _ hva')
  subst hrr
  have he : ExprOffHeap (eraseExpr Γ a) := hoff.1 _ (by simp [IRCmd.exprs])
  have hie : ExprOffHeap (eraseExpr Γ ie) := hoff.1 _ (by simp [IRCmd.exprs])
  have hve : ExprOffHeap (eraseExpr Γ v) := hoff.1 _ (by simp [IRCmd.exprs])
  have hmt : eraseMono Γ t ∈ elemTys Γ := by
    have := mem_elemTys hat; rwa [ctx_elemTys, ctx_eraseMono] at this
  have ht := run_eraseMono_elem hrun hmt
  rw [ctx_eraseMono] at hwr hwt
  obtain ⟨hvr, hht⟩ := allocated_isRef hal
  have hg : AllocGrows s.env.factory s.heap hp := fun o ho ha => (hs.outAlloc o ho).mpr ha
  obtain ⟨u, hu, hut⟩ : ∃ u, σ' (ident objVar) = some u ∧ IsOfTy s.env.factory u refTy := by
    obtain ⟨u, hu, ht⟩ := hs.temps (objVar, refTy) (htc _ (by simp [temps]))
    exact ⟨u, hu, by rwa [hR] at ht⟩
  obtain ⟨k, hk', hkt⟩ : ∃ k, σ' (ident idxVar) = some k ∧ IsOfTy s.env.factory k .int := by
    obtain ⟨k, hk', ht⟩ := hs.temps (idxVar, .int) (htc _ (by simp [temps]))
    exact ⟨k, hk', by rwa [hI] at ht⟩
  obtain ⟨q, hq, hqt⟩ : ∃ q, σ' (ident elemValVar) = some q ∧
      IsOfTy s.env.factory q (eraseMono Γ t) := by
    obtain ⟨q, hq, ht'⟩ := hs.temps (elemValVar, eraseMono Γ t) (htc _ (by simp [temps, hvt]))
    exact ⟨q, hq, by rwa [ht] at ht'⟩
  have hoh := objVar_ne_heapVar
  have hio : ident idxVar ≠ ident objVar := by simp [ident, idxVar, objVar, readObjVar]
  have hih : ident idxVar ≠ ident heapVar := by simp [ident, idxVar, heapVar, readHeapVar]
  have hvo' : ident elemValVar ≠ ident objVar := by simp [ident, elemValVar, objVar, readObjVar]
  have hvi : ident elemValVar ≠ ident idxVar := by simp [ident, elemValVar, idxVar]
  have hvh : ident elemValVar ≠ ident heapVar := by simp [ident, elemValVar, heapVar, readHeapVar]
  let σ₁ := bind σ' (ident objVar) r
  let σ₂ := bind σ₁ (ident idxVar) i
  let σ₃ := bind σ₂ (ident elemValVar) w
  let σ₄ := bind σ₃ (ident heapVar) h'
  have hσ₁ : OffHeap s.env.store σ₁ := fun y hy => by
    simp only [σ₁, bind, ne_objVar hy, ↓reduceIte]; exact hs.offHeap y hy
  have hσ₂ : OffHeap s.env.store σ₂ := fun y hy => by
    have hyi : y ≠ ident idxVar := ne_of_pfx hy "$idx"
    simp only [σ₂, bind, hyi, ↓reduceIte]; exact hσ₁ y hy
  have h₁ : EvalCmdE Core.Expression s.env.factory σ'
      (.set (ident objVar) (.det (eraseExpr Γ a)) md) σ₁ [] :=
    set_runs hwf ((eval_offHeap he hs.offHeap).trans hva') hu hut hvr
  have h₂ : EvalCmdE Core.Expression s.env.factory σ₁
      (.set (ident idxVar) (.det (eraseExpr Γ ie)) md) σ₂ [] :=
    set_runs hwf ((eval_offHeap hie hσ₁).trans hiv') (by simp [σ₁, bind, hio, hk']) hkt hit
  have h₃ : EvalCmdE Core.Expression s.env.factory σ₂
      (.set (ident elemValVar) (.det (eraseExpr Γ v)) md) σ₃ [] :=
    set_runs hwf ((eval_offHeap hve hσ₂).trans hwv') (by simp [σ₂, σ₁, bind, hvo', hvi, hq])
      hqt hwt
  have hσ₂h : σ₂ (ident heapVar) = some s.heap := by
    simp only [σ₂, σ₁, bind, Ne.symm hih, Ne.symm hoh, ↓reduceIte]; exact hs.heap
  have hσ₃h : σ₃ (ident heapVar) = some s.heap := by
    simp only [σ₃, bind, Ne.symm hvh, ↓reduceIte]; exact hσ₂h
  have hσ₃o : σ₃ (ident objVar) = some r := by simp [σ₃, σ₂, σ₁, bind, Ne.symm hio, Ne.symm hvo']
  have hσ₃i : σ₃ (ident idxVar) = some i := by simp [σ₃, σ₂, bind, Ne.symm hvi]
  have hσ₃v : σ₃ (ident elemValVar) = some w := by simp [σ₃, bind]
  have hσ₂o : σ₂ (ident objVar) = some r := by simp [σ₂, σ₁, bind, Ne.symm hio]
  have hσ₂i : σ₂ (ident idxVar) = some i := by simp [σ₂, bind]
  have hwe : Core.Expression.eval s.env.factory σ₃ (elemPutT (eraseMono Γ t) (mkFvar heapVar)
      (mkFvar objVar) (mkFvar idxVar) (mkFvar elemValVar)) = some h' := by
    rw [show elemPutT (eraseMono Γ t) (mkFvar heapVar) (mkFvar objVar) (mkFvar idxVar)
        (mkFvar elemValVar) =
      (elemWriteT (eraseMono Γ t)).substFvarsBy arrRename from rfl,
      eval_arrRename (bs := [("$h", s.heap), ("$o", r), ("$i", i), ("$w", w)])]
    · exact hwr
    · intro y ty hy
      simp only [elemWriteT, elemPutT, updateT, writeT, readT, elemsField, apiCall, mkApp,
        List.foldl, apiVar, mkFvar, LExpr.freeVars, List.nil_append, List.cons_append,
        List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hy
      rcases hy with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        first
        | exact ⟨heapVar, rfl, hσ₃h⟩
        | exact ⟨objVar, rfl, hσ₃o⟩
        | exact ⟨idxVar, rfl, hσ₃i⟩
        | exact ⟨elemValVar, rfl, hσ₃v⟩
  have hh't := writeElem_isHeap hwt hwr
  have h₄ : EvalCmdE Core.Expression s.env.factory σ₃ (.set (ident heapVar) (.det (elemPutT
      (eraseMono Γ t) (mkFvar heapVar) (mkFvar objVar) (mkFvar idxVar) (mkFvar elemValVar))) md)
      σ₄ [] :=
    set_runs hwf hwe hσ₃h hht hh't
  -- the runs of the lowered commands
  let ρ : Imperative.Env Core.Expression := s.env
  obtain ⟨ev₁, r₁, t₁⟩ := set_checked_runs (Γ := (Program.unordered Γ').ctx)
    (ρ := { ρ with store := σ' }) (hp := hp) (ex := s.exn) (vars := vars')
    (e := a) (by rw [hce']; exact h₁)
    (bind_safe ((safeRef_of_ref hvr (.inr hal)).mono hg))
  have r₂ : RunsNormally (Program.unordered Γ').ctx ⟨{ ρ with store := σ₁ }, hp, s.exn⟩
      [.cmd (.assume (elemLabel t) trueT md)] ⟨{ ρ with store := σ₁ }, hp, s.exn⟩
      [.assume
        { factory := s.env.factory, store := σ₁, label := elemLabel t,
          expr := eraseExpr (Program.unordered Γ').ctx trueT, metadata := md }] :=
    .cons (evs' := []) (EvalIRCmd.base (Γ := (Program.unordered Γ').ctx)
      (s := ⟨{ ρ with store := σ₁ }, hp, s.exn⟩) (c := .assume (elemLabel t) trueT md) .eval_assume
      (fun _ _ h1 h2 => absurd h1 h2) rfl) rfl .nil
  obtain ⟨ev₃, r₃, t₃⟩ := set_checked_runs (Γ := (Program.unordered Γ').ctx)
    (ρ := { ρ with store := σ₁ }) (hp := hp) (ex := s.exn) (vars := vars')
    (e := ie) (by rw [hce']; exact h₂)
    (bind_safe (safeRef_of_isOfTy hit (by decide) (by decide) (by decide)))
  have r₄ : RunsNormally (Program.unordered Γ').ctx ⟨{ ρ with store := σ₂ }, hp, s.exn⟩
      [.cmd (.assert "index-out-of-range" inBoundsT md)] ⟨{ ρ with store := σ₂ }, hp, s.exn⟩
      [.assert
        { factory := s.env.factory, store := σ₂, label := "index-out-of-range",
          expr := eraseExpr (Program.unordered Γ').ctx inBoundsT, metadata := md }] :=
    .cons (evs' := []) (by
      cases hr : (Cmd.assert "index-out-of-range" inBoundsT md).readsHeap
      · exact EvalIRCmd.base (Γ := (Program.unordered Γ').ctx)
          (s := ⟨{ ρ with store := σ₂ }, hp, s.exn⟩) .eval_assert (fun _ _ h hne => absurd h hne) hr
      · have hc := EvalIRCmd.check (Γ := (Program.unordered Γ').ctx)
          (s := ⟨{ ρ with store := σ₂ }, hp, s.exn⟩) hr .eval_assert
        rwa [heapStore_bound hσ₂h] at hc) rfl .nil
  obtain ⟨ev₅, r₅, t₅⟩ := set_checked_runs (Γ := (Program.unordered Γ').ctx)
    (ρ := { ρ with store := σ₂ }) (hp := hp) (ex := s.exn) (vars := vars')
    (e := v) (by rw [hce']; exact h₃)
    (bind_safe (hsw.mono hg))
  have r₆ := valChecks_runs (Γ' := (Program.unordered Γ').ctx) (vars' := vars')
    (ρ := { ρ with store := σ₃ }) (hp := hp) (ex := s.exn) hσ₃h
    (checkOf Γ true (mangle t) (mkFvar elemValVar) md)
    checkOf_assert
  obtain ⟨ev₇, r₇, t₇⟩ := set_checked_runs (Γ := (Program.unordered Γ').ctx)
    (ρ := { ρ with store := σ₃ }) (hp := hp) (ex := s.exn) (vars := vars')
    (e := elemPutT (eraseMono Γ t) (mkFvar heapVar) (mkFvar objVar) (mkFvar idxVar)
      (mkFvar elemValVar))
    (by rw [hce', eraseExpr_elemWrite hH hR hI ht]; exact h₄)
    (bind_safe (safeRef_of_isOfTy hh't (by simp [heapTy, refTy]) (by simp [heapTy, compositeTy])
      (by decide)))
  have run := r₁.append (r₂.append (r₃.append (r₄.append (r₅.append (r₆.append r₇)))))
  have hb : ∀ c ∈ checkedCmd (Program.unordered Γ').ctx vars' (setTo objVar a md) ++
      ([IRCmd.cmd (.assume (elemLabel t) trueT md)] ++
      (checkedCmd (Program.unordered Γ').ctx vars' (setTo idxVar ie md) ++
      ([IRCmd.cmd (.assert "index-out-of-range" inBoundsT md)] ++
      (checkedCmd (Program.unordered Γ').ctx vars' (setTo elemValVar v md) ++
      (((checkOf Γ true (mangle t) (mkFvar elemValVar) md).map IRCmd.cmd).flatMap
        (checkedCmd (Program.unordered Γ').ctx vars') ++
      checkedCmd (Program.unordered Γ').ctx vars' (setTo heapVar (elemPutT (eraseMono Γ t)
        (mkFvar heapVar) (mkFvar objVar) (mkFvar idxVar) (mkFvar elemValVar)) md)))))),
      ∃ b, c = .cmd b := by
    intro c hc
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl | hc | rfl | hc | hc | hc
    · exact checkedCmd_allBase (.inl ⟨_, rfl⟩) c hc
    · exact ⟨_, rfl⟩
    · exact checkedCmd_allBase (.inl ⟨_, rfl⟩) c hc
    · exact ⟨_, rfl⟩
    · exact checkedCmd_allBase (.inl ⟨_, rfl⟩) c hc
    · obtain ⟨c', hc', hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp hc'
      exact checkedCmd_allBase (.inl ⟨_, rfl⟩) c hc
    · exact checkedCmd_allBase (.inl ⟨_, rfl⟩) c hc
  obtain ⟨-, hkt⟩ := runsNormally_keepsTy run hb
  have hlab : Core.Expression.eval s.env.factory σ₁
      (eraseExpr (Program.unordered Γ').ctx trueT) =
      some (HasBool.ttVal (P := Core.Expression) s.env.factory) := by
    rw [hce', eraseExpr_trueT]; exact Lambda.LExpr.denoteEval_boolConst
  have hcq : checkOf (Program.unordered Γ).ctx = checkOf Γ := checkOf_congr rfl rfl
  refine ⟨_, [], _, _, [], ?_, run, ?_,
    hs.after (s₁ := ⟨s.env, h', s.exn⟩) rfl rfl (fun y hy => ?_) (by simp [bind])
      (fun p _ u t hu ht => hkt _ u t hu ht) (fun o ho => ?_), .nil, .nil⟩
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append,
      List.cons_append, List.nil_append]
    rfl
  · have sv : Event.SameValue (fun _ => True)
        (.assert
          { factory := s.env.factory,
            store := bindStore [(readHeapVar, s.heap), (readObjVar, r), (idxVar, i)],
            label := "index-out-of-range", expr := eraseExpr (Program.unordered Γ).ctx inBoundsT,
            metadata := md })
        (.assert
          { factory := s.env.factory, store := σ₂, label := "index-out-of-range",
            expr := eraseExpr (Program.unordered Γ').ctx inBoundsT, metadata := md }) :=
      ⟨rfl, rfl, trivial, rfl, by rw [hce, hce'],
        by rw [hce, hce']; exact eval_inBounds hσ₂o hσ₂i⟩
    have tc := valChecks_htrace (Γ₁ := (Program.unordered Γ).ctx)
      (Γ₂ := (Program.unordered Γ').ctx) (hce'.trans hce.symm) (f := s.env.factory) hσ₃v hσ₃h (checkOf Γ true (mangle t) (mkFvar elemValVar) md)
      (elemChecks_fvars (run_constraintsClosed hrun))
    rw [hcq]
    simpa [boundsEvents, List.flatMap_append] using
      t₁.append (.assume hlab (t₃.append (.keep sv (t₅.append (tc.append t₇)))))
  · have hyv : y ≠ ident elemValVar := ne_of_pfx hy "$val"
    have hyi : y ≠ ident idxVar := ne_of_pfx hy "$idx"
    simp only [σ₃, σ₂, σ₁, bind, ne_heapVar hy, hyv, hyi, ne_objVar hy, ↓reduceIte]
    exact hs.offHeap y hy
  · have hka := hha.elemWriteKeepsAllocated (eraseMono Γ t) (by rwa [ctx_elemTys]) s.heap r i w
      h' o hht hvr hit hwt ho hwr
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
  | new | call | virtualCall | throw | newArray => exact hk.elim
  | readElem x a ie ety md => exact readElem_case hrun hv hoff hcs hck htc h hwf hha hcl hs hrecv
  | writeElem a ie v ety md => exact writeElem_case hrun hoff hcs hck htc h hwf hha hs hrecv
  | arrayLength x a md => exact arrayLength_case hrun hv hoff hcs hck htc h hwf hs hrecv
  | instanceOfComponent => cases hcs
  | «opaque» =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hck
    cases h

end -- public section

end Cortex.HeapExplicit
