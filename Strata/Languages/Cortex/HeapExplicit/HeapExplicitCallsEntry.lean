/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsCall
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.SafeRefsProps
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicit
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitProps
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitSim
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitNew
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsProc
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsStep
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsEvents
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsCall

/-! # The entry of a call in the output

A well-typed call of the input enters its callee with a typed store; the output's call of the
lowered callee enters with the same store and the heap in `$heap` (`EntryRel`).

## Key results

- `entry_lowered`: the output's entry store of a call, and its relation to the input's.
-/

namespace Cortex.HeapExplicit

open Imperative Lambda Cortex.Sem

public section

/-- A value evaluated by `EvalExpressions` at the position of `a` in a list of the same length is
the value of the expression at that position. -/
theorem evalExpressions_align {f : Fac} {σ : Store} {α : Type} :
    ∀ {es : List CExpr} {vs : List SemValue} {ps : List α},
      EvalExpressions f σ es vs → ∀ a v, (a, v) ∈ ps.zip vs →
        ∃ e, (e, a) ∈ es.zip ps ∧ Core.Expression.eval f σ e = some v
  | _, _, [], _, _, _, h => by simp at h
  | [], [], _ :: _, .eval_none, _, _, h => by simp at h
  | e :: es, v' :: vs, a' :: ps, .eval_some _ hv hr, a, v, h => by
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨e, .head _, hv⟩
    · obtain ⟨e', he', hev⟩ := evalExpressions_align hr a v h
      exact ⟨e', .tail _ he', hev⟩

/-- Values read at a list of names starting with `x` start with the value of `x`. -/
theorem readValues_cons {f : Fac} {σ : Store} {x : Core.Expression.Ident}
    {xs : List Core.Expression.Ident} {vs : List SemValue} (h : ReadValues f σ (x :: xs) vs) :
    ∃ v vs', vs = v :: vs' ∧ σ x = some v ∧ ReadValues f σ xs vs' := by
  cases h with
  | read_some hx _ hr => exact ⟨_, _, rfl, hx, hr⟩

/-- A value read for the target of an output that is not an input, at the position of the output,
is the value of that output's target. -/
theorem outOnly_align {f : Fac} {σ : Store} (ins : List (Core.Expression.Ident × LTy)) :
    ∀ (lhs : List Core.Expression.Ident) (os : List (Core.Expression.Ident × LTy))
      (vals : List SemValue),
      ReadValues f σ (((lhs.zip (os.map Prod.fst)).filter fun (_, o) =>
        !ins.any (·.1 == o)).map Prod.fst) vals →
      ∀ o v, (o, v) ∈ (os.filter fun (x, _) => !ins.any (·.1 == x)).zip vals →
        ∃ x, (x, o) ∈ lhs.zip os ∧ σ x = some v
  | [], os, vals, h, o, v, hm => by
    cases h
    simp at hm
  | x :: lhs, [], vals, h, o, v, hm => by simp at hm
  | x :: lhs, o' :: os, vals, h, o, v, hm => by
    simp only [List.map_cons, List.zip_cons_cons, List.filter_cons] at h hm
    split at h <;> rename_i hc
    · simp only [hc, ↓reduceIte] at hm
      simp only [List.map_cons] at h
      obtain ⟨v₀, vals', rfl, hx, hr⟩ := readValues_cons h
      rcases List.mem_cons.mp hm with hm | hm
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
        exact ⟨x, .head _, hx⟩
      · obtain ⟨y, hy, hyv⟩ := outOnly_align ins lhs os _ hr o v hm
        exact ⟨y, .tail _ hy, hyv⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hm
      obtain ⟨y, hy, hyv⟩ := outOnly_align ins lhs os _ h o v hm
      exact ⟨y, .tail _ hy, hyv⟩

/-- A type that `safeMono?` maps to `m` erases to the monotype `m`. -/
theorem safeMono_mono {Γ : UnorderedProgram} {t : LTy} {m : LMonoTy}
    (h : safeMono? Γ t = some m) : (eraseTy Γ t).toMonoType? = some m := by
  rw [(safeMono?_some h).1]
  rfl

/-- A variable that a body of a procedure of the input assumes safe at the type `m` is declared
at the erased type of a type that `safeMono?` maps to `m`. -/
private theorem rv_decl {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p : Procedure}
    (hp : p ∈ Γ.procedures) {b : Body} (hb : p.body = some b) {y : String} {m : LMonoTy}
    (hy : (bodyRefVars Γ (refParams Γ p) b).lookup y = some m) :
    ∃ t, safeMono? Γ t = some m ∧ declAnn Γ p b ⟨y, ()⟩ = (eraseTy Γ t).toMonoType? := by
  obtain ⟨hpg, hin⟩ := run_refVarsTyped hrun hp hb hy
  have hmem := List.mem_of_lookup_eq_some hy
  simp only [bodyRefVars, List.mem_append, List.mem_map, refParams, List.mem_filterMap,
    refLocals, List.mem_flatMap, Option.map_eq_some_iff, Prod.mk.injEq] at hmem
  rcases hmem with (⟨_, ⟨⟨x', ty⟩, hxt, _, -, h1⟩, h2⟩ | ⟨lb, hlb, c, hc, hcy⟩) |
    ⟨⟨g, ty⟩, hg, _, -, h1⟩
  · subst h1
    obtain ⟨rfl, -⟩ := h2
    have hm := List.mem_append_left Γ.globals (List.mem_append.mpr hxt)
    exact ⟨ty, hpg _ hm rfl, run_declAnn_params hrun hp hb (x', ty) hm⟩
  · match c, hcy with
    | .cmd (.init x t e md), hcy =>
      cases hs : safeMono? Γ t with
      | none => simp [hs] at hcy
      | some m' =>
        simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcy
        obtain ⟨rfl, -⟩ := hcy
        exact ⟨t, hin lb hlb x t e md hc rfl, run_declAnn_inits hrun hp hb lb hlb x t e md hc⟩
  · obtain ⟨rfl, -⟩ := h1
    have hm := List.mem_append_right (p.inputs ++ p.outputs) hg
    exact ⟨ty, hpg _ hm rfl, run_declAnn_params hrun hp hb (g, ty) hm⟩

/-- A variable that a body of a procedure of the input assumes safe at the type `m` is declared
at `m`. -/
theorem rv_declAnn {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p : Procedure}
    (hp : p ∈ Γ.procedures) {b : Body} (hb : p.body = some b) {y : String} {m : LMonoTy}
    (hy : (bodyRefVars Γ (refParams Γ p) b).lookup y = some m) :
    declAnn Γ p b ⟨y, ()⟩ = some m := by
  obtain ⟨t, ht, he⟩ := rv_decl hrun hp hb hy
  exact he.trans (safeMono_mono ht)

/-- The entry store of a well-typed call holds values of their declared types in the callee's
body, from a caller's store that holds values of the caller's declared types. -/
theorem callFrame_typed {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {n : ProcName}
    {p : Procedure} (hfp : (Program.unordered Γ).ctx.findProcedure? n = some p)
    {b : Body} (hb : p.body = some b) {f : Fac} {σ σ₀ : Store} {args : List Expr}
    {lhs : List Core.Expression.Ident}
    (hcf : CallFrame (Program.unordered Γ).ctx f σ p args lhs σ₀)
    {ann : Core.Expression.Ident → Option LMonoTy} (ht : TypedStore f ann σ)
    (hga : GlobalsAnn Γ ann) (hty : CallArgsTyped Γ ann lhs n args) :
    TypedStore f (declAnn Γ p b) σ₀ := by
  have hp : p ∈ Γ.procedures := List.mem_of_find?_eq_some hfp
  obtain ⟨htyi, htyo⟩ := hty p hfp
  have hce : eraseExpr (Program.unordered Γ).ctx = eraseExpr Γ := by
    exact ctx_eraseExpr _
  obtain ⟨-, -, -, ins, outs, hev, hro, hval⟩ := callFrame_facts hcf
  intro y v m hv hm
  rcases hval y v hv with ⟨hg, hσ⟩ | ⟨xt, hxt, rfl⟩ | ⟨xt, hxt, rfl⟩
  · obtain ⟨g, hgm, rfl⟩ : ∃ g ∈ Γ.globals, g.1 = y := by
      unfold callGlobals at hg
      split at hg <;> obtain ⟨g, hg, he⟩ := List.mem_map.mp hg
      · exact ⟨g, (List.mem_filter.mp hg).1, he⟩
      · exact ⟨g, hg, he⟩
    rw [run_declAnn_params hrun hp hb g (List.mem_append_right _ hgm)] at hm
    exact ht _ v m hσ ((hga g hgm).trans hm)
  · have hxi := (List.of_mem_zip hxt).1
    rw [run_declAnn_params hrun hp hb xt (List.mem_append_left _ (List.mem_append_left _ hxi))]
      at hm
    obtain ⟨e', he', hev'⟩ := evalExpressions_align hev xt v hxt
    rw [List.zip_map_left, List.mem_map] at he'
    obtain ⟨⟨e, xt'⟩, he, hee⟩ := he'
    simp only [Prod.map, id, Prod.mk.injEq] at hee
    obtain ⟨rfl, rfl⟩ := hee
    obtain ⟨τ, hτ, -, hfv, htc⟩ := htyi e _ he
    rw [hm] at hτ
    cases hτ
    rw [hce] at hev'
    exact eval_annTyped hfv htc ht hev'
  · have hxo : xt ∈ p.outputs := (List.mem_filter.mp (List.of_mem_zip hxt).1).1
    rw [run_declAnn_params hrun hp hb xt (List.mem_append_left _ (List.mem_append_right _ hxo))]
      at hm
    obtain ⟨x, hx, hxv⟩ := outOnly_align p.inputs lhs p.outputs outs hro xt v hxt
    exact ht x v m hxv ((htyo x xt hx).trans hm)

/-- In a typed store of a body, each variable the body assumes safe holds a value of the type it
is assumed safe at, a type that has a safety fact. -/
theorem TypedStore.refs {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p : Procedure}
    (hp : p ∈ Γ.procedures) {b : Body} (hb : p.body = some b) {f : Fac} {σ : Store}
    (ht : TypedStore f (declAnn Γ p b) σ) : RefsHold f (bodyRefVars Γ (refParams Γ p) b) σ :=
  fun _ m hy => have ⟨_, hs, he⟩ := rv_decl hrun hp hb hy
    ⟨(safeMono?_some hs).2, fun v hv => ht _ v m hv (he.trans (safeMono_mono hs))⟩

/-- A call of the input that runs a body, from a state related to the output's, enters a state
related to the output's entry state (`EntryRel`); the output's call enters its lowered callee
with the input's entry store and the heap in `$heap`, a store of safe values. -/
theorem entry_lowered {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    {ann : Core.Expression.Ident → Option LMonoTy} {ts : List (String × LMonoTy)}
    {rv : List (String × LMonoTy)} {s s' : CState} (hs : SRel Γ f ann ts rv s s') {n : ProcName}
    {p p' : Procedure} (hfp : (Program.unordered Γ).ctx.findProcedure? n = some p)
    (hl : LoweredProc Γ p p') {args : List Expr} {lhs : List Core.Expression.Ident} {σ₀ : Store}
    (hcf : CallFrame (Program.unordered Γ).ctx s.env.factory s.env.store p args lhs σ₀)
    (hss0 : StoreSafe s.env.factory s.heap σ₀) (hlhs : NamesOff lhs)
    (hargs : ∀ e ∈ args, ExprOffHeap (eraseExpr Γ e)) (hga : GlobalsAnn Γ ann)
    (hty : CallArgsTyped Γ ann lhs n args) :
    CallFrame (Program.unordered Γ').ctx s'.env.factory s'.env.store p' args lhs
        (bind σ₀ (ident heapVar) s.heap) ∧
      StoreSafe s'.env.factory s'.heap (bind σ₀ (ident heapVar) s.heap) ∧
      EntryRel Γ f p (CState.init ⟨σ₀, s.env.factory⟩ s.heap)
        (CState.init ⟨bind σ₀ (ident heapVar) s.heap, s'.env.factory⟩ s'.heap) := by
  have hp : p ∈ Γ.procedures := List.mem_of_find?_eq_some hfp
  obtain ⟨hf, -, hcl⟩ := hs.safe
  subst hf
  have hf' := hs.rel.factory
  have hce : eraseExpr (Program.unordered Γ).ctx = eraseExpr Γ := by
    exact ctx_eraseExpr _
  obtain ⟨hcf', hnone⟩ := callFrame_lowered hrun hp hl hcf hs.rel.offHeap hs.rel.heap
    (LawfulHasVal.valueOfTy_isVal (P := Core.Expression) _ _ _ hs.heapTy)
    (by rw [hce]; exact hargs) hlhs
  have hg : AllocGrows s.env.factory s.heap s'.heap := fun o ho ha =>
    (hs.rel.outAlloc o ho).mpr ha
  refine ⟨hf' ▸ hcf', fun x v hx => ?_, ?_⟩
  · simp only [bind] at hx
    split at hx
    · cases hx
      exact hf' ▸ safeRef_of_isOfTy hs.heapTy (by decide) (by decide) (by decide)
    · exact hf' ▸ (hss0 x v hx).mono hg
  · have hoff : OffHeap σ₀ (bind σ₀ (ident heapVar) s.heap) := fun y hy => by
      have hyh : y ≠ ident heapVar := fun e => hy (e ▸ pfx_heapVar)
      simp [bind, hyh]
    have htyb : ∀ b, p.body = some b → TypedStore s.env.factory (declAnn Γ p b) σ₀ :=
      fun b hb => callFrame_typed hrun hfp hb hcf hs.typed hga hty
    exact { factory := hf'
            offHeap := hoff
            heap := by simp [bind, CState.init]
            fresh := fun y hy hyh => by simp [CState.init, bind, hyh, hnone y hy]
            noHeap := hnone
            outHeap := hs.rel.outHeap
            outAlloc := hs.rel.outAlloc
            safe := ⟨rfl, hss0, hcl⟩
            heapTy := hs.heapTy
            refs := fun b hb => TypedStore.refs hrun hp hb (htyb b hb)
            typed := htyb
            inputs := fun x hx => by
              obtain ⟨_, _, _, _, _, -, -, -, hii, -, hio⟩ := hcf
              have h := (initStates_bound hii x hx).1
              show (σ₀ x).isSome
              rw [initStates_keepBound hio h]; exact h
            exn := ⟨rfl, rfl⟩
            constrained := hs.constrained
            finite := hs.finite
            times := StampsOff.init hoff (hnone heapIdent (heapIdent_eq ▸ pfx_heapVar))
              (by simp [bind, heapIdent_eq]) }

end -- public section

end Cortex.HeapExplicit
