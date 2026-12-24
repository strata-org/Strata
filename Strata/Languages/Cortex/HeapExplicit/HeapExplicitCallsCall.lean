/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsEvents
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

/-! # Calls of the input simulated by the output's

A call of the input enters its callee with an entry store whose values are safe, and the
output's call of the lowered callee enters with the same store and the heap in `$heap`. A callee
that runs a body is simulated by the body's lowering (`EntryRel`, `ResRel`); an abstract callee
by its contract, the output's assumptions of its free contract holding.

## Key definitions

- `EntryRel`, `ResRel`: the entry states and the results of a callee's body.
- `GlobalsRef`: a variable a body assumes safe named like a global is assumed safe at the type
  of that global.
-/

namespace Cortex.HeapExplicit

open Imperative Lambda Cortex.Sem

public section

/-! ## Initializations -/

/-- An initialization keeps the names bound before it. -/
theorem initStates_keepBound {σ σ' : Store} {xs : List Core.Expression.Ident} {vs : List SemValue}
    (h : InitStates σ xs vs σ') {y : Core.Expression.Ident} (hy : (σ y).isSome) : σ' y = σ y := by
  induction h with
  | init_none => rfl
  | @init_some σ₀ x v σ₁ xs vs σ₂ h₁ _ ih =>
    cases h₁ with
    | init hn _ hr =>
    have hxy : x ≠ y := fun e => by subst e; rw [hn] at hy; cases hy
    rw [ih (by rw [hr y hxy]; exact hy), hr y hxy]

/-- An initialization binds its names, and each was unbound before it. -/
theorem initStates_bound {σ σ' : Store} {xs : List Core.Expression.Ident} {vs : List SemValue}
    (h : InitStates σ xs vs σ') : ∀ y ∈ xs, (σ' y).isSome ∧ σ y = none := by
  induction h with
  | init_none => nofun
  | @init_some σ₀ x v σ₁ xs vs σ₂ h₁ h₂ ih =>
    cases h₁ with
    | init hn hs hr =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · refine ⟨?_, hn⟩
      rw [initStates_keepBound h₂ (by rw [hs]; rfl), hs]; rfl
    · obtain ⟨h1, h2⟩ := ih y hy
      refine ⟨h1, ?_⟩
      have hxy : x ≠ y := fun e => by subst e; rw [hs] at h2; cases h2
      rw [← hr y hxy]; exact h2

/-- A value an initialization binds at a name is the value the store had there, or the value of
one of its names there, related to its declaration. -/
theorem initStates_typed {α : Type} {R : α → SemValue → Prop} {σ σ' : Store} {ps : List α}
    {xs : List Core.Expression.Ident} {vs : List SemValue} (k : α → Core.Expression.Ident) (hxs : xs = ps.map k) (hr : List.Rel₂ R ps vs)
    (h : InitStates σ xs vs σ') :
    ∀ y v, σ' y = some v → σ y = some v ∨ ∃ a ∈ ps, k a = y ∧ R a v := by
  induction h generalizing ps with
  | init_none => exact fun y v hv => .inl hv
  | @init_some σ₀ x v₀ σ₁ xs' vs' σ₂ h₁ _ ih =>
    cases ps with
    | nil => cases hxs
    | cons a ps =>
    cases hr with
    | cons ha hr' =>
    simp only [List.map_cons, List.cons.injEq] at hxs
    obtain ⟨rfl, rfl⟩ := hxs
    cases h₁ with
    | init hn hs hrest =>
    intro y v hv
    rcases ih rfl hr' y v hv with h1 | ⟨b, hb, hby, hbv⟩
    · by_cases hxy : k a = y
      · subst hxy
        rw [hs] at h1
        cases h1
        exact .inr ⟨a, .head _, rfl, ha⟩
      · exact .inl ((hrest y hxy).symm.trans h1)
    · exact .inr ⟨b, .tail _ hb, hby, hbv⟩

/-- A value of the erased type of a type that `safeMono?` maps to `m` is a value of `m`. -/
theorem safeMono_val {Γ : UnorderedProgram} {f : Fac} {t : LTy} {m : LMonoTy} {v : SemValue}
    (ht : safeMono? Γ t = some m)
    (hv : HasVal.valueOfTy (P := Core.Expression) f v (eraseTy (Program.unordered Γ).ctx t)) :
    IsOfTy f v m := by
  rw [show eraseTy (Program.unordered Γ).ctx t = eraseTy Γ t by
      cases t; simp only [eraseTy, ctx_eraseMono], (safeMono?_some ht).1] at hv
  exact hv

/-- Values read are related to their names by the store. -/
theorem readValues_rel₂ {f : Fac} {σ : Store} {xs : List Core.Expression.Ident}
    {vs : List SemValue} (h : ReadValues f σ xs vs) : List.Rel₂ (fun x v => σ x = some v) xs vs := by
  induction h with
  | read_none => exact .nil
  | read_some hx _ _ ih => exact .cons hx ih

/-- An initialization initializes as many names as values. -/
theorem initStates_length {σ σ' : Store} {xs : List Core.Expression.Ident} {vs : List SemValue}
    (h : InitStates σ xs vs σ') : xs.length = vs.length := by
  induction h with
  | init_none => rfl
  | init_some _ _ ih => simp [ih]

/-- Lists of one length are related element by element to their positions in their zip. -/
theorem rel₂_zip_self {α β : Type _} : ∀ {as : List α} {bs : List β}, as.length = bs.length →
    List.Rel₂ (fun a b => (a, b) ∈ as.zip bs) as bs
  | [], [], _ => .nil
  | a :: as, b :: bs, h => .cons (by simp) ((rel₂_zip_self (by simpa using h)).imp
      fun {_ _} hm => List.mem_cons_of_mem _ hm)

/-- The entry store of a call binds the globals it passes to the caller's values, each input to
the value of its argument, and each output that is not an input to the value of its target,
and nothing else; the inputs are none of the globals, and the outputs that are not inputs are
none of the globals and inputs. -/
theorem callFrame_facts {Γ : UnorderedProgram} {f : Fac} {σ σ₀ : Store} {p : Procedure}
    {args : List Expr} {lhs : List Core.Expression.Ident}
    (h : CallFrame (Program.unordered Γ).ctx f σ p args lhs σ₀) :
    (∀ g ∈ callGlobals (Program.unordered Γ).ctx p, σ₀ g = σ g) ∧
    (∀ x ∈ p.inputs.map Prod.fst, x ∉ callGlobals (Program.unordered Γ).ctx p) ∧
    (∀ x ∈ (chosenOutputs p).map Prod.fst, x ∉ callGlobals (Program.unordered Γ).ctx p ∧
      x ∉ p.inputs.map Prod.fst) ∧
    ∃ ins outs, EvalExpressions f σ (args.map (eraseExpr (Program.unordered Γ).ctx)) ins ∧
      ReadValues f σ (outOnlyLhs p lhs) outs ∧
      ∀ y v, σ₀ y = some v → (y ∈ callGlobals (Program.unordered Γ).ctx p ∧ σ y = some v) ∨
        (∃ xt, (xt, v) ∈ p.inputs.zip ins ∧ xt.1 = y) ∨
        (∃ xt, (xt, v) ∈ (chosenOutputs p).zip outs ∧ xt.1 = y) := by
  obtain ⟨gvals, ins, outs, σG, σI, hrg, hig, hev, hii, hro, hio⟩ := h
  have hG : ∀ y v, σG y = some v → y ∈ callGlobals (Program.unordered Γ).ctx p ∧ σ y = some v :=
    fun y v hv => by
      rcases initStates_typed id (by simp) (readValues_rel₂ hrg) hig y v hv with h | ⟨g, hg, rfl, hgv⟩
      · cases h
      · exact ⟨hg, hgv⟩
  have hGb := initStates_bound hig
  have hIb := initStates_bound hii
  have hOb := initStates_bound hio
  have hσG : ∀ g ∈ callGlobals (Program.unordered Γ).ctx p, σG g = σ g := fun g hg => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hGb g hg).1
    rw [hv, (hG g v hv).2]
  refine ⟨fun g hg => ?_, fun x hx hxg => ?_, fun x hx => ⟨fun hxg => ?_, fun hxi => ?_⟩,
    ins, outs, hev, hro, fun y v hv => ?_⟩
  · rw [initStates_keepBound hio (by rw [initStates_keepBound hii (hGb g hg).1]; exact (hGb g hg).1),
      initStates_keepBound hii (hGb g hg).1, hσG g hg]
  · have h1 := (hIb x hx).2
    have h2 := (hGb x hxg).1
    rw [h1] at h2
    cases h2
  · have h1 := (hOb x hx).2
    rw [initStates_keepBound hii (hGb x hxg).1] at h1
    have h2 := (hGb x hxg).1
    rw [h1] at h2
    cases h2
  · have h1 := (hOb x hx).2
    have h2 := (hIb x hxi).1
    rw [h1] at h2
    cases h2
  · have hlo := initStates_length hio
    have hli := initStates_length hii
    simp only [List.length_map] at hlo hli
    rcases initStates_typed Prod.fst rfl (rel₂_zip_self hlo) hio y v hv with
      h1 | ⟨xt, -, rfl, hxv⟩
    · rcases initStates_typed Prod.fst rfl (rel₂_zip_self hli) hii y v h1 with
        h2 | ⟨xt, -, rfl, hxv⟩
      · exact .inl (hG y v h2)
      · exact .inr (.inl ⟨xt, hxv, rfl⟩)
    · exact .inr (.inr ⟨xt, hxv, rfl⟩)

/-- A variable that a body of a procedure of the input assumes safe at the type `m` after a
nondeterministic write is a parameter or a global only of a type that `safeMono?` maps to `m`,
and is declared only at such a type. -/
theorem run_refVarsTyped {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p : Procedure}
    (hp : p ∈ Γ.procedures) {b : Body} (hb : p.body = some b) {y : String} {m : LMonoTy}
    (hy : (bodyRefVars Γ (refParams Γ p) b).lookup y = some m) :
    (∀ xt ∈ p.inputs ++ p.outputs ++ Γ.globals, xt.1.name = y → safeMono? Γ xt.2 = some m) ∧
    ∀ lb ∈ b.cfg.blocks, ∀ x t e md, IRCmd.cmd (.init x t e md) ∈ lb.2.cmds → x.name = y →
      safeMono? Γ t = some m := by
  have h := List.all_eq_true.mp (run_refChecks hrun).1 p hp
  rw [hb] at h
  simp only [Option.all_some, Bool.and_eq_true] at h
  have h := h.1.1
  simp only [refVarsTyped, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun ⟨x, t⟩ hxt he => ?_, fun lb hlb x t e md hc he => ?_⟩
  · have hq1 := h1 (x, t) hxt
    simp only [show x.name = y from he, hy, Option.all_some, beq_iff_eq] at hq1
    exact hq1
  · have hq2 := h2 lb hlb _ hc
    simp only [he, hy, Option.all_some, beq_iff_eq] at hq2
    exact hq2

/-! ## Updates -/

/-- An update of names other than `y` keeps `y`. -/
theorem updateStates_keep {σ σ' : Store} {xs : List Core.Expression.Ident} {vs : List SemValue}
    (h : UpdateStates σ xs vs σ') {y : Core.Expression.Ident} (hy : y ∉ xs) : σ' y = σ y := by
  induction h with
  | update_none => rfl
  | update_some h₁ _ ih =>
    cases h₁ with
    | update _ _ hr =>
    rw [ih (List.not_mem_of_not_mem_cons hy), hr y (Ne.symm (List.ne_of_not_mem_cons hy))]

/-- A value an update binds is the store's, or one of the values written to that name. -/
theorem updateStates_read {σ σ' : Store} {xs : List Core.Expression.Ident} {vs : List SemValue}
    {R : Core.Expression.Ident → SemValue → Prop} (hr : List.Rel₂ R xs vs)
    (h : UpdateStates σ xs vs σ') : ∀ y v, σ' y = some v → σ y = some v ∨ (y ∈ xs ∧ R y v) := by
  induction h with
  | update_none => exact fun y v hv => .inl hv
  | @update_some σ₀ x v₀ σ₁ xs vs σ₂ h₁ _ ih =>
    cases hr with
    | cons hx hr' =>
    cases h₁ with
    | update _ hs hrest =>
    intro y v hv
    rcases ih hr' y v hv with h1 | ⟨hy, hyv⟩
    · by_cases hxy : x = y
      · subst hxy
        rw [hs] at h1
        cases h1
        exact .inr ⟨.head _, hx⟩
      · exact .inl ((hrest y hxy).symm.trans h1)
    · exact .inr ⟨.tail _ hy, hyv⟩

/-- An update keeps the names bound. -/
theorem updateStates_isSome {σ σ' : Store} {xs : List Core.Expression.Ident} {vs : List SemValue}
    (h : UpdateStates σ xs vs σ') {y : Core.Expression.Ident} (hy : (σ y).isSome) :
    (σ' y).isSome := by
  induction h with
  | update_none => exact hy
  | @update_some σ₀ x v σ₁ xs vs σ₂ h₁ _ ih =>
    cases h₁ with
    | update _ hs hr =>
    refine ih ?_
    by_cases hxy : x = y
    · subst hxy; rw [hs]; rfl
    · rw [hr y hxy]; exact hy

/-- An update of names, each to a value of the type of the value it holds before the update,
keeps the types of the store. -/
theorem updateStates_keepsTy {f : Fac} {σ σ' : Store} {xs : List Core.Expression.Ident}
    {vs : List SemValue} (h : UpdateStates σ xs vs σ')
    (hr : List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) f σ) xs vs) :
    KeepsTy f σ σ' := by
  intro y u t hy hut
  rcases Classical.em (y ∈ xs) with hyx | hyx
  · cases hv : σ' y with
    | none =>
      have hq3 := updateStates_isSome h (y := y) (by rw [hy]; rfl)
      rw [hv] at hq3
      cases hq3
    | some v =>
      rcases updateStates_read hr h y v hv with h1 | ⟨-, hst⟩
      · exact ⟨v, rfl, by rw [← Option.some.inj (hy.symm.trans h1)]; exact hut⟩
      · obtain ⟨prev, ty, hp, h1, h2⟩ := hst
        cases hp.symm.trans hy
        exact ⟨v, rfl, h2.1, hut.2.trans (h1.2.symm.trans h2.2)⟩
  · exact ⟨u, (updateStates_keep h hyx).trans hy, hut⟩

/-! ## Entries and results of callees -/

/-- The variables `rv` assumed safe after a nondeterministic write, with their types, include
each global that `safeMono?` maps to a type, at that type, and give a global's name only the
type that `safeMono?` maps the global's type to. -/
@[expose] def GlobalsRef (Γ : UnorderedProgram) (rv : List (String × LMonoTy)) : Prop :=
  (∀ g ∈ Γ.globals, ∀ m, safeMono? Γ g.2 = some m → (g.1.name, m) ∈ rv) ∧
    ∀ y m, rv.lookup y = some m → ∀ g ∈ Γ.globals, g.1.name = y → safeMono? Γ g.2 = some m

/-- The declared types `ann` give each global its erased type. -/
@[expose] def GlobalsAnn (Γ : UnorderedProgram) (ann : Core.Expression.Ident → Option LMonoTy) :
    Prop :=
  ∀ g ∈ Γ.globals, ann g.1 = (eraseTy Γ g.2).toMonoType?

/-- The output's state `s₀'` enters the lowering of the body of `p` from the input's entry state
`s₀` in the factory `f`: the input's store with the input's heap in `$heap` and no other name of
the heap, the input's state safe, its heap a heap, the variables the body assumes safe holding
values of their types, every variable typed, every input bound, neither state records an
exception, the fields of the objects the input's heap allocates meet their constraints, and the
input's heap allocates finitely many objects. -/
structure EntryRel (Γ : UnorderedProgram) (f : Fac) (p : Procedure) (s₀ s₀' : CState) : Prop where
  factory : s₀'.env.factory = s₀.env.factory
  offHeap : OffHeap s₀.env.store s₀'.env.store
  heap : s₀'.env.store (ident heapVar) = some s₀.heap
  fresh : ∀ y : Core.Expression.Ident, pfx.isPrefixOf y.name → y ≠ ident heapVar →
    s₀'.env.store y = none
  noHeap : ∀ y : Core.Expression.Ident, pfx.isPrefixOf y.name → s₀.env.store y = none
  outHeap : IsOfTy f s₀'.heap heapTy ∧ WellTagged Γ f s₀'.heap
  outAlloc : ∀ o, IsOfTy f o compositeTy →
    (apiHolds f [("$h", s₀'.heap), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")) ↔
      apiHolds f [("$h", s₀.heap), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")))
  safe : s₀.Safe (Program.unordered Γ).ctx f
  heapTy : IsOfTy f s₀.heap heapTy
  refs : ∀ b, p.body = some b → RefsHold f (bodyRefVars Γ (refParams Γ p) b) s₀.env.store
  typed : ∀ b, p.body = some b → TypedStore f (declAnn Γ p b) s₀.env.store
  inputs : ∀ x ∈ p.inputs.map Prod.fst, (s₀.env.store x).isSome
  exn : s₀.exn = none ∧ s₀'.exn = none
  constrained : HeapConstrained (Program.unordered Γ).ctx f s₀.heap
  finite : FiniteAlloc f s₀.heap
  times : StampsOff s₀.times s₀'.times

/-- The output's result `r'` of the lowering of the body of `p` is related to the input's `r`: the
same kind and exception, related states for the body's temporaries and variables assumed safe,
a safe exception, and a final heap that keeps the objects the entry heap `h₀` allocates. -/
@[expose] def ResRel (Γ : UnorderedProgram) (f : Fac) (p : Procedure) (h₀ : SemValue) :
    RunResult → RunResult → Prop
  | .returned sE, .returned sE' => ∃ b, p.body = some b ∧
      SRel Γ f (declAnn Γ p b) (bodyTemps Γ b) (bodyRefVars Γ (refParams Γ p) b) sE sE' ∧
        AllocGrows f h₀ sE.heap
  | .raised sE v, .raised sE' v' => v' = v ∧ ∃ b, p.body = some b ∧
      SRel Γ f (declAnn Γ p b) (bodyTemps Γ b) (bodyRefVars Γ (refParams Γ p) b) sE sE' ∧
        (SafeRef f sE.heap v ∧ IsOfTy f v compositeTy) ∧
        AllocGrows f h₀ sE.heap
  | _, _ => False

/-- A run of the body of `p` from the input's entry state `s₀` is simulated by a run of the
lowering of the body of the output's `p'` from a related entry state, to a related result. -/
@[expose] def BodyGoal (Γ Γ' : UnorderedProgram) (f : Fac) (p : Procedure) (s₀ : CState)
    (evs : Trace Core.Expression) (r : RunResult) : Prop :=
  ∀ p' s₀', p ∈ Γ.procedures → LoweredProc Γ p p' → EntryRel Γ f p s₀ s₀' →
    ∃ evs' r', RunBody (Program.unordered Γ').ctx p' s₀' evs' r' ∧
      HTrace evs evs' ∧ ResRel Γ f p s₀.heap r r'

/-- A call of `n` into `lhs` with arguments `args` is well typed for the declared types `ann`:
each argument names only declared variables and type-checks at its input's erased type, a ground
monotype, and each target has its output's erased type. -/
@[expose] def CallArgsTyped (Γ : UnorderedProgram) (ann : Core.Expression.Ident → Option LMonoTy)
    (lhs : List Core.Expression.Ident) (n : ProcName) (args : List Expr) : Prop :=
  ∀ q, (Program.unordered Γ).ctx.findProcedure? n = some q →
    (∀ e xt, (e, xt) ∈ args.zip q.inputs → ∃ τ, (eraseTy Γ xt.2).toMonoType? = some τ ∧
      τ.IsGround ∧ (∀ x ∈ HasFvars.getFvars (P := Core.Expression) (eraseExpr Γ e),
        (ann x).isSome) ∧
      LExpr.typeCheck [] ((eraseExpr Γ e).annotateFvars ann) = some τ) ∧
    ∀ x xt, (x, xt) ∈ lhs.zip q.outputs → ann x = (eraseTy Γ xt.2).toMonoType?

/-- A call of the input from `s`, a state with no exception, is simulated by the same call in
the output from a related state, for the caller's temporaries `ts` and variables assumed safe
`rv`, to a related state, with a safe exception. -/
@[expose] def CallGoal (Γ Γ' : UnorderedProgram) (f : Fac) (s : CState)
    (lhs : List Core.Expression.Ident) (n : ProcName) (args : List Expr) (md : MD) (s₁ : CState)
    (evs : Trace Core.Expression) : Prop :=
  ∀ ann ts rv s', SRel Γ f ann ts rv s s' → s.exn = none →
    (∀ p ∈ ts, pfx.isPrefixOf p.1 ∧ ident p.1 ≠ ident heapVar) → NamesOff lhs →
    (∀ e ∈ args, ExprOffHeap (eraseExpr Γ e)) → GlobalsRef Γ rv → GlobalsAnn Γ ann →
    CallArgsTyped Γ ann lhs n args →
    ∃ s₁' evs', CallProc (Program.unordered Γ').ctx s' lhs n args md s₁' evs' ∧
      HTrace evs evs' ∧ SRel Γ f ann ts rv s₁ s₁' ∧
      ∀ v, s₁.exn = some v → SafeRef f s₁.heap v ∧ IsOfTy f v compositeTy

/-! ## Typed arguments -/

/-- An expression whose variables have declared types and that type-checks at `τ` with them, has
a value of `τ` in a store that holds values of their declared types. -/
theorem eval_annTyped {f : Fac} {ann : Core.Expression.Ident → Option LMonoTy} {σ : Store}
    {e : Core.Expression.Expr} {τ : LMonoTy} {v : SemValue}
    (hfv : ∀ x ∈ HasFvars.getFvars (P := Core.Expression) e, (ann x).isSome)
    (htc : LExpr.typeCheck [] (e.annotateFvars ann) = some τ) (ht : TypedStore f ann σ)
    (hv : Core.Expression.eval f σ e = some v) : IsOfTy f v τ := by
  have hann : e.annotateFvars (ValStore.ann (T := Core.CoreLParams) σ) = e.annotateFvars ann := by
    refine LExpr.annotateFvars_congr _ fun x ty hx => ?_
    have hxv : x ∈ HasFvars.getFvars (P := Core.Expression) e := by
      simp only [HasFvars.getFvars, Core.getVars_core_eq, List.mem_map]
      exact ⟨(x, ty), hx, rfl⟩
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (hfv x hxv)
    obtain ⟨u, hu, -⟩ := LExpr.denoteEval_defines hv x hxv
    have hut := ht x u m hu hm
    simp only [ValStore.ann, hu, Option.map_some, hm, Option.some.injEq]
    exact (Option.some.inj hut.2).symm
  exact isOfTy_of_eval hv (hann ▸ LExpr.typeCheck_to_HasTypeA htc)

/-- An argument that `argTyped` accepts type-checks at its input's erased type. -/
theorem argTyped_spec {Γ : UnorderedProgram} {p : Procedure} {b : Body} {e : Expr} {t : LTy}
    (h : argTyped Γ p b e t = true) : ∃ τ, (eraseTy Γ t).toMonoType? = some τ ∧ τ.IsGround ∧
      (∀ x ∈ HasFvars.getFvars (P := Core.Expression) (eraseExpr Γ e),
        (declAnn Γ p b x).isSome) ∧
      LExpr.typeCheck [] ((eraseExpr Γ e).annotateFvars (declAnn Γ p b)) = some τ := by
  simp only [argTyped, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  revert h2
  cases hm : (eraseTy Γ t).toMonoType? with
  | none => intro h2; cases h2
  | some τ =>
    intro h2
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
    exact ⟨τ, rfl, h2.1, h1, h2.2⟩

/-- A call that `callTyped` accepts is well typed (`CallArgsTyped`) for the declared types of
the body. -/
theorem callTyped_spec {Γ : UnorderedProgram} {p : Procedure} {b : Body}
    {lhs : List Core.Expression.Ident} {q : ProcName} {args : List Expr}
    (h : callTyped Γ p b lhs q args = true) : CallArgsTyped Γ (declAnn Γ p b) lhs q args := by
  intro c hc
  simp only [callTyped, show Γ.findProcedure? q = some c from hc, Bool.and_eq_true,
    List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun e xt hx => argTyped_spec (h1 (e, xt) hx), fun x xt hx => ?_⟩
  have h3 := h2 (x, xt) hx
  simp only [Option.any_eq_true, decide_eq_true_eq] at h3
  obtain ⟨t, ht, he⟩ := h3
  simp only [declAnn, ht, Option.bind_some, he]

/-- The checks the pass makes of a body of a procedure of the input. -/
theorem run_bodyChecks {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p : Procedure}
    (hp : p ∈ Γ.procedures) {b : Body} (hb : p.body = some b) :
    refVarsTyped Γ p b = true ∧ namesTyped Γ p b = true ∧ callsTyped Γ p b = true := by
  have h := List.all_eq_true.mp (run_refChecks hrun).1 p hp
  rw [hb] at h
  simp only [Option.all_some, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- A declaration of a body checked by `namesTyped` has the declared type of its name. -/
theorem declAnn_of_agrees {Γ : UnorderedProgram} {p : Procedure} {b : Body} {x : String}
    {t : LTy} (hd : (declTyOf Γ p b x).isSome) (ha : declAgrees Γ p b x t = true) :
    declAnn Γ p b ⟨x, ()⟩ = (eraseTy Γ t).toMonoType? := by
  obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp hd
  simp only [declAgrees, ht', Option.all_some, decide_eq_true_eq] at ha
  simp only [declAnn, ht', Option.bind_some, ha]

/-- In a body of a procedure of the input, a parameter or a global has the declared type of its
name, once erased. -/
theorem run_declAnn_params {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p : Procedure}
    (hp : p ∈ Γ.procedures) {b : Body} (hb : p.body = some b) :
    ∀ xt ∈ p.inputs ++ p.outputs ++ Γ.globals,
      declAnn Γ p b xt.1 = (eraseTy Γ xt.2).toMonoType? := by
  intro xt hxt
  have h := (run_bodyChecks hrun hp hb).2.1
  simp only [namesTyped, Bool.and_eq_true, List.all_eq_true] at h
  have hd : (declTyOf Γ p b xt.1.name).isSome := by
    simp only [declTyOf]
    split
    · rfl
    · rename_i hn
      exact absurd (List.find?_eq_none.mp hn xt hxt) (by simp)
  exact declAnn_of_agrees hd (h.1.1 xt hxt)

/-- In a body of a procedure of the input, an `init` has the declared type of its name, once
erased. -/
theorem run_declAnn_inits {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p : Procedure}
    (hp : p ∈ Γ.procedures) {b : Body} (hb : p.body = some b) :
    ∀ lb ∈ b.cfg.blocks, ∀ x t e md, IRCmd.cmd (.init x t e md) ∈ lb.2.cmds →
      declAnn Γ p b x = (eraseTy Γ t).toMonoType? := by
  intro lb hlb x t e md hc
  have h := (run_bodyChecks hrun hp hb).2.1
  simp only [namesTyped, Bool.and_eq_true, List.all_eq_true] at h
  have hd : (declTyOf Γ p b x.name).isSome := by
    simp only [declTyOf]
    split
    · rfl
    · refine List.isSome_head?.mpr (List.ne_nil_of_mem (a := t) ?_)
      refine List.mem_flatMap.mpr ⟨lb, hlb, List.mem_filterMap.mpr ⟨_, hc, ?_⟩⟩
      simp
  exact declAnn_of_agrees hd (h.1.2 lb hlb _ hc)

end -- public section

end Cortex.HeapExplicit
