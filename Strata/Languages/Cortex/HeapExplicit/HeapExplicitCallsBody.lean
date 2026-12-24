/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsSteps
import Strata.DL.Util.Nodup
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.SafeRefsProps
import all Strata.Languages.Cortex.Module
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

/-! # The entry block of a lowered body

The entry block of a lowered body assumes the reference inputs safe, declares the temporaries
and jumps to the input's entry: from a state that binds `$heap` to a heap and no temporary, it
runs to that entry with true assumptions and the temporaries bound.

## Key results

- `entry_runs`.
-/

namespace Cortex.HeapExplicit

open Imperative Lambda Cortex.Sem

public section

variable {T : Stamps}

/-- Some value of `Ref` is safe in every heap. -/
theorem null_safe {f : Fac} : ∃ n, IsOfTy f n refTy ∧ ∀ h, SafeRef f h n := by
  obtain ⟨n, hn, -⟩ := apiEval_op (f := f) (n := "Ref.null") (ty := refTy) rfl
  exact ⟨n, hn, fun _ => safeRef_of_isOfTy hn (by decide) (by decide) (by decide)⟩

/-- A temporary is a length at `int`. -/
theorem bodyTemps_cases {Γ : UnorderedProgram} {b : Body} {p : String × LMonoTy}
    (hp : p ∈ bodyTemps Γ b) : p = (lenVar, .int) := by
  obtain ⟨lb, -, hp⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hp)
  obtain ⟨c, -, hc⟩ := List.mem_flatMap.mp hp
  exact temps_cases hc

/-- The temporaries have distinct names. -/
private theorem bodyTemps_nodup (Γ : UnorderedProgram) (b : Body) :
    ((bodyTemps Γ b).map Prod.fst).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  refine (eraseDups_Nodup _).imp_of_mem fun {p q} hp hq hne _ => hne ?_
  rw [bodyTemps_cases hp, bodyTemps_cases hq]

/-- The type of a temporary is stable under the erasure, in a program the pass accepts. -/
theorem temp_erase {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {b : Body}
    {p : String × LMonoTy} (hp : p ∈ bodyTemps Γ b) : eraseMono Γ p.2 = p.2 := by
  rw [bodyTemps_cases hp]
  exact run_eraseMono_int hrun

/-- A temporary has a value of its type that is safe in every heap, and its type is stable under
the erasure, in a program the pass accepts. -/
private theorem temp_ok {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac} {b : Body}
    {p : String × LMonoTy} (hp : p ∈ bodyTemps Γ b) :
    (∃ u, IsOfTy f u p.2 ∧ ∀ h, SafeRef f h u) ∧ eraseMono Γ p.2 = p.2 := by
  rw [bodyTemps_cases hp]
  letI := f.model.allInhabited
  have hu : IsOfTy f ⟨_, LMonoTy.int.substTyVars f.tyVarVal, default⟩ .int :=
    (isOfTy_iff rfl).2 ⟨rfl, rfl⟩
  exact ⟨⟨_, hu, fun _ => safeRef_of_isOfTy hu (by decide) (by decide) (by decide)⟩,
    run_eraseMono_int hrun⟩

/-- The declarations of temporaries that no variable of `vars` names and that a store leaves
unbound bind them to values of their types, with no event. -/
theorem temps_init_runs {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hwf : WellFormedSemanticEval (P := Core.Expression) f) {vars : List (String × String)}
    {hp : SemValue} :
    ∀ (ts : List (String × LMonoTy)) (σ : Store), (ts.map Prod.fst).Nodup →
      (∀ p ∈ ts, (∃ u, IsOfTy f u p.2 ∧ ∀ h, SafeRef f h u) ∧ eraseMono Γ p.2 = p.2) →
      (∀ p ∈ ts, σ (ident p.1) = none) → (∀ p ∈ ts, vars.lookup p.1 = none) →
      ∃ σ₁, RunsNormally (Program.unordered Γ').ctx ⟨⟨σ, f⟩, hp, none, T⟩
          ((ts.map fun (x, t) => IRCmd.cmd (.init (ident x) (mono t) .nondet .empty)).flatMap
            (checkedCmd (Program.unordered Γ').ctx vars)) ⟨⟨σ₁, f⟩, hp, none, T⟩ [] ∧
        (∀ p ∈ ts, ∃ u, σ₁ (ident p.1) = some u ∧ IsOfTy f u p.2) ∧
        ∀ y, (∀ p ∈ ts, y ≠ ident p.1) → σ₁ y = σ y
  | [], σ, _, _, _, _ => ⟨σ, .nil, nofun, fun _ _ => rfl⟩
  | (x, t) :: ts, σ, hnd, hc, hf, hv => by
    obtain ⟨hx, hnd⟩ := List.nodup_cons.mp hnd
    obtain ⟨⟨u, hu, hus'⟩, hte₀⟩ := hc _ (.head _)
    have hus : SafeRef f hp u := hus' hp
    have hte : eraseMono (Program.unordered Γ').ctx t = t := by
      obtain ⟨hem, -, -⟩ := ctx_erase hrun
      rw [hem, ctx_eraseMono]
      exact hte₀
    have hbx := hf _ (.head _)
    obtain ⟨σ₁, hr, ht, hk⟩ := temps_init_runs hrun hwf ts (bind σ (ident x) u) hnd
      (fun p hp => hc p (.tail _ hp))
      (fun p hp => by
        have hne : ident p.1 ≠ ident x := fun he => hx (by
          have hq2 := congrArg (·.name) he; simp only [ident] at hq2
          rw [← hq2]; exact List.mem_map_of_mem (f := Prod.fst) (a := p) hp)
        simp only [bind, hne, ↓reduceIte]; exact hf p (.tail _ hp))
      (fun p hp => hv p (.tail _ hp))
    have hck : checkedCmd (Program.unordered Γ').ctx vars
        (.cmd (.init (ident x) (mono t) .nondet .empty)) =
        [.cmd (.init (ident x) (mono t) .nondet .empty)] := by
      simp [checkedCmd, checkedBaseCmd, havocCheck, ident, hv _ (.head _)]
    have he : EvalIRCmd (Program.unordered Γ').ctx ⟨⟨σ, f⟩, hp, none, T⟩
        (.cmd (.init (ident x) (mono t) .nondet .empty))
        ⟨⟨bind σ (ident x) u, f⟩, hp, none, T⟩ [] :=
      EvalIRCmd.base (Γ := (Program.unordered Γ').ctx) (s := ⟨⟨σ, f⟩, hp, none, T⟩)
        (c := .init (ident x) (mono t) .nondet .empty) (σ' := bind σ (ident x) u) (evs := []) (by
        simp only [eraseCmd, eraseTy, mono, hte]
        exact .eval_init_unconstrained (bind_init hbx) hu hwf.var)
        (fun y w hy hne => by
          simp only [bind] at hy
          split at hy
          · cases hy; exact hus
          · exact absurd hy hne)
        (fun _ _ _ h => nomatch h) rfl
    refine ⟨σ₁, ?_, ?_, fun y hy => ?_⟩
    · simpa [hck] using RunsNormally.cons he rfl hr
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · refine ⟨u, ?_, hu⟩
        rw [hk (ident x) fun q hq he => hx (by
          have hq3 := congrArg (·.name) he; simp only [ident] at hq3
          rw [hq3]; exact List.mem_map_of_mem (f := Prod.fst) (a := q) hq)]
        simp [bind]
      · exact ht p hp
    · rw [hk y fun p hp => hy p (.tail _ hp)]
      simp [bind, hy _ (.head _)]

/-- The assumptions that variables of types with a safety fact (`hasSafeT`) holding safe values
are safe run with true assumptions. -/
theorem assumes_run {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hm : HeapApiModel (Program.unordered Γ).ctx f) {vars : List (String × String)} {σ : Store}
    {h hp : SemValue} (hh : σ (ident heapVar) = some h) (hht : IsOfTy f h heapTy) :
    ∀ xs : List (Core.Expression.Ident × LMonoTy),
      (∀ x ∈ xs, hasSafeT x.2 = true ∧ ∃ v, σ x.1 = some v ∧ IsOfTy f v x.2 ∧ SafeRef f h v) →
      (∀ x ∈ xs, ∀ z, x.1 ≠ oldIdent z) →
      ∃ evp, RunsNormally (Program.unordered Γ').ctx ⟨⟨σ, f⟩, hp, none, T⟩
          ((xs.map fun (x, t) => assumeSafe t x .empty).flatMap
            (checkedCmd (Program.unordered Γ').ctx vars)) ⟨⟨σ, f⟩, hp, none, T⟩ evp ∧
        HTrace [] evp
  | [], _, _ => ⟨[], .nil, .nil⟩
  | x :: xs, hx, hxo => by
    obtain ⟨hst, v, hv, hvt, hvs⟩ := hx x (.head _)
    obtain ⟨e₁, h₁, t₁⟩ := assumeSafe_runs hrun (vars := vars) (md := .empty) hm (hp := hp)
      (ex := none) hst hh hv (hxo x (.head _)) hht hvt hvs
    obtain ⟨e₂, h₂, t₂⟩ := assumes_run hrun hm hh hht xs (fun y hy => hx y (.tail _ hy))
      fun y hy => hxo y (.tail _ hy)
    exact ⟨e₁ ++ e₂, by simpa using h₁.append h₂, by simpa [List.flatMap_append] using t₁.append t₂⟩

/-- The entry block of a lowered body runs, from a store that binds `$heap` to a heap, the
inputs `refIns` to safe values of their types, which have safety facts, and no temporary, to
the input's entry with true assumptions, the temporaries bound to values of their types and the
other names kept. -/
theorem entry_runs {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hwf : WellFormedSemanticEval (P := Core.Expression) f)
    (hm : HeapApiModel (Program.unordered Γ).ctx f)
    {refIns refPars : List (Core.Expression.Ident × LMonoTy)} {b : Body} {fr' : Fr}
    (hl : lowerBody Γ refIns refPars b = .ok fr'.body)
    (hvars : ∀ p ∈ bodyTemps Γ b, fr'.vars.lookup p.1 = none) {σ : Store} {h hp : SemValue}
    (hh : σ (ident heapVar) = some h) (hht : IsOfTy f h heapTy)
    (hfresh : ∀ p ∈ bodyTemps Γ b, σ (ident p.1) = none)
    (hrefs : ∀ x ∈ refIns,
      hasSafeT x.2 = true ∧ ∃ v, σ x.1 = some v ∧ IsOfTy f v x.2 ∧ SafeRef f h v)
    (hrefo : ∀ x ∈ refIns, ∀ z, x.1 ≠ oldIdent z) :
    ∃ σ₁ evs,
      ReflTransTrace (StepCortex (Program.unordered Γ').ctx (EvalIRCmd (Program.unordered Γ').ctx))
        (.atBlock (fr'.cfg (Program.unordered Γ').ctx) fr'.body.cfg.entry ⟨⟨σ, f⟩, hp, none, T⟩) evs
        (.atBlock (fr'.cfg (Program.unordered Γ').ctx) b.cfg.entry ⟨⟨σ₁, f⟩, hp, none, T⟩) ∧
      HTrace [] evs ∧
      (∀ p ∈ bodyTemps Γ b, ∃ u, σ₁ (ident p.1) = some u ∧ IsOfTy f u p.2) ∧
      ∀ y, (∀ p ∈ bodyTemps Γ b, y ≠ ident p.1) → σ₁ y = σ y := by
  obtain ⟨-, -, hlk⟩ := lowered_entry hl
  obtain ⟨e₁, h₁, t₁⟩ := assumes_run hrun hm (vars := fr'.vars) (hp := hp) hh hht refIns hrefs
    hrefo
  obtain ⟨σ₁, h₂, ht, hk⟩ := temps_init_runs hrun hwf (vars := fr'.vars) (hp := hp)
    (bodyTemps Γ b) σ (bodyTemps_nodup Γ b) (fun p hp => temp_ok hrun hp) hfresh hvars
  have htt : ceval (Program.unordered Γ').ctx f σ₁ (HasBool.tt : CortexExpression.Expr) =
      some (HasBool.ttVal (P := Core.Expression) f) := by
    have hl : LocExpr.lower (Program.unordered Γ').ctx (HasBool.tt : CortexExpression.Expr) =
        (HasBool.tt : Core.Expression.Expr) := rfl
    simp only [ceval, eraseExpr, hl]
    exact hwf.val.eval_tt σ₁
  have hcmds : fr'.blockCmds (Program.unordered Γ').ctx
      { cmds := entryDecls Γ refIns b, transfer := .jump b.cfg.entry } =
      (refIns.map fun (x, t) => assumeSafe t x .empty).flatMap
        (checkedCmd (Program.unordered Γ').ctx fr'.vars) ++
        ((bodyTemps Γ b).map fun (x, t) => IRCmd.cmd (.init (ident x) (mono t) .nondet .empty)).flatMap
          (checkedCmd (Program.unordered Γ').ctx fr'.vars) := by
    simp [Fr.blockCmds, entryDecls, TransferCmd.jump]
  have hr : ReflTransTrace (StepCortex (Program.unordered Γ').ctx
      (EvalIRCmd (Program.unordered Γ').ctx))
      (.inBlock (fr'.cfg (Program.unordered Γ').ctx) fr'.body.cfg.entry
        (fr'.blockCmds (Program.unordered Γ').ctx
          { cmds := entryDecls Γ refIns b, transfer := .jump b.cfg.entry }) (.jump b.cfg.entry)
        ⟨⟨σ, f⟩, hp, none, T⟩) (e₁ ++ [])
      (.inBlock (fr'.cfg (Program.unordered Γ').ctx) fr'.body.cfg.entry [] (.jump b.cfg.entry)
        ⟨⟨σ₁, f⟩, hp, none, T⟩) := by
    rw [hcmds]; simpa using (h₁.append h₂).steps rfl _ _ [] _
  exact ⟨σ₁, [] ++ ((e₁ ++ []) ++ []),
    .step _ _ _ _ _ (stepFetch (lookup_frCfg.2 ⟨_, hlk, rfl⟩) rfl)
    (.trans _ hr (step_one (stepGoto (b := true) htt rfl))), by simpa using t₁, ht, hk⟩

end -- public section

end Cortex.HeapExplicit
