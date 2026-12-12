/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicitCallsSteps
import Strata.DL.Util.Nodup
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.SafeRefsProps
import all Strata.Languages.Cortex.Module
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

/-- `Ref.null` is a reference, safe in every heap. -/
theorem null_safe {f : Fac} : ∃ n, IsOfTy f n refTy ∧ ∀ h, SafeRef f h n := by
  obtain ⟨n, hn, hne⟩ := apiEval_op (f := f) (n := "Ref.null") (ty := refTy) rfl
  exact ⟨n, hn, fun _ => safeRef_of_ref hn
    (.inl (LExpr.denoteEval_eq_true (apiEval_var.2 ⟨rfl, hn.1⟩) (hne _)))⟩

/-- A temporary is the receiver at `Ref`, an index or a length at `int`, or the value of an
element write at a type `valTyOk` accepts. -/
theorem bodyTemps_cases {Γ : UnorderedProgram} {b : Body} {p : String × LMonoTy}
    (hp : p ∈ bodyTemps Γ b) : p = (objVar, refTy) ∨ p = (idxVar, .int) ∨ p = (lenVar, .int) ∨
      (p.1 = elemValVar ∧ valTyOk Γ p.2 = true) := by
  obtain ⟨lb, -, hp⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hp)
  obtain ⟨c, -, hc⟩ := List.mem_flatMap.mp hp
  exact temps_cases hc

/-- The temporary for the value of an element write has the erased type of an element write of
the body. -/
private theorem bodyTemps_val {Γ : UnorderedProgram} {b : Body} {t : LMonoTy}
    (hp : (elemValVar, t) ∈ bodyTemps Γ b) : t ∈ elemWriteTys Γ b := by
  obtain ⟨lb, hlb, hp⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hp)
  obtain ⟨c, hc, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨a, i, v, vs, m, md, rfl, rfl⟩ := temps_val hp
  exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨lb, hlb, List.mem_filterMap.mpr
    ⟨_, hc, rfl⟩⟩)

/-- The names of the temporaries: the receiver, the index, the length and the value of an
element write are distinct. -/
private theorem temp_names :
    [objVar, idxVar, lenVar, elemValVar].Nodup := by
  simp only [objVar, readObjVar, idxVar, lenVar, elemValVar]; decide

/-- The temporaries have distinct names, in a body whose element writes are at one erased
element type. -/
private theorem bodyTemps_nodup (Γ : UnorderedProgram) (b : Body) (hw : (elemWriteTys Γ b).length ≤ 1) :
    ((bodyTemps Γ b).map Prod.fst).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  refine (eraseDups_Nodup _).imp_of_mem fun {p q} hp hq hne he => hne ?_
  have hn := temp_names
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨q₁, q₂⟩ := q
  simp only at he
  subst he
  have hval : p₁ = elemValVar → p₂ = q₂ := fun h => by
    subst h
    have h1 := bodyTemps_val hp
    have h2 := bodyTemps_val hq
    match hl : elemWriteTys Γ b, hw with
    | [], _ => simp [hl] at h1
    | [_], _ => simp only [hl, List.mem_singleton] at h1 h2; rw [h1, h2]
    | _ :: _ :: _, h => simp at h
  rcases bodyTemps_cases hp with h | h | h | ⟨h, -⟩ <;>
    rcases bodyTemps_cases hq with h' | h' | h' | ⟨h', -⟩ <;>
    simp only [Prod.mk.injEq] at h h' <;>
    first
      | (obtain ⟨rfl, rfl⟩ := h; obtain ⟨-, rfl⟩ := h'; rfl)
      | (rw [hval h])
      | (obtain ⟨rfl, -⟩ := h; simp_all)
      | (obtain ⟨rfl, -⟩ := h'; simp_all)

/-- The type of a temporary is stable under the erasure, in a program the pass accepts. -/
theorem temp_erase {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {b : Body}
    {p : String × LMonoTy} (hp : p ∈ bodyTemps Γ b) : eraseMono Γ p.2 = p.2 := by
  rcases bodyTemps_cases hp with rfl | rfl | rfl | ⟨-, hv⟩
  · exact run_eraseMono_refTy hrun
  · exact run_eraseMono_int hrun
  · exact run_eraseMono_int hrun
  · simp only [valTyOk, Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.1.2

/-- The element writes of a body of a program the pass accepts are at one erased type. -/
theorem run_elemWriteTys {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p : Procedure}
    (hp : p ∈ Γ.procedures) {b : Body} (hb : p.body = some b) : (elemWriteTys Γ b).length ≤ 1 := by
  have h := inputError_none_elemWrites (run_inputError hrun)
  simp only [elemWritesTyped, List.all_eq_true] at h
  simpa [hb] using h p hp

/-- A temporary has a value of its type that is safe in every heap, and its type is stable under
the erasure, in a program the pass accepts. -/
private theorem temp_ok {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac} {b : Body}
    {p : String × LMonoTy} (hp : p ∈ bodyTemps Γ b) :
    (∃ u, IsOfTy f u p.2 ∧ ∀ h, SafeRef f h u) ∧ eraseMono Γ p.2 = p.2 := by
  have inh : ∀ τ : LMonoTy, τ.IsGround → ∃ u, IsOfTy f u τ := fun τ hg =>
    letI := f.model.allInhabited
    ⟨⟨_, τ.substTyVars f.tyVarVal, default⟩, (isOfTy_iff hg).2 ⟨rfl, rfl⟩⟩
  rcases bodyTemps_cases hp with rfl | rfl | rfl | ⟨-, hv⟩
  · obtain ⟨n, hn, hns⟩ := null_safe (f := f)
    exact ⟨⟨n, hn, hns⟩, run_eraseMono_refTy hrun⟩
  · obtain ⟨u, hu⟩ := inh .int rfl
    exact ⟨⟨u, hu, fun _ => safeRef_of_isOfTy hu (by decide) (by decide) (by decide)⟩,
      run_eraseMono_int hrun⟩
  · obtain ⟨u, hu⟩ := inh .int rfl
    exact ⟨⟨u, hu, fun _ => safeRef_of_isOfTy hu (by decide) (by decide) (by decide)⟩,
      run_eraseMono_int hrun⟩
  · simp only [valTyOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
      bne_iff_ne, ne_eq, Bool.not_eq_true'] at hv
    obtain ⟨⟨⟨⟨hg, hs⟩, -⟩, he⟩, -⟩ := hv
    refine ⟨?_, he⟩
    by_cases hr : p.2 = refTy
    · obtain ⟨n, hn, hns⟩ := null_safe (f := f)
      exact ⟨n, hr ▸ hn, hns⟩
    · obtain ⟨hc, hd⟩ := hs.resolve_left hr
      obtain ⟨u, hu⟩ := inh _ hg
      exact ⟨u, hu, fun _ => safeRef_of_isOfTy hu hr hc hd⟩

/-- The declarations of temporaries that no variable of `vars` names and that a store leaves
unbound bind them, to `Ref.null` and to the heap `h`, with no event. -/
theorem temps_init_runs {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hwf : WellFormedSemanticEval (P := Core.Expression) f) {vars : List (String × String)}
    {hp : SemValue} :
    ∀ (ts : List (String × LMonoTy)) (σ : Store), (ts.map Prod.fst).Nodup →
      (∀ p ∈ ts, (∃ u, IsOfTy f u p.2 ∧ ∀ h, SafeRef f h u) ∧ eraseMono Γ p.2 = p.2) →
      (∀ p ∈ ts, σ (ident p.1) = none) → (∀ p ∈ ts, vars.lookup p.1 = none) →
      ∃ σ₁, RunsNormally (Program.unordered Γ').ctx ⟨⟨σ, f⟩, hp, none⟩
          ((ts.map fun (x, t) => IRCmd.cmd (.init (ident x) (mono t) .nondet .empty)).flatMap
            (checkedCmd (Program.unordered Γ').ctx vars)) ⟨⟨σ₁, f⟩, hp, none⟩ [] ∧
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
      simp [checkedCmd, checkedBaseCmd, checkVar, ident, hv _ (.head _)]
    have he : EvalIRCmd (Program.unordered Γ').ctx ⟨⟨σ, f⟩, hp, none⟩
        (.cmd (.init (ident x) (mono t) .nondet .empty)) ⟨⟨bind σ (ident x) u, f⟩, hp, none⟩ [] :=
      EvalIRCmd.base (Γ := (Program.unordered Γ').ctx) (s := ⟨⟨σ, f⟩, hp, none⟩)
        (c := .init (ident x) (mono t) .nondet .empty) (σ' := bind σ (ident x) u) (evs := []) (by
        simp only [eraseCmd, mapBaseCmd, mapExprOrNondet, eraseTy, mono, hte]
        exact .eval_init_unconstrained (bind_init hbx) hu hwf.var)
        (fun y w hy hne => by
          simp only [bind] at hy
          split at hy
          · cases hy; exact hus
          · exact absurd hy hne)
        rfl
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

/-- The assumptions that safe references are safe run with true assumptions. -/
theorem assumes_run {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hm : HeapApiModel (Program.unordered Γ).ctx f) {vars : List (String × String)} {σ : Store}
    {h hp : SemValue} (hh : σ (ident heapVar) = some h) (hht : IsOfTy f h heapTy) :
    ∀ xs : List Core.Expression.Ident,
      (∀ x ∈ xs, ∃ v, σ x = some v ∧ IsOfTy f v refTy ∧ SafeRef f h v) →
      ∃ evp, RunsNormally (Program.unordered Γ').ctx ⟨⟨σ, f⟩, hp, none⟩
          ((xs.map fun x => assumeSafe x .empty).flatMap
            (checkedCmd (Program.unordered Γ').ctx vars)) ⟨⟨σ, f⟩, hp, none⟩ evp ∧
        HTrace [] evp
  | [], _ => ⟨[], .nil, .nil⟩
  | x :: xs, hx => by
    obtain ⟨v, hv, hvt, hvs⟩ := hx x (.head _)
    obtain ⟨e₁, h₁, t₁⟩ := assumeSafe_runs hrun (vars := vars) (md := .empty) hm (hp := hp)
      (ex := none) hh hv
      hht hvt hvs
    obtain ⟨e₂, h₂, t₂⟩ := assumes_run hrun hm hh hht xs fun y hy => hx y (.tail _ hy)
    exact ⟨e₁ ++ e₂, by simpa using h₁.append h₂, by simpa [List.flatMap_append] using t₁.append t₂⟩

/-- The entry block of a lowered body runs, from a store that binds `$heap` to a heap, the
reference inputs to safe references and no temporary, to the input's entry with true
assumptions, the temporaries bound to values of their types and the other names kept. -/
theorem entry_runs {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hwf : WellFormedSemanticEval (P := Core.Expression) f)
    (hm : HeapApiModel (Program.unordered Γ).ctx f) {refIns refPars : List Core.Expression.Ident}
    {b : Body} (hw : (elemWriteTys Γ b).length ≤ 1) {fr' : Fr}
    (hl : lowerBody Γ refIns refPars b = .ok fr'.body)
    (hvars : ∀ p ∈ bodyTemps Γ b, fr'.vars.lookup p.1 = none) {σ : Store} {h hp : SemValue}
    (hh : σ (ident heapVar) = some h) (hht : IsOfTy f h heapTy)
    (hfresh : ∀ p ∈ bodyTemps Γ b, σ (ident p.1) = none)
    (hrefs : ∀ x ∈ refIns, ∃ v, σ x = some v ∧ IsOfTy f v refTy ∧ SafeRef f h v) :
    ∃ σ₁ evs,
      ReflTransTrace (StepCortex (Program.unordered Γ').ctx (EvalIRCmd (Program.unordered Γ').ctx))
        (.atBlock (fr'.cfg (Program.unordered Γ').ctx) fr'.body.cfg.entry ⟨⟨σ, f⟩, hp, none⟩) evs
        (.atBlock (fr'.cfg (Program.unordered Γ').ctx) b.cfg.entry ⟨⟨σ₁, f⟩, hp, none⟩) ∧
      HTrace [] evs ∧
      (∀ p ∈ bodyTemps Γ b, ∃ u, σ₁ (ident p.1) = some u ∧ IsOfTy f u p.2) ∧
      ∀ y, (∀ p ∈ bodyTemps Γ b, y ≠ ident p.1) → σ₁ y = σ y := by
  obtain ⟨-, -, hlk⟩ := lowered_entry hl
  obtain ⟨e₁, h₁, t₁⟩ := assumes_run hrun hm (vars := fr'.vars) (hp := hp) hh hht refIns hrefs
  obtain ⟨σ₁, h₂, ht, hk⟩ := temps_init_runs hrun hwf (vars := fr'.vars) (hp := hp)
    (bodyTemps Γ b) σ (bodyTemps_nodup Γ b hw) (fun p hp => temp_ok hrun hp) hfresh hvars
  have htt : ceval (Program.unordered Γ').ctx f σ₁ HasBool.tt =
      some (HasBool.ttVal (P := Core.Expression) f) := hwf.val.eval_tt σ₁
  have hcmds : fr'.blockCmds (Program.unordered Γ').ctx
      { cmds := entryDecls Γ refIns b, transfer := .jump b.cfg.entry } =
      (refIns.map fun x => assumeSafe x .empty).flatMap (checkedCmd (Program.unordered Γ').ctx fr'.vars) ++
        ((bodyTemps Γ b).map fun (x, t) => IRCmd.cmd (.init (ident x) (mono t) .nondet .empty)).flatMap
          (checkedCmd (Program.unordered Γ').ctx fr'.vars) := by
    simp [Fr.blockCmds, entryDecls, TransferCmd.jump]
  have hr : ReflTransTrace (StepCortex (Program.unordered Γ').ctx
      (EvalIRCmd (Program.unordered Γ').ctx))
      (.inBlock (fr'.cfg (Program.unordered Γ').ctx) fr'.body.cfg.entry
        (fr'.blockCmds (Program.unordered Γ').ctx
          { cmds := entryDecls Γ refIns b, transfer := .jump b.cfg.entry }) (.jump b.cfg.entry)
        ⟨⟨σ, f⟩, hp, none⟩) (e₁ ++ [])
      (.inBlock (fr'.cfg (Program.unordered Γ').ctx) fr'.body.cfg.entry [] (.jump b.cfg.entry)
        ⟨⟨σ₁, f⟩, hp, none⟩) := by
    rw [hcmds]; simpa using (h₁.append h₂).steps rfl _ _ [] _
  exact ⟨σ₁, [] ++ ((e₁ ++ []) ++ []),
    .step _ _ _ _ _ (stepFetch (lookup_frCfg.2 ⟨_, hlk, rfl⟩) rfl)
    (.trans _ hr (step_one (stepGoto (b := true) htt rfl))), by simpa using t₁, ht, hk⟩

end -- public section

end Cortex.HeapExplicit
