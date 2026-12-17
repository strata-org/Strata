/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SSATypingProc
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SSATypingCtors
public import Strata.Languages.Core.Analysis.WPPipelineSoundness
public import Strata.Transform.SSA.SSACoreCorrect
import Strata.Languages.Core.Analysis.WPPipelineSoundness.TypedOverStatePhases
import Strata.Languages.Core.Typing.Props.ProgramTypeProps
import Strata.Languages.Core.Typing.Props.TypingSpecProps
import Strata.Languages.Core.IdentifiersProps
import Strata.Util.ExceptProps
import all Strata.Transform.CoreTransform
import all Strata.Transform.SSA.SSACoreProgram

/-! # The SSA phase keeps the program well typed over the state, closed over its entry names

A run of the SSA phase (`Core.ssaPipelinePhase`) from the segment `.contractFree` of the
invariant ends in a program well typed over the state once each obligation procedure is closed
over the entry names of the procedure it comes from (`ssa_typedOverState`). The phase keeps the
state, every declaration other than a procedure, and the names of each kind up to the procedures
it drops; each procedure it keeps stays well typed in its context (`ssaProc_wellTyped`), whose
constructors include those of the factory the phase evaluates under, since every datatype block
comes before every procedure (`isGroundConstr_of_wpFactory`).

Key theorem: `ssa_typedOverState`. -/

public section

namespace Core.Specification.Analysis.WPPipeline

open Core Lambda TypeSpec Imperative Imperative.WP

/-- A run of the SSA phase keeps the state. -/
private theorem ssaPipelinePhase_state {m : Lambda.Factory CoreLParams} {program out : Program}
    {s s' : Transform.CoreTransformState} {b : Bool}
    (h : ((Core.ssaPipelinePhase m).transform program).run s = (.ok (b, out), s')) :
    s' = s := by
  simp only [Core.ssaPipelinePhase, Core.ssaTransform, liftDiagTransform,
    Transform.liftDiag] at h
  rcases hw : ssaProgramOf program m with _ | mid <;> rw [hw] at h <;> cases h
  rfl

/-- An obligation procedure the SSA phase gives a procedure has its name. -/
private theorem ssaProc_some {fac : Lambda.Factory CoreLParams} {G : IdSet Expression}
    {q : Procedure} {d : Decl} (h : Core.WP.ssaProc fac G q = .ok (some d)) :
    ∃ out, d = Decl.obligationProc q.header.name out := by
  unfold Core.WP.ssaProc at h
  split at h
  · cases h
  · simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    split at h
    · cases h
    · simp only [Except.ok.injEq, Option.some.injEq] at h
      exact ⟨_, h.symm⟩
  · simp [pure, Except.pure] at h

/-- A declaration typed under one program is typed under another, when it is not a procedure. -/
private theorem declWellTyped_of_not_proc {P P' : Program} {C C' : LContext CoreLParams}
    {ts : TypeScopes} {d : Decl} (h : DeclWellTyped P C ts d C') (hd : ∀ q md, d ≠ .proc q md) :
    DeclWellTyped P' C ts d C' := by
  cases h <;> first | exact absurd rfl (hd _ _) | (constructor <;> assumption)

/-- When the concatenation of the images of a list has no duplicates, neither has each image. -/
private theorem nodup_of_mem_flatMap {α β : Type} {l : List α} {f : α → List β} {a : α}
    (ha : a ∈ l) (h : (l.flatMap f).Nodup) : (f a).Nodup := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
  rw [List.flatMap_append, List.flatMap_cons] at h
  exact ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).nodup h

/-- Dropping declarations, or replacing them by declarations of the same kind and names, keeps
    the names of each kind a sublist. -/
private theorem names_sublist (k : DeclKind) {ds : List Decl} {os : List (Option Decl)}
    (h : List.Rel₂ (fun d o => o = none ∨
      ∃ d', o = some d' ∧ declNameKind d' = declNameKind d ∧ d'.names = d.names) ds os) :
    (((os.filterMap id).filter fun d => declNameKind d == k).flatMap Decl.names).Sublist
      ((ds.filter fun d => declNameKind d == k).flatMap Decl.names) := by
  induction h with
  | nil => exact List.Sublist.refl _
  | @cons d o _ _ h _ ih =>
    rcases h with rfl | ⟨d', rfl, hk, hn⟩
    · simp only [List.filterMap_cons, id, List.filter_cons]
      split
      · rw [List.flatMap_cons]
        exact ih.trans (List.sublist_append_right _ _)
      · exact ih
    · simp only [List.filterMap_cons, id, List.filter_cons, hk]
      split
      · rw [List.flatMap_cons, List.flatMap_cons, hn]
        exact ih.append_left _
      · exact ih

/-- **The SSA phase keeps the declarations typed, closed over the entry names.** Let the
    declarations `pre ++ rest` of `p` be typed from `C₀` through `C₁` to `Cf`, and let the SSA
    phase give `os` for `rest` (`ssaProc` on a procedure, a declaration kept otherwise). Then
    the declarations of `os` other than dropped procedures, closed over `vs`, are typed from `C₁`
    to `Cf`, under any program. -/
private theorem decls_closed {fac : Lambda.Factory CoreLParams} {G : IdSet Expression}
    {vs : CoreIdent → @LMonoTySignature Unit} {p P'' : Program} {C₀ : LContext CoreLParams}
    (hfac : wpFactory Lambda.FactoryG.default p = .ok fac)
    (hdbp : DatatypesBeforeProcs p) (hent : ObligationExtraction.WPPipelineEntryWellTyped p)
    (hta : ∀ q md, Decl.proc q md ∈ p.decls → q.header.typeArgs = [])
    (hvs : ∀ q md lay o, Decl.proc q md ∈ p.decls → q.body = .structured lay o →
      vs q.header.name = entrySig G q lay)
    (hrec : ∀ fs md, Decl.recFuncBlock fs md ∈ p.decls → (fs.map (·.name.name)).Nodup) :
    ∀ (rest pre : List Decl) (C₁ Cf : LContext CoreLParams) (os : List (Option Decl)),
      pre ++ rest = p.decls → DeclsWellTyped p C₀ [] pre C₁ → DeclsWellTyped p C₁ [] rest Cf →
      List.Rel₂ (fun d o => (∀ q md, d = .proc q md → Core.WP.ssaProc fac G q = .ok o) ∧
        ((∀ q md, d ≠ .proc q md) → o = some d)) rest os →
      DeclsWellTyped P'' C₁ [] (closeProcs vs { p with decls := os.filterMap id }).decls Cf
  | [], _, C₁, Cf, os, _, _, hrest, hR => by
    cases hrest
    cases hR
    exact .nil _ _
  | d :: rest, pre, C₁, Cf, os, heq, hpre, hrest, hR => by
    cases hrest with
    | cons _ C₂ _ _ _ _ hd hrest' =>
    cases hR with
    | @cons _ o _ os' hdo hR' =>
    have hmem : d ∈ p.decls := heq ▸ List.mem_append_right pre List.mem_cons_self
    have ih := decls_closed (P'' := P'') hfac hdbp hent hta hvs hrec rest (pre ++ [d]) C₂ Cf os'
      (by rw [List.append_assoc]; exact heq) (hpre.append (.cons _ _ _ _ _ _ hd (.nil _ _)))
      hrest' hR'
    by_cases hp : ∃ q md, d = .proc q md
    · obtain ⟨q, md, rfl⟩ := hp
      cases hd with
      | proc _ _ _ hpw =>
      have ho := hdo.1 q md rfl
      cases o with
      | none => exact ih
      | some d' =>
        cases hb : q.body with
        | cfg => simp [Core.WP.ssaProc, hb] at ho
        | abstract => simp [Core.WP.ssaProc, hb, pure, Except.pure] at ho
        | structured lay o' =>
          have hdata : ∀ block md', Decl.type (.data block) md' ∈ p.decls →
              Decl.type (.data block) md' ∈ pre := fun block md' hm => by
            have h2 := hdbp
            unfold DatatypesBeforeProcs at h2
            rw [← heq] at hm h2
            rcases List.mem_append.1 hm with h | h
            · exact h
            · rcases List.mem_cons.1 h with h | h
              · cases h
              · exact absurd rfl ((List.pairwise_cons.1 (List.pairwise_append.1 h2).2.1).1 _ h
                  q md block md' rfl)
          have hctor := isGroundConstr_of_wpFactory hfac hdata hpre fun fs md' hm =>
            hrec fs md' (heq ▸ List.mem_append_left _ hm)
          obtain ⟨Q, md', rfl, hn, hQ⟩ := ssaProc_wellTyped (P' := P'') hctor hpw
            (hta q md hmem) hb (hent q md lay o' hmem hb) ho
          show DeclsWellTyped P'' C₁ [] (.proc { Q with header := { Q.header with
            outputs := Q.header.outputs ++ vs Q.header.name } } md' ::
              (closeProcs vs { p with decls := os'.filterMap id }).decls) Cf
          rw [hn, hvs q md lay o' hmem hb]
          exact .cons _ _ _ _ _ _ (.proc _ _ _ _ hQ) ih
    · have hnp : ∀ q md, d ≠ .proc q md := fun q md he => hp ⟨q, md, he⟩
      obtain rfl := hdo.2 hnp
      have hcl : (closeProcs vs { p with decls := d :: os'.filterMap id }).decls =
          d :: (closeProcs vs { p with decls := os'.filterMap id }).decls := by
        cases d <;> first | rfl | exact absurd rfl (hnp _ _)
      show DeclsWellTyped P'' C₁ []
        (closeProcs vs { p with decls := d :: os'.filterMap id }).decls Cf
      rw [hcl]
      exact .cons _ _ _ _ _ _ (declWellTyped_of_not_proc hd hnp) ih

/-- **The SSA phase keeps the program, with each procedure closed over some variables, well
    typed over the state.** A run of the SSA phase from the segment `.contractFree` of the
    invariant ends in a program that, with each procedure closed over some variables, is well
    typed over the state the run ends in. The statement leaves the variables existential, as
    `Inv .passive` does; the proof closes each obligation procedure over the entry names of the
    procedure it comes from (`entrySig`). -/
theorem ssa_typedOverState {s s' : Transform.CoreTransformState} {p p' : Program}
    (hi : Inv Lambda.FactoryG.default .contractFree s p)
    (hr : (Core.ssaPipelinePhase Lambda.FactoryG.default).Runs s p s' p') :
    ∃ vs, TypedOverState s' (closeProcs vs p') := by
  obtain ⟨-, -, -, -, -, -, ⟨hpoly, -⟩, ⟨-, hdbp⟩, -, hent, -, -, -, -, hT⟩ := hi
  obtain ⟨⟨C, hK, hO, hD, hnames, Cf, hdecls⟩, hwf⟩ := hT
  obtain ⟨b, h⟩ := hr
  obtain rfl := ssaPipelinePhase_state h
  obtain ⟨fac, hfac, hssa⟩ := Core.WP.ssaPipelinePhase_ok h
  let G : IdSet Expression :=
    IdSet.ofList (Core.WP.avoidOf [] (fac.toArray.toList.map (·.name) ++ Core.WP.declNames p))
  let vs : CoreIdent → @LMonoTySignature Unit := fun n =>
    match Program.Procedure.find? p n with
    | some q => match q.body with
      | .structured lay _ => entrySig G q lay
      | _ => []
    | none => []
  refine ⟨vs, ⟨C, hK, hO, hD, ?_⟩, hwf⟩
  unfold Core.WP.ssaProgram at hssa
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hssa
  split at hssa
  · cases hssa
  rename_i ds' hds'
  simp only [Except.ok.injEq] at hssa
  subst hssa
  have hrel := mapM_except_rel₂ _ _ _ hds'
  have hta : ∀ q md, Decl.proc q md ∈ p.decls → q.header.typeArgs = [] := fun q md hq => by
    have := List.all_eq_true.1 hpoly _ hq
    simpa [List.isEmpty_iff] using this
  have hvs : ∀ q md lay o, Decl.proc q md ∈ p.decls → q.body = .structured lay o →
      vs q.header.name = entrySig G q lay := fun q md lay o hq hb => by
    simp only [vs, find?_of_mem_of_programNamesOfKind_nodup p q md (hnames .proc) hq, hb]
  refine ⟨fun k => ?_, Cf, ?_⟩
  · rw [programNamesOfKind_closeProcs]
    refine (names_sublist k (hrel.imp fun d o hd => ?_)).nodup (hnames k)
    split at hd
    · cases o with
      | none => exact .inl rfl
      | some d' =>
        obtain ⟨out, rfl⟩ := ssaProc_some hd
        exact .inr ⟨_, rfl, rfl, rfl⟩
    · simp only [Except.ok.injEq] at hd
      exact .inr ⟨_, hd.symm, rfl, rfl⟩
  · have hrecn : ∀ fs md, Decl.recFuncBlock fs md ∈ p.decls → (fs.map (·.name.name)).Nodup :=
      fun fs md hm => by
        have h1 : (fs.map (·.name)).Nodup := nodup_of_mem_flatMap (f := Decl.names)
          (List.mem_filter.2 ⟨hm, by simp [declNameKind]⟩) (hnames .func)
        have h3 := List.Pairwise.map (S := fun a b : String => a ≠ b) (fun x : CoreIdent => x.name)
          (fun a b hne he => hne (coreIdent_eq_of_name he)) h1
        simp only [List.map_map, Function.comp_def] at h3
        exact h3
    exact decls_closed hfac hdbp hent hta hvs hrecn p.decls [] _ Cf ds' rfl (.nil _ _) hdecls
      (hrel.imp fun d o hd => ⟨fun q md he => by subst he; exact hd, fun hnp => by
        split at hd
        · exact absurd rfl (hnp _ _)
        · simpa using hd.symm⟩)

end Core.Specification.Analysis.WPPipeline

end -- public section
