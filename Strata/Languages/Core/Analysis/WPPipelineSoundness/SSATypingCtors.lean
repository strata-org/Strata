/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SimplifyTypingFns
public import Strata.Transform.Passive.CoreProgram
import Strata.Languages.Core.ProgramProps
import Strata.Languages.Core.Typing.Props.FactoryBeforeProcedureProps
import all Strata.DL.Lambda.FactoryProps

/-! # The constructors of the SSA phase's factory are known where a procedure is typed

The SSA phase folds operator applications on constants under the factory of the WP pipeline on
the program (`Core.wpFactory`), and keeps a folded constant only when each datatype value in it
names a constructor of that factory (`Lambda.LConst.ctorsIn`). Every constructor of that factory
is a function generated for a datatype block of the program (`wpFactory_constr`): Core's
built-ins hold no constructor. When every datatype block of the program is declared before a
procedure, the context the procedure is typed in has each of these functions under its name
(`isGroundConstr_of_wpFactory`), so every constant whose datatype values name constructors of
the factory names constructors of that context.

Key theorems: `wpFactory_constr`, `isGroundConstr_of_wpFactory`. -/

public section

namespace Core.Specification.Analysis.WPPipeline

open Core Lambda TypeSpec

/-- **Every constructor of the WP pipeline's factory is generated for a datatype block of the
    program**: Core's built-ins, which the factory extends with the program's datatype functions,
    hold no constructor. -/
theorem wpFactory_constr {fac : Lambda.Factory CoreLParams} {p : Program} {n : String}
    {f : LFunc CoreLParams} (h : wpFactory Lambda.FactoryG.default p = .ok fac)
    (hn : fac[n]? = some f) (hc : f.isConstr = Bool.true) :
    ∃ block md, Decl.type (.data block) md ∈ p.decls ∧ f ∈ declFns (.type (.data block) md) := by
  obtain ⟨fac0, h0, h⟩ := (Except.bind_is_ok _ _ _).1 h
  have H0 : ∀ g, fac0[n]? = some g → g.isConstr = Bool.true →
      ∃ block md, Decl.type (.data block) md ∈ p.decls ∧
        g ∈ declFns (.type (.data block) md) := fun g hg hgc => by
    rw [Lambda.FactoryG.getElem?_addFactory h0, Lambda.FactoryG.getElem?_eq_none_of_not_mem
      (Lambda.FactoryG.default_empty n), Option.or_none] at hg
    exact absurd (coreFactory_notConstr g (Lambda.FactoryG.getElem?_is_some_implies_mem hg)) (by
      rw [hgc]; decide)
  have hsub : ∀ b ∈ programDatatypes p, ∃ md, Decl.type (.data b) md ∈ p.decls := fun b hb => by
    obtain ⟨d, hd, hdb⟩ := List.mem_filterMap.1 hb
    cases d with
    | type t md =>
      cases t with
      | data b0 => cases hdb; exact ⟨md, hd⟩
      | _ => cases hdb
    | _ => cases hdb
  clear h0
  generalize programDatatypes p = l at h hsub
  induction l generalizing fac0 with
  | nil => exact H0 f (Except.ok.inj h ▸ hn) hc
  | cons b rest ih =>
    obtain ⟨F1, h1, h⟩ := (Except.bind_is_ok _ _ _).1 h
    obtain ⟨fs, hfs, h1⟩ := (Except.bind_is_ok _ _ _).1 h1
    refine ih F1 (fun g hg hgc => ?_) h fun b' hb' => hsub b' (List.mem_cons_of_mem _ hb')
    rw [Lambda.FactoryG.getElem?_addFactory h1] at hg
    cases h0 : fac0[n]? with
    | some g0 =>
      rw [h0] at hg
      obtain rfl := Option.some.inj hg
      exact H0 _ h0 hgc
    | none =>
      rw [h0, Option.none_or] at hg
      obtain ⟨md, hmd⟩ := hsub b List.mem_cons_self
      refine ⟨b, md, hmd, ?_⟩
      simp only [declFns, hfs]
      exact Array.mem_toList_iff.2 (Lambda.FactoryG.getElem?_is_some_implies_mem hg)

/-- **A context that types every datatype block of the program has each constructor of the WP
    pipeline's factory at its ground signatures**: when the declarations `pre`, typed from `C₀`
    to `C`, hold every datatype block of `p` and name apart the members of each recursive block,
    every constructor of `wpFactory` of `p` at a ground signature (`Factory.isGroundConstr`) is
    one of `C` at that signature. -/
theorem isGroundConstr_of_wpFactory {fac : Lambda.Factory CoreLParams} {p P : Program}
    {C₀ C : LContext CoreLParams} {ts : TypeScopes} {pre : List Decl}
    (hfac : wpFactory Lambda.FactoryG.default p = .ok fac)
    (hdata : ∀ block md, Decl.type (.data block) md ∈ p.decls → Decl.type (.data block) md ∈ pre)
    (hpre : DeclsWellTyped P C₀ ts pre C)
    (hrec : ∀ fs md, Decl.recFuncBlock fs md ∈ pre → (fs.map (·.name.name)).Nodup) :
    ∀ n as s, fac.isGroundConstr n as s = Bool.true →
      C.functions.isGroundConstr n as s = Bool.true := by
  intro n as s h
  unfold Lambda.FactoryG.isGroundConstr at h ⊢
  cases hn : fac[n]? with
  | none => rw [hn] at h; cases h
  | some f =>
    rw [hn] at h
    have hc : f.isConstr = Bool.true := by
      simp only [Bool.and_eq_true] at h
      exact h.1.1
    obtain ⟨block, md, hd, hfd⟩ := wpFactory_constr hfac hn hc
    have hmem : f ∈ pre.flatMap declFns := List.mem_flatMap.2 ⟨_, hdata block md hd, hfd⟩
    obtain ⟨hnd, hnone⟩ := hpre.declFns_fresh hrec
    have hname := Lambda.FactoryG.getElem?_name hn
    have hfind : (pre.flatMap declFns).find? (·.name.name == n) = some f := by
      rw [List.find?_eq_some_iff_append]
      obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem
      refine ⟨by simp [hname], l₁, l₂, hl, fun g hg => ?_⟩
      have hnd' := hl ▸ hnd
      rw [List.map_append, List.map_cons, List.nodup_append] at hnd'
      have hne := hnd'.2.2 _ (List.mem_map_of_mem hg) _ List.mem_cons_self
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
      exact hname ▸ hne
    rw [hpre.getElem?_functions, ← hname, hnone f hmem, Option.none_or, hname, hfind]
    exact h

end Core.Specification.Analysis.WPPipeline

end -- public section
