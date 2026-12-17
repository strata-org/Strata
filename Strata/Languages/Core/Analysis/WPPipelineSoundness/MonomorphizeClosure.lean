/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.NamesAvoid

import all Strata.Transform.MonomorphizeFunctionsProps
import all Strata.Transform.MonomorphizeFunctions
public import Strata.Util.Worklist
import all Strata.Util.Worklist
import Strata.Util.WorklistProps
import Strata.Util.StateMProps
/-! # Functions at a name monomorphization indexes

`collectPolymorphicFuncDecls` indexes the polymorphic functions of a program by name, together
with the factory's functions. A name it resolves names a function at its source: a polymorphic
function of the declaration at the recorded index, under that name, or the factory's function of
that name.

Key theorem: `lookup_some`. -/

namespace Core.Specification.Analysis.WPPipeline

open Core Imperative Lambda Core.MonomorphizeFunctions Core.NameMangling Strata.PtrCache

public section


/-- **A name the pass indexes as polymorphic names a function at its source**: a polymorphic
    function of the declaration at its index, under that name, or the factory's function of
    that name. -/
theorem lookup_some {p : Program} {F : Lambda.Factory CoreLParams} {n : String}
    {fdef : Function} {src : FuncSource}
    (h : (collectPolymorphicFuncDecls p F).lookup F n = some (fdef, src)) :
    (∃ didx d, src = .program didx ∧ p.decls[didx]? = some d ∧ fdef ∈ d.funcs ∧
      fdef.name.name = n) ∨
    (src = .factory ∧ ∃ lf, F.get? n = some lf ∧ fdef = lf.toFunc) := by
  unfold PolymorphicFuncDecls.lookup at h
  split at h
  · rename_i f hf
    obtain ⟨didx, hdidx, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
    refine .inl ⟨didx, ?_⟩
    let Good : Std.HashMap String Function × Std.HashMap String Nat → Prop := fun acc =>
      ∀ f' i, acc.1.get? n = some f' → acc.2.get? n = some i →
        ∃ d, p.decls[i]? = some d ∧ f' ∈ d.funcs ∧ f'.name.name = n
    have hins : ∀ acc (x : Decl × Nat) (f : Function), x ∈ p.decls.zipIdx → f ∈ x.1.funcs →
        Good acc → Good (collectPolymorphicFuncDecls.insertIfPoly acc x.2 f) := by
      intro acc x f hx hf hg f' i h1 h2
      simp only [Good, collectPolymorphicFuncDecls.insertIfPoly] at h1 h2 hg
      grind [List.mem_zipIdx_iff_getElem?]
    obtain ⟨d, hd, hfd, hn⟩ := List.foldlRecOn (motive := Good) _ _
      (fun f' i h1 _ => by simp at h1) (fun acc ha x hx => by
        obtain ⟨d, i⟩ := x
        cases d with
        | func f md => exact hins acc _ f hx (List.mem_singleton_self f) ha
        | recFuncBlock fs md =>
          exact fs.foldlRecOn (motive := Good) _ ha fun a hga f hf => hins a _ f hx hf hga
        | _ => exact ha) fdef didx hf hdidx
    exact ⟨d, rfl, hd, hfd, hn⟩
  · split at h
    · obtain ⟨lf, hlf, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
      exact .inr ⟨rfl, lf, hlf, rfl⟩
    · cases h

end

end Core.Specification.Analysis.WPPipeline
