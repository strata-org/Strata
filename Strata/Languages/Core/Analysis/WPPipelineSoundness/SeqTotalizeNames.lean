/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeInv
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeDenote
import Strata.Languages.Core.Analysis.WPPipelineSoundness.InternalNamesSubset
import all Strata.Languages.Core.NameSets
import all Strata.Transform.SeqTotalize
import all Strata.DL.Util.Func

/-! # The internal names of the totalized program

Totalization renames the checked sequence operations to their total twins, which are not
internal names, and keeps every other name, so a program without CFG bodies gains no internal
name by totalization (`internalNames_totDecls`).

## Key theorems

- `exprs_totFn`: the expressions of a totalized function are the function's, totalized.
- `internalNames_totDecls`: every internal name of the totalized program is one of the
  program's.
-/

public section

namespace Core.Specification.Analysis.WPPipeline

open Core Imperative Lambda Core.SeqTotalize

/-- The expressions of a totalized function are the function's, totalized. -/
theorem exprs_totFn (f : Function) : (totFn f).exprs = f.exprs.map totalize := by
  cases hb : f.body <;> cases hm : f.measure <;>
    simp [Strata.DL.Util.Func.exprs, totFn, hb, hm]

/-- The total twins are not internal names. -/
private theorem twin_not_internal {n t : String} (h : twin? n = some t) :
    Strata.Name.isInternal t = Bool.false := by
  unfold twin? at h
  split at h <;> cases h <;>
  · rw [Bool.eq_false_iff]
    intro hi
    unfold Strata.Name.isInternal Strata.Name.internalMarker at hi
    rw [String.startsWith_string_iff] at hi
    simp at hi

open Program.InternalNames in
/-- **Totalizing an expression adds no internal name**: it renames operators to total twins,
    which are not internal names. -/
private theorem exprNames_tot :
    ∀ (e : Expression.Expr) (x : String), x ∈ exprNames (tot e) → x ∈ exprNames e
  | .const .., _, h | .bvar .., _, h | .fvar .., _, h => h
  | .op m o ty, x, h => by
    simp only [tot] at h
    split at h
    · rename_i t ht
      rw [exprNames, optTy_unionLike ty (add {} t) x, mem_add] at h
      rw [exprNames, optTy_unionLike ty (add {} o.name) x, mem_add]
      rcases h with (h | ⟨rfl, hi⟩) | h
      · exact absurd h (Std.HashSet.not_mem_empty)
      · exact nomatch (twin_not_internal ht).symm.trans hi
      · exact .inr h
    · exact h
  | .abs _ _ _ e, x, h => by
    simp only [tot, exprNames, mem_union'] at h ⊢
    exact h.imp_right (exprNames_tot e x)
  | .quant _ _ _ _ tr e, x, h => by
    simp only [tot, exprNames, mem_union'] at h ⊢
    exact h.imp (Or.imp_right (exprNames_tot tr x)) (exprNames_tot e x)
  | .app _ f a, x, h => by
    simp only [tot, exprNames, mem_union'] at h ⊢
    exact h.imp (exprNames_tot f x) (exprNames_tot a x)
  | .ite _ c t e, x, h => by
    simp only [tot, exprNames, mem_union'] at h ⊢
    exact h.imp (Or.imp (exprNames_tot c x) (exprNames_tot t x)) (exprNames_tot e x)
  | .eq _ a b, x, h => by
    simp only [tot, exprNames, mem_union'] at h ⊢
    exact h.imp (exprNames_tot a x) (exprNames_tot b x)

/-- **Totalizing an expression adds no internal name**, for the totalization the pipeline
    runs (`totalize`). -/
private theorem exprNames_totalize (e : Expression.Expr) (x : String)
    (h : x ∈ Program.InternalNames.exprNames (totalize e)) :
    x ∈ Program.InternalNames.exprNames e :=
  exprNames_tot e x (totalize_eq e ▸ h)

open Program.InternalNames in
/-- **The internal names collected from a totalized function are among those collected from
    the function.** -/
private theorem function_totFn_le (f : Function) : Le (function · (totFn f)) (function · f) :=
  .congr (fun _ => rfl) (fun _ => rfl)
    (Le.comp (exprs_unionLike (totFn f).exprs) (exprs_unionLike f.exprs)
      (Le.refl fun acc => addAll (monoTy (signature (addAll (add acc f.name.name) f.typeArgs)
        f.inputs) f.output) f.lemmas)
      (by rw [exprs_totFn]; exact exprs_le exprNames_totalize f.exprs))

open Program.InternalNames in
/-- **Totalizing a declaration without CFG body adds no internal name.** -/
private theorem decl_totDecl_le : ∀ d : Decl,
    (∀ q md, d = .proc q md → ∀ g o, q.body ≠ .cfg g o) → Le (decl · (totDecl d)) (decl · d)
  | .type .., _ => fun _ h => h
  | .proc q md, hc => fun x hx => by
    change x ∈ procedure (addAll {} []) (totProc q) at hx
    rw [totProc_eq (hc q md rfl)] at hx
    exact Le.comp (procedure_unionLike _) (procedure_unionLike q) (Le.refl (addAll · []))
      (procedure_le exprNames_totalize q) x hx
  | .func f _, _ => fun x hx => by
    change x ∈ function (addAll {} [f.name.name]) (totFn f) at hx
    exact Le.comp (function_unionLike (totFn f)) (function_unionLike f)
      (Le.refl (addAll · [f.name.name])) (function_totFn_le f) x hx
  | .recFuncBlock fs md, _ => fun x hx => by
    have e : (fs.map totFn).map (·.name) = fs.map (·.name) := by rw [List.map_map]; rfl
    change x ∈ (fs.map totFn).foldl function
      (addAll {} (((fs.map totFn).map (·.name)).map (·.name))) at hx
    rw [e] at hx
    exact Le.comp (UnionLike.foldl function_unionLike _) (UnionLike.foldl function_unionLike _)
      (Le.refl (addAll · ((fs.map (·.name)).map (·.name))))
      (Le.foldl_map function_unionLike fs fun f _ => function_totFn_le f) x hx
  | .ax a _, _ => fun x hx => by
    change x ∈ expr (add (addAll {} []) a.name) (totalize a.e) at hx
    exact Le.comp (expr_unionLike (totalize a.e)) (expr_unionLike a.e)
      (Le.refl fun acc => add (addAll acc []) a.name) (expr_le exprNames_totalize a.e) x hx
  | .lemma l _, _ => fun x hx => by
    change x ∈ expr (addAll (add (addAll {} []) l.name) l.typeArgs) (totalize l.e) at hx
    exact Le.comp (expr_unionLike (totalize l.e)) (expr_unionLike l.e)
      (Le.refl fun acc => addAll (add (addAll acc []) l.name) l.typeArgs)
      (expr_le exprNames_totalize l.e) x hx
  | .distinct n es _, _ => fun x hx => by
    change x ∈ exprs (add (addAll {} []) n.name) (es.map totalize) at hx
    exact Le.comp (exprs_unionLike (es.map totalize)) (exprs_unionLike es)
      (Le.refl fun acc => add (addAll acc []) n.name) (exprs_le exprNames_totalize es) x hx

/-- **Totalizing a program without CFG bodies adds no internal name**: every internal name of the
    totalized program is one of the program's. -/
theorem internalNames_totDecls {p : Program}
    (hc : ∀ q md, Decl.proc q md ∈ p.decls → ∀ g o, q.body ≠ .cfg g o) (x : String)
    (hx : x ∈ ({ p with decls := p.decls.map totDecl } : Program).internalNames) :
    x ∈ p.internalNames := by
  obtain ⟨hi, d', hd', hx⟩ := (Program.mem_internalNames _ x).1 hx
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
  exact (Program.mem_internalNames p x).2
    ⟨hi, d, hd, decl_totDecl_le d (fun q md he => hc q md (he ▸ hd)) x hx⟩

end Core.Specification.Analysis.WPPipeline

end
