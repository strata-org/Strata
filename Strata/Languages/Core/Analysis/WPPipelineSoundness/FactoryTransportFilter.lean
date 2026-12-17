/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.NamesAvoid

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.FactoryTransport
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.ProgramPredicates
public import Strata.Languages.Core.Analysis.WPPipelineSoundness
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.FactorySwap
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.FactoryRestrict
public import Strata.DL.Lambda.LExprEval
public import Strata.DL.Lambda.LExprWF
public import Strata.DL.Lambda.FactoryWF
public import Strata.DL.Imperative.BigStep.Sem
public import Strata.Transform.DeadDefElimProps
public import Strata.DL.Imperative.BigStep.Adequacy
public import Strata.Languages.Core.StmtExtendCallBridgeProps
public import Strata.Transform.CoreTransformProps
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import Strata.DL.Lambda.LExprCtorsInProps
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Imperative.CmdSemantics
import Strata.Languages.Core.ProgramProps
import all Strata.Transform.CoreTransform
import all Strata.Languages.Core.Program

/-! # Declarations the expanding models read

The declarations that add to the runtime factory (`addsToRuntime`) determine the runtime factory
and the declared datatype and function names. So two declaration lists whose procedures line up
(`ProcsAligned`), as a rewrite of procedure bodies gives (`procsAligned_of_eraseBody`), have the
same expanding models at their procedures (`ProcModelsExpand.of_aligned`).

Key definitions: `addsToRuntime`, `ProcsAligned`.
Key theorems: `ProcModelsExpand.of_aligned`, `procsAligned_of_eraseBody`. -/

public section

namespace Core.Specification.Analysis.WPPipeline.LoopElim

open Core Imperative Lambda

/-- Does the declaration add functions to a runtime factory (`Decl.addToRuntimeFactory`): is it
    a function, a recursive block or a datatype block? -/
@[expose] def addsToRuntime : Decl → Bool
  | .func .. | .recFuncBlock .. | .type (.data _) _ => true
  | _ => false

/-- A fold over a filter's kept elements is the fold over all when dropped ones are no-ops. -/
private theorem foldl_filter_of_skip {α β : Type} (g : β → α → β) (f : α → Bool)
    (hg : ∀ b a, f a = Bool.false → g b a = b) :
    ∀ (ds : List α) (b : β), (ds.filter f).foldl g b = ds.foldl g b
  | [], _ => rfl
  | d :: ds, b => by
    cases h : f d <;> simp [h, hg, foldl_filter_of_skip g f hg ds]

/-- A `flatMap` over a filter's kept elements is that over all when dropped ones map to `[]`. -/
private theorem flatMap_filter_of_nil {α β : Type} (g : α → List β) (f : α → Bool)
    (hg : ∀ a, f a = Bool.false → g a = []) : ∀ ds : List α, (ds.filter f).flatMap g = ds.flatMap g
  | [] => rfl
  | d :: ds => by
    cases h : f d <;> simp [h, hg, flatMap_filter_of_nil g f hg ds]

/-- The declarations that add functions to a runtime factory give it all the functions. -/
private theorem runtimeFactoryOf_filter_adds (base : Lambda.Factory CoreLParams) (ds : List Decl) :
    runtimeFactoryOf base (ds.filter addsToRuntime) = runtimeFactoryOf base ds :=
  foldl_filter_of_skip _ _ (fun F d h => by
    rcases d with ⟨_ | _ | _, _⟩ | _ | _ | _ | _ | _ | _ <;>
      first | rfl | simp [addsToRuntime] at h) ds base

/-- The declarations that add functions to a runtime factory declare all the datatypes. -/
private theorem declsDatatypeNames_filter_adds (ds : List Decl) :
    declsDatatypeNames (ds.filter addsToRuntime) = declsDatatypeNames ds :=
  flatMap_filter_of_nil _ _ (fun d h => by
    rcases d with ⟨_ | _ | _, _⟩ | _ | _ | _ | _ | _ | _ <;>
      first | rfl | simp [addsToRuntime] at h) ds

/-- The declarations that add functions to a runtime factory name all the functions. -/
private theorem declsFuncNames_filter_adds (ds : List Decl) :
    declsFuncNames (ds.filter addsToRuntime) = declsFuncNames ds :=
  congrArg (List.map _) (flatMap_filter_of_nil _ _ (fun d h => by
    rcases d with ⟨_ | _ | _, _⟩ | _ | _ | _ | _ | _ | _ <;>
      first | rfl | simp [addsToRuntime] at h) ds)

/-- **Declaration lists whose procedures line up**: the second replaces each declaration of the
    first that is no procedure by one that is no procedure and adds the same functions to a
    runtime factory (the same declaration, when it adds any or is an axiom),
    drops procedures of the first, or
    replaces a procedure of the first by a procedure. -/
inductive ProcsAligned : List Decl → List Decl → Prop
  | nil : ProcsAligned [] []
  | other {d d' ds ds'} : (∀ q md, d' ≠ Decl.proc q md) → addsToRuntime d' = addsToRuntime d →
      (addsToRuntime d = Bool.true → d' = d) → (∀ a md, d = Decl.ax a md → d' = d) →
      ProcsAligned ds ds' → ProcsAligned (d :: ds) (d' :: ds')
  | drop {q md ds ds'} : ProcsAligned ds ds' → ProcsAligned (Decl.proc q md :: ds) ds'
  | proc {q md q' md' ds ds'} : ProcsAligned ds ds' →
      ProcsAligned (Decl.proc q md :: ds) (Decl.proc q' md' :: ds')

/-- Lined-up declaration lists stay lined up past a declaration both keep. -/
private theorem ProcsAligned.keep {ds ds' : List Decl} (h : ProcsAligned ds ds') (d : Decl) :
    ProcsAligned (d :: ds) (d :: ds') := by
  rcases Classical.em (∃ q md, d = Decl.proc q md) with ⟨q, md, rfl⟩ | hd
  · exact .proc h
  · exact .other (fun q md he => hd ⟨q, md, he⟩) rfl (fun _ => rfl) (fun _ _ _ => rfl) h

/-- Lined-up declaration lists have the same declarations that add functions, and every
    procedure of the second sits at a procedure of the first with the same such declarations
    before it and after it. -/
private theorem ProcsAligned.adds {ds ds' : List Decl} (h : ProcsAligned ds ds') :
    ds'.filter addsToRuntime = ds.filter addsToRuntime ∧
    ∀ i q md, ds'[i]? = some (Decl.proc q md) → ∃ j q' md', ds[j]? = some (Decl.proc q' md') ∧
      (ds'.take i).filter addsToRuntime = (ds.take j).filter addsToRuntime ∧
      (ds'.drop i).filter addsToRuntime = (ds.drop j).filter addsToRuntime := by
  induction h with
  | nil => exact ⟨rfl, fun _ _ _ h => nomatch h⟩
  | @other d d' _ _ hne hf hk _ _ ih =>
    have hc : ∀ l l' : List Decl, l'.filter addsToRuntime = l.filter addsToRuntime →
        (d' :: l').filter addsToRuntime = (d :: l).filter addsToRuntime := fun l l' he => by
      cases ha : addsToRuntime d <;> simp [hf, ha, he, hk]
    refine ⟨hc _ _ ih.1, ?_⟩
    rintro (_ | i) q md hi
    · exact absurd (Option.some.inj hi) (hne q md)
    · obtain ⟨j, q', md', hj, ht, hd⟩ := ih.2 i q md hi
      exact ⟨j + 1, q', md', hj, hc _ _ ht, hd⟩
  | drop _ ih => exact ⟨ih.1, fun i q md hi => (ih.2 i q md hi).elim fun j h => ⟨j + 1, h⟩⟩
  | proc _ ih =>
    refine ⟨ih.1, fun i q md hi => ?_⟩
    rcases i with _ | i
    · exact ⟨0, _, _, rfl, rfl, ih.1⟩
    · exact (ih.2 i q md hi).elim fun j h => ⟨j + 1, h⟩

/-- **Every procedure of the second of lined-up declaration lists sits at a procedure of the
    first** with the same declarations that add functions before it and after it, and with every
    axiom before it in the first also before it in the second. -/
private theorem ProcsAligned.addsAx {ds ds' : List Decl} (h : ProcsAligned ds ds') :
    ∀ i q md, ds'[i]? = some (Decl.proc q md) → ∃ j q' md', ds[j]? = some (Decl.proc q' md') ∧
      (ds'.take i).filter addsToRuntime = (ds.take j).filter addsToRuntime ∧
      (ds'.drop i).filter addsToRuntime = (ds.drop j).filter addsToRuntime ∧
      ∀ a amd, Decl.ax a amd ∈ ds.take j → Decl.ax a amd ∈ ds'.take i := by
  induction h with
  | nil => exact fun _ _ _ h => nomatch h
  | @other d d' _ _ hne hf hk hax _ ih =>
    have hc : ∀ l l' : List Decl, l'.filter addsToRuntime = l.filter addsToRuntime →
        (d' :: l').filter addsToRuntime = (d :: l).filter addsToRuntime := fun l l' he => by
      cases ha : addsToRuntime d <;> simp [hf, ha, he, hk]
    rintro (_ | i) q md hi
    · exact absurd (Option.some.inj hi) (hne q md)
    · obtain ⟨j, q', md', hj, ht, hd, hx⟩ := ih i q md hi
      exact ⟨j + 1, q', md', hj, hc _ _ ht, hd, fun a amd hm => (List.mem_cons.1 hm).elim
        (fun hm => hax a amd hm.symm ▸ hm ▸ List.mem_cons_self ..)
        fun hm => List.mem_cons_of_mem _ (hx a amd hm)⟩
  | drop _ ih =>
    intro i q md hi
    obtain ⟨j, q', md', hj, ht, hd, hx⟩ := ih i q md hi
    exact ⟨j + 1, q', md', hj, ht, hd, fun a amd hm =>
      hx a amd ((List.mem_cons.1 hm).resolve_left nofun)⟩
  | proc ha ih =>
    rintro (_ | i) q md hi
    · exact ⟨0, _, _, rfl, rfl, ha.adds.1, nofun⟩
    · obtain ⟨j, q', md', hj, ht, hd, hx⟩ := ih i q md hi
      exact ⟨j + 1, q', md', hj, ht, hd, fun a amd hm =>
        List.mem_cons_of_mem _ (hx a amd ((List.mem_cons.1 hm).resolve_left nofun))⟩

/-- **Lined-up programs keep the expanding models at the procedures** (`ProcModelsExpand`):
    every procedure of the second sits at a procedure of the first with the same declarations
    that add functions before it and after it, and those determine the expansion. -/
theorem ProcModelsExpand.of_aligned {base : Lambda.Factory CoreLParams} {p p' : Program}
    (ha : ProcsAligned p.decls p'.decls) (h : ProcModelsExpand base p) :
    ProcModelsExpand base p' := by
  intro i qp md hi M hM hS hC hR ⟨σ, hA⟩
  obtain ⟨j, q, md', hj, ht, hd, hx⟩ := ha.addsAx i qp md hi
  obtain ⟨M', hM', hS', hC', hR', hX⟩ := h j q md' hj M (by
    rw [hM, ← runtimeFactoryOf_filter_adds, ht, runtimeFactoryOf_filter_adds]) hS hC hR
    ⟨σ, fun a amd hm => hA a amd (hx a amd hm)⟩
  refine ⟨M', by rw [hM', ← runtimeFactoryOf_filter_adds, ← ha.adds.1,
    runtimeFactoryOf_filter_adds], hS', hC', hR', ?_⟩
  simp only [declsFuncNames_eq_funcNames] at hX ⊢
  rwa [← declsDatatypeNames_filter_adds, ← declsFuncNames_filter_adds, hd,
    declsDatatypeNames_filter_adds, declsFuncNames_filter_adds]

/-- A rewrite of procedure bodies lines up the procedures (`ProcsAligned`). -/
theorem procsAligned_of_eraseBody :
    ∀ {ds ds' : List Decl}, ds.map eraseBody = ds'.map eraseBody → ProcsAligned ds ds'
  | [], [], _ => .nil
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | d :: ds, d' :: ds', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have ih := procsAligned_of_eraseBody h.2
    rcases Classical.em (∃ q md, d = .proc q md) with ⟨q, md, rfl⟩ | hp
    · cases d' <;> simp only [eraseBody, reduceCtorEq, false_and] at h
      exact .proc ih
    · have hd : eraseBody d = d := by cases d <;> first | rfl | exact absurd ⟨_, _, rfl⟩ hp
      have h1 : d = eraseBody d' := hd ▸ h.1
      cases d' with
      | proc q md => exact absurd ⟨_, _, h1⟩ hp
      | _ => obtain rfl := h1; exact ih.keep _

end Core.Specification.Analysis.WPPipeline.LoopElim

end -- public section
