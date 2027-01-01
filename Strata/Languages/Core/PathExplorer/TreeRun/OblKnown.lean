/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.TreeRun.MergeNames
public import Strata.Languages.Core.PathExplorer.RefSimCmd
import all Strata.Languages.Core.PathExplorer.TreeRun.Step
import all Strata.Languages.Core.PathExplorer.TreeRun.Names
import all Strata.Languages.Core.PathExplorer.TreeRun.Scope
import all Strata.Languages.Core.PathExplorer.TreeRun.Structured
import all Strata.Languages.Core.PathExplorer.TreeRun.MergeNames
import all Strata.Languages.Core.PathExplorer.RefSimCmd
import all Strata.Languages.Core.PathExplorer

/-! # The obligations a path follows mention only names it knows

Along a path of the path explorer (`--vcgen symexec`), the obligations recorded so far
(`OblKnown`) are `OblIn` and know only names the path knows: a structured step keeps this for
the obligations followed so far and the step's new ones (`structured_step_oblKnown`), and a merge
keeps it from either branch (`mergeBranches_oblKnown`), since the merged path knows what both
branches know. So the data of every followed obligation mentions only names the path knows
(`OblKnown.vars`), and two models that agree on those names match the obligations with events
alike (a private lemma of `PathExplorer/RefSimCmd`).
-/

namespace Core.SymExec

open Imperative Lambda

/-- Every obligation of `os` is `OblIn`, and the names it knows are names the path state `st`
    knows. -/
@[expose] public def OblKnown (pre : String) (B : NameSet) (st : PathState) (os : List Obl) :
    Prop :=
  ∀ o ∈ os, OblIn pre B o ∧ NameSubset (KnownNames B o.choices o.defs) (PathKnown B st)

/-- Suffixes of the choices and of the definitions know only names the whole lists know. -/
private theorem kn_suffix {B : NameSet} {chs chs' : List Choice} {defs defs' : List Def}
    (hc : chs <:+ chs') (hd : defs <:+ defs') :
    NameSubset (KnownNames B chs defs) (KnownNames B chs' defs') :=
  kn_deep (fun _ ⟨c, hcm, hce⟩ => ⟨c, hc.subset hcm, hce⟩) fun _ h => hd.subset h

/-- **A structured step keeps the followed obligations known.** From a configuration `CfgIn`
    the names a `PathIn` path state knows, at a seed at least its counter, every outcome of the
    step knows the names the obligations followed so far know, and the step's new obligations
    are `OblIn` and know only names the outcome knows. -/
public theorem structured_step_oblKnown {c : ExploreCfg} {F : Lambda.Factory CoreLParams}
    {B : NameSet} {fuel : Nat} {k : StmtConfig c} {st : PathState} {seed : Nat}
    {os : List Obl} (hseed : st.next ≤ seed) (hk : CfgIn c F (PathKnown B st) k)
    (hs : PathIn c.pre B st) (hos : OblKnown c.pre B st os) :
    ∀ o ∈ (structuredShape c).step fuel k c (stepInput (structuredShape c) k st seed),
      OblKnown c.pre B { o.2 with segment := [] } (os ++ o.2.segment.reverse) := by
  intro o ho
  obtain ⟨hP, -, hsub⟩ := structured_step_known (B := B) fuel k (stepInput _ k st seed) hk
    (hs.stepInput hseed (stepInput_types hk hs.types)) o ho
  intro ob hob
  rcases List.mem_append.1 hob with h | h
  · exact ⟨(hos ob h).1, fun x hx => hsub x ((hos ob h).2 x hx)⟩
  · have h := List.mem_reverse.1 h
    have hch : ob.choices <:+ o.2.choices :=
      ((structured_step_rel (R := ChSuf) fuel k _).1 o ho).1 (fun _ h => by cases h) ob h
    obtain ⟨new, h1, h2⟩ := (structured_step_rel (R := Grows) fuel k _).1 o ho
    have hnew : o.2.segment = new := by rw [h1]; exact List.append_nil _
    rw [hnew] at h
    have hdf : ob.defs <:+ o.2.defs := (h2.mem_ext ob h).2
    exact ⟨hP.segment ob (hnew ▸ h), kn_suffix hch hdf⟩

/-- **A merge keeps the followed obligations known**: obligations that know only names one
    branch knows know only names the merged path knows. -/
public theorem mergeBranches_oblKnown {scfg : ExploreCfg} {C σ : Type}
    {sh : ProcBodyShape scfg C} {pre : String} {B : NameSet} {j : Join} {n : Nat}
    {a b m : Entry C σ} {dn u n' : Nat} {os : List Obl}
    (h : mergeBranches sh j n a b = some (m, dn, u, n'))
    (hos : OblKnown pre B a.st os ∨ OblKnown pre B b.st os) : OblKnown pre B m.st os := by
  obtain ⟨hKA, hKB⟩ := mergeBranches_known (B := B) h
  intro o ho
  rcases hos with hos | hos
  · exact ⟨(hos o ho).1, fun x hx => hKA x ((hos o ho).2 x hx)⟩
  · exact ⟨(hos o ho).1, fun x hx => hKB x ((hos o ho).2 x hx)⟩

/-- The data of an `OblIn` obligation mentions only names it knows. -/
private theorem OblIn.vars {pre : String} {B : NameSet} {o : Obl} (h : OblIn pre B o) :
    ∀ p, OblVars o p → KnownNames B o.choices o.defs p := by
  intro p hp
  rcases hp with hp | ⟨q, hq, hp⟩ | ⟨d, hd, hp | hp⟩
  · exact (h.2.1 p hp).1
  · exact (h.1 q hq p hp).1
  · exact Or.inr (Or.inr ⟨d, hd, hp⟩)
  · obtain ⟨newer, older, he⟩ := List.append_of_mem hd
    refine kn_deep (fun _ h => h) (fun d' hd' => ?_) p ((h.2.2 newer d older he).1 p hp).1
    rw [he]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hd')

/-- The data of every followed obligation (`OblKnown`) mentions only names the path knows. -/
public theorem OblKnown.vars {pre : String} {B : NameSet} {st : PathState} {os : List Obl}
    (h : OblKnown pre B st os) : ∀ o ∈ os, ∀ p, OblVars o p → PathKnown B st p :=
  fun o ho p hp => (h o ho).2 p ((h o ho).1.vars p hp)

end Core.SymExec
