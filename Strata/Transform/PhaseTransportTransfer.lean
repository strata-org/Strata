/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.PhaseTransport
import all Strata.Transform.PassiveVCGenCoreProgram
import all Strata.Languages.Core.Statement
import all Strata.DL.Imperative.Cmd
import all Strata.DL.Imperative.Procedure
import all Strata.Util.ListMap

/-! # Transferring the precondition of the bracketed CFG contract triple between procedures

A pipeline phase between the procedure filter and the passive VC phase keeps the precondition
of the bracketed CFG contract triple (`Core.Transport.BracketPre`) of a procedure when it keeps
the names of its inputs and outputs, gives it clauses that read no more variables than the
clauses they replace (`Core.Transport.ClauseReadsLe`), and keeps the labels of a CFG body
(`Core.Transport.BracketPre.transfer`).

Key definitions: `Core.Transport.ClauseReadsLe`.

Key theorems: `Core.Transport.BracketPre.transfer`. -/

namespace Core
namespace Transport

open Imperative PassiveVC

public section

/-! ## Transferring `BracketPre` from one procedure to another -/

/-- The clause `c'` reads no more than the clause `c`: both are checked, or both are free, and
    every variable `c'` reads is one `c` reads. -/
@[expose] def ClauseReadsLe (c' c : String × Procedure.Check) : Prop :=
  c'.2.attr = c.2.attr ∧
    ∀ x ∈ HasFvars.getFvars (P := Expression) c'.2.expr,
      x ∈ HasFvars.getFvars (P := Expression) c.2.expr

/-- Clauses mapped one by one to clauses reading no more read pointwise no more. -/
theorem rel₂_map_of {f : String × Procedure.Check → String × Procedure.Check}
    {l : List (String × Procedure.Check)} (h : ∀ c ∈ l, ClauseReadsLe (f c) c) :
    List.Rel₂ ClauseReadsLe (l.map f) l := by
  induction l with
  | nil => exact .nil
  | cons c l ih =>
    exact .cons (h c List.mem_cons_self) (ih fun c hc => h c (List.mem_cons_of_mem _ hc))

/-- A `mapM` whose steps keep the first component of each pair keeps the first components. -/
theorem mapM_run_map_fst {σ α β γ : Type} (f : α × β → StateM σ (α × γ))
    (hf : ∀ x s, ((f x).run s).1.1 = x.1) :
    ∀ (l : List (α × β)) (s : σ), ((l.mapM f).run s).1.map Prod.fst = l.map Prod.fst
  | [], _ => rfl
  | x :: l, s => by
    have h1 := hf x s
    have h2 := mapM_run_map_fst f hf l
    simp only [List.mapM_cons, StateT.run, bind, StateT.bind, pure, StateT.pure] at h1 h2 ⊢
    generalize f x s = r at h1 ⊢
    obtain ⟨y, s1⟩ := r
    have h3 := h2 s1
    dsimp only at h1 ⊢
    generalize List.mapM f l s1 = r at h3 ⊢
    obtain ⟨ys, s2⟩ := r
    simp only [List.map_cons, ← h1, ← h3]

/-- Every list of clauses reads pointwise no more than itself. -/
theorem rel₂_refl (l : List (String × Procedure.Check)) : List.Rel₂ ClauseReadsLe l l := by
  induction l with
  | nil => exact .nil
  | cons c l ih => exact .cons ⟨rfl, fun _ h => h⟩ ih

/-- The variables the contract commands of a specification read are the free variables of its
    preconditions and of its checked postconditions. -/
private theorem contractReads_eq (s : Procedure.Spec) :
    (requiresAssumes s ++ ensuresCmds s).flatMap (HasVarsImp.readVars (P := Expression)) =
      (s.preconditions.toList ++ s.postconditions.toList.filter (·.2.attr = .Default)).flatMap
        fun c => HasFvars.getFvars (P := Expression) c.2.expr := by
  simp only [requiresAssumes, ensuresCmds, Check.assumes, Check.asserts, List.flatMap_append,
    List.flatMap_map]
  congr 1
  refine congrArg List.flatten (List.map_congr_left fun c hc => ?_)
  have hd : c.2.attr = .Default := by simpa using (List.mem_filter.1 hc).2
  rw [hd]
  rfl

/-- Headers with the same input and output names have the same bracketing names. -/
private theorem declNames_congr {h h' : Procedure.Header} (hi : h'.inputs.keys = h.inputs.keys)
    (ho : h'.outputs.keys = h.outputs.keys) :
    (headerTypeDecls h' ++ oldSnapshotDecls h').flatMap
        (HasVarsImp.definedVars (P := Expression) · false) =
      (headerTypeDecls h ++ oldSnapshotDecls h).flatMap
        (HasVarsImp.definedVars (P := Expression) · false) := by
  have key : ∀ (I O I' O' : List (CoreIdent × Lambda.LMonoTy)), I'.map Prod.fst = I.map Prod.fst →
      O'.map Prod.fst = O.map Prod.fst →
      (I' ++ O'.filter fun x => !(I'.map Prod.fst).contains x.1).map Prod.fst ++
          (I'.filter fun x => (O'.map Prod.fst).contains x.1).map (CoreIdent.mkOld ·.1.name) =
        (I ++ O.filter fun x => !(I.map Prod.fst).contains x.1).map Prod.fst ++
          (I.filter fun x => (O.map Prod.fst).contains x.1).map (CoreIdent.mkOld ·.1.name) := by
    intro I O I' O' hI hO
    have hf : ∀ (l : List (CoreIdent × Lambda.LMonoTy)) (P : CoreIdent → Bool),
        (l.filter fun x => P x.1).map Prod.fst = (l.map Prod.fst).filter P :=
      fun l P => by rw [List.filter_map]; rfl
    have hg : ∀ (l : List (CoreIdent × Lambda.LMonoTy)) (P : CoreIdent → Bool),
        (l.filter fun x => P x.1).map (CoreIdent.mkOld ·.1.name) =
          ((l.map Prod.fst).filter P).map (CoreIdent.mkOld ·.name) :=
      fun l P => by rw [← hf, List.map_map]; rfl
    rw [hI, hO, List.map_append, List.map_append, hf O' fun i => !(I.map Prod.fst).contains i,
      hf O fun i => !(I.map Prod.fst).contains i, hg I' fun i => (O.map Prod.fst).contains i,
      hg I fun i => (O.map Prod.fst).contains i, hI, hO]
  rw [ListMap.keys_eq_map_fst, ListMap.keys_eq_map_fst] at hi ho
  rw [declNames_eq, declNames_eq]
  unfold Procedure.Header.getOutputOnlyParams Procedure.Header.getInoutParams getInoutParams
  simp only [ListMap.keys_eq_map_fst]
  exact key _ _ _ _ hi ho

/-- Pointwise less-reading clauses read no more variables. -/
private theorem reads_le {l' l : List (String × Procedure.Check)}
    (h : List.Rel₂ ClauseReadsLe l' l) {x : Expression.Ident}
    (hx : x ∈ l'.flatMap fun c => HasFvars.getFvars (P := Expression) c.2.expr) :
    x ∈ l.flatMap fun c => HasFvars.getFvars (P := Expression) c.2.expr := by
  induction h with
  | nil => exact hx
  | cons hab _ ih =>
    rcases List.mem_append.1 (List.flatMap_cons ▸ hx) with hx | hx
    · exact List.flatMap_cons ▸ List.mem_append_left _ (hab.2 x hx)
    · exact List.flatMap_cons ▸ List.mem_append_right _ (ih hx)

/-- Pointwise less-reading clauses stay so once the free ones are dropped. -/
private theorem rel₂_filter {l' l : List (String × Procedure.Check)}
    (h : List.Rel₂ ClauseReadsLe l' l) :
    List.Rel₂ ClauseReadsLe (l'.filter (·.2.attr = .Default)) (l.filter (·.2.attr = .Default)) := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih =>
    simp only [List.filter_cons, hab.1]
    split
    · exact .cons hab ih
    · exact ih

/-- **`BracketPre` passes to a procedure with the same parameter names, a contract reading no
    more and the same CFG labels**: `q` has the input and output names of `p`, each of its
    preconditions and postconditions reads no more than the corresponding one of `p`
    (`ClauseReadsLe`), and a CFG body of `q` has the labels of a CFG body of `p`. -/
theorem BracketPre.transfer {p q : Procedure} (hp : BracketPre p)
    (hi : q.header.inputs.keys = p.header.inputs.keys)
    (ho : q.header.outputs.keys = p.header.outputs.keys)
    (hpre : List.Rel₂ ClauseReadsLe q.spec.preconditions.toList p.spec.preconditions.toList)
    (hpost : List.Rel₂ ClauseReadsLe q.spec.postconditions.toList p.spec.postconditions.toList)
    (hl : ∀ g opq, q.body = .cfg g opq → ∃ g' opq', p.body = .cfg g' opq' ∧ g.labels = g'.labels) :
    BracketPre q := by
  obtain ⟨hn, hr, hlab⟩ := hp
  rw [BracketPre, declNames_congr hi ho, contractReads_eq]
  refine ⟨hn, fun x hx => hr x ?_, fun g opq hg => ?_⟩
  · rw [contractReads_eq, List.flatMap_append]
    rw [List.flatMap_append] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact List.mem_append_left _ (reads_le hpre hx)
    · exact List.mem_append_right _ (reads_le (rel₂_filter hpost) hx)
  · obtain ⟨g', opq', hg', he⟩ := hl g opq hg
    exact he ▸ hlab g' opq' hg'

end -- public section

end Transport
end Core
