/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Util.ExceptProps
import Strata.Transform.CoreTransformProps
public import Strata.Languages.Core.PipelinePhaseUnits
public import Strata.Languages.Core.PipelineUnitChainProps
public import Strata.Languages.Core.PipelinePhaseProps
public import Strata.Transform.CallElim
public import Strata.Transform.CoreTypeCheck
import all Strata.Transform.CoreTypeCheckBody
public import Strata.Transform.TerminationCheckPhase
import all Strata.Languages.Core.PipelineUnitChain
import all Strata.DL.Imperative.Procedure
import all Strata.Languages.Core.PipelinePhase
import all Strata.Transform.TerminationCheck
import all Strata.Transform.TerminationCheckPhase
import all Strata.Transform.NondetElim
import all Strata.Languages.Core.NameSets
import Strata.Languages.Core.NameSetsProps
import all Strata.Transform.FilterProcedures
import all Strata.Transform.CoreTransform
import all Strata.Transform.CallElim
public import Strata.Transform.CallElimPhase
public import Strata.Transform.DesugarAsserts
import all Strata.Transform.DesugarAsserts
import all Strata.Transform.CallElimPhase
public import Strata.Transform.CFGLoopElim
import all Strata.Transform.CFGLoopElim
public import Strata.Transform.SeqTotalize
public import Strata.Transform.PrecondElim
import Strata.Transform.PrecondElimProps
import all Strata.Transform.PrecondElim
import all Strata.Transform.SeqTotalize
import all Strata.Languages.Core.Counterexample.Model
import all Strata.Languages.Core.Counterexample.ModelToValuation
import all Strata.Languages.Core.Counterexample.ValuationToRun
import Strata.DL.Imperative.Counterexample.Tactics
import all Strata.Languages.Core.Program
import all Strata.Transform.CoreTypeCheck
import all Strata.Languages.Core.ProgramType
import all Strata.Languages.Core.ProcedureType
import all Strata.Languages.Core.TypeSkolem
import all Strata.Languages.Core.Procedure
import all Init.Util
import Strata.Languages.Core.ProcedureTypeProps
import Strata.Util.Tactics
import Strata.Languages.Core.ProgramProps

/-! # Phases act procedure by procedure

The program-level transform of several phases maps the body (`Program.bodyOf`) and the
unit (`Program.unitBodyOf`, the contract-wrapped body) of a procedure by a fixed map, so a
back-link stated at that map applies at the procedure's units.  Each result is about a
successful run of the phase (`PipelinePhase.Produces`).

Key theorems:

* `termCheckPhase_bodyOf`, `termCheckPhase_unitBodyOf` — `termCheck` leaves the body and
  the unit of every procedure unchanged (it adds lemmas, not procedures);
* `nondetElimPhase_bodyOf`, `nondetElimPhase_unitBodyOf` — `nondetElim` maps every body and
  every unit by `Block.nondetElim`;
* `filterProceduresPhase_bodyOf`, `filterProceduresPhase_unitBodyOf` — `filterProcedures`
  keeps the body and the unit of every procedure it keeps;
* `assertFactPhase_output` — an `assertFactPhase` returns its input program;
* `filterProceduresPhase_filter_unique` — a filter keeps every procedure of a name it keeps,
  when the input's names are unique (`Program.ProcNamesUnique`);
* `termCheckPhase_unitNamed` — `termCheck` leaves the unit of every input procedure
  unchanged;
* `nondetElimPhase_hasProc`, `nondetElimPhase_unitNamed` — `nondetElim` keeps the
  procedure names and maps each unit by `Block.nondetElim`;
* `typeCheckPhase_procNamesUnique`, `eraseAscriptionsPhase_procNamesUnique`,
  `filterProceduresPhase_procNamesUnique`,
  `cfgLoopElimPhase_procNamesUnique`, `callElimPhase_procNamesUnique`,
  `termCheckPhase_procNamesUnique`, `precondElimPhase_procNamesUnique`,
  `seqTotalizePhase_procNamesUnique` — these phases keep unique procedure names unique;
* `filterProceduresPhase_keepsRecBlocks`, `assertFactPhase_keepsRecBlocks`,
  `cfgLoopElimPhase_keepsRecBlocks`, `callElimPhase_keepsRecBlocks` — these phases output only
  recursive blocks of their input (`PipelinePhase.KeepsRecBlocks`), and so do phases run one
  after the other that do (`PhasesProduce.recBlocksFrom`);
* `eraseAscriptionsPhase_recBlocksErasedFrom` — each recursive block the ascription-erasing
  phase outputs is one of its input, its members' ascriptions possibly erased;
* `typeCheckPhase_decls` — the type-checking phase returns the declarations `Core.typeCheck`
  returns;
* `termCheckPhase_of_post` — what every run of `termCheck` gives holds of what the
  termination-check phase produces;
* `typeCheckPhase_noCFGBodies` — `typeCheck` keeps a program free of CFG bodies
  (`ProgramFact.noCFGBodies`). -/

namespace Core

open Imperative Transform
open Decl Program Block TermCheck

public section

/-! ## Bodies depend only on the procedures of their name -/

/-- Two programs with the same procedures named `n`, in the same order, have the same body
    of `n` (`Program.bodyOf`). -/
private theorem Program.bodyOf_eq_of_filter {p p' : Program} {n : String}
    (h : p'.decls.filter (Decl.isProcNamed n) = p.decls.filter (Decl.isProcNamed n)) :
    p'.bodyOf n = p.bodyOf n := by
  have hfs := List.findSome?_filter (bodyNamed n) (isProcNamed n)
    (fun x h => by cases x <;> grind [isProcNamed, bodyNamed])
  rw [bodyOf, bodyOf, ← hfs, h, hfs]

/-- Two programs with the same procedures named `n`, in the same order, have the same unit
    of `n` (`Program.unitBodyOf`). -/
private theorem Program.unitBodyOf_eq_of_filter {p p' : Program} {n : String}
    (h : p'.decls.filter (Decl.isProcNamed n) = p.decls.filter (Decl.isProcNamed n)) :
    p'.unitBodyOf n = p.unitBodyOf n := by
  have hfs := List.findSome?_filter (unitNamed n) (isProcNamed n)
    (fun x h => by cases x <;> grind [isProcNamed, unitNamed])
  rw [unitBodyOf, unitBodyOf, ← hfs, h, hfs]

/-! ## `termCheck` -/

/-- Filtering by `Decl.isProc` and then by `Decl.isProcNamed n` is filtering by
    `Decl.isProcNamed n`. -/
private theorem filter_isProc_isProcNamed (n : String) (l : List Decl) :
    (l.filter Decl.isProc).filter (Decl.isProcNamed n) = l.filter (Decl.isProcNamed n) := by
  rw [List.filter_filter]
  congr 1
  funext d
  cases d <;> simp [Decl.isProcNamed, Decl.isProc, Decl.kind]

/-- A successful run of `termCheck` returns declarations with the same procedures named `n`,
    in the same order, as its input (from `termCheck_post`). -/
private theorem termCheck_filter (p : Program) {tyTaken : Std.HashSet String} {n : String} :
    Post (TermCheck.termCheck p tyTaken)
      (fun r => r.2.decls.filter (Decl.isProcNamed n) = p.decls.filter (Decl.isProcNamed n)) :=
  (termCheck_post p tyTaken).mono fun _ h => by
    rw [← filter_isProc_isProcNamed, h.1, filter_isProc_isProcNamed]

/-- **`termCheck` leaves every procedure unchanged**: for every name `n`, the body of `n`
    after a successful run is the body before. -/
private theorem termCheck_bodyOf_ok (p : Program) {tyTaken : Std.HashSet String} {n : String} :
    Post (TermCheck.termCheck p tyTaken) (fun r => r.2.bodyOf n = p.bodyOf n) :=
  (termCheck_filter p).mono fun _ h => Program.bodyOf_eq_of_filter h

/-- For every name `n`, the unit of `n` (its contract-wrapped body) after a successful run
    of `termCheck` is the unit before. -/
private theorem termCheck_unitBodyOf_ok (p : Program) {tyTaken : Std.HashSet String} {n : String} :
    Post (TermCheck.termCheck p tyTaken) (fun r => r.2.unitBodyOf n = p.unitBodyOf n) :=
  (termCheck_filter p).mono fun _ h => Program.unitBodyOf_eq_of_filter h

/-! ## `nondetElim` -/

/-- If `ys` is related to `xs` elementwise by `R`, and `R x y` makes `g y` the image of
    `g x` under `k`, the first `some` result of `g` over `ys` is the image under `k` of the
    first over `xs`. -/
private theorem findSome?_forall₂_map {α γ : Type} {R : α → α → Prop} (g : α → Option γ) (k : γ → γ)
    (hR : ∀ x y, R x y → g y = (g x).map k) :
    ∀ {xs ys : List α}, List.Rel₂ R xs ys → ys.findSome? g = (xs.findSome? g).map k
  := fun h => by induction h <;> grind

/-- If every successful `f x` is related to `x` by `R` on its first component, a
    successful `xs.mapM f` is related to `xs` elementwise on the first components. -/
private theorem mapM_ok_listRel {α β ε : Type} {f : α → Except ε (α × β)} {R : α → α → Prop}
    (hf : ∀ x y, f x = .ok y → R x y.1) :
    ∀ {xs : List α} {ys}, xs.mapM f = .ok ys → List.Rel₂ R xs (ys.map Prod.fst) :=
  fun h => (mapM_except_rel₂ _ _ _ h).map_right Prod.fst hf

/-- A successful run of `nondetElim` returns the first components of a successful
    `nondetElimDecl` over the declarations. -/
private theorem nondetElim_ok {p : Program} {start : Nat} {gb : String} {Q : Program → Prop}
    (h : ∀ ys, p.decls.mapM (NondetElim.nondetElimDecl start gb) = .ok ys →
      Q { decls := ys.map Prod.fst }) :
    Post (NondetElim.nondetElim p start gb) (fun r => Q r.2) := fun s r s' hrun => by
  cases hmap : p.decls.mapM (NondetElim.nondetElimDecl start gb) with
  | error => simp only [NondetElim.nondetElim, hmap, liftExcept] at hrun; cases hrun
  | ok ys =>
    simp only [NondetElim.nondetElim, hmap, liftExcept] at hrun
    cases hrun
    exact h ys hmap

/-- **`nondetElim` maps every body by `Block.nondetElim`**: after a successful run, the body
    of every procedure name is `Block.nondetElim` of its body before. -/
private theorem nondetElim_bodyOf_ok (p : Program) (start : Nat) (gb : String) :
    Post (NondetElim.nondetElim p start gb)
      (fun r => ∀ n, r.2.bodyOf n = Block.nondetElim (p.bodyOf n) start gb) := by
  refine nondetElim_ok (Q := fun q => ∀ n, q.bodyOf n = Block.nondetElim (p.bodyOf n) start gb)
    fun ys hys n => ?_
  have hrel := mapM_ok_listRel (R := fun d a => ∀ n, Decl.bodyNamed n a =
    (Decl.bodyNamed n d).map (Block.nondetElim · start gb)) (fun d y hy => ?_) hys
  · simp only [Program.bodyOf]
    rw [findSome?_forall₂_map _ _ (fun x y h => h n) hrel]
    cases (p.decls.findSome? _) <;> simp [Block.nondetElim, Block.nondetElimM]
  · rcases d with _ | _ | _ | _ | ⟨⟨_, _, _ | _⟩⟩ | _ <;>
      simp only [NondetElim.nondetElimDecl] at hy <;> cases hy <;> simp!

/-- `nondetElim` leaves a prefix of commands in place. -/
private theorem nondetElimM_cmds_append {gb : String} (cs : List Statement)
    (hcs : ∀ s ∈ cs, ∃ c, s = .cmd c) (rest : List Statement) (σ : StringGenState) :
    Block.nondetElimM gb (cs ++ rest) σ =
      (cs ++ (Block.nondetElimM gb rest σ).1, (Block.nondetElimM gb rest σ).2) := by
  induction cs with
  | nil => rfl
  | cons s cs ih =>
    obtain ⟨c, rfl⟩ := hcs s (.head _)
    simp [Block.nondetElimM, Stmt.nondetElimM, ih fun s h => hcs s (.tail _ h)]

/-- A list prepended inside a pattern match on a statement-list result can be moved out of
    the match, past a suffix appended afterwards. -/
private theorem pair_append_match (x : List Statement × StringGenState) (a cs : List Statement) :
    (a ++ (x.1 ++ cs), x.2) =
      ((match x with | (r, σ2) => (a ++ r, σ2)).1 ++ cs,
        (match x with | (r, σ2) => (a ++ r, σ2)).2) := by simp

/-- `nondetElim` leaves a suffix of commands in place. -/
private theorem nondetElimM_append_cmds {gb : String} (cs : List Statement)
    (hcs : ∀ s ∈ cs, ∃ c, s = .cmd c) :
    ∀ (body : List Statement) (σ : StringGenState),
    Block.nondetElimM gb (body ++ cs) σ =
      ((Block.nondetElimM gb body σ).1 ++ cs, (Block.nondetElimM gb body σ).2)
  := fun body => by
  induction body with
  | nil => intro σ; simpa [Block.nondetElimM] using nondetElimM_cmds_append _ hcs [] σ
  | cons s b ih =>
    intro σ
    simp only [List.cons_append, Block.nondetElimM, ih]
    exact pair_append_match _ _ _

/-- **`nondetElim` commutes with the contract wrapping**: the assumed preconditions and
    the asserted postconditions are commands, which it leaves in place. -/
private theorem nondetElim_procPassive (q : Procedure) (ss : List Statement) (start : Nat)
    (gb : String) :
    Block.nondetElim (WPObl.procPassive q ss) start gb =
      WPObl.procPassive q (Block.nondetElim ss start gb) := by
  grind [Block.nondetElim, WPObl.procPassive, nondetElimM_cmds_append, nondetElimM_append_cmds]

/-- **`nondetElim` maps every unit by `Block.nondetElim`**: after a successful run, the unit
    (contract-wrapped body) of every procedure name is `Block.nondetElim` of its unit
    before. -/
private theorem nondetElim_unitBodyOf_ok (p : Program) (start : Nat) (gb : String) :
    Post (NondetElim.nondetElim p start gb)
      (fun r => ∀ n, r.2.unitBodyOf n = Block.nondetElim (p.unitBodyOf n) start gb) := by
  refine nondetElim_ok
    (Q := fun q => ∀ n, q.unitBodyOf n = Block.nondetElim (p.unitBodyOf n) start gb)
    fun ys hys n => ?_
  have hrel := mapM_ok_listRel (R := fun d a => ∀ n, Decl.unitNamed n a =
    (Decl.unitNamed n d).map (Block.nondetElim · start gb)) (fun d y hy => ?_) hys
  · simp only [Program.unitBodyOf]
    rw [findSome?_forall₂_map _ _ (fun x y h => h n) hrel]
    cases (p.decls.findSome? _) <;> simp [Block.nondetElim, Block.nondetElimM]
  · rcases d with _ | _ | _ | _ | ⟨⟨_, _, _ | _⟩⟩ | _ <;>
      simp only [NondetElim.nondetElimDecl] at hy <;> cases hy <;>
      simp! [nondetElim_procPassive] <;> try (intro; rfl)

/-! ## `filterProcedures` -/

/-- A successful `FilterProcedures.run` returns a program whose declarations are a filter
    of the input's. -/
private theorem filterProceduresPhase_run_ok' (p : Program) (procs : List String)
    (respectNoFilter : Bool) :
    Post (FilterProcedures.run p procs respectNoFilter)
      (fun r => ∃ keep : Decl → Bool, r.2.decls = p.decls.filter keep) := by
  repeat refine .bind (Post.true _) fun _ _ => ?_
  exact .pure ⟨_, rfl⟩

/-- **Filtering the declarations keeps the body of a procedure it keeps**: if the
    declarations of `p'` are a filter of those of `p`, `p` has at most one procedure named
    `n`, and `p'` still has one, the body of `n` in `p'` is its body in `p`. -/
private theorem bodyOf_of_filter {p p' : Program} {keep : Decl → Bool}
    (h : p'.decls = p.decls.filter keep)
    {n : String} (huniq : (p.decls.filter (Decl.isProcNamed n)).length ≤ 1)
    (hmem : ∃ d ∈ p'.decls, Decl.isProcNamed n d = true) : p'.bodyOf n = p.bodyOf n := by
  have ⟨_, hd, hn⟩ := hmem
  rw [h] at hd
  apply Program.bodyOf_eq_of_filter
  rw [h]
  exact (List.filter_sublist.filter _).eq_of_length_le
    (Nat.le_trans huniq (List.length_pos_of_mem (List.mem_filter.2 ⟨hd, hn⟩)))

/-- **Filtering the declarations keeps the unit of a procedure it keeps**: if the
    declarations of `p'` are a filter of those of `p`, `p` has at most one procedure named
    `n`, and `p'` still has one, the unit (contract-wrapped body) of `n` in `p'` is its unit
    in `p`. -/
private theorem unitBodyOf_of_filter {p p' : Program} {keep : Decl → Bool}
    (h : p'.decls = p.decls.filter keep)
    {n : String} (huniq : (p.decls.filter (Decl.isProcNamed n)).length ≤ 1)
    (hmem : ∃ d ∈ p'.decls, Decl.isProcNamed n d = true) : p'.unitBodyOf n = p.unitBodyOf n := by
  have ⟨_, hd, hn⟩ := hmem
  rw [h] at hd
  apply Program.unitBodyOf_eq_of_filter
  rw [h]
  exact (List.filter_sublist.filter _).eq_of_length_le
    (Nat.le_trans huniq (List.length_pos_of_mem (List.mem_filter.2 ⟨hd, hn⟩)))

/-! ## Phase-level statements -/

/-- A property `Q` that every successful run of a phase's transform on `p` gives its output
    program holds of every program the phase produces from `p` (`PipelinePhase.Produces`). -/
private theorem PipelinePhase.Produces.of_post {pp : PipelinePhase} {p p' : Program}
    {Q : Program → Prop}
    (h : Post (pp.transform p) (fun r => Q r.2)) (hp : pp.Produces p p') : Q p' := by
  have ⟨s, s', hp⟩ := hp
  refine Post.bind h ?_ s p' s' hp
  exact fun ⟨_, _⟩ c => .pure c

/-- If `termCheck` produces `p'` from `p` (`PipelinePhase.Produces`), it leaves the body of
    every procedure unchanged. -/
theorem termCheckPhase_bodyOf {p p' : Program} (hp : termCheckPipelinePhase.Produces p p')
    {n : String} : p'.bodyOf n = p.bodyOf n :=
  hp.of_post (Q := (·.bodyOf n = _)) (by
    show Post (Transform.recordIdentPrefixes [abstractTyPrefix] p
      (Transform.withClaimedPrefixes "termCheck" [TermCheck.termTyVarPrefix] p
        (fun free => termCheck p (p.takenWithPrefix (!free) TermCheck.termTyVarPrefix))
        (recorded := fun changed out => if changed then
          TermCheck.termTyVarPrefix :: TermCheck.lemmaPrefixes p out else []))) _
    exact Post.recordIdentPrefixes (Q := (·.bodyOf n = _))
      (Post.withClaimedPrefixes (Q := (·.bodyOf n = _)) (fun _ => termCheck_bodyOf_ok p)
        fun _ _ h => h) fun _ _ h => h)

/-- If `nondetElim` produces `p'` from `p` (`PipelinePhase.Produces`), it maps the body of
    every procedure by `Block.nondetElim`, numbering the guards from one number `start`. -/
theorem nondetElimPhase_bodyOf {p p' : Program}
    (hp : NondetElim.nondetElimPipelinePhase.Produces p p') :
    ∃ start, ∀ n,
      p'.bodyOf n = Block.nondetElim (p.bodyOf n) start (NondetElim.chosenPrefix p) :=
  hp.of_post (Q := fun q => ∃ start, ∀ n,
      q.bodyOf n = Block.nondetElim (p.bodyOf n) start (NondetElim.chosenPrefix p))
    (by
    show Post (Transform.withClaimedPrefixes "nondetElim" [] p
      (fun _ => NondetElim.nondetElim p 0 (NondetElim.chosenPrefix p))
      (recorded := fun changed _ => if changed then
        Imperative.NondetElim.prefixesReserved (NondetElim.chosenPrefix p) else [])) _
    exact Post.withClaimedPrefixes
      (Q := fun q => ∃ start, ∀ n,
      q.bodyOf n = Block.nondetElim (p.bodyOf n) start (NondetElim.chosenPrefix p))
      (fun _ => (nondetElim_bodyOf_ok p _ _).mono fun _ h => ⟨_, h⟩) fun _ _ h => h)

/-- If `filterProcedures` produces `p'` from `p` (`PipelinePhase.Produces`), the
    declarations of `p'` are a filter of those of `p`. -/
private theorem filterProceduresPhase_decls {procs : List String} {respectNoFilter : Bool}
    {p p' : Program}
    (hp : (filterProceduresPipelinePhase procs respectNoFilter).Produces p p') :
    ∃ keep : Decl → Bool, p'.decls = p.decls.filter keep :=
  hp.of_post (Q := fun q => ∃ k : Decl → Bool, q.decls = p.decls.filter k)
    (.bind (filterProceduresPhase_run_ok' p _ _) fun ⟨_, _⟩ h => .pure h)

/-- If `filterProcedures` produces `p'` from `p` (`PipelinePhase.Produces`), it keeps the
    body of a procedure it keeps, when `p` has at most one procedure of that name. -/
theorem filterProceduresPhase_bodyOf {procs : List String} {respectNoFilter : Bool}
    {p p' : Program}
    (hp : (filterProceduresPipelinePhase procs respectNoFilter).Produces p p') {n : String}
    (huniq : (p.decls.filter (Decl.isProcNamed n)).length ≤ 1)
    (hmem : ∃ d ∈ p'.decls, Decl.isProcNamed n d = true) : p'.bodyOf n = p.bodyOf n :=
  (filterProceduresPhase_decls hp).elim fun _ hk => bodyOf_of_filter hk huniq hmem

/-- If `termCheck` produces `p'` from `p` (`PipelinePhase.Produces`), it leaves the unit
    (contract-wrapped body) of every procedure unchanged. -/
theorem termCheckPhase_unitBodyOf {p p' : Program} (hp : termCheckPipelinePhase.Produces p p')
    {n : String} : p'.unitBodyOf n = p.unitBodyOf n :=
  hp.of_post (Q := (·.unitBodyOf n = _)) (by
    show Post (Transform.recordIdentPrefixes [abstractTyPrefix] p
      (Transform.withClaimedPrefixes "termCheck" [TermCheck.termTyVarPrefix] p
        (fun free => termCheck p (p.takenWithPrefix (!free) TermCheck.termTyVarPrefix))
        (recorded := fun changed out => if changed then
          TermCheck.termTyVarPrefix :: TermCheck.lemmaPrefixes p out else []))) _
    exact Post.recordIdentPrefixes (Q := (·.unitBodyOf n = _))
      (Post.withClaimedPrefixes (Q := (·.unitBodyOf n = _)) (fun _ => termCheck_unitBodyOf_ok p)
        fun _ _ h => h) fun _ _ h => h)

/-- If `nondetElim` produces `p'` from `p` (`PipelinePhase.Produces`), it maps the unit
    (contract-wrapped body) of every procedure by `Block.nondetElim`, numbering the guards from
    one number `start`. -/
theorem nondetElimPhase_unitBodyOf {p p' : Program}
    (hp : NondetElim.nondetElimPipelinePhase.Produces p p') :
    ∃ start, ∀ n,
      p'.unitBodyOf n = Block.nondetElim (p.unitBodyOf n) start (NondetElim.chosenPrefix p) :=
  hp.of_post
    (Q := fun q => ∃ start, ∀ n,
      q.unitBodyOf n = Block.nondetElim (p.unitBodyOf n) start (NondetElim.chosenPrefix p))
    (by
    show Post (Transform.withClaimedPrefixes "nondetElim" [] p
      (fun _ => NondetElim.nondetElim p 0 (NondetElim.chosenPrefix p))
      (recorded := fun changed _ => if changed then
        Imperative.NondetElim.prefixesReserved (NondetElim.chosenPrefix p) else [])) _
    exact Post.withClaimedPrefixes
      (Q := fun q => ∃ start, ∀ n,
      q.unitBodyOf n = Block.nondetElim (p.unitBodyOf n) start (NondetElim.chosenPrefix p))
      (fun _ => (nondetElim_unitBodyOf_ok p _ _).mono fun _ h => ⟨_, h⟩) fun _ _ h => h)

/-- If `filterProcedures` produces `p'` from `p` (`PipelinePhase.Produces`), it keeps the
    unit (contract-wrapped body) of a procedure it keeps, when `p` has at most one procedure
    of that name. -/
theorem filterProceduresPhase_unitBodyOf {procs : List String} {respectNoFilter : Bool}
    {p p' : Program}
    (hp : (filterProceduresPipelinePhase procs respectNoFilter).Produces p p') {n : String}
    (huniq : (p.decls.filter (Decl.isProcNamed n)).length ≤ 1)
    (hmem : ∃ d ∈ p'.decls, Decl.isProcNamed n d = true) : p'.unitBodyOf n = p.unitBodyOf n :=
  (filterProceduresPhase_decls hp).elim fun _ hk => unitBodyOf_of_filter hk huniq hmem

/-- If an `assertFactPhase` produces `p'` from `p` (`PipelinePhase.Produces`), then
    `p' = p`. -/
theorem assertFactPhase_output {f : ProgramFact}
    {hc : f.check?.isSome = true} {p p' : Program}
    (hp : (assertFactPhase f hc).Produces p p') : p' = p :=
  hp.of_post (Q := (· = p)) (by
    dsimp only [assertFactPhase, assertFact]
    split
    · exact .pure rfl
    · exact .throw)

/-- An `assertFactPhase`'s recorded link (the identity lift) is valid at a pair of equal
    units (`LinkPreservesAt`: read as a targeted link, it preserves counterexample validity
    along the forward map sending exactly that unit to itself). -/
theorem assertFactPhase_linkPreservesAt [LiftWorkBudget] {f : ProgramFact}
    {hc : f.check?.isSome = true} (π : String → Option Procedure) (input output : Program)
    (a : List Statement) :
    LinkPreservesAt π (((assertFactPhase f hc).buildBackLink input output).withPrograms
      input output) a a :=
  (linkPreservesAt_withPrograms _ _ _ _ _ _).2
    (linkPreservesAt_linked_id _ _ _ fun _ _ _ _ hT _ ho => by
      obtain ⟨rfl, rfl⟩ := CexLift.unitStep_eq_some hT; exact ho)

end -- public section
end Core

namespace Core

open Imperative Transform

public section

/-- `hasProc` asks whether some declaration is a procedure of that name. -/
private theorem Program.hasProc_eq_any (p : Program) (n : String) :
    p.hasProc n = p.decls.any (Decl.isProcNamed n) :=
  rfl

/-- Programs with the same procedures named `m` have the same unit for `m`. -/
theorem findSome_unitNamed_eq_of_filter {p p' : Program} {m : String}
    (h : p'.decls.filter (Decl.isProcNamed m) = p.decls.filter (Decl.isProcNamed m)) :
    p'.decls.findSome? (Decl.unitNamed m) = p.decls.findSome? (Decl.unitNamed m) := by
  have hfilter := List.findSome?_filter (Decl.unitNamed m) (Decl.isProcNamed m)
    (fun x h => by cases x <;> simp_all [Decl.isProcNamed, Decl.unitNamed])
  rw [← hfilter, h, hfilter]

/-- `termCheck` keeps the procedures of every name. -/
private theorem termCheckPhase_filter {p p' : Program} (hp : termCheckPipelinePhase.Produces p p')
    {n : String} :
    p'.decls.filter (Decl.isProcNamed n) = p.decls.filter (Decl.isProcNamed n) := by
  exact hp.of_post (Q := fun q => q.decls.filter (Decl.isProcNamed n) = _) fun _ ⟨_, _⟩ _ hr => by
    simp only [termCheckPipelinePhase] at hr
    obtain ⟨_, ht, rfl⟩ := Transform.recordIdentPrefixes_run hr
    obtain ⟨_, _, _, _, ht', -, rfl⟩ := Transform.withClaimedPrefixes_run ht
    have h := termCheck_filter (n := n) p _ _ _ ht'
    exact h

/-- `termCheck` leaves the unit of every procedure name unchanged. -/
theorem termCheckPhase_unitNamed {p p' : Program} (hp : termCheckPipelinePhase.Produces p p')
    (m : String) :
    p'.decls.findSome? (Decl.unitNamed m) = p.decls.findSome? (Decl.unitNamed m) :=
  findSome_unitNamed_eq_of_filter (termCheckPhase_filter hp)

/-- A filter on an input with unique procedure names keeps every procedure of a name it
    keeps. -/
theorem filterProceduresPhase_filter_unique {procs : List String} {respectNoFilter : Bool}
    {p p' : Program}
    (hp : (filterProceduresPipelinePhase procs respectNoFilter).Produces p p')
    (huniq : p.ProcNamesUnique) (m : String) (h : p'.hasProc m = true) :
    p'.decls.filter (Decl.isProcNamed m) = p.decls.filter (Decl.isProcNamed m) := by
  obtain ⟨keep, hk⟩ := filterProceduresPhase_decls hp
  rw [Program.hasProc_eq_any, List.any_eq_true] at h
  obtain ⟨d, hd, hn⟩ := h
  rw [hk] at hd ⊢
  have hpos := List.length_pos_of_mem (List.mem_filter.2 ⟨hd, hn⟩)
  exact (List.filter_sublist.filter _).eq_of_length_le (Nat.le_trans (huniq m) hpos)

/-- A filter keeps unique procedure names unique: it drops declarations and adds none. -/
theorem filterProceduresPhase_procNamesUnique {procs : List String} {respectNoFilter : Bool}
    {p p' : Program}
    (hp : (filterProceduresPipelinePhase procs respectNoFilter).Produces p p')
    (hu : p.ProcNamesUnique) : p'.ProcNamesUnique := fun n => by
  obtain ⟨keep, hk⟩ := filterProceduresPhase_decls hp
  rw [hk]
  exact Nat.le_trans (List.filter_sublist.filter _).length_le (hu n)

/-- `termCheck` keeps unique procedure names unique: it keeps the procedures of every name. -/
theorem termCheckPhase_procNamesUnique {p p' : Program}
    (hp : termCheckPipelinePhase.Produces p p') (hu : p.ProcNamesUnique) :
    p'.ProcNamesUnique := fun n => by
  rw [termCheckPhase_filter hp]
  exact hu n

/-- `nondetElim` keeps every declaration's procedure name and maps its unit by
    `Block.nondetElim`, numbering the guards from `start`. -/
private theorem nondetElim_decls_ok (p : Program) (start : Nat) (gb : String) :
    Post (Core.NondetElim.nondetElim p start gb) (fun r => List.Rel₂ (fun d d' => ∀ n,
      Decl.isProcNamed n d' = Decl.isProcNamed n d ∧
      Decl.unitNamed n d' = (Decl.unitNamed n d).map (Block.nondetElim · start gb))
      p.decls r.2.decls) := by
  refine nondetElim_ok (Q := fun q => List.Rel₂ _ p.decls q.decls)
    fun ys hys => mapM_ok_listRel (fun d y hy n => ?_) hys
  rcases d with _ | _ | _ | _ | ⟨⟨_, _, _ | _⟩⟩ | _ <;>
    simp only [NondetElim.nondetElimDecl] at hy <;> cases hy <;>
    simp! [Decl.unitNamed, nondetElim_procPassive] <;> try (split <;> rfl)

/-- Related declaration lists agree on declaring a procedure of each name. -/
private theorem any_isProcNamed_of_rel {R : Decl → Decl → Prop}
    (hR : ∀ d d', R d d' → ∀ n, Decl.isProcNamed n d' = Decl.isProcNamed n d) (n : String) :
    ∀ {xs ys : List Decl}, List.Rel₂ R xs ys →
      ys.any (Decl.isProcNamed n) = xs.any (Decl.isProcNamed n)
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp [hR _ _ h n, any_isProcNamed_of_rel hR n hs]

/-- What a run of the `nondetElim` phase relates: every declaration keeps its procedure name and
    has its unit mapped by `Block.nondetElim` with the guards numbered from 0 under the guard
    base `NondetElim.chosenPrefix p` (`nondetElim_decls_ok`). -/
private theorem nondetElimPhase_decls {p p' : Program}
    (hp : NondetElim.nondetElimPipelinePhase.Produces p p') :
    List.Rel₂ (fun d d' => ∀ n,
      Decl.isProcNamed n d' = Decl.isProcNamed n d ∧
      Decl.unitNamed n d' =
        (Decl.unitNamed n d).map (Block.nondetElim · 0 (NondetElim.chosenPrefix p)))
      p.decls p'.decls :=
  hp.of_post (Q := fun q =>
      List.Rel₂ (fun d d' => ∀ n,
      Decl.isProcNamed n d' = Decl.isProcNamed n d ∧
      Decl.unitNamed n d' =
        (Decl.unitNamed n d).map (Block.nondetElim · 0 (NondetElim.chosenPrefix p)))
      p.decls q.decls) fun _ ⟨_, _⟩ _ hr => by
    simp only [NondetElim.nondetElimPipelinePhase, modelPreservingPipelinePhase] at hr
    obtain ⟨_, _, _, _, ht, -, rfl⟩ := Transform.withClaimedPrefixes_run hr
    have h := nondetElim_decls_ok p _ _ _ _ _ ht
    exact h

/-- `nondetElim` keeps the procedure names. -/
theorem nondetElimPhase_hasProc {p p' : Program}
    (hp : NondetElim.nondetElimPipelinePhase.Produces p p') (n : String) :
    p'.hasProc n = p.hasProc n := by
  rw [Program.hasProc_eq_any, Program.hasProc_eq_any]
  exact any_isProcNamed_of_rel (fun _ _ h n => (h n).1) n (nondetElimPhase_decls hp)

/-- `nondetElim` maps the unit of every procedure by `Block.nondetElim`, numbering the guards
    from 0 under the guard base `NondetElim.chosenPrefix p`. -/
theorem nondetElimPhase_unitNamed {p p' : Program}
    (hp : NondetElim.nondetElimPipelinePhase.Produces p p') (n : String) :
    p'.decls.findSome? (Decl.unitNamed n) =
      (p.decls.findSome? (Decl.unitNamed n)).map
        (Block.nondetElim · 0 (NondetElim.chosenPrefix p)) :=
  findSome?_forall₂_map _ _ (fun _ _ h => (h n).2) (nondetElimPhase_decls hp)

/-! ## `typeCheck` -/

/-- `Decl.procName?` is the direct match on the declaration: a procedure's name, and none for any
    other declaration. -/
private theorem procNameOf_eq :
    Decl.procName? = fun d => match d with | .proc q _ => some q.header.name.1 | _ => none := by
  funext d; cases d <;> rfl

/-- A program with the procedure names of a program with unique procedure names, in the same
    order, has unique procedure names. -/
private theorem procNamesUnique_of_names {p q : Program}
    (h : q.decls.filterMap Decl.procName? = p.decls.filterMap Decl.procName?)
    (hu : p.ProcNamesUnique) :
    q.ProcNamesUnique := fun n => by
  rw [Decl.filter_isProcNamed_length, h, ← Decl.filter_isProcNamed_length]
  exact hu n

/-- `procNamesUnique_of_names` from the procedure names of every declaration (`none` for a
    declaration that is not a procedure). -/
private theorem procNamesUnique_of_map {p q : Program}
    (h : q.decls.map Decl.procName? = p.decls.map Decl.procName?) (hu : p.ProcNamesUnique) :
    q.ProcNamesUnique :=
  procNamesUnique_of_names (by simpa [List.filterMap_map] using congrArg (List.filterMap id) h)
    hu

/-- Renaming the reserved type parameters of a procedure keeps its name. -/
private theorem renameReservedTypeArgs_name (avoid : Unit → List String) (proc : Procedure)
    (annot : Unit → List Lambda.LMonoTy) :
    (proc.renameReservedTypeArgs avoid annot).header.name = proc.header.name := by
  unfold Procedure.renameReservedTypeArgs renameReservedWith
  dsimp only
  split
  all_goals rfl

/-- A procedure the checker proper (`typeCheckCore`) accepts comes back with its name. -/
private theorem typeCheckCore_name {scope progSigs : Thunk (Std.HashSet String)}
    {C : Expression.TyContext} {Env : Expression.TyEnv} {p : Program} {proc : Procedure}
    {md : Imperative.MetaData Expression} {tn : Unit → List String}
    {r : Procedure × Expression.TyEnv}
    (h : Procedure.typeCheckCore scope progSigs C Env p proc md tn = .ok r) :
    r.1.header.name = proc.header.name := by
  unfold Procedure.typeCheckCore at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  elim_errs h
  split at h <;> elim_errs h <;> cases h <;> rfl

/-- A procedure the procedure checker (`Procedure.typeCheckIn`) accepts comes back with its
    name. -/
private theorem typeCheckIn_name {scope progSigs : Thunk (Std.HashSet String)}
    {C : Expression.TyContext} {Env : Expression.TyEnv} {p : Program} {proc : Procedure}
    {md : Imperative.MetaData Expression} {r : Procedure × Expression.TyEnv}
    (h : Procedure.typeCheckIn scope progSigs C Env p proc md = .ok r) :
    r.1.header.name = proc.header.name :=
  (typeCheckCore_name (Procedure.typeCheckIn_core_ok h)).trans (renameReservedTypeArgs_name ..)

/-- The declaration the proposition check returns for `d` (`d` itself when it returns none)
    has the procedure name of `d`. -/
private theorem routeProp_procName {d : Decl} {S : Std.HashSet String}
    {C : Expression.TyContext} {Env : Expression.TyEnv} {fr : Strata.FileRange}
    {r : Option Decl × Expression.TyEnv}
    (h : d.routePropBeforeRegistration S C Env fr = .ok r) :
    Decl.procName? (r.1.getD d) = Decl.procName? d := by
  unfold Decl.routePropBeforeRegistration Decl.propCheck? at h
  cases d <;> simp only [bind, Except.bind] at h <;>
    grind [Decl.procName?, Decl.getProc?, Except.mapError]

/-- A successful step of the program checker on `decl` continues with a checked declaration
    that has the procedure name of `decl`. -/
private theorem stepThen_ok {α : Type} {program : Program} {PS : Thunk (Std.HashSet String)}
    {S : Std.HashSet String} {C : Expression.TyContext} {Env : Expression.TyEnv} {decl : Decl}
    {k : Decl → Expression.TyContext → Expression.TyEnv → Std.HashSet String →
      Except Strata.Message α} {r : α}
    (h : Program.typeCheck.stepThen program PS S C Env decl k = .ok r) :
    ∃ decl' C' Env' S',
      Decl.procName? decl' = Decl.procName? decl ∧ k decl' C' Env' S' = .ok r := by
  unfold Program.typeCheck.stepThen at h
  simp only [bind, Except.bind, tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch]
    at h
  repeat' (split at h <;> try (first | cases h | contradiction))
  all_goals refine ⟨_, _, _, _, ?_, h⟩
  all_goals clear h
  all_goals try rfl
  all_goals rename_i heq
  all_goals repeat' (split at heq <;> try (first | (cases heq; done) | contradiction))
  all_goals try
    cases heq
    rename_i heq
    repeat' (split at heq <;> try (first | (cases heq; done) | contradiction))
    all_goals cases heq
  all_goals try rfl
  all_goals grind [Decl.procName?, Decl.getProc?, typeCheckIn_name, routeProp_procName]

/-- A successful run of the program checker's declaration walk over `ds` after the checked
    declarations `acc` returns declarations with the procedure names of `acc` reversed
    followed by those of `ds`, position by position. -/
private theorem goWith_procNames {program : Program} {PS : Thunk (Std.HashSet String)} :
    ∀ (ds acc : List Decl) (S : Std.HashSet String) (C : Expression.TyContext)
      (Env : Expression.TyEnv) (r : Decls × Expression.TyEnv),
      Program.typeCheck.goWith program PS S C Env ds acc = .ok r →
      r.1.map Decl.procName? = acc.reverse.map Decl.procName? ++ ds.map Decl.procName?
  | [], acc, S, C, Env, r, h => by cases h; simp
  | d :: ds, acc, S, C, Env, r, h => by
    obtain ⟨d', C', E', S', hn, h⟩ := stepThen_ok h
    simp [goWith_procNames ds (d' :: acc) S' C' E' r h, hn]

/-- A program the program checker accepts comes back with the procedure name at every
    position of its declarations. -/
private theorem programTypeCheckIn_procNames {S : Std.HashSet String}
    {C : Expression.TyContext} {Env : Expression.TyEnv} {p : Program}
    {r : Program × Expression.TyEnv}
    (h : Program.typeCheckIn S C Env p = .ok r) :
    r.1.decls.map Decl.procName? = p.decls.map Decl.procName? := by
  unfold Program.typeCheckIn at h
  obtain ⟨_, -, h⟩ := (Except.bind_is_ok _ _ _).1 h
  dsimp only at h
  unfold Program.typeCheck.withStart at h
  obtain ⟨⟨ds, E⟩, hg, h⟩ := (Except.bind_is_ok _ _ _).1 h
  cases h
  simpa using goWith_procNames _ _ _ _ _ _ hg

/-- A program `Core.typeCheck` accepts comes back with the procedure name at every position
    of its declarations. -/
private theorem coreTypeCheck_procNames {options : VerifyOptions} {p p' : Program}
    {factory : Option (Lambda.Factory CoreLParams)} {moreFns : Lambda.Factory CoreLParams}
    (h : Core.typeCheck options p factory moreFns = .ok p') :
    p'.decls.map Decl.procName? = p.decls.map Decl.procName? := by
  unfold Core.typeCheck at h
  simp only [bind, Except.bind] at h
  repeat' (split at h <;> try (first | (cases h; done) | contradiction))
  all_goals
    simp only [dbgTrace, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact programTypeCheckIn_procNames ‹_›

/-- A successful run of the type-checking phase keeps the procedure name at every position of
    the declarations. -/
private theorem typeCheckPhase_procNames {options : VerifyOptions}
    {factory : Option (Lambda.Factory CoreLParams)} {moreFns : Lambda.Factory CoreLParams}
    (p : Program) :
    Post ((typeCheckPipelinePhase options factory moreFns).transform p)
      (fun r => r.2.decls.map Decl.procName? = p.decls.map Decl.procName?) := by
  simp only [typeCheckPipelinePhase, modelPreservingPipelinePhase]
  split
  · refine .pure ?_
    simp only [Program.withCollectedIdentPrefixes, Program.addIdentPrefixes_decls]
    exact coreTypeCheck_procNames ‹_›
  · exact Post.throw

/-- The type-checking phase keeps procedure names unique (`Program.ProcNamesUnique`). -/
theorem typeCheckPhase_procNamesUnique {options : VerifyOptions}
    {factory : Option (Lambda.Factory CoreLParams)} {moreFns : Lambda.Factory CoreLParams}
    {p p' : Program} (hp : (typeCheckPipelinePhase options factory moreFns).Produces p p')
    (hu : p.ProcNamesUnique) : p'.ProcNamesUnique :=
  procNamesUnique_of_map (hp.of_post (Q := fun q => q.decls.map Decl.procName? = _)
    (typeCheckPhase_procNames p)) hu

/-- Renaming the reserved type parameters of a procedure keeps whether its body is a CFG. -/
private theorem renameReservedTypeArgs_isCfg (avoid : Unit → List String) (proc : Procedure)
    (annot : Unit → List Lambda.LMonoTy) :
    (proc.renameReservedTypeArgs avoid annot).body.isCfg = proc.body.isCfg := by
  unfold Procedure.renameReservedTypeArgs renameReservedWith
  dsimp only
  split
  · rfl
  · simp only [Procedure.renameTypeArgs, Procedure.mapTys]
    split <;> (rename_i h; rw [h]) <;> rfl

/-- A procedure the checker proper (`typeCheckCore`) accepts with a body that is not a CFG comes
    back with a body that is not a CFG. -/
private theorem typeCheckCore_isCfg {scope progSigs : Thunk (Std.HashSet String)}
    {C : Expression.TyContext} {Env : Expression.TyEnv} {p : Program} {proc : Procedure}
    {md : Imperative.MetaData Expression} {tn : Unit → List String}
    {r : Procedure × Expression.TyEnv}
    (h : Procedure.typeCheckCore scope progSigs C Env p proc md tn = .ok r)
    (hb : proc.body.isCfg = false) : r.1.body.isCfg = false := by
  unfold Procedure.typeCheckCore at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  elim_errs h
  split at h <;> elim_errs h <;> cases h <;>
    simp_all [Imperative.Body.isCfg, Imperative.Body.getCfg, Except.isOk, Except.toBool]

/-- A procedure the procedure checker (`Procedure.typeCheckIn`) accepts with a body that is not
    a CFG comes back with a body that is not a CFG. -/
private theorem typeCheckIn_isCfg {scope progSigs : Thunk (Std.HashSet String)}
    {C : Expression.TyContext} {Env : Expression.TyEnv} {p : Program} {proc : Procedure}
    {md : Imperative.MetaData Expression} {r : Procedure × Expression.TyEnv}
    (h : Procedure.typeCheckIn scope progSigs C Env p proc md = .ok r)
    (hb : proc.body.isCfg = false) : r.1.body.isCfg = false :=
  typeCheckCore_isCfg (Procedure.typeCheckIn_core_ok h) ((renameReservedTypeArgs_isCfg ..).trans hb)

/-- The declaration the proposition check returns for `d` (`d` itself when it returns none) is
    a procedure without a CFG body, or no procedure, when `d` is. -/
private theorem routeProp_isStructured {d : Decl} {S : Std.HashSet String}
    {C : Expression.TyContext} {Env : Expression.TyEnv} {fr : Strata.FileRange}
    {r : Option Decl × Expression.TyEnv}
    (h : d.routePropBeforeRegistration S C Env fr = .ok r) (hd : d.isStructuredOrNonProc) :
    (r.1.getD d).isStructuredOrNonProc := by
  unfold Decl.routePropBeforeRegistration Decl.propCheck? at h
  cases d <;> simp only [bind, Except.bind] at h <;>
    grind [Decl.isStructuredOrNonProc, Except.mapError]

/-- A successful step of the program checker on `decl`, a procedure without a CFG body or no
    procedure, continues with such a checked declaration. -/
private theorem stepThen_isStructured {α : Type} {program : Program}
    {PS : Thunk (Std.HashSet String)} {S : Std.HashSet String} {C : Expression.TyContext}
    {Env : Expression.TyEnv} {decl : Decl}
    {k : Decl → Expression.TyContext → Expression.TyEnv → Std.HashSet String →
      Except Strata.Message α} {r : α} (hd : decl.isStructuredOrNonProc)
    (h : Program.typeCheck.stepThen program PS S C Env decl k = .ok r) :
    ∃ decl' C' Env' S', decl'.isStructuredOrNonProc ∧ k decl' C' Env' S' = .ok r := by
  unfold Program.typeCheck.stepThen at h
  simp only [bind, Except.bind, tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch]
    at h
  repeat' (split at h <;> try (first | cases h | contradiction))
  all_goals refine ⟨_, _, _, _, ?_, h⟩
  all_goals clear h
  all_goals try exact hd
  all_goals rename_i heq
  all_goals repeat' (split at heq <;> try (first | (cases heq; done) | contradiction))
  all_goals try
    cases heq
    rename_i heq
    repeat' (split at heq <;> try (first | (cases heq; done) | contradiction))
    all_goals cases heq
  all_goals try exact hd
  all_goals grind [Decl.isStructuredOrNonProc, typeCheckIn_isCfg, routeProp_isStructured]

/-- A successful run of the program checker's declaration walk over `ds` after the checked
    declarations `acc`, all procedures without CFG bodies or no procedures, returns such
    declarations. -/
private theorem goWith_allStructured {program : Program} {PS : Thunk (Std.HashSet String)} :
    ∀ (ds acc : List Decl) (S : Std.HashSet String) (C : Expression.TyContext)
      (Env : Expression.TyEnv) (r : Decls × Expression.TyEnv),
      Program.typeCheck.goWith program PS S C Env ds acc = .ok r →
      acc.all Decl.isStructuredOrNonProc → ds.all Decl.isStructuredOrNonProc →
      r.1.all Decl.isStructuredOrNonProc
  | [], acc, S, C, Env, r, h, ha, _ => by cases h; simpa using ha
  | d :: ds, acc, S, C, Env, r, h, ha, hd => by
    simp only [List.all_cons, Bool.and_eq_true] at hd
    obtain ⟨d', C', E', S', hn, h⟩ := stepThen_isStructured hd.1 h
    exact goWith_allStructured ds (d' :: acc) S' C' E' r h (by simp_all) hd.2

/-- A program without CFG bodies that the program checker accepts comes back without CFG
    bodies. -/
private theorem programTypeCheckIn_allStructured {S : Std.HashSet String}
    {C : Expression.TyContext} {Env : Expression.TyEnv} {p : Program}
    {r : Program × Expression.TyEnv}
    (h : Program.typeCheckIn S C Env p = .ok r) (hp : p.allStructured) :
    r.1.allStructured := by
  unfold Program.typeCheckIn at h
  obtain ⟨_, -, h⟩ := (Except.bind_is_ok _ _ _).1 h
  dsimp only at h
  unfold Program.typeCheck.withStart at h
  obtain ⟨⟨ds, E⟩, hg, h⟩ := (Except.bind_is_ok _ _ _).1 h
  cases h
  exact goWith_allStructured _ _ _ _ _ _ hg (by simp) hp

/-- A program without CFG bodies that `Core.typeCheck` accepts comes back without CFG bodies. -/
private theorem coreTypeCheck_allStructured {options : VerifyOptions} {p p' : Program}
    {factory : Option (Lambda.Factory CoreLParams)} {moreFns : Lambda.Factory CoreLParams}
    (h : Core.typeCheck options p factory moreFns = .ok p') (hp : p.allStructured) :
    p'.allStructured := by
  unfold Core.typeCheck at h
  simp only [bind, Except.bind] at h
  repeat' (split at h <;> try (first | (cases h; done) | contradiction))
  all_goals
    simp only [dbgTrace, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact programTypeCheckIn_allStructured ‹_› hp

/-- **The type-checking phase keeps the absence of CFG bodies**: a run of it from a program
    without CFG bodies (`ProgramFact.noCFGBodies`) ends in one. -/
theorem typeCheckPhase_noCFGBodies {options : VerifyOptions}
    {factory : Option (Lambda.Factory CoreLParams)} {moreFns : Lambda.Factory CoreLParams}
    {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : (typeCheckPipelinePhase options factory moreFns).Runs s p s' p')
    (hn : ProgramFact.noCFGBodies.holds p) : ProgramFact.noCFGBodies.holds p' := by
  obtain ⟨_, h⟩ := h
  simp only [typeCheckPipelinePhase, modelPreservingPipelinePhase] at h
  split at h
  · simp only [ProgramFact.holds] at hn ⊢
    cases h
    simp only [Program.withCollectedIdentPrefixes, Program.addIdentPrefixes_decls,
      Program.allStructured] at hn ⊢
    exact coreTypeCheck_allStructured ‹_› hn
  · cases h

/-- A successful run of the ascription-erasing phase keeps the procedure name at every position
    of the declarations: it rewrites expressions only. -/
private theorem eraseAscriptionsPhase_procNames (p : Program) :
    Post (eraseAscriptionsPipelinePhase.transform p)
      (fun r => r.2.decls.map Decl.procName? = p.decls.map Decl.procName?) := by
  simp only [eraseAscriptionsPipelinePhase, modelPreservingPipelinePhase]
  split
  · exact .pure rfl
  · refine .pure ?_
    simp only [Program.eraseAscriptions, Program.mapExprs, List.map_map]
    congr 1
    funext d
    cases d <;> simp [Decl.mapExprs, Decl.procName?, Procedure.mapAllExprs, Procedure.mapExprs]

/-- The ascription-erasing phase keeps procedure names unique (`Program.ProcNamesUnique`). -/
theorem eraseAscriptionsPhase_procNamesUnique {p p' : Program}
    (hp : eraseAscriptionsPipelinePhase.Produces p p') (hu : p.ProcNamesUnique) :
    p'.ProcNamesUnique :=
  procNamesUnique_of_map (hp.of_post (Q := fun q => q.decls.map Decl.procName? = _)
    (eraseAscriptionsPhase_procNames p)) hu

/-- A successful run of the desugaring of `assert`s keeps the procedure name at every position
    of the declarations: it rewrites procedure bodies only. -/
private theorem desugarAssertsPhase_procNames (p : Program) :
    Post (desugarAssertsPipelinePhase.transform p)
      (fun r => r.2.decls.map Decl.procName? = p.decls.map Decl.procName?) := by
  simp only [desugarAssertsPipelinePhase, desugarAssertsTransform]
  split
  · exact .pure rfl
  · refine .pure ?_
    simp only [Program.desugarAsserts, List.map_map]
    congr 1
    funext d
    cases d <;> rfl

/-- The desugaring of `assert`s keeps procedure names unique (`Program.ProcNamesUnique`). -/
theorem desugarAssertsPhase_procNamesUnique {p p' : Program}
    (hp : desugarAssertsPipelinePhase.Produces p p') (hu : p.ProcNamesUnique) :
    p'.ProcNamesUnique :=
  procNamesUnique_of_map (hp.of_post (Q := fun q => q.decls.map Decl.procName? = _)
    (desugarAssertsPhase_procNames p)) hu

/-! ## `callElim` -/

/-- `runProgramTyped` keeps the procedure name at every position of the declarations. -/
private theorem runProgramTyped_procNames
    (f : TypeSpec.TypeScopes → Statement → CoreTransformM (Option (List Statement)))
    (p : Program) (tl : Option (List String))
    (cc : Option (TypeSpec.TypeScopes → Command → CoreTransformM (Option (List Command))))
    (cb : Option (Procedure → DetCFG → CoreTransformM (Bool × DetCFG))) :
    Post (runProgramTyped f p tl cc cb) (fun r => r.2.decls.map (fun d => match d with
      | .proc q _ => some q.header.name.1 | _ => none) = p.decls.map (fun d => match d with
      | .proc q _ => some q.header.name.1 | _ => none)) := by
  unfold runProgramTyped
  refine .bind (Post.true _) fun _ _ => ?_
  refine .bind (Post.forIn_list _ (fun b => b.2.map (fun d => match d with
      | .proc q _ => some q.header.name.1 | _ => none) = p.decls.map (fun d => match d with
      | .proc q _ => some q.header.name.1 | _ => none)) rfl ?_) fun b h => ?_
  · rintro ⟨d, i⟩ hx b hb
    dsimp only
    repeat' first
      | exact .pure hb
      | exact Post.throw
      | split
      | refine .bind (Post.true _) fun _ _ => ?_
    all_goals
      refine .pure ?_
      rw [List.mem_zipIdx_iff_getElem?] at hx
      simp only [ForInStep.value]
      rw [List.map_set, hb]
      apply List.ext_getElem?
      intro j
      rw [List.getElem?_set]
      split <;> (try split) <;> simp_all [List.getElem?_map]
  · obtain ⟨_, _⟩ := b
    exact .bind (Post.true _) fun _ _ => .pure h

/-- A transform `t` that keeps the procedure name at every position of the declarations of
    `p`, followed by the declarations of the types it generated (`declareGeneratedTypes`),
    keeps the procedure names of `p` in order. -/
private theorem declareGeneratedTypes_procNames (pre : String) (taken : Std.HashSet String)
    (t : CoreTransformM (Bool × Program)) (p : Program)
    (h : Post t (fun r => r.2.decls.map (fun d => match d with
      | .proc q _ => some q.header.name.1 | _ => none) = p.decls.map (fun d => match d with
      | .proc q _ => some q.header.name.1 | _ => none))) :
    Post (declareGeneratedTypes pre taken t) (fun r => r.2.decls.filterMap (fun d => match d with
      | .proc q _ => some q.header.name.1 | _ => none) = p.decls.filterMap (fun d => match d with
      | .proc q _ => some q.header.name.1 | _ => none)) := by
  unfold declareGeneratedTypes
  refine .bind (Post.true _) fun _ _ => ?_
  refine .bind h fun r hr => ?_
  have hf := congrArg (List.filterMap id) hr
  simp only [List.filterMap_map, Function.id_comp] at hf
  refine .bind (Post.true _) fun _ _ => ?_
  dsimp only
  split
  · exact .pure hf
  · exact .bind (Post.true _) fun _ _ => .pure (by simp [hf, Decl.opaqueType])

/-- `callElim` keeps the procedure names, in order. -/
private theorem callElimPhase_names {p p' : Program} (hp : callElimPipelinePhase.Produces p p') :
    p'.decls.filterMap Decl.procName? = p.decls.filterMap Decl.procName? := by
  let pfx := CallElim.chosenPrefix p
  let typfx := CallElim.chosenTyPrefix p
  have hok := declareGeneratedTypes_procNames typfx {} _ p
    (runProgramTyped_procNames (CallElim.callElimCmd pfx typfx {}
        (({} : Std.HashSet String).insertMany (CallElim.takenLabels p))) p none
      (some (CallElim.callElimCommand pfx typfx {}
        (({} : Std.HashSet String).insertMany (CallElim.takenLabels p)))) none)
  rw [procNameOf_eq]
  exact hp.of_post (Q := fun q => q.decls.filterMap (fun d => match d with
      | .proc q _ => some q.header.name.1 | _ => none) = p.decls.filterMap (fun d => match d with
      | .proc q _ => some q.header.name.1 | _ => none))
    (fun _ ⟨_, _⟩ _ hr => by
      simp only [callElimPipelinePhase] at hr
      obtain ⟨_, -, _, _, ht, -, rfl⟩ := Transform.withClaimedPrefixes_run hr
      have h := (Post.bind (Post.true _) fun _ _ => .bind (Post.true _) fun _ _ =>
        .bind (Post.true _) fun _ _ => hok) _ _ _ ht
      exact h)

/-- `callElim` keeps unique procedure names unique. -/
theorem callElimPhase_procNamesUnique {p p' : Program} (hp : callElimPipelinePhase.Produces p p')
    (hu : p.ProcNamesUnique) : p'.ProcNamesUnique :=
  procNamesUnique_of_names (callElimPhase_names hp) hu

/-- CFG loop elimination keeps unique procedure names unique: it rewrites procedure bodies
    only. -/
theorem cfgLoopElimPhase_procNamesUnique {p p' : Program}
    (hp : cfgLoopElimPipelinePhase.Produces p p') (hu : p.ProcNamesUnique) :
    p'.ProcNamesUnique := by
  have hc : Post (CFGLoopElim.cfgLoopElim p)
      (fun r => r.2.decls.map Decl.procName? = p.decls.map Decl.procName?) :=
    procNameOf_eq ▸ runProgramTyped_procNames _ p none _ _
  refine procNamesUnique_of_map (hp.of_post (Q := fun q => q.decls.map Decl.procName? = _)
    fun _ ⟨_, _⟩ _ hr => ?_) hu
  simp only [cfgLoopElimPipelinePhase] at hr
  obtain ⟨_, ht, rfl⟩ := Transform.recordIdentPrefixes_run hr
  simp only [Program.addIdentPrefixes_decls]
  exact (Post.bind (Post.true _) fun _ _ => hc) _ _ _ ht

/-- The rewrite of checked sequence operations keeps unique procedure names unique: it maps
    each procedure to one with the same header name. -/
theorem seqTotalizePhase_procNamesUnique {p p' : Program}
    (hp : seqTotalizePipelinePhase.Produces p p') (hu : p.ProcNamesUnique) :
    p'.ProcNamesUnique := by
  refine procNamesUnique_of_map (hp.of_post (Q := fun q => q.decls.map Decl.procName? = _) ?_) hu
  have hm : (p.decls.map fun decl => match decl with
      | .proc proc md => .proc (SeqTotalize.totalizeProcedure proc) md
      | .func f md => .func (SeqTotalize.totalizeFunction f) md
      | .recFuncBlock fs md => .recFuncBlock (fs.map SeqTotalize.totalizeFunction) md
      | .ax a md => .ax { a with e := SeqTotalize.totalize a.e } md
      | .lemma l md => .lemma { l with e := SeqTotalize.totalize l.e } md
      | .distinct n es md => .distinct n (es.map SeqTotalize.totalize) md
      | .type .. => decl).map Decl.procName? = p.decls.map Decl.procName? := by
    rw [List.map_map]
    refine List.map_congr_left fun d _ => ?_
    cases d <;> try rfl
    rename_i q _
    simp only [Function.comp_apply, Decl.procName?,
      SeqTotalize.totalizeProcedure, Procedure.mapExprs]
    split <;> rfl
  simp only [seqTotalizePipelinePhase, modelPreservingPipelinePhase, SeqTotalize.totalizeProgram]
  refine .bind (Post.true _) fun _ _ => ?_
  split
  · exact .bind (Post.true _) fun _ _ => .pure hm
  · exact .pure hm

/-- Precondition elimination keeps unique procedure names unique, in either way of checking
    contracts: the procedures it generates for contracts get fresh names. -/
theorem precondElimPhase_procNamesUnique {mode : ContractWFMode} {p p' : Program}
    (hp : (precondElimPipelinePhase mode).Produces p p') (hu : p.ProcNamesUnique) :
    p'.ProcNamesUnique :=
  hp.of_post (Q := Program.ProcNamesUnique) fun _ ⟨_, _⟩ _ hr => by
    simp only [precondElimPipelinePhase, modelPreservingPipelinePhase] at hr
    obtain ⟨_, ht, rfl⟩ := Transform.recordIdentPrefixes_run hr
    obtain ⟨_, _, _, _, ht', -, rfl⟩ := Transform.withClaimedPrefixes_run ht
    simp only [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, pure, ExceptT.pure, StateT.bind,
      ExceptT.bindCont, get, getThe, MonadStateOf.get, StateT.get, ExceptT.lift, liftM,
      monadLift, MonadLift.monadLift, Functor.map, StateT.map] at ht'
    generalize hpe : PrecondElim.precondElim p mode _ _ = r at ht'
    obtain ⟨_ | ⟨c, o⟩, σ⟩ := r
    · cases ht'
    · obtain ⟨⟨-, rfl⟩, -⟩ := ht'
      intro n
      rw [Program.addIdentPrefixes_decls, Program.addIdentPrefixes_decls]
      have h := PrecondElim.precondElim_procNamesUnique p mode _ hu _ _ _ hpe n
      split <;> simpa using h

/-! ## Recursive blocks along the phases -/

/-- Phases that keep recursive blocks, run one after the other, keep recursive blocks. -/
theorem PhasesProduce.recBlocksFrom {ps : List PipelinePhase} {p p' : Program}
    (h : PhasesProduce ps p p') (hk : ∀ pp ∈ ps, pp.KeepsRecBlocks) :
    Program.RecBlocksFrom p p' := by
  induction h with
  | nil => exact fun _ _ h => h
  | cons hp _ ih =>
    exact fun fs md hm => hk _ (List.mem_cons_self ..) _ _ hp fs md
      (ih (fun pp hpp => hk pp (List.mem_cons_of_mem _ hpp)) fs md hm)

/-- The declaration `d` when it is not a procedure. -/
private def nonProc : Decl → Option Decl
  | .proc _ _ => none
  | d => some d

/-- A program with the same declarations other than procedures, at the same positions, has
    only recursive blocks of the other. -/
private theorem recBlocksFrom_of_map {p q : Program}
    (h : q.decls.map nonProc = p.decls.map nonProc) : Program.RecBlocksFrom p q := by
  intro fs md hm
  have hs : some (Decl.recFuncBlock fs md) ∈ p.decls.map nonProc := by
    rw [← h]; exact List.mem_map_of_mem (f := nonProc) hm
  obtain ⟨d, hd, he⟩ := List.mem_map.1 hs
  cases d <;> simp_all [nonProc]

/-- `runProgramTyped` keeps every declaration that is not a procedure at its position. -/
private theorem runProgramTyped_nonProc
    (f : TypeSpec.TypeScopes → Statement → CoreTransformM (Option (List Statement)))
    (p : Program) (tl : Option (List String))
    (cc : Option (TypeSpec.TypeScopes → Command → CoreTransformM (Option (List Command))))
    (cb : Option (Procedure → DetCFG → CoreTransformM (Bool × DetCFG))) :
    Post (runProgramTyped f p tl cc cb)
      (fun r => r.2.decls.map nonProc = p.decls.map nonProc) := by
  unfold runProgramTyped
  refine .bind (Post.true _) fun _ _ => ?_
  refine .bind (Post.forIn_list _ (fun b => b.2.map nonProc = p.decls.map nonProc) rfl ?_)
    fun b h => ?_
  · rintro ⟨d, i⟩ hx b hb
    dsimp only
    repeat' first
      | exact .pure hb
      | exact Post.throw
      | split
      | refine .bind (Post.true _) fun _ _ => ?_
    all_goals
      refine .pure ?_
      rw [List.mem_zipIdx_iff_getElem?] at hx
      simp only [ForInStep.value]
      rw [List.map_set, hb]
      apply List.ext_getElem?
      intro j
      rw [List.getElem?_set]
      split <;> (try split) <;> simp_all [List.getElem?_map, nonProc]
  · obtain ⟨_, _⟩ := b
    exact .bind (Post.true _) fun _ _ => .pure h

/-- Declaring the generated types keeps the recursive blocks of the transform it follows. -/
private theorem declareGeneratedTypes_recBlocks (pre : String) (taken : Std.HashSet String)
    (t : CoreTransformM (Bool × Program)) (p : Program)
    (h : Post t (fun r => Program.RecBlocksFrom p r.2)) :
    Post (declareGeneratedTypes pre taken t) (fun r => Program.RecBlocksFrom p r.2) := by
  unfold declareGeneratedTypes
  refine .bind (Post.true _) fun _ _ => ?_
  refine .bind h fun r hr => ?_
  refine .bind (Post.true _) fun _ _ => ?_
  dsimp only
  split
  · exact .pure hr
  · exact .bind (Post.true _) fun _ _ => .pure fun fs md hm => hr fs md (by
      simpa [Decl.opaqueType] using hm)

/-- The procedure filter keeps recursive blocks: its output's declarations are a filter of its
    input's. -/
theorem filterProceduresPhase_keepsRecBlocks (procs : List String) (keep : Bool) :
    (filterProceduresPipelinePhase procs keep).KeepsRecBlocks := fun _ _ hp fs md hm => by
  obtain ⟨k, h⟩ := filterProceduresPhase_decls hp
  rw [h] at hm
  exact (List.mem_filter.1 hm).1

/-- A phase asserting a fact keeps recursive blocks: it returns its input. -/
theorem assertFactPhase_keepsRecBlocks (f : ProgramFact) (hc : f.check?.isSome = true) :
    (assertFactPhase f hc).KeepsRecBlocks := fun _ _ hp => by
  rw [assertFactPhase_output hp]; exact fun _ _ h => h

/-- CFG loop elimination keeps recursive blocks: it rewrites procedures only. -/
theorem cfgLoopElimPhase_keepsRecBlocks : cfgLoopElimPipelinePhase.KeepsRecBlocks :=
  fun p _ hp => by
  have hc : Post (CFGLoopElim.cfgLoopElim p)
      (fun r => r.2.decls.map nonProc = p.decls.map nonProc) :=
    runProgramTyped_nonProc _ p none _ _
  refine hp.of_post (Q := Program.RecBlocksFrom p) fun _ ⟨_, _⟩ _ hr => ?_
  simp only [cfgLoopElimPipelinePhase] at hr
  obtain ⟨_, ht, rfl⟩ := Transform.recordIdentPrefixes_run hr
  have h := (Post.bind (Post.true _) fun _ _ => hc) _ _ _ ht
  exact recBlocksFrom_of_map (by simpa only [Program.addIdentPrefixes_decls] using h)

/-- Call elimination keeps recursive blocks: it rewrites procedures and adds type
    declarations. -/
theorem callElimPhase_keepsRecBlocks : callElimPipelinePhase.KeepsRecBlocks :=
  fun p _ hp => by
  have hok :
      Post (CallElim.callElim' p (CallElim.chosenPrefix p) (CallElim.chosenTyPrefix p))
        (fun r => Program.RecBlocksFrom p r.2) :=
    declareGeneratedTypes_recBlocks _ _ _ p ((runProgramTyped_nonProc _ p none _ _).mono
      fun _ h => recBlocksFrom_of_map h)
  refine hp.of_post (Q := Program.RecBlocksFrom p) fun _ ⟨_, _⟩ _ hr => ?_
  simp only [callElimPipelinePhase] at hr
  obtain ⟨_, -, _, _, ht, -, rfl⟩ := Transform.withClaimedPrefixes_run hr
  have h := (Post.bind (Post.true _) fun _ _ => .bind (Post.true _) fun _ _ =>
    .bind (Post.true _) fun _ _ => hok) _ _ _ ht
  exact fun fs md hm => h fs md (by simpa only [Program.addIdentPrefixes_decls] using hm)

/-- Each recursive block the ascription-erasing phase outputs is a block of its input, or that
    block with the ascriptions of its members erased. -/
theorem eraseAscriptionsPhase_recBlocksErasedFrom {p p' : Program}
    (hp : eraseAscriptionsPipelinePhase.Produces p p') : Program.RecBlocksErasedFrom p p' :=
  hp.of_post (Q := Program.RecBlocksErasedFrom p) (by
    simp only [eraseAscriptionsPipelinePhase, modelPreservingPipelinePhase]
    split
    · exact .pure fun fs md hm => ⟨fs, hm, .inl rfl⟩
    · refine .pure fun fs md hm => ?_
      simp only [Program.eraseAscriptions, Program.mapExprs, List.mem_map] at hm
      obtain ⟨d, hd, he⟩ := hm
      cases d <;> simp only [Decl.mapExprs, Decl.recFuncBlock.injEq, reduceCtorEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨_, hd, .inr rfl⟩)

/-- The type-checking phase with no factory returns the declarations `Core.typeCheck` returns. -/
theorem typeCheckPhase_decls {options : VerifyOptions} {moreFns : Lambda.Factory CoreLParams}
    {p p' : Program} (hp : (typeCheckPipelinePhase options none moreFns).Produces p p') :
    ∃ p₁, Core.typeCheck options p none moreFns = .ok p₁ ∧ p'.decls = p₁.decls :=
  hp.of_post (Q := fun q => ∃ p₁, Core.typeCheck options p none moreFns = .ok p₁ ∧
      q.decls = p₁.decls) (by
    simp only [typeCheckPipelinePhase, modelPreservingPipelinePhase]
    split
    · exact .pure ⟨_, ‹_›, by
        simp [Program.withCollectedIdentPrefixes, Program.addIdentPrefixes_decls]⟩
    · exact Post.throw)

/-- A property `Q b` that every successful run of `termCheck` on `p`, its type variables
    avoiding the names `p.takenWithPrefix b termTyVarPrefix`, gives its output's declarations
    holds, for some `b`, of the declarations of every program the termination-check phase
    produces from `p`. -/
theorem termCheckPhase_of_post {p p' : Program} (hp : termCheckPipelinePhase.Produces p p')
    {Q : Bool → List Decl → Prop}
    (h : ∀ b, Post (TermCheck.termCheck p (p.takenWithPrefix b TermCheck.termTyVarPrefix))
      fun r => Q b r.2.decls) :
    ∃ b, Q b p'.decls :=
  hp.of_post (Q := fun q => ∃ b, Q b q.decls) (by
    show Post (Transform.recordIdentPrefixes [abstractTyPrefix] p
      (Transform.withClaimedPrefixes "termCheck" [TermCheck.termTyVarPrefix] p
        (fun free => TermCheck.termCheck p (p.takenWithPrefix (!free) TermCheck.termTyVarPrefix))
        (recorded := fun changed out => if changed then
          TermCheck.termTyVarPrefix :: TermCheck.lemmaPrefixes p out else []))) _
    have hQ (q : Program) (pfxs : List String) (hq : ∃ b, Q b q.decls) :
        ∃ b, Q b (q.addIdentPrefixes pfxs).decls := by
      simpa only [Program.addIdentPrefixes_decls] using hq
    exact Post.recordIdentPrefixes (Post.withClaimedPrefixes
      (fun free => (h (!free)).mono fun _ hr => ⟨_, hr⟩) hQ) hQ)

end -- public section

end Core
