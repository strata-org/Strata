/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.TrivialPassesCorrect
public import Strata.Languages.Cortex.PruneUnreachable
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.AST
import all Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.PruneUnreachable
import all Strata.DL.Imperative.CFG
import Strata.DL.Imperative.CFGProps
import Strata.Languages.Cortex.LangDefProps

/-! # Correctness of `PruneUnreachable`

`PruneUnreachable.run` drops the blocks of each body that no path from the entry reaches
(`pruneBlocks`), and refuses a body with handlers. A run only fetches blocks its entry reaches,
since the search that decides reachability is closed under successors
(`Imperative.CFG.reachableLabels_closed`), so a run of a body is a run of its pruned body. The
relation reads a body beyond the blocks a run fetches in two places, which the theorem's premises
make agree:

- the constrained variables of a frame (`constrainedVars`) are those of its procedure's
  parameters and of the body's `init`s, the last one of a name first: with one declared type per name, and every declared name declared in a
  reachable block, the pruned body gives each name the same constrained type (`Body.Prunable`);
- the initial-environment well-formedness reads which variables a body uses and declares, and
  the parameters of the procedure the entry frame names, which the pruned program has with its
  body pruned.

The successor map of a body keeps the last block of a label and a fetch the first, so the labels
must also be distinct.

## Key theorems

- `pruneUnreachable_overapproximates`: the pass trace-overapproximates its input, up to equal
  traces and equal environments, for an input whose bodies pass `Body.Prunable`, from an entry
  whose frame's body is the body of the procedure the frame names.
- `run_eq`: what the pass returns.

## Key definitions

- `pruneBlocks`, `pruneProc`, `Body.inits`, `Body.Prunable`, `UnorderedProgram.bodiesPrunable`.
-/

namespace Cortex.PruneUnreachable

open Imperative Lambda Strata.Logic Imperative.Specification.Transform Cortex.Sem

public section

/-! ## The pass -/

/-- The body `b` without the blocks that no path from its entry reaches. -/
@[expose] def pruneBlocks (b : Body) : Body :=
  { b with cfg := { b.cfg with
      blocks := b.cfg.blocks.filter fun (l, _) => b.cfg.reachableLabels.contains l } }

/-- The procedure `p` with its body pruned (`pruneBlocks`). -/
@[expose] def pruneProc (p : Procedure) : Procedure := { p with body := p.body.map pruneBlocks }

/-- A pruned body is the body without its unreached blocks, and has no handlers. -/
private theorem pruneBody_ok {b b' : Body} (h : pruneBody b = .ok b') :
    b' = pruneBlocks b ∧ b.handlers = [] := by
  unfold pruneBody Body.refuseHandlers at h
  by_cases he : b.handlers.isEmpty
  · simp only [he, ite_true, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    exact ⟨h.symm, List.isEmpty_iff.1 he⟩
  · simp [he, bind, Except.bind] at h

/-- A procedure the pass accepts is pruned, and its body has no handlers. -/
private theorem pruneProc_ok {p q : Procedure}
    (h : (do return { p with body := ← p.body.mapM pruneBody } : Except String Procedure) =
      .ok q) :
    q = pruneProc p ∧ ∀ b, p.body = some b → b.handlers = [] := by
  cases hpb : p.body with
  | none =>
    simp only [bind, Except.bind, hpb, Option.mapM_none, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨by simp [pruneProc, hpb], nofun⟩
  | some b =>
    cases hp : pruneBody b with
    | error e => simp [hpb, hp, bind, Except.bind, Functor.map, Except.map] at h
    | ok b' =>
      simp only [bind, Except.bind, hpb, Option.mapM_some, Functor.map, Except.map, hp, pure,
        Except.pure, Except.ok.injEq] at h
      obtain ⟨rfl, hh⟩ := pruneBody_ok hp
      subst h
      exact ⟨by simp [pruneProc, hpb], fun c hc => by cases hc; exact hh⟩

/-- On a program whose bodies have no handlers, the pass prunes every body; it refuses a program
with a body that has handlers. -/
theorem run_eq {Γ Γ' : UnorderedProgram} (h : run Γ = .ok Γ') :
    Γ' = { Γ with procedures := Γ.procedures.map pruneProc } ∧
      ∀ p ∈ Γ.procedures, ∀ b, p.body = some b → b.handlers = [] := by
  have hl : ∀ (ps ps' : List Procedure),
      ps.mapM (fun p => do return { p with body := ← p.body.mapM pruneBody }) = .ok ps' →
      ps' = ps.map pruneProc ∧ ∀ p ∈ ps, ∀ b, p.body = some b → b.handlers = [] := by
    intro ps
    induction ps with
    | nil => intro ps' h; cases h; exact ⟨rfl, nofun⟩
    | cons p ps ih =>
      intro ps' h
      rw [List.mapM_cons] at h
      simp only [bind, Except.bind] at h
      split at h
      · cases h
      · next q hq =>
        split at h
        · cases h
        · next qs hqs =>
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          obtain ⟨rfl, hh⟩ := pruneProc_ok hq
          obtain ⟨rfl, hhs⟩ := ih qs hqs
          exact ⟨rfl, fun r hr => (List.mem_cons.1 hr).elim (· ▸ hh) (hhs r)⟩
  simp only [run, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · next ps hps =>
    cases h
    obtain ⟨rfl, hh⟩ := hl _ _ hps
    exact ⟨rfl, hh⟩

/-! ## The premises -/

/-- The variables the `init`s of the body `b` declare, with their declared types, in order. -/
@[expose] def _root_.Cortex.Body.inits (b : Body) : List (Core.Expression.Ident × LTy) :=
  b.cfg.blocks.flatMap fun lb => lb.2.cmds.filterMap fun
    | .cmd (.init x t _ _) => some (x, t)
    | _ => none

/-- The static checks of a body that pruning needs: distinct block labels, one declared type per
variable name, every variable an `init` declares declared by an `init` of a block the entry
reaches, and every array type the body mentions mentioned by a block the entry reaches, so that
the program's array types (`arrayTys`), which the relation and the models of the heap read, do
not change. -/
@[expose] def _root_.Cortex.Body.Prunable (b : Body) : Prop :=
  (b.cfg.blocks.map Prod.fst).Nodup ∧
    (∀ a ∈ b.inits, ∀ a' ∈ b.inits, a.1.name = a'.1.name → a.2 = a'.2) ∧
    (∀ a ∈ b.inits, ∃ a' ∈ (pruneBlocks b).inits, a'.1 = a.1) ∧
    ∀ t ∈ bodyArrayTys b, t ∈ bodyArrayTys (pruneBlocks b)

instance : DecidablePred Body.Prunable := fun b => by unfold Body.Prunable; infer_instance

/-- Every body of a procedure of `Γ` passes `Body.Prunable`. -/
@[expose] def _root_.Cortex.UnorderedProgram.bodiesPrunable (Γ : UnorderedProgram) : Prop :=
  ∀ p ∈ Γ.procedures, ∀ b, p.body = some b → b.Prunable

instance : DecidablePred UnorderedProgram.bodiesPrunable := fun Γ => by
  unfold UnorderedProgram.bodiesPrunable; infer_instance

/-! ## Pruned bodies -/

/-- A filter on keys keeps the lookup of a kept key. -/
private theorem lookup_filter {β : Type} (q : String × β → Bool) (k : String → Bool)
    (hq : ∀ l v, q (l, v) = k l) {t : String} (ht : k t = true) :
    ∀ bs : List (String × β), (bs.filter q).lookup t = bs.lookup t
  | [] => rfl
  | (l, v) :: bs => by
    have ih := lookup_filter q k hq ht bs
    rw [List.filter_cons, hq]
    by_cases hl : t = l
    · subst hl; simp [ht]
    · have hb : (t == l) = false := by simp [hl]
      cases hk : k l <;> simp [List.lookup_cons, ih, hb]

/-- The pruned body has the blocks of the reached labels. -/
private theorem lookup_pruneBlocks {b : Body} {t : Label} (ht : t ∈ b.cfg.reachableLabels) :
    (pruneBlocks b).cfg.blocks.lookup t = b.cfg.blocks.lookup t :=
  lookup_filter _ (b.cfg.reachableLabels.contains ·) (fun _ _ => rfl)
    (Std.HashSet.mem_iff_contains.1 ht) _

/-- A block of the pruned body is a block of the body. -/
private theorem mem_pruneBlocks {b : Body} {lb : Label × LBlock}
    (h : lb ∈ (pruneBlocks b).cfg.blocks) : lb ∈ b.cfg.blocks :=
  (List.mem_filter.1 h).1

/-- The successors of a reached block are reached, for distinct labels. -/
private theorem reached_targets {b : Body} (hn : (b.cfg.blocks.map Prod.fst).Nodup) {t : Label}
    (ht : t ∈ b.cfg.reachableLabels) {blk : LBlock} (hl : b.cfg.blocks.lookup t = some blk)
    {s : Label} (hs : s ∈ blk.transfer.targets) : s ∈ b.cfg.reachableLabels := by
  refine CFG.reachableLabels_closed ht ?_
  rw [CFG.succMap_getD hn, hl]
  exact hs

/-- An `init` of the pruned body is an `init` of the body. -/
private theorem inits_pruneBlocks {b : Body} {a : Core.Expression.Ident × LTy}
    (h : a ∈ (pruneBlocks b).inits) : a ∈ b.inits := by
  simp only [Body.inits, List.mem_flatMap] at h ⊢
  obtain ⟨lb, hlb, ha⟩ := h
  exact ⟨lb, mem_pruneBlocks hlb, ha⟩

/-! ## The constrained variables of a pruned body -/

/-- The constrained variables among the declarations `as`: each with the constrained type its
type names. -/
private def cvOf (Γ : UnorderedProgram) (as : List (Core.Expression.Ident × LTy)) :
    List (String × String) :=
  as.filterMap fun a => (constrainedName? Γ a.2).map (a.1.name, ·)

/-- The constrained variables of a body are those of its `init`s, the last first, before those
of the parameters. -/
private theorem constrainedVars_eq (Γ : UnorderedProgram)
    (ps : List (Core.Expression.Ident × LTy)) (b : Body) :
    constrainedVars Γ ps (some b) = (cvOf Γ b.inits).reverse ++ constrainedVars Γ ps none := by
  have hcmds : ∀ (cs : List IRCmd) (m : List (String × String)),
      cs.foldl (fun m c => match c with
        | .cmd (.init x t _ _) => addConstrainedVar Γ m x t
        | _ => m) m =
      (cvOf Γ (cs.filterMap fun
        | .cmd (.init x t _ _) => some (x, t)
        | _ => none)).reverse ++ m := by
    intro cs
    induction cs with
    | nil => intro m; rfl
    | cons c cs ih =>
      intro m
      rw [List.foldl_cons, ih]
      rcases c with ⟨_ | _ | _ | _ | _⟩ | _ <;>
        simp only [List.filterMap_cons, cvOf] <;>
        try (simp only [addConstrainedVar]; split <;> simp_all)
  have hblocks : ∀ (bs : List (Label × LBlock)) (m : List (String × String)),
      bs.foldl (fun m (lb : Label × LBlock) => lb.2.cmds.foldl (fun m c => match c with
        | .cmd (.init x t _ _) => addConstrainedVar Γ m x t
        | _ => m) m) m =
      (cvOf Γ (bs.flatMap fun lb => lb.2.cmds.filterMap fun
        | .cmd (.init x t _ _) => some (x, t)
        | _ => none)).reverse ++ m := by
    intro bs
    induction bs with
    | nil => intro m; rfl
    | cons lb bs ih =>
      intro m
      rw [List.foldl_cons, ih, hcmds]
      simp [cvOf, List.flatMap_cons, List.filterMap_append]
  exact hblocks b.cfg.blocks _

/-- A lookup in an appended list is the first list's, or else the second's. -/
private theorem lookup_append (n : String) :
    ∀ (A M : List (String × String)), (A ++ M).lookup n = (A.lookup n).or (M.lookup n)
  | [], _ => rfl
  | (k, v) :: A, M => by
    simp only [List.cons_append, List.lookup_cons]
    split <;> simp [lookup_append n A M]

/-- A lookup finds a binding of the list, and finds none only when the list has none. -/
private theorem lookup_mem (n : String) :
    ∀ (A : List (String × String)),
      (∀ v, A.lookup n = some v → (n, v) ∈ A) ∧ (A.lookup n = none → ∀ v, (n, v) ∉ A)
  | [] => ⟨nofun, fun _ _ h => nomatch h⟩
  | (k, w) :: A => by
    obtain ⟨ih₁, ih₂⟩ := lookup_mem n A
    simp only [List.lookup_cons]
    split
    · next he =>
      have hk : n = k := beq_iff_eq.1 he
      subst hk
      exact ⟨fun v h => by cases h; exact .head _, nofun⟩
    · next he =>
      have hk : n ≠ k := fun h => by simp [h] at he
      refine ⟨fun v h => .tail _ (ih₁ v h), fun h v hv => ?_⟩
      rcases List.mem_cons.1 hv with hv | hv
      · cases hv; exact hk rfl
      · exact ih₂ h v hv

/-- Two lists with the same bindings of `n`, the second binding `n` to at most one value, look `n`
up the same way in front of any list. -/
private theorem lookup_append_congr {n : String} {A A' : List (String × String)}
    (hU' : ∀ v w, (n, v) ∈ A' → (n, w) ∈ A' → v = w)
    (hm : ∀ v, (n, v) ∈ A ↔ (n, v) ∈ A') (M : List (String × String)) :
    (A ++ M).lookup n = (A' ++ M).lookup n := by
  rw [lookup_append, lookup_append]
  obtain ⟨h₁, h₂⟩ := lookup_mem n A
  obtain ⟨h₁', h₂'⟩ := lookup_mem n A'
  cases hA : A.lookup n with
  | none =>
    cases hA' : A'.lookup n with
    | none => rfl
    | some w => exact absurd ((hm w).2 (h₁' w hA')) (h₂ hA w)
  | some v =>
    cases hA' : A'.lookup n with
    | none => exact absurd ((hm v).1 (h₁ v hA)) (h₂' hA' v)
    | some w => simp [hU' v w ((hm v).1 (h₁ v hA)) (h₁' w hA')]

/-- The constrained variables of a body that passes `Body.Prunable` look each name up as those of
its pruned body. -/
private theorem constrainedVars_pruneBlocks (Γ : UnorderedProgram) {b : Body} (hb : b.Prunable)
    (ps : List (Core.Expression.Ident × LTy)) (n : String) :
    (constrainedVars Γ ps (some (pruneBlocks b))).lookup n =
      (constrainedVars Γ ps (some b)).lookup n := by
  obtain ⟨-, hU, hR, -⟩ := hb
  have hmem : ∀ (as : List (Core.Expression.Ident × LTy)) v, (n, v) ∈ (cvOf Γ as).reverse ↔
      ∃ a ∈ as, a.1.name = n ∧ constrainedName? Γ a.2 = some v := by
    intro as v
    simp only [List.mem_reverse, cvOf, List.mem_filterMap, Option.map_eq_some_iff,
      Prod.mk.injEq]
    exact ⟨fun ⟨a, ha, w, hw, h1, h2⟩ => ⟨a, ha, h1, h2 ▸ hw⟩,
      fun ⟨a, ha, h1, h2⟩ => ⟨a, ha, v, h2, h1, rfl⟩⟩
  have huniq : ∀ (as : List (Core.Expression.Ident × LTy)), (∀ a ∈ as, a ∈ b.inits) →
      ∀ v w, (n, v) ∈ (cvOf Γ as).reverse → (n, w) ∈ (cvOf Γ as).reverse → v = w := by
    intro as hs v w hv hw
    obtain ⟨a, ha, han, hav⟩ := (hmem as v).1 hv
    obtain ⟨a', ha', han', haw⟩ := (hmem as w).1 hw
    rw [hU a (hs a ha) a' (hs a' ha') (han.trans han'.symm)] at hav
    exact Option.some.inj (hav.symm.trans haw)
  rw [constrainedVars_eq, constrainedVars_eq]
  refine lookup_append_congr (huniq _ fun a ha => ha) (fun v => ⟨fun h => ?_, fun h => ?_⟩) _
  · obtain ⟨a, ha, h1, h2⟩ := (hmem _ v).1 h
    exact (hmem _ v).2 ⟨a, inits_pruneBlocks ha, h1, h2⟩
  · obtain ⟨a, ha, h1, h2⟩ := (hmem _ v).1 h
    obtain ⟨a', ha', h'⟩ := hR a ha
    refine (hmem _ v).2 ⟨a', ha', by rw [h']; exact h1, ?_⟩
    rw [hU a' (inits_pruneBlocks ha') a ha (by rw [h'])]
    exact h2

/-- A filter on keys looks a key up as the list does when it keeps the key, and finds nothing
otherwise. -/
private theorem lookup_filter_key (q : String × String → Bool) (k : String → Bool)
    (hq : ∀ l v, q (l, v) = k l) (n : String) :
    ∀ A : List (String × String), (A.filter q).lookup n = if k n then A.lookup n else none
  | [] => by split <;> rfl
  | (l, v) :: A => by
    have ih := lookup_filter_key q k hq n A
    rw [List.filter_cons, hq]
    by_cases hl : n = l
    · subst hl
      cases hk : k n
      · simpa [hk] using ih
      · simp
    · have hb : (n == l) = false := by simp [hl]
      cases hk : k l <;> simp [List.lookup_cons, ih, hb]

/-- The checks of a variable read the constrained variables only through their lookups. -/
private theorem checkVar_congr {Γ : UnorderedProgram} {v v' : List (String × String)}
    (h : ∀ n, v'.lookup n = v.lookup n) : checkVar Γ v' = checkVar Γ v := by
  funext a x md; simp only [checkVar, h]

/-- The checks around a command read the constrained variables only through their lookups. -/
private theorem checkedCmd_congr {Γ : UnorderedProgram} {v v' : List (String × String)}
    (h : ∀ n, v'.lookup n = v.lookup n) : checkedCmd Γ v' = checkedCmd Γ v := by
  have hc := checkVar_congr (Γ := Γ) h
  have hh : havocCheck Γ v' = havocCheck Γ v := by
    funext x md; simp only [havocCheck, h]
  have hb : checkedBaseCmd Γ v' = checkedBaseCmd Γ v := by
    funext c; unfold checkedBaseCmd; split <;> simp only [hc, hh]
  funext c
  unfold checkedCmd
  split <;> simp [hb, hc, h, callPostChecks]

/-- The constrained variables of a procedure whose body passes `Body.Prunable` look each name up
as those of the procedure with its body pruned. -/
private theorem constrainedVars_pruneProc (Γ : UnorderedProgram) {p : Procedure}
    (hp : ∀ b, p.body = some b → b.Prunable)
    (ps : List (Core.Expression.Ident × LTy)) (n : String) :
    (constrainedVars Γ ps (pruneProc p).body).lookup n =
      (constrainedVars Γ ps p.body).lookup n := by
  simp only [pruneProc]
  cases hb : p.body with
  | none => rfl
  | some b => exact constrainedVars_pruneBlocks Γ (hp b hb) ps n

/-- The constrained variables of a procedure, with its body pruned, look each name up as the
procedure's do. -/
private theorem procVars_pruneProc (Γ : UnorderedProgram) {p : Procedure}
    (hp : ∀ b, p.body = some b → b.Prunable)
    (n : String) : (procVars Γ (pruneProc p)).lookup n = (procVars Γ p).lookup n := by
  simp only [procVars]
  rw [lookup_filter_key _ (fun x => !(p.outputs.map (·.1.name)).contains x) (fun _ _ => rfl),
    lookup_filter_key _ (fun x => !(p.outputs.map (·.1.name)).contains x) (fun _ _ => rfl)]
  split
  · exact constrainedVars_pruneProc Γ hp _ n
  · rfl

/-- The assumptions at entry of a procedure are those of the procedure with its body pruned. -/
private theorem entryChecks_pruneProc (Γ : UnorderedProgram) {p : Procedure}
    (hp : ∀ b, p.body = some b → b.Prunable) :
    entryChecks Γ (pruneProc p) = entryChecks Γ p := by
  simp only [entryChecks, checkVar_congr (Γ := Γ) (constrainedVars_pruneProc Γ hp _)]
  rfl

/-- The checks at a normal return of a procedure are those of the procedure with its body
pruned. -/
private theorem exitChecks_pruneProc (Γ : UnorderedProgram) {p : Procedure}
    (hp : ∀ b, p.body = some b → b.Prunable) :
    exitChecks Γ (pruneProc p) = exitChecks Γ p := by
  simp only [exitChecks, checkVar_congr (Γ := Γ) (constrainedVars_pruneProc Γ hp _)]
  rfl

/-- The globals a call passes read whether the callee has a body, not the body. -/
private theorem callGlobals_pruneProc (Γ : UnorderedProgram) (p : Procedure) :
    callGlobals Γ (pruneProc p) = callGlobals Γ p := by
  simp only [callGlobals, pruneProc, Option.isNone_map]
  rfl

/-- Pruning keeps whether a procedure is abstract. -/
private theorem isAbstract_pruneProc (p : Procedure) : (pruneProc p).isAbstract = p.isAbstract := by
  simp only [pruneProc, Procedure.isAbstract]
  cases p.body <;> rfl

/-! ## Runs of the pruned program -/

section Sim

variable {Γ : UnorderedProgram}

/-- A frame of the pruned program runs a frame of the input: its body is the input frame's
pruned, which passes `Body.Prunable` and has no handlers; its constrained variables look each
name up as the input frame's; the rest is the input frame's. -/
private structure FrRel (fr fr' : Fr) : Prop where
  body : fr'.body = pruneBlocks fr.body
  prunable : fr.body.Prunable
  handlers : fr.body.handlers = []
  throws : fr'.throws = fr.throws
  vars : ∀ n, fr'.vars.lookup n = fr.vars.lookup n
  exits : fr'.exits = fr.exits

/-- A configuration of the pruned program runs one of the input: the same block, state and
remaining commands, in the CFGs of related frames, at a reached label, with a transfer to reached
labels. -/
private def CRel (Γ : UnorderedProgram) : CConfig → CConfig → Prop
  | .atBlock cfg t s, .atBlock cfg' t' s' =>
    ∃ fr fr', cfg = fr.cfg Γ ∧ cfg' = fr'.cfg { Γ with procedures := Γ.procedures.map pruneProc } ∧
      FrRel fr fr' ∧ t = t' ∧ s = s' ∧ t ∈ fr.body.cfg.reachableLabels
  | .inBlock cfg t cs tr s, .inBlock cfg' t' cs' tr' s' =>
    ∃ fr fr', cfg = fr.cfg Γ ∧ cfg' = fr'.cfg { Γ with procedures := Γ.procedures.map pruneProc } ∧
      FrRel fr fr' ∧ t = t' ∧ cs = cs' ∧ tr = tr' ∧ s = s' ∧ t ∈ fr.body.cfg.reachableLabels ∧
      ∀ x ∈ tr.targets, x ∈ fr.body.cfg.reachableLabels
  | .returned s, .returned s' => s = s'
  | .raised s v, .raised s' v' => s = s' ∧ v = v'
  | _, _ => False

/-- The pruned program finds the pruned procedure of each name. -/
private theorem findProcedure_prune (n : ProcName) :
    UnorderedProgram.findProcedure? { Γ with procedures := Γ.procedures.map pruneProc } n =
      (Γ.findProcedure? n).map pruneProc := by
  simp only [UnorderedProgram.findProcedure?, List.find?_map]
  rfl

/-- A pruned procedure of a program whose bodies pass `Body.Prunable` mentions the array types
of the procedure. -/
private theorem procArrayTys_prune (hP : Γ.bodiesPrunable) {p : Procedure}
    (hp : p ∈ Γ.procedures) (t : LMonoTy) :
    t ∈ procArrayTys (pruneProc p) ↔ t ∈ procArrayTys p := by
  cases hb : p.body with
  | none => simp only [pruneProc, procArrayTys, hb, Option.map_none]
  | some b =>
    have h1 : t ∈ bodyArrayTys (pruneBlocks b) → t ∈ bodyArrayTys b := by
      simp only [bodyArrayTys, pruneBlocks, List.mem_flatMap, List.mem_filter]
      rintro ⟨lb, ⟨hlb, -⟩, h⟩
      exact ⟨lb, hlb, h⟩
    simp only [pruneProc, procArrayTys, hb, Option.map_some, Option.getD_some, List.mem_append]
    exact or_congr_right ⟨h1, (hP p hp b hb).2.2.2 t⟩

/-- The pruned program has the array types of an input whose bodies pass `Body.Prunable`. -/
private theorem arrayTys_prune (hP : Γ.bodiesPrunable) :
    ArrayTysKept Γ (Γ.procedures.map pruneProc) := fun t => by
  simp only [arrayTys, List.mem_eraseDups, List.mem_append, List.flatMap_map, List.mem_flatMap]
  exact or_congr_right ⟨fun ⟨p, hp, h⟩ => ⟨p, hp, (procArrayTys_prune hP hp t).1 h⟩,
    fun ⟨p, hp, h⟩ => ⟨p, hp, (procArrayTys_prune hP hp t).2 h⟩⟩

/-- The pruned program has the constrained parameters of the input. -/
private theorem procConstrained_prune :
    procConstrained { Γ with procedures := Γ.procedures.map pruneProc } = procConstrained Γ := by
  funext n
  simp only [procConstrained, ← List.map_reverse, List.find?_map]
  change (match Option.map pruneProc (List.find? (fun p => p.name == n) Γ.procedures.reverse) with
    | some p => _ | none => _) = _
  cases List.find? (fun p => p.name == n) Γ.procedures.reverse <;> rfl

/-- The summary of an uncaught exception reads the callee's `throws`, which pruning keeps. -/
private theorem raiseSummary_prune (c : IRCmd) :
    raiseSummary { Γ with procedures := Γ.procedures.map pruneProc } c = raiseSummary Γ c := by
  cases c <;> simp only [raiseSummary, raiseSummary.callSummary, findProcedure_prune] <;>
    (try cases Γ.findProcedure? _) <;> rfl

/-- The frame of a procedure's body runs as the frame of its pruned body in the pruned program. -/
private theorem frRel_procFrame (hP : Γ.bodiesPrunable)
    (hH : ∀ p ∈ Γ.procedures, ∀ b, p.body = some b → b.handlers = []) {p : Procedure}
    (hp : p ∈ Γ.procedures) {b : Body} (hb : p.body = some b) :
    FrRel (procFrame Γ p b)
      (procFrame { Γ with procedures := Γ.procedures.map pruneProc } (pruneProc p)
        (pruneBlocks b)) where
  body := rfl
  prunable := hP p hp b hb
  handlers := hH p hp b hb
  throws := rfl
  vars := procVars_pruneProc Γ (hP p hp)
  exits := exitChecks_pruneProc Γ (hP p hp)

/-- The commands a block runs in a frame of the pruned program are those it runs in the related
frame of the input. -/
private theorem blockCmds_prune {fr fr' : Fr} (h : FrRel fr fr') (blk : LBlock) :
    Fr.blockCmds { Γ with procedures := Γ.procedures.map pruneProc } fr' blk =
      Fr.blockCmds Γ fr blk := by
  simp only [Fr.blockCmds, checkedCmd_procs procConstrained_prune, checkedCmd_congr h.vars,
    h.exits]

/-- A block that the CFG of a frame of the input has at a reached label is the block the CFG of
the related frame of the pruned program has there. -/
private theorem lookup_prune {fr fr' : Fr} (h : FrRel fr fr') {t : Label}
    (ht : t ∈ fr.body.cfg.reachableLabels) {blk : IBlock}
    (hl : List.lookup t (fr.cfg Γ).blocks = some blk) :
    List.lookup t (fr'.cfg { Γ with procedures := Γ.procedures.map pruneProc }).blocks =
      some blk := by
  obtain ⟨b, hb, rfl⟩ := lookup_frCfg.1 hl
  refine lookup_frCfg.2 ⟨b, by rw [h.body, lookup_pruneBlocks ht]; exact hb, ?_⟩
  rw [blockCmds_prune h b, h.body, h.throws]
  rfl

/-- A block of the CFG of a frame whose body has no handlers is covered by no handler. -/
private theorem handlerFor_nil {fr : Fr} (h : fr.body.handlers = []) {t : Label} {blk : IBlock}
    (hl : List.lookup t (fr.cfg Γ).blocks = some blk) (ty : LMonoTy) :
    blk.handlerFor? Γ ty = none := by
  obtain ⟨b, -, rfl⟩ := lookup_frCfg.1 hl
  simp [IBlock.handlerFor?, h]

/-- **Runs of the input are runs of the pruned program.** A run of the input from a configuration
related to one of the pruned program is a run of the pruned program from that configuration, to
a related one. By mutual induction over commands, calls and bodies. -/
private theorem runs_prune (hP : Γ.bodiesPrunable)
    (hH : ∀ p ∈ Γ.procedures, ∀ b, p.body = some b → b.handlers = [])
    {c c' : CConfig} {evs : Trace Core.Expression}
    (h : ReflTransTrace (StepCortex Γ (EvalIRCmd Γ)) c evs c') {d : CConfig} (hd : CRel Γ c d) :
    ∃ d', ReflTransTrace (StepCortex { Γ with procedures := Γ.procedures.map pruneProc }
      (EvalIRCmd { Γ with procedures := Γ.procedures.map pruneProc })) d evs d' ∧
        CRel Γ c' d' := by
  have hiso : ∀ n, (UnorderedProgram.findProcedure?
      { Γ with procedures := Γ.procedures.map pruneProc } n).isSome =
      (Γ.findProcedure? n).isSome := fun n => by rw [findProcedure_prune, Option.isSome_map]
  refine EvalIRCmd.rec_1
    (motive_1 := fun s c s' evs _ =>
      EvalIRCmd { Γ with procedures := Γ.procedures.map pruneProc } s c s' evs)
    (motive_2 := fun s lhs n args md s' evs _ =>
      CallProc { Γ with procedures := Γ.procedures.map pruneProc } s lhs n args md s' evs)
    (motive_3 := fun p s₀ evs r _ => p ∈ Γ.procedures →
      RunBody { Γ with procedures := Γ.procedures.map pruneProc } (pruneProc p) s₀ evs r)
    (motive_4 := fun c evs c' _ => ∀ d, CRel Γ c d →
      ∃ d', ReflTransTrace (StepCortex { Γ with procedures := Γ.procedures.map pruneProc }
        (EvalIRCmd { Γ with procedures := Γ.procedures.map pruneProc })) d evs d' ∧ CRel Γ c' d')
    (motive_5 := fun c evs c' _ => ∀ d, CRel Γ c d →
      ∃ d', StepCortex { Γ with procedures := Γ.procedures.map pruneProc }
        (EvalIRCmd { Γ with procedures := Γ.procedures.map pruneProc }) d evs d' ∧ CRel Γ c' d')
    (motive_6 := fun c evs c' _ => ∀ d, CRel Γ c d →
      ∃ d', StepCortex { Γ with procedures := Γ.procedures.map pruneProc }
        (EvalIRCmd { Γ with procedures := Γ.procedures.map pruneProc }) d evs d' ∧ CRel Γ c' d')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ h d hd
  · intro s c s' evs hev hw hr hn hh
    exact .baseState (by rw [eraseCmd_procs]; exact hev) hw (by rw [eraseCmd_procs]; exact hr) hn
      (by rw [sfReads_procs]; exact hh)
  · intro s c σ evs hr hev
    exact .check (by rw [eraseCmd_procs]; exact hr) (by rw [eraseCmd_procs]; exact hev)
  · intro s c σ' evs hc hn hev hw hl hr
    exact .baseHeap (by rw [sfReads_procs]; exact hc) hn (by rw [eraseCmd_procs]; exact hev) hw hl
      (by rw [eraseCmd_procs]; exact hr)
  · intro s loc rhs md s' hn hl
    exact .setLoc hn (EvalCLoc.congr ceval_procs.symm rfl fieldMonoTy_procs.symm
      checkedConstraint_procs.symm hn hl)
  · intro s x ty inits md cd v h₁ h' σ' hc hn hw hv hu hov
    exact .new hc hn (by rw [newWrites_procs, listedFields_procs]; exact hw) hv hu
      (by rw [objConstrained_procs]; exact hov)
  · intro s x obj ty md v mty b σ' hm ho htt hv hu
    exact .instanceOf hm (by rw [ceval_procs]; exact ho) (by rw [typeTest_procs]; exact htt) hv hu
  · intro s x ety len md t n v h' σ' hty hat hinh hl hint hnew hv hu
    rw [← negLenEvents_procs]
    exact .newArray hty ((arrayTys_prune hP _).2 hat) (by rw [elemInhabited_procs]; exact hinh)
      (by rw [ceval_procs]; exact hl) hint (by rw [newArr_procs (arrayTys_prune hP)]; exact hnew)
      hv hu
  · intro s x arr idx ety md a i t w σ' ha hal hi hint hty hat hw hv hu
    rw [← boundsEvents_procs]
    exact .readElem (by rw [ceval_procs]; exact ha) hal (by rw [ceval_procs]; exact hi) hint
      hty ((arrayTys_prune hP _).2 hat) (by rw [eraseMono_procs]; exact hw) hv hu
  · intro s arr idx rhs ety md a i w t h' ha hal hi hint hw hs hty hat hwt hwr
    rw [← boundsEvents_procs, ← checkEvents_procs, ← checkOf_procs]
    exact .writeElem (by rw [ceval_procs]; exact ha) hal (by rw [ceval_procs]; exact hi)
      hint (by rw [ceval_procs]; exact hw) hs hty ((arrayTys_prune hP _).2 hat)
      (by rw [eraseMono_procs]; exact hwt) (by rw [eraseMono_procs]; exact hwr)
  · intro s x arr md a n σ' ha hal hn hv hu
    exact .arrayLength (by rw [ceval_procs]; exact ha) hal hn hv hu
  · intro s x obj arr md v a b σ' ho ha hct hv hu
    exact .instanceOfComponent (by rw [ceval_procs]; exact ho) (by rw [ceval_procs]; exact ha)
      (by rw [componentTest_procs]; exact hct) hv hu
  · intro s e md v ho hs
    exact .throw (by rw [ceval_procs]; exact ho) hs
  · exact .snapshot
  · exact fun _ ih => .call ih
  · intro s lhs owner meth r rs md v t s' evs ho hd _ ih
    have hpre : callPreChecks { Γ with procedures := Γ.procedures.map pruneProc } =
        callPreChecks Γ := by
      funext q args md; simp only [callPreChecks, procConstrained_prune]; rfl
    rw [← stateCheckEvents_procs, ← hpre]
    refine .virtualCall (by rw [ceval_procs]; exact ho) hd ?_
    rw [dispatch_procs hiso]
    exact ih
  · intro s lhs n args md p σ₀ evs sE outs σG σ' hfp habs hcf hs₀ hnu _ hnd hrd hgb hrel hup ih
    have hp := List.mem_of_find?_eq_some hfp
    rw [← entryChecks_pruneProc Γ (hP p hp), ← checkEvents_procs, ← requiresEvents_procs,
      ← ensuresEvents_procs]
    refine .normal (p := pruneProc p) (by rw [findProcedure_prune, hfp]; rfl)
      (by rw [isAbstract_pruneProc]; exact habs)
      (by rw [callFrame_procs]; unfold CallFrame; rw [callGlobals_pruneProc]; exact hcf) hs₀
      (by rw [eraseExpr_procs]; exact hnu)
      (ih hp) hnd hrd (by unfold GlobalsBack; rw [callGlobals_pruneProc]; exact hgb) hrel hup
  · intro s lhs n args md p σ₀ evs sE v σG hfp habs hcf hs₀ hnu _ hnd hgb ih
    have hp := List.mem_of_find?_eq_some hfp
    rw [← entryChecks_pruneProc Γ (hP p hp), ← checkEvents_procs, ← requiresEvents_procs]
    refine .raised (p := pruneProc p) (by rw [findProcedure_prune, hfp]; rfl)
      (by rw [isAbstract_pruneProc]; exact habs)
      (by rw [callFrame_procs]; unfold CallFrame; rw [callGlobals_pruneProc]; exact hcf) hs₀
      (by rw [eraseExpr_procs]; exact hnu)
      (ih hp) hnd (by unfold GlobalsBack; rw [callGlobals_pruneProc]; exact hgb)
  · intro s lhs n args md p σ₀ σ₁ outs σG σ' _ hfp habs hcf hs₀ hhav hh hgr hs₁ hnd hrd hgb hrel
      hup
    have hp := List.mem_of_find?_eq_some hfp
    rw [← entryChecks_pruneProc Γ (hP p hp), ← checkEvents_procs, ← requiresEvents_procs,
      ← assumeEnsuresEvents_procs]
    refine .abstract (p := pruneProc p) (by rw [findProcedure_prune, hfp]; rfl)
      (by rw [isAbstract_pruneProc]; exact habs)
      (by rw [callFrame_procs]; unfold CallFrame; rw [callGlobals_pruneProc]; exact hcf) hs₀ hhav
      hh (by rw [cortexGrows_procs (arrayTys_prune hP)]; exact hgr) hs₁ hnd hrd
      (by unfold GlobalsBack; rw [callGlobals_pruneProc]; exact hgb) hrel hup
  · intro p b s₀ evs sE hb _ ih hp
    obtain ⟨d', htr, hd'⟩ := ih (.atBlock
      ((procFrame { Γ with procedures := Γ.procedures.map pruneProc } (pruneProc p)
        (pruneBlocks b)).cfg { Γ with procedures := Γ.procedures.map pruneProc })
      (pruneBlocks b).cfg.entry s₀)
      ⟨_, _, rfl, rfl, frRel_procFrame hP hH hp hb, rfl, rfl, CFG.entry_mem_reachableLabels _⟩
    cases d' <;> simp only [CRel] at hd'
    subst hd'
    exact .returned (by simp [pruneProc, hb]) htr
  · intro p b s₀ evs sE v hb _ ih hp
    obtain ⟨d', htr, hd'⟩ := ih (.atBlock
      ((procFrame { Γ with procedures := Γ.procedures.map pruneProc } (pruneProc p)
        (pruneBlocks b)).cfg { Γ with procedures := Γ.procedures.map pruneProc })
      (pruneBlocks b).cfg.entry s₀)
      ⟨_, _, rfl, rfl, frRel_procFrame hP hH hp hb, rfl, rfl, CFG.entry_mem_reachableLabels _⟩
    cases d' <;> simp only [CRel] at hd'
    obtain ⟨rfl, rfl⟩ := hd'
    exact .raised (by simp [pruneProc, hb]) htr
  · exact fun c d hd => ⟨d, .refl d, hd⟩
  · intro x e y r z _ _ ih ih' d hd
    obtain ⟨d₁, h₁, hd₁⟩ := ih d hd
    obtain ⟨d₂, h₂, hd₂⟩ := ih' d₁ hd₁
    exact ⟨d₂, .step _ _ _ _ _ h₁ h₂, hd₂⟩
  · exact fun _ ih => ih
  · intro cfg t c cs tr s s' v evs ty h blk _ _ _ hl hh _ _ d hd
    cases d <;> simp only [CRel] at hd
    obtain ⟨fr, fr', rfl, -, hfr, -⟩ := hd
    exact absurd hh (by rw [handlerFor_nil hfr.handlers hl]; exact nofun)
  · intro cfg t c cs tr s s' v evs ty th blk _ hx hty hl hhf hth ih d hd
    cases d <;> simp only [CRel] at hd
    obtain ⟨fr, fr', rfl, rfl, hfr, rfl, rfl, rfl, rfl, ht, -⟩ := hd
    exact ⟨.raised s' v, .cmd_uncaught_throws ih hx hty (lookup_prune hfr ht hl)
      (by rw [handlerFor_procs]; exact hhf) hth, rfl, rfl⟩
  · intro cfg t c cs tr s s' v evs ty blk _ hx hty hl hhf hth ih d hd
    cases d <;> simp only [CRel] at hd
    obtain ⟨fr, fr', rfl, rfl, hfr, rfl, rfl, rfl, rfl, ht, -⟩ := hd
    refine ⟨.returned { s' with exn := none }, ?_, rfl⟩
    have hu : uncaughtEvents { Γ with procedures := Γ.procedures.map pruneProc } =
        uncaughtEvents Γ := by
      funext f σ c
      simp only [uncaughtEvents, raiseSummary_prune]
    rw [← hu]
    exact .cmd_uncaught_nothrows ih hx hty (lookup_prune hfr ht hl)
      (by rw [handlerFor_procs]; exact hhf) hth
  · intro cfg t lhs args md cs tr s p a n x ty pre y w σ' hfp hin ha hn hpre hun hl hst hsafe hu
      d hd
    cases d <;> simp only [CRel] at hd
    obtain ⟨fr, fr', rfl, rfl, hfr, rfl, rfl, rfl, rfl, ht, htr⟩ := hd
    rw [← unwrapEvent_procs]
    exact ⟨_, .unwrapNull (p := pruneProc p) (by rw [findProcedure_prune, hfp]; rfl)
      hin ha (by rw [ceval_procs]; exact hn) hpre (by rw [unwrapFails_procs]; exact hun) hl hst
      hsafe hu, fr, fr', rfl, rfl, hfr, rfl, rfl, rfl, rfl, ht, htr⟩
  · intro cfg t f m b hl d hd
    cases d <;> simp only [CRel] at hd
    obtain ⟨fr, fr', rfl, rfl, hfr, rfl, rfl, ht⟩ := hd
    obtain ⟨b₀, hb₀, rfl⟩ := lookup_frCfg.1 hl
    exact ⟨_, .base (.fetch (lookup_prune hfr ht hl)), fr, fr', rfl, rfl, hfr, rfl, rfl, rfl,
      rfl, ht, fun x hx => reached_targets hfr.prunable.1 ht hb₀ hx⟩
  · intro cfg t c cs tr f m m' evs _ ih d hd
    cases d <;> simp only [CRel] at hd
    obtain ⟨fr, fr', rfl, rfl, hfr, rfl, rfl, rfl, rfl, ht, htr⟩ := hd
    exact ⟨_, .base (.step_cmd ih), fr, fr', rfl, rfl, hfr, rfl, rfl, rfl, rfl, ht, htr⟩
  · intro cfg t c lt lf md f m hcond d hd
    cases d <;> simp only [CRel] at hd
    obtain ⟨fr, fr', rfl, rfl, hfr, rfl, rfl, rfl, rfl, -, htr⟩ := hd
    refine ⟨_, .base (.goto_true (by simp only [cortexGuard, ceval_procs]; exact hcond)), fr, fr',
      rfl, rfl, hfr, rfl, rfl, htr lt ?_⟩
    simp only [TransferCmd.targets]
    split <;> simp
  · intro cfg t c lt lf md f m hcond d hd
    cases d <;> simp only [CRel] at hd
    obtain ⟨fr, fr', rfl, rfl, hfr, rfl, rfl, rfl, rfl, -, htr⟩ := hd
    refine ⟨_, .base (.goto_false (by simp only [cortexGuard, ceval_procs]; exact hcond)), fr,
      fr', rfl, rfl, hfr, rfl, rfl, htr lf ?_⟩
    simp only [TransferCmd.targets]
    split
    · next he => simp [beq_iff_eq.1 he]
    · simp
  · intro cfg t lt lf md f m d hd
    cases d <;> simp only [CRel] at hd
    obtain ⟨fr, fr', rfl, rfl, hfr, rfl, rfl, rfl, rfl, -, htr⟩ := hd
    exact ⟨_, .base .nondet_true, fr, fr', rfl, rfl, hfr, rfl, rfl, htr lt (by simp)⟩
  · intro cfg t lt lf md f m d hd
    cases d <;> simp only [CRel] at hd
    obtain ⟨fr, fr', rfl, rfl, hfr, rfl, rfl, rfl, rfl, -, htr⟩ := hd
    exact ⟨_, .base .nondet_false, fr, fr', rfl, rfl, hfr, rfl, rfl, htr lf (by simp)⟩
  · intro cfg t md f m d hd
    cases d <;> simp only [CRel] at hd
    obtain ⟨fr, fr', rfl, rfl, hfr, rfl, rfl, rfl, rfl, -⟩ := hd
    exact ⟨_, .base .finish, rfl⟩

end Sim

/-! ## The initial environment -/

/-- A variable the pruned body uses is one the body uses. -/
private theorem used_pruneBlocks {b : Body} {x : Core.Expression.Ident}
    (h : x ∈ (pruneBlocks b).used) : x ∈ b.used := by
  simp only [Body.used, List.mem_flatMap] at h ⊢
  obtain ⟨lb, hlb, hx⟩ := h
  exact ⟨lb, mem_pruneBlocks hlb, hx⟩

/-- A variable a body declares is one an `init` of it declares. -/
private theorem mem_declared {b : Body} {x : Core.Expression.Ident} :
    x ∈ b.declared ↔ ∃ t, (x, t) ∈ b.inits := by
  simp only [Body.declared, Body.inits, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨lb, hlb, c, hc, hx⟩
    rcases c with ⟨_ | _ | _ | _ | _⟩ | _ <;> simp only [IRCmd.declared, List.mem_singleton,
      List.not_mem_nil] at hx
    subst hx
    exact ⟨_, lb, hlb, _, hc, rfl⟩
  · rintro ⟨t, lb, hlb, c, hc, hx⟩
    rcases c with ⟨_ | _ | _ | _ | _⟩ | _ <;> simp only [Option.some.injEq, reduceCtorEq] at hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
    exact ⟨lb, hlb, _, hc, by simp [IRCmd.declared]⟩

/-- The handler table check of a body without handlers succeeds. -/
private theorem checkHandlers_nil {Γ : UnorderedProgram} {b : Body} (h : b.handlers = []) :
    b.checkHandlers Γ = .ok () := by
  simp [Body.checkHandlers, h]
  rfl

/-- The initial-environment well-formedness of a run of the input carries over to the pruned
program and the pruned frame. -/
private theorem initEnvWF_prune {Γ : UnorderedProgram} (hP : Γ.bodiesPrunable)
    (hH : ∀ p ∈ Γ.procedures, ∀ b, p.body = some b → b.handlers = [])
    {params : Core.Logic.InitEnvWFParams} {st : Frame} {p : Procedure} (hp : p ∈ Γ.procedures)
    (hpb : p.body = some st.body) {ρ : Imperative.Env Core.Expression}
    (h : CortexInitEnvWF Γ params st ρ) :
    CortexInitEnvWF { Γ with procedures := Γ.procedures.map pruneProc } params
      { st with body := pruneBlocks st.body } ρ where
  toWellFormedSemanticEval := h.toWellFormedSemanticEval
  storeWellDefined := h.storeWellDefined
  refTag := refTag_procs (arrayTys_prune hP) h.refTag
  heapApi := heapApi_procs (arrayTys_prune hP) h.heapApi
  procsWF q hq b hb := by
    obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hq
    cases hqb : q.body with
    | none => simp [pruneProc, hqb] at hb
    | some c =>
      simp only [pruneProc, hqb, Option.map_some, Option.some.injEq] at hb
      subst hb
      obtain ⟨hi, ho, -⟩ := h.procsWF q hq' c hqb
      exact ⟨hi, ho, checkHandlers_nil (hH q hq' c hqb)⟩
  entryHandlers := checkHandlers_nil (b := pruneBlocks st.body) (hH p hp st.body hpb)
  entryReadsDefined x hx hnd := h.entryReadsDefined x (used_pruneBlocks hx) fun hd => by
    obtain ⟨t, ht⟩ := mem_declared.1 hd
    obtain ⟨a', ha', h'⟩ := (hP p hp _ hpb).2.2.1 _ ht
    obtain ⟨y, u⟩ := a'
    simp only at h'
    subst h'
    exact hnd (mem_declared.2 ⟨u, ha'⟩)
  entryDeclaredUndefined x hx := by
    obtain ⟨t, ht⟩ := mem_declared.1 hx
    exact h.entryDeclaredUndefined x (mem_declared.2 ⟨t, inits_pruneBlocks ht⟩)
  globalsTyped := by rw [eraseTy_procs]; exact h.globalsTyped
  paramsTyped q hq xt hx v hv := by
    rw [findProcedure_prune] at hq
    obtain ⟨q, hq', rfl⟩ := Option.map_eq_some_iff.1 hq
    rw [eraseTy_procs]
    exact h.paramsTyped q hq' xt hx v hv
  inputsBound := Frame.inputsBound_of (st := st) rfl (fun q hq => by
    rw [findProcedure_prune] at hq
    obtain ⟨q, hq', rfl⟩ := Option.map_eq_some_iff.1 hq
    exact ⟨q, hq', rfl⟩) (fun _ h => h) h.inputsBound
  entryHeap := h.entryHeap
  entryRefsBound q hq hin x hx := by
    rw [findProcedure_prune] at hq
    obtain ⟨q, hq', rfl⟩ := Option.map_eq_some_iff.1 hq
    have hr : refInputs { Γ with procedures := Γ.procedures.map pruneProc } (pruneProc q) =
        refInputs Γ q := by
      simp only [refInputs, safeMono?, eraseTy_procs]
      rfl
    exact h.entryRefsBound q hq' hin x (hr ▸ hx)
  reservedFresh := h.reservedFresh

/-! ## The theorem -/

/-- **`PruneUnreachable` trace-overapproximates its input.** For an input whose bodies pass
`Body.Prunable` (distinct block labels, one declared type per variable name, every declared
variable declared in a reached block), from an entry whose frame's body is the body of the
procedure the frame names: every finite run, terminal run and exiting run of the input from the
entry is a run of the output from the entry with its frame's body pruned, with the same trace and
the same final environment, and the initial environment is well formed for the output. -/
theorem pruneUnreachable_overapproximates {Γ Γ' : UnorderedProgram} (h : run Γ = .ok Γ')
    (hP : Γ.bodiesPrunable) (params : Core.Logic.InitEnvWFParams) :
    OverapproximatesTracesUptoWhen (· = ·) (· = ·) (· = ·)
      (EventLang.cortex (.unordered Γ)) (EventLang.cortex (.unordered Γ'))
      (fun st => some { st with frame := { st.frame with body := pruneBlocks st.frame.body } })
      (fun st => ∃ p, Γ.findProcedure? st.frame.proc = some p ∧ p.body = some st.frame.body)
      params params := by
  obtain ⟨rfl, hH⟩ := run_eq h
  intro st st' hT ⟨p, hfp, hpb⟩ ρ₀ ρ₀' hρ hwf
  cases hT
  cases hρ
  have hp := List.mem_of_find?_eq_some hfp
  have hq : st.frame.procOf (Program.unordered Γ).ctx = p := Frame.procOf_eq hfp hpb
  have hq' : ({ st.frame with body := pruneBlocks st.frame.body } : Frame).procOf
      (Program.unordered { Γ with procedures := Γ.procedures.map pruneProc }).ctx = pruneProc p :=
    Frame.procOf_eq (Γ := { Γ with procedures := Γ.procedures.map pruneProc })
      (by rw [findProcedure_prune]; exact congrArg (Option.map pruneProc) hfp)
      (by simp [pruneProc, hpb])
  have hd : CRel (Program.unordered Γ).ctx (st.frame.entryCfg (Program.unordered Γ).ctx ρ₀)
      (Frame.entryCfg (Program.unordered { Γ with procedures := Γ.procedures.map pruneProc }).ctx
        { st.frame with body := pruneBlocks st.frame.body } ρ₀) := by
    refine ⟨_, _, rfl, rfl, ⟨rfl, hP p hp _ hpb, hH p hp _ hpb, rfl, fun n => ?_, ?_⟩, rfl, ?_,
      rfl, rfl, CFG.entry_mem_reachableLabels _, fun x hx => ?_⟩
    · simp only [Frame.toFr, hq, hq']
      exact procVars_pruneProc _ (hP p hp) n
    · simp only [Frame.toFr, hq, hq']
      exact exitChecks_pruneProc _ (hP p hp)
    · rw [hq, hq']
      exact congrArg _ (entryChecks_pruneProc _ (hP p hp)).symm
    simp only [TransferCmd.jump, TransferCmd.targets_condGoto_self, List.mem_singleton] at hx
    exact hx ▸ CFG.entry_mem_reachableLabels _
  have hrun : ∀ {τ d}, (EventLang.cortex (.unordered Γ)).traceStar
      ((EventLang.cortex (.unordered Γ)).stmtCfg st ρ₀) τ d →
      ∃ d', (EventLang.cortex
          (.unordered { Γ with procedures := Γ.procedures.map pruneProc })).traceStar
        ((EventLang.cortex
            (.unordered { Γ with procedures := Γ.procedures.map pruneProc })).stmtCfg
          { st with frame := { st.frame with body := pruneBlocks st.frame.body } } ρ₀) τ d' ∧
        ∀ ρ, d = .done ρ → d' = .done ρ := by
    intro τ d htr
    rcases StepProc.run_cases htr with ⟨c', rfl, h'⟩ | ⟨s, evs₁, rfl, h', rfl⟩
    · obtain ⟨d', htr', -⟩ := runs_prune (Γ := (Program.unordered Γ).ctx) hP hH h' hd
      exact ⟨_, StepProc.run_running htr', fun _ h => ProcConfig.noConfusion h⟩
    · obtain ⟨d', htr', hd'⟩ := runs_prune (Γ := (Program.unordered Γ).ctx) hP hH h' hd
      cases d' <;> simp only [CRel] at hd'
      subst hd'
      refine ⟨_, ?_, fun _ h => h⟩
      rw [← ensuresEvents_procs (ps := Γ.procedures.map pruneProc)]
      exact StepProc.run_done htr'
  refine ⟨fun cfg τ htr => ?_, fun ρ' τ htr => ?_, fun _ ρ' τ htr => ?_,
    initEnvWF_prune (Γ := (Program.unordered Γ).ctx) hP hH hp hpb hwf⟩
  · obtain ⟨d', htr', -⟩ := hrun htr
    exact ⟨d', τ, htr', rfl⟩
  all_goals
    obtain ⟨d', htr', hd'⟩ := hrun htr
    obtain rfl := hd' ρ' rfl
    exact ⟨ρ', τ, htr', rfl, rfl⟩

end -- public section

end Cortex.PruneUnreachable
