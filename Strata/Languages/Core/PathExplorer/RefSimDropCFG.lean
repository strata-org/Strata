/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Typing.Spec.TypingSpec
public import Strata.DL.Imperative.CFGDominatorsCorrect
public import Strata.Languages.Core.PathExplorerProps
import all Strata.Languages.Core.PathExplorerProps
import Strata.Languages.Core.Typing.Props.TypingSpecProps
import Strata.DL.Imperative.CFGReachProps
import Strata.Util.RelationsProps
import Strata.Util.ListUtilsProps
import Strata.DL.Imperative.BasicBlockProps

/-! # The locals a CFG merge drops are dead from the join on

At a merge at block `j` of a CFG body, the path explorer (`--vcgen symexec`) leaves out of each
branch's store the locals that no block dominating `j` declares (`cfgOutOfScope`, by the
computed dominators `computeDominators`; `cfgShape_dropAtJoin_block`).

For a graph the CFG type checker accepts (`CFGWellTypedWith`), a local out of scope at a block
`j` of `R` that a block `d0` of `R` reaching `j` declares is dead from `j` on
(`cfg_outOfScope_dead`): every block `t` that `j` reaches is in `R`, does not have `x` in scope
where it starts, declares no `x`, and so neither reads nor writes `x` (`CmdExtsWellTyped.vars`,
`ExprWellTyped.not_mem_getFvars`). A block that `j` reaches and declares `x` would follow the
declaration at `d0` (`initsOnce`, or `j` itself declares `x` and dominates itself); a block `t`
with `x` in scope has a declaring block `d` that dominates it (`scopesDominated`), but some walk
from the entry reaches `j` avoiding `d` (`computeDominators_correct`), and `j` reaches `t`
avoiding `d`, as `d` declares `x`.

A block of a checked graph declares no body variable (`cfgWellTyped_declared_not_body`), so a
dropped local is never one of the procedure's formals (`cfg_outOfScope_not_body`).

A variable dead at a reference CFG configuration (`CFGDeadAt`) stays dead along the reference
steps (`cfgDeadAt_step`). `CFGDropExt r r'` says `r'` is `r` with more variables bound, each dead
at `r`: after a merge, the explorer's configuration stands for such an `r` of the reference run's
`r'` (`cfgDropExt_dropVars`), where exact tracking (`RefSim.Tracks`) fails, since the reference
store binds the dropped locals.
-/

namespace Core.SymExec

open Imperative Lambda TypeSpec

/-- In a CFG typed by `CFGWellTypedWith`, a block in `R` jumps only to labels in `R`. -/
private theorem cfgWellTyped_jump_R {P : Program} {C : LContext CoreLParams} {ts : TypeScopes}
    {g : Core.DetCFG} {R : String → Prop} {Γ : String → TypeScopes}
    (hwt : CFGWellTypedWith P C ts g R Γ) {t u : String} (ht : R t)
    (hj : CFG.Jump g t u) : R u := by
  obtain ⟨b, hb, hu⟩ := hj
  obtain ⟨ts', -, htr⟩ := hwt.blocksTyped t b ht hb
  generalize b.transfer = tr at hu htr
  cases htr with
  | condGoto p lt lf md _ hl hr _ _ =>
    rcases (TransferCmd.mem_targets_condGoto u p lt lf md).1 hu with rfl | rfl <;> assumption
  | finish => simp [TransferCmd.targets] at hu
  | nondetGoto lt lf md hl hr _ _ =>
    rcases (TransferCmd.mem_targets_nondetGoto u lt lf md).1 hu with rfl | rfl <;> assumption

/-- In a CFG typed by `CFGWellTypedWith`, every label a label in `R` reaches is in `R`. -/
private theorem cfgWellTyped_reach_R {P : Program} {C : LContext CoreLParams} {ts : TypeScopes}
    {g : Core.DetCFG} {R : String → Prop} {Γ : String → TypeScopes}
    (hwt : CFGWellTypedWith P C ts g R Γ) {t u : String} (ht : R t)
    (h : ReflTrans (CFG.Jump g) t u) : R u := by
  induction h with
  | refl => exact ht
  | step _ _ _ hxy _ ih => exact ih (cfgWellTyped_jump_R hwt ht hxy)

/-- A reach that never enters `d` stays out of `d` along every step. -/
private theorem reflTrans_avoid_of {g : Core.DetCFG} {d : String} :
    ∀ {a b : String}, ReflTrans (CFG.Jump g) a b →
      (∀ u, ReflTrans (CFG.Jump g) a u → u ≠ d) →
      ReflTrans (fun u v => CFG.Jump g u v ∧ v ≠ d) a b := by
  intro a b h
  induction h with
  | refl => exact fun _ => .refl _
  | step x y z hxy _ ih =>
    intro hn
    exact .step _ _ _ ⟨hxy, hn y (.step _ _ _ hxy (.refl _))⟩
      (ih fun u hu => hn u (.step _ _ _ hxy hu))

public section

/-- The commands `cs` and the jump `tr` neither declare, read nor write `x`: no command declares,
    reads or modifies `x`, and a conditional jump's guard does not mention it. -/
@[expose] def CFGAvoids (x : Expression.Ident) (cs : List Command)
    (tr : TransferCmd String Expression) : Prop :=
  x ∉ cs.flatMap Command.definedVars ∧
    (∀ c ∈ cs, x ∉ HasVarsImp.readVars (P := Expression) c ++
      HasVarsImp.modifiedVars (P := Expression) c) ∧
    ∀ p lt lf md, tr = .condGoto p lt lf md → x ∉ HasFvars.getFvars (P := Expression) p

/-- Every block that `l` reaches in `g`, `l` itself included, `CFGAvoids` `x`. -/
@[expose] def CFGDeadFrom (g : Core.DetCFG) (x : Expression.Ident) (l : String) : Prop :=
  ∀ t, ReflTrans (CFG.Jump g) l t → ∀ bt, g.blocks.lookup t = some bt →
    CFGAvoids x bt.cmds bt.transfer

/-- `x` is dead at a reference CFG configuration: no step from it on declares, reads or writes
    `x`. Before a block, the blocks it reaches avoid `x`; inside one, the remaining commands and
    the jump avoid `x`, and so do the blocks the jump's targets reach. -/
@[expose] def CFGDeadAt (x : Expression.Ident) : CFGConfig String Command Expression → Prop
  | .atBlock g l _ => CFGDeadFrom g x l
  | .inBlock g _ cs tr _ => CFGAvoids x cs tr ∧ ∀ t ∈ tr.targets, CFGDeadFrom g x t
  | .terminal _ => True

/-- **A dead variable stays dead.** A step of the reference CFG semantics, for any command
    semantics, from a configuration where `x` is dead leads to one where `x` is dead. -/
theorem cfgDeadAt_step {EventT : Type _} {EvalCmd : EvalCmdParamE Expression Command EventT}
    {x : Expression.Ident} {r r' : CFGConfig String Command Expression} {evs : List EventT}
    (h : StepCFGE Expression EvalCmd r evs r') (hd : CFGDeadAt x r) : CFGDeadAt x r' := by
  cases h with
  | fetch hb =>
    rename_i g t _ _ b
    refine ⟨hd t (.refl _) b hb, fun u hu => fun v huv bv hbv => ?_⟩
    exact hd v (.step _ _ _ ⟨b, hb, hu⟩ huv) bv hbv
  | step_cmd _ =>
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hd
    refine ⟨⟨fun hx => h1 (List.mem_flatMap.2 ?_), fun c hc => h2 c (List.mem_cons_of_mem _ hc),
      h3⟩, h4⟩
    obtain ⟨c, hc, hx⟩ := List.mem_flatMap.1 hx
    exact ⟨c, List.mem_cons_of_mem _ hc, hx⟩
  | goto_true _ =>
    exact hd.2 _ ((TransferCmd.mem_targets_condGoto _ _ _ _ _).2 (.inl rfl))
  | goto_false _ =>
    exact hd.2 _ ((TransferCmd.mem_targets_condGoto _ _ _ _ _).2 (.inr rfl))
  | nondet_true =>
    exact hd.2 _ ((TransferCmd.mem_targets_nondetGoto _ _ _ _).2 (.inl rfl))
  | nondet_false =>
    exact hd.2 _ ((TransferCmd.mem_targets_nondetGoto _ _ _ _).2 (.inr rfl))
  | finish => trivial

/-- The reference CFG configuration `r` with its store replaced by `σ`. -/
@[expose] def cfgWithStore (σ : SemanticStore Expression) :
    CFGConfig String Command Expression → CFGConfig String Command Expression
  | .atBlock g l ρ => .atBlock g l { ρ with store := σ }
  | .inBlock g l cs tr ρ => .inBlock g l cs tr { ρ with store := σ }
  | .terminal ρ => .terminal { ρ with store := σ }

/-- The reference CFG configuration `r'` is `r` with more variables bound, each dead at `r`:
    `r'` is `r` with another store, which agrees with `r`'s except at variables `r`'s store
    leaves unbound and that are dead at `r` (`CFGDeadAt`). A configuration of the path explorer
    after a CFG merge stands for such an `r` of the reference run's `r'`: the merge leaves out
    locals the run binds. -/
@[expose] def CFGDropExt (r r' : CFGConfig String Command Expression) : Prop :=
  r' = cfgWithStore r'.getStore r ∧
    ∀ x, r'.getStore x = r.getStore x ∨ (r.getStore x = none ∧ CFGDeadAt x r)

/-- Whether a variable is dead at a configuration does not depend on its store. -/
private theorem cfgDeadAt_cfgWithStore {x : Expression.Ident} {σ : SemanticStore Expression} :
    ∀ {r : CFGConfig String Command Expression}, CFGDeadAt x (cfgWithStore σ r) ↔ CFGDeadAt x r
  | .atBlock .. | .inBlock .. | .terminal _ => Iff.rfl

/-- The store of a configuration with its store replaced. -/
@[simp] private theorem getStore_cfgWithStore {σ : SemanticStore Expression} :
    ∀ {r : CFGConfig String Command Expression}, (cfgWithStore σ r).getStore = σ
  | .atBlock .. | .inBlock .. | .terminal _ => rfl

/-- Replacing a store twice keeps the second. -/
@[simp] private theorem cfgWithStore_cfgWithStore {σ σ' : SemanticStore Expression} :
    ∀ {r : CFGConfig String Command Expression},
      cfgWithStore σ' (cfgWithStore σ r) = cfgWithStore σ' r
  | .atBlock .. | .inBlock .. | .terminal _ => rfl

/-- A configuration replaced by its own store is itself. -/
@[simp] private theorem cfgWithStore_getStore :
    ∀ {r : CFGConfig String Command Expression}, cfgWithStore r.getStore r = r
  | .atBlock .. | .inBlock .. | .terminal _ => rfl

/-- Every configuration extends itself. -/
theorem CFGDropExt.refl (r : CFGConfig String Command Expression) : CFGDropExt r r :=
  ⟨cfgWithStore_getStore.symm, fun _ => .inl rfl⟩

/-- Extensions by dead variables compose. -/
theorem CFGDropExt.trans {r1 r2 r3 : CFGConfig String Command Expression}
    (h12 : CFGDropExt r1 r2) (h23 : CFGDropExt r2 r3) : CFGDropExt r1 r3 := by
  obtain ⟨e12, s12⟩ := h12
  obtain ⟨e23, s23⟩ := h23
  refine ⟨by rw [e23, e12, cfgWithStore_cfgWithStore, getStore_cfgWithStore], fun x => ?_⟩
  have hd : ∀ x, CFGDeadAt x r2 ↔ CFGDeadAt x r1 := fun x => by
    rw [e12]; exact cfgDeadAt_cfgWithStore
  rcases s23 x with h | ⟨h2, hd2⟩
  · rcases s12 x with h' | h'
    · exact .inl (h.trans h')
    · exact .inr ⟨h'.1, h'.2⟩
  · rcases s12 x with h' | h'
    · exact .inr ⟨h' ▸ h2, (hd x).1 hd2⟩
    · exact .inr h'

/-- **A merge's dropped store is extended by the branch's.** At a block `j`, the configuration
    whose store leaves out the variables `out` (`dropVars`) of the store `σ` is extended by the
    configuration with `σ` when each variable of `out` that `σ` binds is dead from `j` on. -/
theorem cfgDropExt_dropVars {g : Core.DetCFG} {j : String} {f : Expression.Factory}
    {σ : SemanticStore Expression} {out : List Expression.Ident}
    (hd : ∀ x ∈ out, (σ x).isSome → CFGDeadFrom g x j) :
    CFGDropExt (.atBlock g j { store := dropVars out σ, factory := f })
      (.atBlock g j { store := σ, factory := f }) := by
  refine ⟨rfl, fun x => ?_⟩
  show σ x = dropVars out σ x ∨ (dropVars out σ x = none ∧ CFGDeadFrom g x j)
  unfold dropVars
  by_cases hx : x ∈ out
  · simp only [hx, ↓reduceIte, true_and]
    cases h : σ x with
    | none => exact .inl rfl
    | some v => exact .inr (hd x hx (by rw [h]; rfl))
  · simp only [hx, ↓reduceIte, true_or]

/-- **A checked graph's blocks declare no body variable.** In a CFG typed by
    `CFGWellTypedWith` from the body scopes `ts`, a local a block declares is not in `ts`. -/
private theorem cfgWellTyped_declared_not_body {P : Program} {C : LContext CoreLParams}
    {ts : TypeScopes} {g : Core.DetCFG} {R : String → Prop} {Γ : String → TypeScopes}
    (hwt : CFGWellTypedWith P C ts g R Γ) {d : String}
    {bd : Imperative.BasicBlock String Command Expression}
    (hbd : g.blocks.lookup d = some bd) {x : Expression.Ident} (hx : x ∈ WF.blockInitVars bd) :
    ts.find? x = none := by
  by_cases hR : R d
  · obtain ⟨ts', hcs, -⟩ := hwt.blocksTyped d bd hR hbd
    have hfresh := hcs.vars.2.1 x hx
    cases h1 : ts.find? x with
    | none => rfl
    | some ty => rw [hwt.scopesKeepBody d hR x ty h1] at hfresh; cases hfresh
  · obtain ⟨ts', hcs, -⟩ := hwt.othersTyped d bd hR hbd
    exact hcs.vars.2.1 x hx

/-- **A local out of scope at a join is dead from the join on.** In a CFG typed by
    `CFGWellTypedWith`, let a merge at a block `j` in `R` leave out the local `x`
    (`cfgOutOfScope`), and let a block `d0` in `R` that reaches `j` declare `x`. Then every block
    `t` that `j` reaches is in `R`, does not have `x` in scope where it starts, declares no `x`,
    and neither reads nor writes `x` (`CFGAvoids`): from `j` on, `x` is dead
    (`CFGDeadFrom`). -/
theorem cfg_outOfScope_dead {P : Program} {C : LContext CoreLParams} {ts : TypeScopes}
    {g : Core.DetCFG} {R : String → Prop} {Γ : String → TypeScopes}
    (hwt : CFGWellTypedWith P C ts g R Γ) {x : Expression.Ident} {j d0 : String}
    {bd0 : Imperative.BasicBlock String Command Expression}
    (hout : x ∈ cfgOutOfScope g.computeDominators
      (g.blocks.map fun (d, b) => (d, WF.blockInitVars b)) j) (hj : R j) (hd0R : R d0)
    (hbd0 : g.blocks.lookup d0 = some bd0)
    (hx0 : x ∈ WF.blockInitVars bd0) (hd0j : ReflTrans (CFG.Jump g) d0 j) :
    ∀ t, ReflTrans (CFG.Jump g) j t →
      R t ∧ (Γ t).find? x = none ∧ ∀ bt, g.blocks.lookup t = some bt →
        CFGAvoids x bt.cmds bt.transfer := by
  have hnd : g.labels.Nodup := hwt.labelsNodup
  have hlab : ∀ t, R t → t ∈ g.labels := fun t ht => by
    obtain ⟨b, hb⟩ := hwt.blocksExist t ht
    exact CFG.mem_labels_of_lookup hb
  have hentry : g.entry ∈ g.labels := hlab _ hwt.entryReachable
  -- Some walk from the entry reaches `j` avoiding each block that declares `x`.
  have hwalk : ∀ d bd, g.blocks.lookup d = some bd → x ∈ WF.blockInitVars bd →
      ∃ ls, CFG.Walk (CFG.Edge g.succMap) g.entry j ls ∧ d ∉ ls := by
    intro d bd hbd hxd
    have hf : CFG.Dom.dominates g.computeDominators d j = false := by
      cases h : CFG.Dom.dominates g.computeDominators d j
      · rfl
      · exact absurd hxd (cfgOutOfScope_not_dominating hout d _
          (List.mem_map.2 ⟨(d, bd), List.mem_of_lookup_eq_some hbd, rfl⟩) h)
    have hr : CFG.Reaches g.succMap g.entry j :=
      CFG.Reaches.of_jumps hnd (hwt.scopesReachable j hj)
    have hiff := CFG.computeDominators_correct g hnd hentry (hlab j hj) hr d
    rw [hf] at hiff
    have hnw : ¬ CFG.WalkDominates g.succMap g.entry d j := fun h => by
      cases hiff.2 h
    unfold CFG.WalkDominates at hnw
    simp only [Classical.not_forall, exists_prop] at hnw
    exact hnw
  -- No block that `j` reaches declares `x`.
  have hnodecl : ∀ t, ReflTrans (CFG.Jump g) j t →
      ∀ bt, g.blocks.lookup t = some bt → x ∉ WF.blockInitVars bt := by
    intro t hjt bt hbt hxt
    have htR := cfgWellTyped_reach_R hwt hj hjt
    cases hd0j with
    | step _ v _ hv hvj =>
      exact hwt.initsOnce d0 t bd0 bt x hd0R htR hbd0 hbt hx0 hxt v hv
        (ReflTrans_Transitive _ _ _ _ hvj hjt)
    | refl =>
      cases hjt with
      | step _ v _ hv hvt => exact hwt.initsOnce _ t bd0 bt x hd0R htR hbd0 hbt hx0 hxt v hv hvt
      | refl =>
        obtain ⟨ls, hls, hn⟩ := hwalk _ bd0 hbd0 hx0
        obtain ⟨rest, rfl⟩ := hls.head
        exact hn List.mem_cons_self
  -- No block that `j` reaches has `x` in scope where it starts.
  have hnoscope : ∀ t, ReflTrans (CFG.Jump g) j t → (Γ t).find? x = none := by
    intro t hjt
    cases hty : (Γ t).find? x with
    | none => rfl
    | some ty =>
      exfalso
      rcases hwt.scopesDominated t (cfgWellTyped_reach_R hwt hj hjt) x ty hty with hb | hab
      · rw [cfgWellTyped_declared_not_body hwt hbd0 hx0] at hb
        cases hb
      · obtain ⟨d, bd, hbd, hxd, -, hdom⟩ := hab
        obtain ⟨ls, hls, hn⟩ := hwalk d bd hbd hxd
        have h2 : ReflTrans (fun u v => CFG.Edge g.succMap u v ∧ v ≠ d) j t :=
          (reflTrans_avoid_of hjt fun u hu hud => hnodecl u hu bd (hud ▸ hbd) hxd).mono
            fun _ _ h => ⟨(CFG.edge_iff_jump hnd).2 h.1, h.2⟩
        obtain ⟨w', hw', hav⟩ := CFG.Walk.extend_avoid h2 hls fun u hu => .inr fun h => hn (h ▸ hu)
        rcases hav d (hdom w' hw') with he | hne
        · exact hn (he ▸ hls.start_mem)
        · exact hne rfl
  intro t hjt
  have htR := cfgWellTyped_reach_R hwt hj hjt
  have hsc := hnoscope t hjt
  refine ⟨htR, hsc, fun bt hbt => ⟨hnodecl t hjt bt hbt, ?_⟩⟩
  obtain ⟨ts', hcs, htr⟩ := hwt.blocksTyped t bt htR hbt
  obtain ⟨hrw, -, hend⟩ := hcs.vars
  have hnd' : x ∉ bt.cmds.flatMap fun c => HasVarsImp.definedVars (P := Expression) c false :=
    hnodecl t hjt bt hbt
  refine ⟨fun c hc hx => ?_, fun p lt lf md htp => ?_⟩
  · rcases hrw c hc x hx with h | h
    · rw [hsc] at h; cases h
    · exact hnd' h
  · rw [htp] at htr
    cases htr with
    | condGoto _ _ _ _ hp =>
      refine hp.not_mem_getFvars ?_
      cases h : ts'.find? x with
      | none => rfl
      | some _ =>
        rcases (hend x).1 (by rw [h]; rfl) with h' | h'
        · rw [hsc] at h'; cases h'
        · exact absurd h' hnd'

/-- A local a merge at `j` leaves out, under the premises of `cfg_outOfScope_dead`, is dead from
    `j` on (`CFGDeadFrom`). -/
theorem cfg_outOfScope_deadFrom {P : Program} {C : LContext CoreLParams} {ts : TypeScopes}
    {g : Core.DetCFG} {R : String → Prop} {Γ : String → TypeScopes}
    (hwt : CFGWellTypedWith P C ts g R Γ) {x : Expression.Ident} {j d0 : String}
    {bd0 : Imperative.BasicBlock String Command Expression}
    (hout : x ∈ cfgOutOfScope g.computeDominators
      (g.blocks.map fun (d, b) => (d, WF.blockInitVars b)) j) (hj : R j) (hd0R : R d0)
    (hbd0 : g.blocks.lookup d0 = some bd0) (hx0 : x ∈ WF.blockInitVars bd0)
    (hd0j : ReflTrans (CFG.Jump g) d0 j) : CFGDeadFrom g x j :=
  fun t hjt bt hbt => (cfg_outOfScope_dead hwt hout hj hd0R hbd0 hx0 hd0j t hjt).2.2 bt hbt

/-- **A local a CFG merge leaves out is no body variable.** In a CFG typed by `CFGWellTypedWith`
    from the body scopes `ts`, a local a merge at any block leaves out (`cfgOutOfScope`) is not
    in `ts`: some block declares it, and no block declares a body variable. -/
theorem cfg_outOfScope_not_body {P : Program} {C : LContext CoreLParams} {ts : TypeScopes}
    {g : Core.DetCFG} {R : String → Prop} {Γ : String → TypeScopes}
    (hwt : CFGWellTypedWith P C ts g R Γ) {x : Expression.Ident} {j : String}
    (hout : x ∈ cfgOutOfScope g.computeDominators
      (g.blocks.map fun (d, b) => (d, WF.blockInitVars b)) j) :
    ts.find? x = none := by
  simp only [cfgOutOfScope, List.mem_flatMap] at hout
  obtain ⟨p, hp, hx⟩ := hout
  obtain ⟨⟨d, bd⟩, hbd, rfl⟩ := List.mem_map.1 hp
  have hxd : x ∈ WF.blockInitVars bd := by
    cases h : CFG.Dom.dominates g.computeDominators d j
    · simp only [h, Bool.cond_false, List.mem_filter] at hx
      exact hx.1
    · simp [h] at hx
  exact cfgWellTyped_declared_not_body hwt
    (List.lookup_of_mem_nodup g.blocks hwt.labelsNodup d bd hbd) hxd

end -- public section

end Core.SymExec
