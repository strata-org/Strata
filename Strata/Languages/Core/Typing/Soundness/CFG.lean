/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.ProcedureType
public import Strata.Languages.Core.Typing.Spec.TypingSpec
public import Strata.Languages.Core.Typing.Soundness.StatementOutput
public import Strata.Languages.Core.ProcedureProps
public import Strata.DL.Imperative.CFGDominatorsProps
public import Strata.Languages.Core.Typing.Soundness.StatementInitTys
import all Strata.Languages.Core.Typing.Soundness.StatementInitTys
import all Strata.Languages.Core.Typing.Soundness.Statement
import all Strata.Languages.Core.Typing.Props.StatementTypeProps
import all Strata.Languages.Core.Typing.Soundness.Command
public import Strata.Languages.Core.ProcedureTypeProps
import all Strata.Languages.Core.ProcedureTypeProps
import all Strata.Languages.Core.ProcedureType
import Strata.Languages.Core.Typing.Props.CmdTypeProps
import Strata.Languages.Core.Typing.Props.SourceExprResolveProps
import Strata.Util.ExceptProps
import Strata.Util.Tactics
import Strata.DL.Imperative.CFGProps
import Strata.Util.HashMapProps
public import Strata.DL.Imperative.CFGReachProps
import Strata.DL.Imperative.CFGCyclesProps
import Strata.Languages.Core.InitsNotReachableProps
import Strata.Util.RelationsProps
import Strata.Languages.Core.Typing.Props.TypeSkolemProps
import Strata.DL.Lambda.LExprTypeSpecProps
import Strata.Languages.Core.Typing.Props.FunctionTypeProps
import Strata.DL.Imperative.MetaDataProps
import Strata.Languages.Core.Typing.Props.StatementEraseProps
import Strata.Languages.Core.Typing.Props.ExprEraseProps
import Strata.DL.Lambda.LExprTEraseProps
import all Strata.DL.Imperative.MetaData

/-! ## Output soundness of the control-flow graph checker

What `CFG.typeCheck` establishes about the graph it returns.

Key results:
* `CFG.typeCheck_sound_output`: a successful run returns a graph typed by `CFGWellTypedWith`
  from the base scopes under the final substitution, with the input's reachable labels as `R`.
  It assumes the hypotheses of `Statement.typeCheckCmd_sound_output`, registered substitution
  range and variable types, and `CFG.AnalysesCorrectFor` the input: the checker starts each
  block in its immediate dominator's scopes plus that dominator's locals, so the scopes are
  sound at jumps only if the dominator tree is right; `initsOnce` holds only if its cycle and
  same-local searches are right.
* `CFG.AnalysesCorrectFor`: the graph analyses the checker relies on (the dominator tree, the
  cycle search and the same-local reachability search) are correct for a graph; `of_targets`
  carries it to a graph with the same entry, labels, targets and declared locals.
* `CFGWellTypedWith.deskolemize`: a graph typed with a procedure's skolem constants stays typed
  when deskolemized, with the procedure's type parameters rigid.
* `CFG.typeCheck_calledProcedureNames_eq`, `CFG.typeCheck_litTyNames_eq`: the checker keeps the
  procedures a graph calls and the type names of its literals.
* `CFG.typeCheck_blocksRel_aliases`: the returned graph has the input's entry, and its blocks in
  order with the same labels, targets and metadata keys; each command is a checked input command
  and each branch guard a resolved input guard, with a type substitution applied. It holds for
  any invariant of the checking contexts that checking keeps. `CFG.typeCheck_cmdsRel` is its
  commands-only form.
* `CFG.typeCheck_readVars`: every variable a command or branch guard of an accepted graph reads
  is a local of the graph or bound in `Env`. `CFG.typeCheck_initsNotHeader`: no local is named
  like a name of the procedure's entry scope. `CFG.typeCheck_initsNotReachableB`: the run passed
  `initsNotReachableB`.
* `CFG.typeCheck_initTypesAgree`: every local of the returned graph has one type, from
  `Procedure.initTypeConflictFrom_eq_none`.
* `CFG.typeCheck_eraseAnnots_eq`: the returned graph erases to the erasure of the input.
  `CFG.typeCheck_initTys`: its declared types are instances of the written ones.
-/

namespace Core

open Lambda Imperative
open TypeSpec

public section

/-- The declared types of a control flow graph are those of the commands of its blocks, in
    order. -/
private theorem DetCFG.initTys_eq (c : DetCFG) :
    c.initTys = c.blocks.flatMap fun (_, blk) => blk.cmds.flatMap cmdInitTys := by
  simp only [DetCFG.initTys, Imperative.DetCFG.initTypes, List.map_flatMap]
  rfl

namespace CFG

open Procedure
open Imperative.CFG (cycleLabelsWith)
open Strata (FileRange)

/-! ### Loops of the CFG checker -/

/-- A loop over labeled items whose body only inserts an entry under the current item's label
    leaves the entry of any label outside the list unchanged. -/
private theorem forIn_insert_other {β γ σ ε}
    (f : String × β → Std.HashMap String γ × σ → Except ε (ForInStep (Std.HashMap String γ × σ))) :
    ∀ (xs : List (String × β)), (∀ x ∈ xs, ∀ s r, f x s = .ok r →
      ∃ g s', r = .yield (s.1.insert x.1 g, s')) →
    ∀ (init res : Std.HashMap String γ × σ) (k : String),
      k ∉ xs.map Prod.fst → forIn xs init f = .ok res → res.1[k]? = init.1[k]? := by
  intro xs
  induction xs with
  | nil =>
    intro _ init res k _ h
    rw [List.forIn_nil] at h
    cases h
    rfl
  | cons a as ih =>
    intro hf init res k hk h
    obtain ⟨r, hr, hcase⟩ := List.forIn_cons_ok_inv h
    obtain ⟨g, s', rfl⟩ := hf a List.mem_cons_self init r hr
    rcases hcase with ⟨b, hb, -⟩ | ⟨b, hb, hrest⟩
    · cases hb
    · cases hb
      have hka : k ∉ as.map Prod.fst := fun hm => hk (List.mem_cons_of_mem _ hm)
      have hne : (a.1 == k) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        exact hk (heq ▸ List.mem_cons_self)
      rw [ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) _ res k hka hrest,
        Std.HashMap.getElem?_insert, hne]
      rfl

/-- A successful loop over items with distinct labels, whose body inserts under each item's label
    an entry related by `R` to the item, ends with every item's label mapped to such an entry. -/
private theorem forIn_insert_spec {β γ σ ε} (R : β → γ → Prop)
    (f : String × β → Std.HashMap String γ × σ → Except ε (ForInStep (Std.HashMap String γ × σ))) :
    ∀ (xs : List (String × β)), (∀ x ∈ xs, ∀ s r, f x s = .ok r →
      ∃ g s', r = .yield (s.1.insert x.1 g, s') ∧ R x.2 g) →
    ∀ (init res : Std.HashMap String γ × σ),
      (xs.map Prod.fst).Nodup → forIn xs init f = .ok res →
      ∀ x ∈ xs, ∃ g, res.1[x.1]? = some g ∧ R x.2 g := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _ _ x hx; cases hx
  | cons a as ih =>
    intro hf init res hnd h x hx
    have hf' : ∀ x ∈ as, ∀ s r, f x s = .ok r → ∃ g s', r = .yield (s.1.insert x.1 g, s') := by
      intro x hx s r h
      obtain ⟨g, s', hr, -⟩ := hf x (List.mem_cons_of_mem _ hx) s r h
      exact ⟨g, s', hr⟩
    obtain ⟨r, hr, hcase⟩ := List.forIn_cons_ok_inv h
    obtain ⟨g, s', rfl, hR⟩ := hf a List.mem_cons_self init r hr
    rcases hcase with ⟨b, hb, -⟩ | ⟨b, hb, hrest⟩
    · cases hb
    · cases hb
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hx with rfl | hx'
      · refine ⟨g, ?_, hR⟩
        rw [forIn_insert_other f as hf' _ res x.1 hnd.1 hrest, Std.HashMap.getElem?_insert_self]
      · exact ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) _ res hnd.2 hrest x hx'

/-- The command loop of the CFG checker: each result it collects is the command checker's result
    on the command at the same position, so it is related to that command by any `Q` that holds
    between a command and its checked form in an environment whose context satisfies `I`. The
    loop starts in such an environment, and checking each of its commands keeps `I`, which the
    final environment then satisfies. -/
private theorem forIn_typeCheckCmd_spec {C : Core.Expression.TyContext} {P : Program}
    {f : Strata.Message → Strata.Message}
    (I : Lambda.TContext Unit → Prop) (Q : Command → Command → Prop) (xs : List Command)
    (hI : ∀ x ∈ xs, ∀ E E' y, I E.context → Statement.typeCheckCmd C E P x = .ok (y, E') →
      I E'.context)
    (hQ : ∀ E E' x y, I E.context → Statement.typeCheckCmd C E P x = .ok (y, E') → Q x y) :
    ∀ (init res : Lambda.TEnv Unit × List Command), I init.1.context →
      forIn xs init (fun cmd (s : Lambda.TEnv Unit × List Command) => do
          let r ← (Statement.typeCheckCmd C s.fst P cmd).mapError f
          pure (ForInStep.yield (r.snd, r.fst :: s.snd))) = .ok res →
      I res.1.context ∧ ∃ ys, res.2 = ys.reverse ++ init.2 ∧ List.Rel₂ Q xs ys := by
  intro init res hA hloop
  refine List.forIn_collect_spec (fun (E : Lambda.TEnv Unit) => I E.context) Q _ xs ?_ init res hA
    hloop
  intro c hc st r hst h
  rw [Except.bind_is_ok] at h
  obtain ⟨⟨y, E'⟩, hy, h⟩ := h
  replace hy := Except.mapError_ok_h' hy
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨y, E', rfl, hI c hc _ _ _ hst hy, hQ _ _ _ _ hst hy⟩

/-- An entry of `cfgInitDeclTypes` comes from an `init` of its block. -/
private theorem mem_initDeclTypes {cfg : DetCFG} {x : Expression.Ident} {ty : Expression.Ty}
    {lbl : String} (h : (x, ty, lbl) ∈ cfgInitDeclTypes cfg) :
    ∃ blkIn e md, (lbl, blkIn) ∈ cfg.blocks ∧
      Imperative.CmdExt.cmd (Imperative.Cmd.init x ty e md) ∈ blkIn.cmds := by
  simp only [cfgInitDeclTypes, List.mem_flatMap, List.mem_filterMap] at h
  obtain ⟨⟨l, blk⟩, hb, c, hc, hx⟩ := h
  rcases c with ⟨⟨x', ty', e', md'⟩ | _ | _ | _ | _⟩ | _
  · obtain ⟨rfl, rfl, rfl⟩ : x' = x ∧ ty' = ty ∧ l = lbl := by simpa using hx
    exact ⟨blk, e', md', hb, hc⟩
  all_goals simp at hx

/-- The variable of a block-level declaration the CFG checker resolves is one of the CFG's
    locals. -/
private theorem mem_cfgInitVars_of_initDeclTypes {cfg : DetCFG} {x : Expression.Ident}
    {ty : Expression.Ty} {lbl : String} (h : (x, ty, lbl) ∈ cfgInitDeclTypes cfg) :
    x ∈ WF.cfgInitVars cfg := by
  obtain ⟨blk, e, md, hb, hc⟩ := mem_initDeclTypes h
  simp only [WF.cfgInitVars, WF.blockInitVars, List.mem_flatMap]
  exact ⟨(lbl, blk), hb, _, hc, by simp [Imperative.CmdExt.definedVars, Imperative.Cmd.definedVars]⟩

/-- The CFG returned by a successful `CFG.typeCheck` run has the input's entry and blocks, with
    the same labels in the same order. Each of its commands is related by `Q` to the input command
    at the same position, and each branch guard by `G` to the input guard, with the same targets.
    Each block's metadata has the same keys, with expression values related by `G`
    to the input's. This holds for any `Q` that holds between a command and the command checker's
    result on it in an environment whose context satisfies `I`, and any `G` that holds between a
    guard or metadata expression and its resolution in such an environment; both must survive
    applying a type substitution to the result. `I` holds of `Env`'s context, and is kept by the
    resolver, by checking a command of the CFG, and by adding the CFG's locals to a context, the
    only steps that change the context a block is checked in. -/
private theorem typeCheck_blocksRel_inv {C : Core.Expression.TyContext}
    {Env : Core.Expression.TyEnv} {P : Program} {proc : Procedure} {cfg : DetCFG}
    {sourceLoc : Strata.FileRange} {res : DetCFG × Core.Expression.TyEnv}
    (I : Lambda.TContext Unit → Prop)
    (Q : Command → Command → Prop) (G : Core.Expression.Expr → Core.Expression.Expr → Prop)
    (hI : I Env.context)
    (hIdecls : ∀ (Γ : Lambda.TContext Unit) (ds : List (Expression.Ident × Expression.Ty)), I Γ →
      (∀ d ∈ ds, d.1 ∈ WF.cfgInitVars cfg) →
      I { Γ with types := Γ.types.addInNewest (Strata.Util.HMap.ofList ds) })
    (hIres : ∀ E e et E', I E.context → SourceExpr.resolve C E e = .ok (et, E') → I E'.context)
    (hIcmd : ∀ lb ∈ cfg.blocks, ∀ x ∈ lb.2.cmds, ∀ E E' y, I E.context →
      Statement.typeCheckCmd C E P x = .ok (y, E') → I E'.context)
    (hQ : ∀ E E' x y, I E.context → Statement.typeCheckCmd C E P x = .ok (y, E') → Q x y)
    (hsubst : ∀ x y S, Q x y → Q x (Statement.Command.subst S y))
    (hG : ∀ E p pa E', I E.context → SourceExpr.resolve C E p = .ok (pa, E') →
      G p pa.unresolved)
    (hGsubst : ∀ p q S, G p q → G p (Lambda.LExpr.applyTypeSubst q S))
    (hrun : CFG.typeCheck C Env P proc cfg sourceLoc = .ok res) :
    DetCFG.BlocksRel Q G cfg res.1 := by
  unfold CFG.typeCheck at hrun
  obtain ⟨hu, hrun⟩ := Except.seq_guard_ok_iff.mp hrun
  have huniq : (cfg.blocks.map Prod.fst).Nodup := checkUniqueLabels_sound hu
  iterate 9 (obtain ⟨-, hrun⟩ := Except.seq_guard_ok_iff.mp hrun)
  rw [Except.bind_is_ok] at hrun
  obtain ⟨r1, hr1, hrun⟩ := hrun
  have hdecl1 : ∀ d ∈ r1.1, d.1 ∈ WF.cfgInitVars cfg := by
    refine List.forIn_yield_inv (fun s => ∀ d ∈ s.1, d.1 ∈ WF.cfgInitVars cfg) _ _ ?_ _ _
      (fun _ h => absurd h List.not_mem_nil) hr1
    rintro ⟨x, ty, lbl⟩ hmem st r hst h
    have hx := mem_cfgInitVars_of_initDeclTypes hmem
    dsimp only at h
    simp only [bind, Except.bind] at h
    elim_err h with v1 h1
    obtain ⟨ty1, e1⟩ := v1
    elim_err h with v2 h2
    obtain ⟨ty2, e2⟩ := v2
    have hyield : ∃ E, r = .yield ((x, ty2, lbl) :: st.1, E) := by
      split at h <;> (simp only [pure, Except.pure, Except.ok.injEq] at h; exact ⟨_, h.symm⟩)
    obtain ⟨E, rfl⟩ := hyield
    refine ⟨_, rfl, fun d hd => ?_⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hx
    · exact hst d hd
  obtain ⟨-, hrun⟩ := Except.seq_guard_ok_iff.mp hrun
  dsimp only at hrun
  rw [Except.bind_is_ok] at hrun
  obtain ⟨r2, hr2, hrun⟩ := hrun
  have hdecl2 : ∀ lbl, ∀ d ∈ r2.getD lbl [], d.1 ∈ WF.cfgInitVars cfg := by
    refine List.forIn_yield_inv
      (fun (m : Std.HashMap String (List (Expression.Ident × Expression.Ty))) =>
        ∀ lbl, ∀ d ∈ m.getD lbl [], d.1 ∈ WF.cfgInitVars cfg) _ _ ?_ _ _ ?_ hr2
    · rintro ⟨x, ty, lbl⟩ hmem m r hm h
      have hx : x ∈ WF.cfgInitVars cfg := hdecl1 _ (List.mem_reverse.mp hmem)
      split at h
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        refine ⟨_, rfl, fun l d hd => ?_⟩
        rw [Std.HashMap.getD_insert] at hd
        split at hd
        · rcases List.mem_cons.mp hd with rfl | hd
          · exact hx
          · exact hm _ _ hd
        · exact hm _ _ hd
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact ⟨_, rfl, hm⟩
    · intro lbl d hd
      simp at hd
  rw [Except.bind_is_ok] at hrun
  obtain ⟨r3, hr3, hrun⟩ := hrun
  have hscope : ∀ lbl, I (r3.getD lbl Env.context) := by
    refine List.forIn_yield_inv (fun (m : Std.HashMap String (Lambda.TContext Unit)) =>
      ∀ lbl, I (m.getD lbl Env.context)) _ _ ?_ _ _ ?_ hr3
    · intro lbl _ m r hm h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      refine ⟨_, rfl, fun k => ?_⟩
      rw [Std.HashMap.getD_insert]
      split
      · split
        · exact hI
        · split
          · exact hm _
          · exact hIdecls _ _ (hm _) (hdecl2 _)
      · exact hm k
    · intro lbl
      simp only [Std.HashMap.getD_empty]
      exact hI
  rw [Except.bind_is_ok] at hrun
  obtain ⟨r4, hloop, hrun⟩ := hrun
  iterate 2 (obtain ⟨-, hrun⟩ := Except.seq_guard_ok_iff.mp hrun)
  simp only [pure, Except.pure, Except.ok.injEq] at hrun
  subst hrun
  have hsubstRel : ∀ (S : Lambda.Subst) {xs ys : List Command}, List.Rel₂ Q xs ys →
      List.Rel₂ Q xs (ys.map (Statement.Command.subst S)) :=
    fun S => List.Rel₂.map_right _ (fun x y hxy => hsubst x y S hxy)
  have hmain := forIn_insert_spec (fun (blk g : Imperative.BasicBlock String Command Expression) =>
      List.Rel₂ Q blk.cmds g.cmds ∧ DetCFG.TransferRel G blk.transfer g.transfer ∧
        Imperative.MetaData.Rel G blk.md g.md) _
    cfg.blocks ?hbody _ r4 huniq hloop
  case hbody =>
    intro x hx s r h
    -- The block's metadata is checked first, in the block's scope, before its commands.
    rw [Except.bind_is_ok] at h
    obtain ⟨s0, hmdloop, h⟩ := h
    rw [← Array.forIn_toList] at hmdloop
    have hmdSpec := List.forIn_collect_spec (fun (E : Lambda.TEnv Unit) => I E.context)
      (fun (e y : Imperative.MetaDataElem Expression) =>
        e.fld = y.fld ∧ Imperative.MetaDataElem.Value.Rel G e.value y.value) _
      x.2.md.toList ?hmdbody _ s0 ?hmdstart hmdloop
    case hmdstart =>
      dsimp only
      split
      · exact hscope x.1
      · exact hI
    case hmdbody =>
      intro elem _ st r hst hr
      rcases elem with ⟨fld, value⟩
      cases value with
      | expr e =>
        rw [Except.bind_is_ok] at hr
        obtain ⟨v, hv, hr⟩ := hr
        have hres : SourceExpr.resolve C st.fst e = .ok v :=
          Except.mapError_ok_h' (SourceExpr.orFreeVarError_eq_ok.mp (Except.mapError_ok_h' hv))
        have hctx := hIres _ _ _ _ hst hres
        have hrel : Imperative.MetaDataElem.Value.Rel G (.expr e)
            (.expr (Lambda.LExpr.unresolved v.fst)) :=
          hG _ _ _ _ hst hres
        split at hr <;> split at hr <;> first
          | (rw [Except.bind_is_ok] at hr
             obtain ⟨b, -, hr⟩ := hr
             cases hr
             exact ⟨_, _, rfl, hctx, rfl, hrel⟩)
          | (cases hr
             exact ⟨_, _, rfl, hctx, rfl, hrel⟩)
      | _ =>
        simp only [pure, Except.pure, Except.ok.injEq] at hr
        subst hr
        refine ⟨_, _, rfl, hst, rfl, ?_⟩
        apply Imperative.MetaDataElem.Value.Rel.refl_of_ne_expr
        intro e hne
        cases hne
    obtain ⟨hs0, zs, hzs, hmdrel⟩ := hmdSpec
    rw [List.append_nil] at hzs
    have hmdRel : Imperative.MetaData.Rel G x.2.md s0.2.reverse.toArray := by
      show List.Rel₂ _ x.2.md.toList s0.2.reverse.toArray.toList
      rw [List.toList_toArray, hzs, List.reverse_reverse]
      exact hmdrel
    rw [Except.bind_is_ok] at h
    obtain ⟨s1, hinner, h⟩ := h
    obtain ⟨hs1, ys, hys, hrel⟩ := forIn_typeCheckCmd_spec I Q x.2.cmds (hIcmd x hx) hQ _ s1 hs0
      hinner
    rw [List.append_nil] at hys
    have hrev : s1.2.reverse = ys := by rw [hys, List.reverse_reverse]
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases htr : x.2.transfer with
    | condGoto p lt lf md =>
      rw [htr] at h
      dsimp only at h
      split at h
      · contradiction
      · rename_i v hv
        split at h
        · contradiction
        · rename_i v1 hv1
          have hres : SourceExpr.resolve C s1.fst p = .ok v :=
            Except.mapError_ok_h' (SourceExpr.orFreeVarError_eq_ok.mp (Except.mapError_ok_h' hv))
          have hguard : G p v.fst.unresolved := hG _ _ _ _ hs1 hres
          split at h
          · cases h
            exact ⟨_, _, rfl, hrev ▸ hrel, ⟨hguard, rfl, rfl, rfl⟩, hmdRel⟩
          · cases h
            refine ⟨_, _, rfl, hrev ▸ hsubstRel _ hrel, ?_, ?_⟩
            · exact ⟨hGsubst _ _ _ hguard, rfl, rfl, rfl⟩
            · exact Imperative.MetaData.Rel.mapExprs_right _ (fun p q hpq => hGsubst p q _ hpq)
                hmdRel
    | finish md =>
      rw [htr] at h
      dsimp only at h
      split at h
      · cases h
        exact ⟨_, _, rfl, hrev ▸ hrel, rfl, hmdRel⟩
      · cases h
        exact ⟨_, _, rfl, hrev ▸ hsubstRel _ hrel, rfl,
          Imperative.MetaData.Rel.mapExprs_right _ (fun p q hpq => hGsubst p q _ hpq) hmdRel⟩
    | nondetGoto lt lf md =>
      rw [htr] at h
      dsimp only at h
      split at h
      · cases h
        exact ⟨_, _, rfl, hrev ▸ hrel, ⟨rfl, rfl, rfl⟩, hmdRel⟩
      · cases h
        exact ⟨_, _, rfl, hrev ▸ hsubstRel _ hrel, ⟨rfl, rfl, rfl⟩,
          Imperative.MetaData.Rel.mapExprs_right _ (fun p q hpq => hGsubst p q _ hpq) hmdRel⟩
  refine ⟨rfl, Std.HashMap.rel₂_filterMap_get? _
    (fun (blk g : Imperative.BasicBlock String Command Expression) =>
      List.Rel₂ Q blk.cmds g.cmds ∧ DetCFG.TransferRel G blk.transfer g.transfer ∧
        Imperative.MetaData.Rel G blk.md g.md) cfg.blocks ?_⟩
  intro x hx
  obtain ⟨g0, hg0, hrel0⟩ := hmain x hx
  refine ⟨_, by rw [Std.HashMap.getElem?_fold_insert, hg0]; rfl, ?_⟩
  cases hr : (Imperative.CFG.reachableLabels cfg).contains x.fst
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hrel0
  · simp only [↓reduceIte]
    obtain ⟨hc, ht, hm⟩ := hrel0
    refine ⟨hsubstRel _ hc, ?_,
      Imperative.MetaData.Rel.mapExprs_right _ (fun p q hpq => hGsubst p q _ hpq) hm⟩
    simp only [Statement.BasicBlock.subst]
    cases htr : g0.transfer with
    | condGoto p' lt' lf' md' =>
      cases htx : x.2.transfer with
      | condGoto p lt lf md =>
        rw [htx, htr] at ht
        obtain ⟨hg, hlt, hlf, hmd⟩ := ht
        exact ⟨hGsubst _ _ _ hg, hlt, hlf, hmd⟩
      | finish md => rw [htx, htr] at ht; exact ht.elim
      | nondetGoto _ _ _ => rw [htx, htr] at ht; exact ht.elim
    | finish md' =>
      cases htx : x.2.transfer with
      | condGoto p lt lf md => rw [htx, htr] at ht; exact ht.elim
      | finish md => rw [htx, htr] at ht; exact ht
      | nondetGoto _ _ _ => rw [htx, htr] at ht; exact ht.elim
    | nondetGoto lt' lf' md' =>
      cases htx : x.2.transfer with
      | condGoto _ _ _ _ => rw [htx, htr] at ht; exact ht.elim
      | finish _ => rw [htx, htr] at ht; exact ht.elim
      | nondetGoto lt lf md => rw [htx, htr] at ht; exact ht

/-- The CFG returned by a successful `CFG.typeCheck` run has the input's entry and blocks, with
    the same labels in the same order. Each of its commands is related by `Q` to the input command
    at the same position, each branch guard by `G` to the input guard, with the same targets, and
    each block's metadata expressions by `G` to the input's. This holds for any `Q` that holds
    between a command and the command checker's result on it in an environment with `Env`'s alias
    list, and any `G` that holds between a guard or metadata expression and its resolution in such
    an environment; both must survive applying a type substitution to the result. -/
theorem typeCheck_blocksRel_aliases {C : Core.Expression.TyContext} {Env : Core.Expression.TyEnv}
    {P : Program} {proc : Procedure} {cfg : DetCFG} {sourceLoc : Strata.FileRange}
    {res : DetCFG × Core.Expression.TyEnv} (Q : Command → Command → Prop)
    (G : Core.Expression.Expr → Core.Expression.Expr → Prop)
    (hQ : ∀ E E' x y, E.context.aliases = Env.context.aliases →
      Statement.typeCheckCmd C E P x = .ok (y, E') → Q x y)
    (hsubst : ∀ x y S, Q x y → Q x (Statement.Command.subst S y))
    (hG : ∀ E p pa E', SourceExpr.resolve C E p = .ok (pa, E') → G p pa.unresolved)
    (hGsubst : ∀ p q S, G p q → G p (Lambda.LExpr.applyTypeSubst q S))
    (hrun : CFG.typeCheck C Env P proc cfg sourceLoc = .ok res) :
    DetCFG.BlocksRel Q G cfg res.1 :=
  typeCheck_blocksRel_inv (·.aliases = Env.context.aliases) Q G rfl (fun _ _ h _ => h)
    (fun E e et E' h hres => (SourceExpr.resolve_context_pop_equiv C E E' e et hres).2.trans h)
    (fun _ _ _ _ _ _ _ h hc => (Statement.typeCheckCmd_preserves_context _ _ _ _ _ _ hc).2.trans h)
    hQ hsubst (fun E p pa E' _ h => hG E p pa E' h) hGsubst hrun

/-- A CFG `CFG.typeCheck` accepts reads only its locals and the variables `Env` binds: every
    variable a command or a branch guard of a block reads is declared by a block or bound in
    `Env`'s context. Each block is checked in `Env`'s context extended with the locals its
    dominators declare, a command adds only the local it declares, and the resolver rejects a free
    variable its context does not bind. -/
theorem typeCheck_readVars {C : Core.Expression.TyContext} {Env : Core.Expression.TyEnv}
    {P : Program} {proc : Procedure} {cfg : DetCFG} {sourceLoc : Strata.FileRange}
    {res : DetCFG × Core.Expression.TyEnv}
    (hrun : CFG.typeCheck C Env P proc cfg sourceLoc = .ok res) :
    ∀ x ∈ Imperative.HasVarsImp.readVars (P := Expression) cfg,
      x ∈ WF.cfgInitVars cfg ∨ x ∈ Env.context.knownVars := by
  have hrel := typeCheck_blocksRel_inv
    (fun Γ => ∀ x ∈ Γ.knownVars, x ∈ WF.cfgInitVars cfg ∨ x ∈ Env.context.knownVars)
    (fun c _ => ∀ x ∈ Imperative.HasVarsImp.readVars (P := Expression) c,
      x ∈ WF.cfgInitVars cfg ∨ x ∈ Env.context.knownVars)
    (fun p _ => ∀ x ∈ Imperative.HasFvars.getFvars p,
      x ∈ WF.cfgInitVars cfg ∨ x ∈ Env.context.knownVars)
    (fun x hx => .inr hx)
    (fun Γ ds hΓ hds x hx => by
      rcases Strata.Util.HMaps.mem_keys_addInNewest hx with hx | hx
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (Strata.Util.HMap.mem_keys_ofList _ _ hx)
        exact .inl (hds d hd)
      · exact hΓ x hx)
    (fun E e et E' hE hres x hx => hE x
      ((knownVars_iff_of_findEq (SourceExpr.resolve_context_FindEq C E E' e et hres) x).mp hx))
    (fun lb hlb c hc E E' y hE h x hx => by
      rcases Statement.typeCheckCmd_knownVars h x hx with hx | hx
      · exact hE x hx
      · exact .inl (List.mem_flatMap.mpr ⟨lb, hlb, List.mem_flatMap.mpr ⟨c, hc, hx⟩⟩))
    (fun E E' c y hE h x hx => hE x (Statement.typeCheckCmd_readVars_known h x hx))
    (fun _ _ _ h => h)
    (fun E p pa E' hE h x hx => hE x (SourceExpr.resolve_getFvars_known h x hx))
    (fun _ _ _ h => h)
    hrun
  intro x hx
  simp only [Imperative.HasVarsImp.readVars, List.mem_flatMap, List.mem_append] at hx
  obtain ⟨⟨lbl, blk⟩, hb, hx⟩ := hx
  obtain ⟨lb', -, -, hcmds, htr, hmd⟩ := hrel.2.exists_of_mem_left hb
  rcases hx with (⟨c, hc, hx⟩ | hx) | ⟨v, hv, hx⟩
  · obtain ⟨c', -, hq⟩ := hcmds.exists_of_mem_left hc
    exact hq x hx
  rotate_left
  · cases v with
    | expr e =>
      obtain ⟨e', hG⟩ := hmd.exists_of_loopInvariant hv
      exact hG x hx
    | _ => cases hx
  · dsimp only at hx htr
    cases htrb : blk.transfer with
    | condGoto p lt lf md =>
      rw [htrb] at hx htr
      cases htr' : lb'.2.transfer with
      | condGoto p' lt' lf' md' =>
        rw [htr'] at htr
        exact htr.1 x hx
      | finish md' =>
        rw [htr'] at htr
        exact htr.elim
      | nondetGoto _ _ _ =>
        rw [htr'] at htr
        exact htr.elim
    | finish md =>
      rw [htrb] at hx
      cases hx
    | nondetGoto _ _ _ =>
      rw [htrb] at hx
      cases hx

/-- No local of a CFG `CFG.typeCheck` accepts for a procedure is named like a name of the
    procedure's entry scope: a parameter, or `old x` for an in-out parameter `x`. -/
theorem typeCheck_initsNotHeader {C : Core.Expression.TyContext} {Env : Core.Expression.TyEnv}
    {P : Program} {proc : Procedure} {cfg : DetCFG} {sourceLoc : Strata.FileRange}
    {res : DetCFG × Core.Expression.TyEnv}
    (hrun : CFG.typeCheck C Env P proc cfg sourceLoc = .ok res) :
    ∀ x ∈ WF.cfgInitVars cfg, x ∉ proc.entryScope := by
  unfold CFG.typeCheck at hrun
  iterate 9 (obtain ⟨-, hrun⟩ := Except.seq_guard_ok_iff.mp hrun)
  obtain ⟨h, -⟩ := Except.seq_guard_ok_iff.mp hrun
  unfold checkInitsNotHeader at h
  split at h
  · rename_i hb
    intro x hx hmem
    simp only [initsNotHeaderB, List.all_eq_true] at hb
    have := hb x hx
    simp [Std.HashSet.contains_ofList, hmem] at this
  · cases h

/-- A successful `CFG.typeCheck` run passed the same-local reachability search
    `initsNotReachableB` on the input graph. -/
theorem typeCheck_initsNotReachableB {C : Core.Expression.TyContext} {Env : Core.Expression.TyEnv}
    {P : Program} {proc : Procedure} {cfg : DetCFG} {sourceLoc : Strata.FileRange}
    {res : DetCFG × Core.Expression.TyEnv}
    (hrun : CFG.typeCheck C Env P proc cfg sourceLoc = .ok res) :
    initsNotReachableB (cfgInitDeclBlocks cfg) cfg.reachableLabels cfg.succMap = true := by
  unfold CFG.typeCheck at hrun
  iterate 8 (obtain ⟨-, hrun⟩ := Except.seq_guard_ok_iff.mp hrun)
  obtain ⟨hnr, -⟩ := Except.seq_guard_ok_iff.mp hrun
  unfold checkInitsNotReachable at hnr
  exact (Except.ite_error_else_eq_ok.mp hnr).1

/-- When `initTypeConflictFrom keep declared decls` finds no conflict, every kept entry of `decls`
    has the type `declared` holds for its local, and any two kept entries of one local have one
    type. -/
theorem _root_.Core.Procedure.initTypeConflictFrom_eq_none {keep : Expression.Ty → Bool} :
    ∀ {decls : List (Expression.Ident × Expression.Ty × String)}
      {declared : Std.HashMap Expression.Ident (Expression.Ty × String)},
      initTypeConflictFrom keep declared decls = none →
      (∀ x ty lbl, (x, ty, lbl) ∈ decls → keep ty = true →
        ∀ p, declared.get? x = some p → p.1 = ty) ∧
      (∀ x ty₁ l₁ ty₂ l₂, (x, ty₁, l₁) ∈ decls → (x, ty₂, l₂) ∈ decls →
        keep ty₁ = true → keep ty₂ = true → ty₁ = ty₂)
  | [], _, _ =>
    ⟨fun _ _ _ h => absurd h List.not_mem_nil, fun _ _ _ _ _ h => absurd h List.not_mem_nil⟩
  | (y, ty, lbl) :: rest, declared, h => by
    simp only [initTypeConflictFrom] at h
    by_cases hk : keep ty = true
    · simp only [hk, ↓reduceIte] at h
      cases hg : declared.get? y with
      | some q =>
        obtain ⟨ty0, lbl0⟩ := q
        rw [hg] at h
        simp only at h
        by_cases hne : (ty0 != ty) = true
        · simp only [hne, ↓reduceIte] at h; cases h
        · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
          have h0 : ty0 = ty := by simpa using hne
          obtain ⟨ih1, ih2⟩ := initTypeConflictFrom_eq_none h
          refine ⟨fun x t l hm hkt p hp => ?_, fun x t1 l1 t2 l2 h1 h2 hk1 hk2 => ?_⟩
          · rcases List.mem_cons.1 hm with he | hm
            · obtain ⟨rfl, rfl, rfl⟩ := by simpa using he
              rw [hg] at hp; cases hp; exact h0
            · exact ih1 x t l hm hkt p hp
          · rcases List.mem_cons.1 h1 with he1 | hr1 <;> rcases List.mem_cons.1 h2 with he2 | hr2
            · simp only [Prod.mk.injEq] at he1 he2; rw [he1.2.1, he2.2.1]
            · simp only [Prod.mk.injEq] at he1; obtain ⟨rfl, rfl, -⟩ := he1
              rw [← h0]; exact ih1 x t2 l2 hr2 hk2 _ hg
            · simp only [Prod.mk.injEq] at he2; obtain ⟨rfl, rfl, -⟩ := he2
              rw [← h0]; exact (ih1 x t1 l1 hr1 hk1 _ hg).symm
            · exact ih2 x t1 l1 t2 l2 hr1 hr2 hk1 hk2
      | none =>
        rw [hg] at h
        obtain ⟨ih1, ih2⟩ := initTypeConflictFrom_eq_none h
        have hins : ∀ x, (declared.insert y (ty, lbl)).get? x =
            if y = x then some (ty, lbl) else declared.get? x := by
          intro x
          simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, beq_iff_eq]
        refine ⟨fun x t l hm hkt p hp => ?_, fun x t1 l1 t2 l2 h1 h2 hk1 hk2 => ?_⟩
        · rcases List.mem_cons.1 hm with he | hm
          · obtain ⟨rfl, rfl, rfl⟩ := by simpa using he
            rw [hg] at hp; cases hp
          · by_cases hyx : y = x
            · subst hyx; rw [hg] at hp; cases hp
            · exact ih1 x t l hm hkt p (by simpa only [hins, hyx, ↓reduceIte] using hp)
        · have hy : ∀ t' l', (y, t', l') ∈ rest → keep t' = true → ty = t' := fun t' l' hm hk' =>
            ih1 y t' l' hm hk' (ty, lbl) (by simp only [hins, ↓reduceIte])
          rcases List.mem_cons.1 h1 with he1 | hr1 <;> rcases List.mem_cons.1 h2 with he2 | hr2
          · simp only [Prod.mk.injEq] at he1 he2; rw [he1.2.1, he2.2.1]
          · simp only [Prod.mk.injEq] at he1; obtain ⟨rfl, rfl, -⟩ := he1
            exact hy t2 l2 hr2 hk2
          · simp only [Prod.mk.injEq] at he2; obtain ⟨rfl, rfl, -⟩ := he2
            exact (hy t1 l1 hr1 hk1).symm
          · exact ih2 x t1 l1 t2 l2 hr1 hr2 hk1 hk2
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := initTypeConflictFrom_eq_none h
      refine ⟨fun x t l hm hkt p hp => ?_, fun x t1 l1 t2 l2 h1 h2 hk1 hk2 => ?_⟩
      · rcases List.mem_cons.1 hm with he | hm
        · obtain ⟨rfl, rfl, rfl⟩ := by simpa using he
          exact absurd hkt hk
        · exact ih1 x t l hm hkt p hp
      · rcases List.mem_cons.1 h1 with he1 | h1
        · simp only [Prod.mk.injEq] at he1; rw [he1.2.1] at hk1; exact absurd hk1 hk
        rcases List.mem_cons.1 h2 with he2 | h2
        · simp only [Prod.mk.injEq] at he2; rw [he2.2.1] at hk2; exact absurd hk2 hk
        exact ih2 x t1 l1 t2 l2 h1 h2 hk1 hk2

/-- An `init` of a block of `cfg` is an entry of `cfgInitDeclTypes cfg`. -/
private theorem initDeclTypes_of_mem {cfg : DetCFG} {lbl : String}
    {blk : Imperative.BasicBlock String Command Expression} {x : Expression.Ident}
    {ty : Expression.Ty} {e : Imperative.ExprOrNondet Expression}
    {md : Imperative.MetaData Expression} (hb : (lbl, blk) ∈ cfg.blocks)
    (hc : Imperative.CmdExt.cmd (Imperative.Cmd.init x ty e md) ∈ blk.cmds) :
    (x, ty, lbl) ∈ cfgInitDeclTypes cfg := by
  simp only [cfgInitDeclTypes, List.mem_flatMap, List.mem_filterMap]
  exact ⟨(lbl, blk), hb, _, hc, rfl⟩

/-- Every local of the graph a successful `CFG.typeCheck` run returns has one type: any two of its
    `init`s, in any blocks, declare it at the same type. -/
theorem typeCheck_initTypesAgree {C : Core.Expression.TyContext} {Env : Core.Expression.TyEnv}
    {P : Program} {proc : Procedure} {cfg : DetCFG} {sourceLoc : Strata.FileRange}
    {res : DetCFG × Core.Expression.TyEnv}
    (hrun : CFG.typeCheck C Env P proc cfg sourceLoc = .ok res) :
    ∀ lb₁ ∈ res.1.blocks, ∀ lb₂ ∈ res.1.blocks, ∀ x ty₁ e₁ md₁ ty₂ e₂ md₂,
      Imperative.CmdExt.cmd (Imperative.Cmd.init x ty₁ e₁ md₁) ∈ lb₁.2.cmds →
      Imperative.CmdExt.cmd (Imperative.Cmd.init x ty₂ e₂ md₂) ∈ lb₂.2.cmds → ty₁ = ty₂ := by
  have hg : ∃ g E, res = (g, E) ∧
      checkSolvedInitTypesAgree proc.header.name (cfgInitDeclTypes g) sourceLoc = .ok () := by
    unfold CFG.typeCheck at hrun
    iterate 10 (obtain ⟨-, hrun⟩ := Except.seq_guard_ok_iff.mp hrun)
    rw [Except.bind_is_ok] at hrun
    obtain ⟨r1, -, hrun⟩ := hrun
    obtain ⟨-, hrun⟩ := Except.seq_guard_ok_iff.mp hrun
    rw [Except.bind_is_ok] at hrun
    obtain ⟨r2, -, hrun⟩ := hrun
    rw [Except.bind_is_ok] at hrun
    obtain ⟨r3, -, hrun⟩ := hrun
    rw [Except.bind_is_ok] at hrun
    obtain ⟨r4, -, hrun⟩ := hrun
    obtain ⟨-, hrun⟩ := Except.seq_guard_ok_iff.mp hrun
    obtain ⟨hc, hrun⟩ := Except.seq_guard_ok_iff.mp hrun
    simp only [pure, Except.pure, Except.ok.injEq] at hrun
    exact ⟨_, _, hrun.symm, hc⟩
  obtain ⟨g, E, rfl, hc⟩ := hg
  have hnone : initTypeConflictFrom (fun _ => true) {} (cfgInitDeclTypes g) = none := by
    unfold checkSolvedInitTypesAgree at hc
    split at hc
    · assumption
    · cases hc
  intro ⟨l₁, b₁⟩ h₁ ⟨l₂, b₂⟩ h₂ x ty₁ e₁ md₁ ty₂ e₂ md₂ hc₁ hc₂
  exact (Procedure.initTypeConflictFrom_eq_none hnone).2 x ty₁ l₁ ty₂ l₂
    (initDeclTypes_of_mem h₁ hc₁) (initDeclTypes_of_mem h₂ hc₂) rfl rfl

/-- The CFG returned by a successful `CFG.typeCheck` run has the input's blocks, with the same
    labels in the same order, and each of its commands is related by `Q` to the input command at
    the same position, for any `Q` that holds between a command and the command checker's result
    on it and survives applying a type substitution to that result. -/
theorem typeCheck_cmdsRel {C : Core.Expression.TyContext} {Env : Core.Expression.TyEnv}
    {P : Program} {proc : Procedure} {cfg : DetCFG} {sourceLoc : Strata.FileRange}
    {res : DetCFG × Core.Expression.TyEnv} (Q : Command → Command → Prop)
    (hQ : ∀ E E' x y, Statement.typeCheckCmd C E P x = .ok (y, E') → Q x y)
    (hsubst : ∀ x y S, Q x y → Q x (Statement.Command.subst S y))
    (hrun : CFG.typeCheck C Env P proc cfg sourceLoc = .ok res) :
    DetCFG.CmdsRel Q cfg res.1 := by
  have hb := typeCheck_blocksRel_aliases Q (fun _ _ => True) (fun E E' x y _ h => hQ E E' x y h)
    hsubst (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) hrun
  exact List.Rel₂.imp (fun _ _ h => ⟨h.1, h.2.1⟩) hb.2

/-- The CFG that `CFG.typeCheck` returns erases to the erasure of its source: the checker only
    adds type annotations to the commands and branch guards, and keeps the entry, the labels, the
    targets and the metadata. -/
theorem typeCheck_eraseAnnots_eq {C : Expression.TyContext} {Env : Expression.TyEnv}
    {P : Program} {proc : Procedure} {cfg : DetCFG} {sourceLoc : Strata.FileRange}
    {res : DetCFG × Expression.TyEnv}
    (hrun : CFG.typeCheck C Env P proc cfg sourceLoc = .ok res) :
    DetCFG.eraseAnnots res.1 = DetCFG.eraseAnnots cfg := by
  have hrel : DetCFG.BlocksRel (fun x y => Command.eraseAnnots y = Command.eraseAnnots x)
      (fun p q => q.eraseTypes = p.eraseTypes) cfg res.1 :=
    CFG.typeCheck_blocksRel_aliases _ _
      (fun _ _ _ _ _ hc => Statement.typeCheckCmd_eraseAnnots_eq _ _ _ _ _ _ hc)
      (fun _ y S hq => (Command.eraseAnnots_subst S y).trans hq)
      (fun _ _ _ _ hr => SourceExpr.resolve_unresolved_eraseTypes _ _ _ _ _ hr)
      (fun _ q S hq => (LExpr.eraseTypes_applyTypeSubst q S).trans hq) hrun
  unfold DetCFG.eraseAnnots
  exact DetCFG.mapCmdsGuards_eq_of_blocksRel _ _ (fun _ _ hxy => hxy) (fun _ _ hxy => hxy) hrel

/-- Declared types related as type schemes are related as monotypes. -/
private theorem rel₂_declTyRel_toMono {A : List TypeAlias} :
    ∀ {l X : List LTy}, List.Rel₂ (DeclTyRel A) l X →
      List.Rel₂ (InitTyRel A) (l.map LTy.toMonoTypeUnsafe) (X.map LTy.toMonoTypeUnsafe)
  | _, _, .nil => .nil
  | _, _, .cons hhd hrest => by
    obtain ⟨t', rfl, hrel⟩ := hhd
    exact .cons hrel (rel₂_declTyRel_toMono hrest)

/-- The returned CFG's declared types are instances of the written ones, up to the aliases of the
    incoming environment. -/
private theorem typeCheck_initTys {C : Expression.TyContext} {Env : Expression.TyEnv}
    {P : Program} {proc : Procedure} {cfg : DetCFG} {sourceLoc : Strata.FileRange}
    {res : DetCFG × Expression.TyEnv}
    (hwf : TContext.AliasesWF Env.context)
    (hrun : CFG.typeCheck C Env P proc cfg sourceLoc = .ok res) :
    List.Rel₂ (InitTyRel Env.context.aliases) cfg.initTys res.1.initTys := by
  have hwfA : ∀ a ∈ Env.context.aliases, TypeAlias.WF a := TContext.AliasesWF.mem hwf
  have hb := CFG.typeCheck_blocksRel_aliases (C := C) (P := P) (proc := proc)
    (fun x y => List.Rel₂ (DeclTyRel Env.context.aliases) (CmdExt.initTypes x)
      (CmdExt.initTypes y)) (fun _ _ => True)
    (fun E E' x y hE h => by
      have hwfE : TContext.AliasesWF E.context := fun a ha => hwf a (hE ▸ ha)
      have hrel := Statement.typeCheckCmd_declTyRel C E E' P x y hwfE h
      rwa [hE] at hrel)
    (fun x y S hxy => by
      rw [Command.initTypes_subst]
      refine List.Rel₂.map_right (LTy.subst S) (fun a b hab => ?_) hxy
      obtain ⟨t', rfl, hrel⟩ := hab
      exact ⟨LMonoTy.subst S t', rfl, InitTyRel.subst hwfA S hrel⟩)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial) hrun
  rw [DetCFG.initTys_eq, DetCFG.initTys_eq]
  refine List.Rel₂.flatMap (fun lb lb' hlb => ?_) hb.2
  refine List.Rel₂.flatMap (fun x y hxy => ?_) hlb.2.1
  exact rel₂_declTyRel_toMono hxy

/-! ### The graph analyses the checker relies on -/

/-- The graph analyses `CFG.typeCheck` relies on are correct for `cfg`: `computeIdoms`
(`ComputeIdomsCorrectFor`), the cycle search `cycleLabelsWith` (`CycleLabelsComplete`) and the
same-local reachability search `initsNotReachableB` (`InitsNotReachableSound`). Each is
proved: the first by `Imperative.CFG.computeIdomsCorrect_holds`, the second by
`Imperative.CFG.cycleLabelsComplete` and the third by `Procedure.initsNotReachableSound_holds`,
so `of_correct` gives it for every `cfg`. -/
@[expose] def AnalysesCorrectFor (cfg : DetCFG) : Prop :=
  Imperative.CFG.ComputeIdomsCorrectFor cfg ∧
    Imperative.CFG.CycleLabelsComplete cfg.succMap cfg.labels ∧
    Procedure.InitsNotReachableSound (Procedure.cfgInitDeclBlocks cfg) cfg.reachableLabels
      cfg.succMap

/-- The analyses are correct for every `cfg`: each is correct for every input
(`Imperative.CFG.computeIdomsCorrect_holds`, `Imperative.CFG.cycleLabelsCorrect_holds`,
`Procedure.initsNotReachableCorrect_holds`). -/
theorem AnalysesCorrectFor.of_correct (cfg : DetCFG) : AnalysesCorrectFor cfg :=
  ⟨Imperative.CFG.computeIdomsCorrect_holds Expression Command cfg,
    Imperative.CFG.cycleLabelsCorrect_holds _ _, Procedure.initsNotReachableCorrect_holds _ _ _⟩

/-- The analyses are correct for every `cfg` (`of_correct`). -/
theorem AnalysesCorrectFor.of_idoms (cfg : DetCFG) : AnalysesCorrectFor cfg :=
  of_correct cfg

/-- `AnalysesCorrectFor` carries over between two graphs with the same entry, the same block
    labels and branch targets, and the same declared locals in each block. -/
theorem AnalysesCorrectFor.of_targets {c c' : DetCFG} (h : AnalysesCorrectFor c)
    (he : c.entry = c'.entry)
    (hb : c.blocks.map (fun p => (p.1, p.2.transfer.targets)) =
      c'.blocks.map (fun p => (p.1, p.2.transfer.targets)))
    (hd : Procedure.cfgInitDeclBlocks c = Procedure.cfgInitDeclBlocks c') :
    AnalysesCorrectFor c' := by
  have hl : c.labels = c'.labels := by
    simpa [List.map_map, Function.comp_def, Imperative.CFG.labels] using
      congrArg (List.map Prod.fst) hb
  have hs : c.succMap = c'.succMap := by
    rw [Imperative.CFG.succMap, Imperative.CFG.succMap, Imperative.CFG.succMapWith_map_targets,
      Imperative.CFG.succMapWith_map_targets (bs := c'.blocks), hb]
  have hlen : c.blocks.length = c'.blocks.length := by
    simpa using congrArg List.length hb
  have hr : c.reachableLabels = c'.reachableLabels := by
    simp only [Imperative.CFG.reachableLabels, hs, hlen, he]
  obtain ⟨hidom, hcyc, hinit⟩ := h
  exact ⟨hidom.of_targets he hb, hs ▸ hl ▸ hcyc, hd ▸ hr ▸ hs ▸ hinit⟩

end CFG

/-! ### The declarations the checker stores -/

/-- How the checker rewrites the declarations of `c` into `c'`: `c'` declares what `c` declares,
    and an `init` at a monotype `m0` becomes an `init` of the same variable at `m0` alias-resolved
    against `Γ`, under some substitution that `Sf` absorbs. Unlike `DeclTyRel` (alias equivalence,
    unknown substitution), this pins the stored type exactly, as needed for a local's stored type
    to equal, under the final substitution, its type in the scopes of blocks below it. -/
private def InitStored (Γ : TContext Unit) (Sf : Subst) (c c' : Command) : Prop :=
  Command.definedVars c' = Command.definedVars c ∧
  ∀ x m0 e md, c = .cmd (.init x (.forAll [] m0) e md) →
    ∃ σ e' md', Subst.absorbs Sf σ ∧
      c' = .cmd (.init x (.forAll [] (LMonoTy.subst σ (Γ.resolveTy m0))) e' md')

/-- `InitStored` holds for any substitution absorbing the one it holds for. -/
private theorem InitStored.mono {Γ : TContext Unit} {Sf Sf' : Subst} {c c' : Command}
    (h : InitStored Γ Sf c c') (habs : Subst.absorbs Sf' Sf) : InitStored Γ Sf' c c' :=
  ⟨h.1, fun x m0 e md hc => by
    obtain ⟨σ, e', md', hσ, hc'⟩ := h.2 x m0 e md hc
    exact ⟨σ, e', md', Subst.absorbs_trans _ _ _ hσ habs, hc'⟩⟩

/-- `InitStored` depends on its context only through the aliases. -/
private theorem InitStored.congr {Γ Γ' : TContext Unit} {Sf : Subst} {c c' : Command}
    (hal : Γ.aliases = Γ'.aliases) (h : InitStored Γ Sf c c') : InitStored Γ' Sf c c' := by
  refine ⟨h.1, fun x m0 e md hc => ?_⟩
  rw [← TContext.resolveTy_congr (T := CoreLParams) hal]
  exact h.2 x m0 e md hc

/-- Checking a command relates it to its result by `InitStored`, from the context it is checked
    in, for the substitution of the environment it ends in. -/
private theorem typeCheckCmd_initStored {C : LContext CoreLParams} {E E' : TEnv Unit}
    {P : Program} {c c' : Command} (h : Statement.typeCheckCmd C E P c = .ok (c', E')) :
    InitStored E.context E'.stateSubstInfo.subst c c' := by
  have hres : ∀ {xty xtyP : LTy} {E1 : TEnv Unit} {m0 : LMonoTy},
      CmdType.preprocess C E xty = .ok (xtyP, E1) → xty = .forAll [] m0 →
      xtyP = .forAll [] (E.context.resolveTy m0) ∧ E1 = E := by
    intro xty xtyP E1 m0 hpre hxty
    obtain ⟨m1, mtyP, rfl, rfl, hE1, -, hwf⟩ := CmdType.preprocess_inv C E E1 xty xtyP hpre
    simp only [LTy.forAll.injEq, true_and] at hxty
    subst hxty
    exact ⟨by rw [SourceTyResolves.unique hwf.hresolve
      (TContext.resolveTy_sourceTyResolves (T := CoreLParams) E.context m1)], hE1⟩
  refine ⟨(Statement.typeCheckCmd_vars_eq _ _ _ _ _ _ h).2, ?_⟩
  cases Statement.typeCheckCmd_ok_inv h with
  | cmd run =>
    cases run with
    | initDet hlookup hself hpre hinfer hunify hpost =>
      intro x m0 e md hc
      simp only [CmdExt.cmd.injEq, Cmd.init.injEq] at hc
      obtain ⟨rfl, rfl, -, rfl⟩ := hc
      obtain ⟨rfl, rfl⟩ := hres hpre rfl
      obtain ⟨rfl, rfl⟩ := CmdType.postprocess_inv C _ _ _ _ hpost
      exact ⟨_, _, _, Subst.absorbs_refl _ (SubstInfo.isWF _), rfl⟩
    | initNondet hlookup hpre hpost =>
      intro x m0 e md hc
      simp only [CmdExt.cmd.injEq, Cmd.init.injEq] at hc
      obtain ⟨rfl, rfl, -, rfl⟩ := hc
      obtain ⟨rfl, rfl⟩ := hres hpre rfl
      obtain ⟨rfl, rfl⟩ := CmdType.postprocess_inv C _ _ _ _ hpost
      exact ⟨_, _, _, Subst.absorbs_refl _ (SubstInfo.isWF _), rfl⟩
    | setDet | setNondet | assert | check | assume | cover =>
      exact fun _ _ _ _ hc => by cases hc
  | call => exact fun _ _ _ _ hc => by cases hc

/-- If a command list is related to its checked form by `InitStored`, declares no variable twice,
    and declares `x` at a monotype `m0`, then under any `S` absorbing `Sf` the checked list
    declares `x` at `m0` alias-resolved with `S` applied. -/
private theorem cmdsInitTy_of_initStored {Γ : TContext Unit} {Sf S : Subst}
    (habs : Subst.absorbs S Sf) {x : Expression.Ident} {m0 : LMonoTy}
    {e : ExprOrNondet Expression} {md : MetaData Expression} :
    ∀ {cs cs' : List Command}, List.Rel₂ (InitStored Γ Sf) cs cs' →
      (cs.flatMap Command.definedVars).Nodup → .cmd (.init x (.forAll [] m0) e md) ∈ cs →
      cmdsInitTy x (cs'.map (Statement.Command.subst S)) =
        some (.forAll [] (LMonoTy.subst S (Γ.resolveTy m0)))
  | _, _, .nil, _, hmem => absurd hmem List.not_mem_nil
  | c :: cs, c' :: cs', .cons hc hrest, hnd, hmem => by
    rw [List.flatMap_cons, List.nodup_append] at hnd
    by_cases hhd : c = .cmd (.init x (.forAll [] m0) e md)
    · obtain ⟨σ, e', md', hσ, rfl⟩ := hc.2 x m0 e md hhd
      simp only [List.map_cons, Statement.Command.subst, Statement.Cmd.subst, cmdsInitTy,
        ↓reduceIte]
      show some (LTy.subst S (.forAll [] (LMonoTy.subst σ (Γ.resolveTy m0)))) = _
      rw [show LTy.subst S (.forAll [] (LMonoTy.subst σ (Γ.resolveTy m0)))
        = .forAll [] (LMonoTy.subst S (LMonoTy.subst σ (Γ.resolveTy m0))) from rfl,
        LMonoTy.subst_absorbs S σ _ (Subst.absorbs_trans _ _ _ hσ habs)]
    · have hmem' : .cmd (.init x (.forAll [] m0) e md) ∈ cs :=
        (List.mem_cons.mp hmem).resolve_left (Ne.symm hhd)
      have hx : x ∈ cs.flatMap Command.definedVars :=
        List.mem_flatMap.mpr ⟨_, hmem', by
          simp [Imperative.CmdExt.definedVars, Imperative.Cmd.definedVars]⟩
      have hcx : x ∉ Command.definedVars c := fun hxc => hnd.2.2 x hxc x hx rfl
      have ih := cmdsInitTy_of_initStored habs hrest hnd.2.1 hmem'
      rw [← hc.1] at hcx
      rcases c' with ⟨⟨y, _, _, _⟩ | _ | _ | _ | _⟩ | _ <;>
        simp_all only [List.mem_flatMap, ne_eq, forall_exists_index, and_imp, List.mem_cons,
          or_true, CmdExt.definedVars, Cmd.definedVars, List.not_mem_nil, or_false, List.map_cons,
          Statement.Command.subst, Statement.Cmd.subst, cmdsInitTy, ite_eq_right_iff,
          Option.some.injEq]
      all_goals exact fun h => absurd h.symm hcx

/-- The CFG checker's loop over a block's commands. From a well-formed environment whose context
    is a nonempty alias-resolved stack, with a well-formed function table, it ends in an
    environment that is again so, with the same aliases, a substitution absorbing the start's,
    and output related to input by `InitStored` for the final substitution.
    If also the start context holds only monotypes, no alias is named after a registered type, and
    alias resolution fixes the factory signatures, then for any `S` absorbing the final
    substitution under which the output stores only registered types: the final context holds only
    monotypes, and the output with `S` applied is typed by `CmdExtsWellTyped` from the start
    scopes, ending in scopes with the lookups of the final scopes (both `S`-applied and
    alias-resolved). -/
private theorem cfgCmds_sound_output (C : LContext CoreLParams) (P : Program) (S : Subst)
    {f : Strata.Message → Strata.Message} :
    ∀ (cs : List Command) (Env : TEnv Unit) (acc : List Command)
      (res : TEnv Unit × List Command),
      forIn cs (Env, acc) (fun cmd (s : TEnv Unit × List Command) => do
          let r ← (Statement.typeCheckCmd C s.fst P cmd).mapError f
          pure (ForInStep.yield (r.snd, r.fst :: s.snd))) = .ok res →
      LExpr.TEnvWF (T := CoreLParams) Env → FactorySigWF C.functions →
      TContext.AliasesResolved Env.context → Env.context.types ≠ [] →
      (LExpr.TEnvWF (T := CoreLParams) res.1 ∧ TContext.AliasesResolved res.1.context ∧
        res.1.context.types ≠ [] ∧ res.1.context.aliases = Env.context.aliases ∧
        Subst.absorbs res.1.stateSubstInfo.subst Env.stateSubstInfo.subst ∧
        Env.genEnv.genState.tyGen ≤ res.1.genEnv.genState.tyGen) ∧
      ∃ cs' : List Command, res.2 = cs'.reverse ++ acc ∧
        List.Rel₂ (InitStored Env.context res.1.stateSubstInfo.subst) cs cs' ∧
        (MonoScope (IDMeta := Unit) Env.context →
          (∀ al ∈ Env.context.aliases, C.knownTypes.containsName al.name = false) →
          FactorySigsFixed Env.context.aliases C.functions →
          Subst.absorbs S res.1.stateSubstInfo.subst →
          (∀ c ∈ cs', CmdStoredTysKnown C (Statement.Command.subst S c)) →
          MonoScope (IDMeta := Unit) res.1.context ∧
          ∃ ts', CmdExtsWellTyped C (P.resolveSigs Env.context.aliases)
              (TContext.subst Env.context.dealias S).types
              (cs'.map (Statement.Command.subst S)) ts' ∧
            ∀ x, ts'.find? x = (TContext.subst res.1.context.dealias S).types.find? x) := by
  intro cs
  induction cs with
  | nil =>
    intro Env acc res h he _ hr hne
    rw [List.forIn_nil] at h
    cases h
    exact ⟨⟨he, hr, hne, rfl, Subst.absorbs_refl _ Env.stateSubstInfo.isWF, Nat.le_refl _⟩, [],
        rfl, .nil, fun hmono _ _ _ _ => ⟨hmono, _,
      .nil _ _ (Strata.Util.HMaps.Equiv.refl _), fun _ => rfl⟩⟩
  | cons c cs ih =>
    intro Env acc res h he hf hr hne
    rw [List.forIn_cons, Except.bind_is_ok] at h
    obtain ⟨r, hr0, h⟩ := h
    rw [Except.bind_is_ok] at hr0
    obtain ⟨⟨c', Env1⟩, htc, hr0⟩ := hr0
    replace htc := Except.mapError_ok_h' htc
    simp only [pure, Except.pure, Except.ok.injEq] at hr0
    subst hr0
    simp only at h
    have he1 : LExpr.TEnvWF (T := CoreLParams) Env1 :=
      Statement.typeCheckCmd_preserves_TEnvWF C Env Env1 P c c' htc he hf
    have hr1 : TContext.AliasesResolved Env1.context :=
      Statement.typeCheckCmd_preserves_aliasesResolved C Env Env1 P c c' htc hr
    have hne1 : Env1.context.types ≠ [] :=
      Statement.typeCheckCmd_preserves_context_types_ne C Env Env1 P c c' htc hne
    have hal1 : Env1.context.aliases = Env.context.aliases :=
      (Statement.typeCheckCmd_preserves_context C Env Env1 P c c' htc).2
    have habs1 : Subst.absorbs Env1.stateSubstInfo.subst Env.stateSubstInfo.subst :=
      Statement.typeCheckCmd_absorbs C Env Env1 P c c' htc he hf
    obtain ⟨⟨heR, hrR, hneR, halR, habsR, hgenR⟩, csR, hresR, hrelR, hrestR⟩ :=
      ih Env1 (c' :: acc) res h he1 hf hr1 hne1
    refine ⟨⟨heR, hrR, hneR, halR.trans hal1, Subst.absorbs_trans _ _ _ habs1 habsR,
      Nat.le_trans (Statement.typeCheckCmd_genState_tyGen_mono C Env Env1 P c c' htc) hgenR⟩,
      c' :: csR, ?_, ?_, ?_⟩
    · rw [hresR, List.reverse_cons, List.append_assoc]
      rfl
    · exact .cons ((typeCheckCmd_initStored htc).mono habsR)
        (hrelR.imp fun _ _ h => h.congr hal1)
    · intro hmono hAN hsigs habsS hS
      have habsS1 : Subst.absorbs S Env1.stateSubstInfo.subst :=
        Subst.absorbs_trans _ _ _ habsR habsS
      obtain ⟨tsc, hcmd', hfe⟩ :=
        Statement.typeCheckCmd_sound_output C Env Env1 P c c' S htc he hf hr hne hmono hAN hsigs
          (hS c' List.mem_cons_self) habsS1
      rw [LContext.resolveTable_eq_self hsigs] at hcmd'
      have hmonoIn : MonoScope (IDMeta := Unit) (TContext.subst Env.context.dealias S) :=
        (MonoScope_subst_iff _ S).mpr ((MonoScope_dealias_iff Env.context).mpr hmono)
      have hmonoC := TypeSpec.CmdExtWellTyped.monoScope hcmd' hmonoIn
      have hmonoM : MonoScope (IDMeta := Unit) (TContext.subst Env1.context.dealias S) := by
        intro z tz hz
        exact hmonoC z tz ((hfe z).trans hz)
      have hmono1 : MonoScope (IDMeta := Unit) Env1.context :=
        (MonoScope_dealias_iff Env1.context).mp ((MonoScope_subst_iff _ S).mp hmonoM)
      obtain ⟨hmonoR, tsR, hcsR, hfeR⟩ :=
        hrestR hmono1 (hal1 ▸ hAN) (hal1 ▸ hsigs) habsS
          (fun x hx => hS x (List.mem_cons_of_mem _ hx))
      rw [hal1] at hcsR
      obtain ⟨tsR', hcsR', hfeR'⟩ := hcsR.of_findEq hfe
      exact ⟨hmonoR, tsR', .cons _ _ _ _ _ hcmd' hcsR',
        fun x => (hfeR' x).trans (hfeR x)⟩

/-- The CFG checker's command loop keeps the substitution range and ambient types registered and
    the context monomorphic, and its final substitution absorbs the start's, given a well-formed
    start environment with those properties and no alias named after a registered type. Under any
    substitution with registered range absorbing the final one, every returned command stores only
    registered types. -/
private theorem cfgCmds_storedTysKnown (C : LContext CoreLParams) (P : Program)
    (hf : FactorySigWF C.functions) (h_arrow : C.knownTypes["arrow"]? = some 2)
    (h_bool : C.knownTypes["bool"]? = some 0) (h_lit : LExpr.LiteralTysKnown C)
    {f : Strata.Message → Strata.Message} :
    ∀ (cs : List Command) (Env : TEnv Unit) (acc : List Command)
      (res : TEnv Unit × List Command),
      forIn cs (Env, acc) (fun cmd (s : TEnv Unit × List Command) => do
          let r ← (Statement.typeCheckCmd C s.fst P cmd).mapError f
          pure (ForInStep.yield (r.snd, r.fst :: s.snd))) = .ok res →
      LExpr.TEnvWF (T := CoreLParams) Env → MonoScope (IDMeta := Unit) Env.context →
      (∀ al ∈ Env.context.aliases, C.knownTypes.containsName al.name = false) →
      Subst.RangeKnown Env.stateSubstInfo.subst C.knownTypes →
      AmbientTypesKnown C.knownTypes Env →
      Subst.RangeKnown res.1.stateSubstInfo.subst C.knownTypes ∧
        AmbientTypesKnown C.knownTypes res.1 ∧ MonoScope (IDMeta := Unit) res.1.context ∧
        Subst.absorbs res.1.stateSubstInfo.subst Env.stateSubstInfo.subst ∧
        ∃ cs' : List Command, res.2 = cs'.reverse ++ acc ∧
          ∀ S, Subst.absorbs S res.1.stateSubstInfo.subst → Subst.RangeKnown S C.knownTypes →
            ∀ c ∈ cs', CmdStoredTysKnown C (Statement.Command.subst S c) := by
  intro cs
  induction cs with
  | nil =>
    intro Env acc res h he hmono _ hR hA
    rw [List.forIn_nil] at h
    cases h
    exact ⟨hR, hA, hmono, Subst.absorbs_refl _ Env.stateSubstInfo.isWF, [], rfl,
      fun _ _ _ _ hc => absurd hc List.not_mem_nil⟩
  | cons c cs ih =>
    intro Env acc res h he hmono hAN hR hA
    rw [List.forIn_cons, Except.bind_is_ok] at h
    obtain ⟨r, hr0, h⟩ := h
    rw [Except.bind_is_ok] at hr0
    obtain ⟨⟨c', Env1⟩, htc, hr0⟩ := hr0
    replace htc := Except.mapError_ok_h' htc
    simp only [pure, Except.pure, Except.ok.injEq] at hr0
    subst hr0
    simp only at h
    have he1 : LExpr.TEnvWF (T := CoreLParams) Env1 :=
      Statement.typeCheckCmd_preserves_TEnvWF C Env Env1 P c c' htc he hf
    have hal1 : Env1.context.aliases = Env.context.aliases :=
      (Statement.typeCheckCmd_preserves_context C Env Env1 P c c' htc).2
    have habs1 : Subst.absorbs Env1.stateSubstInfo.subst Env.stateSubstInfo.subst :=
      Statement.typeCheckCmd_absorbs C Env Env1 P c c' htc he hf
    obtain ⟨hR1, hA1, hM1, hc'⟩ := Statement.typeCheckCmd_storedTysKnown C Env Env1 P c c' htc he
      hf hmono h_arrow h_bool h_lit hAN hR hA
    obtain ⟨hRR, hAR, hMR, habsR, csR, hresR, hcsR⟩ :=
      ih Env1 (c' :: acc) res h he1 hM1 (hal1 ▸ hAN) hR1 hA1
    refine ⟨hRR, hAR, hMR, Subst.absorbs_trans _ _ _ habs1 habsR, c' :: csR, ?_, ?_⟩
    · rw [hresR, List.reverse_cons, List.append_assoc]
      rfl
    · intro S hS hRS c0 hc0
      rcases List.mem_cons.mp hc0 with rfl | hc0
      · exact hc' S (Subst.absorbs_trans _ _ _ habsR hS) hRS
      · exact hcsR S hS hRS c0 hc0

/-- A branch guard the CFG checker accepts: it resolves in a well-formed environment with an
    alias-resolved, monomorphic context, and its type unifies with `bool`. Under any `S` absorbing
    the unifier for which the guard's binder and operator annotations are registered once `S` is
    applied, the guard with `S` applied is a well-typed boolean in the `S`-applied, alias-resolved
    scopes of the environment it was resolved in. -/
private theorem cfgGuard_sound_output (C : LContext CoreLParams) (E E1 : TEnv Unit)
    (p : Expression.Expr) (pa : LExprT CoreLParams.mono) (boolS : SubstInfo) (S : Subst)
    (hres : SourceExpr.resolve C E p = .ok (pa, E1))
    (hu : Constraints.unify [(pa.toLMonoTy, LMonoTy.bool)] E1.stateSubstInfo = .ok boolS)
    (he : LExpr.TEnvWF (T := CoreLParams) E) (hf : FactorySigWF C.functions)
    (hr : TContext.AliasesResolved E.context) (hmono : MonoScope (IDMeta := Unit) E.context)
    (hsigs : FactorySigsFixed E.context.aliases C.functions)
    (habs : Subst.absorbs S boolS.subst)
    (hknown : AnnotsKnown C (LExpr.applyTypeSubst (LExpr.unresolved pa) S)) :
    ExprWellTyped C (TContext.subst E.context.dealias S).types
      (LExpr.applyTypeSubst (LExpr.unresolved pa) S) LMonoTy.bool := by
  have habs1 : Subst.absorbs S E1.stateSubstInfo.subst :=
    Subst.absorbs_trans _ _ _ (Constraints.unify_absorbs _ _ _ hu) habs
  have hty := hasTypeA_applyTypeSubst S (resolveSource_HasTypeA _ pa C E E1 hres he hf hr)
  have hbool : LMonoTy.subst S pa.toLMonoTy = LMonoTy.bool := by
    have hu' := Constraints.unify_sound _ _ _ hu _ List.mem_cons_self
    simp only at hu'
    rw [← LMonoTy.subst_absorbs S boolS.subst _ habs, hu',
        LMonoTy.subst_absorbs S boolS.subst _ habs,
      LMonoTy.subst_bool]
  rw [hbool] at hty
  exact ⟨hty, hknown,
    resolveSource_annotAgree_dealias _ pa C E E1 hres he hf hmono hsigs
      (TContext.FindEq.refl _) S habs1⟩

/-! ### Block scopes -/

/-- A context the CFG checker can start a block in, for the base environment `Env`: it has
    `Env`'s aliases and a nonempty stack, every lookup is a monotype, and every type variable of
    its types is fresh for `Env`'s generator. -/
private structure ScopeOK (Env : TEnv Unit) (Γ : TContext Unit) : Prop where
  aliases : Γ.aliases = Env.context.aliases
  types_ne : Γ.types ≠ []
  mono : MonoScope (IDMeta := Unit) Γ
  fresh : ∀ v, v ∈ TContext.knownTypeVars Γ →
    ∀ n, n ≥ Env.genEnv.genState.tyGen → v ≠ TState.tyPrefix ++ toString n

/-- The base context is a block-start context. -/
private theorem ScopeOK.base {Env : TEnv Unit} (he : LExpr.TEnvWF (T := CoreLParams) Env)
    (hne : Env.context.types ≠ []) (hmono : MonoScope (IDMeta := Unit) Env.context) :
    ScopeOK Env Env.context :=
  ⟨rfl, hne, hmono, he.ctxFreshForGen⟩

/-- Adding declarations at monotypes with type variables fresh for `Env`'s generator to the
    newest scope of a block-start context gives a block-start context. -/
private theorem ScopeOK.addInNewest {Env : TEnv Unit} {Γ : TContext Unit}
    {ds : List (Expression.Ident × LTy)} (h : ScopeOK Env Γ)
    (hds : ∀ d ∈ ds, LTy.boundVars d.2 = [] ∧
      ∀ v, v ∈ LTy.freeVars d.2 → ∀ n, n ≥ Env.genEnv.genState.tyGen →
        v ≠ TState.tyPrefix ++ toString n) :
    ScopeOK Env { Γ with types := Γ.types.addInNewest (Strata.Util.HMap.ofList ds) } := by
  have hvals : ∀ ty ∈ (Strata.Util.HMap.ofList ds).values, ∃ d ∈ ds, d.2 = ty := by
    intro ty hty
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (Strata.Util.HMap.mem_values_ofList ds ty hty)
    exact ⟨d, hd, rfl⟩
  refine ⟨h.aliases, ?_, ?_, ?_⟩
  · cases hΓ : Γ.types with
    | nil => exact absurd hΓ h.types_ne
    | cons scope rest =>
      simp only [Strata.Util.HMaps.addInNewest_cons]
      exact List.cons_ne_nil _ _
  · intro z tz hz
    cases hΓ : Γ.types with
    | nil => exact absurd hΓ h.types_ne
    | cons scope rest =>
      simp only [hΓ, Strata.Util.HMaps.find?_addInNewest] at hz
      cases hs : scope.find? z with
      | some v =>
        rw [hs] at hz
        simp only [Option.some_or, Option.some.injEq] at hz
        subst hz
        exact h.mono z v (by simp only [hΓ, Strata.Util.HMaps.find?, hs])
      | none =>
        rw [hs] at hz
        simp only [Option.none_or] at hz
        cases hm : (Strata.Util.HMap.ofList ds).find? z with
        | some v =>
          rw [hm] at hz
          simp only [Option.some_or, Option.some.injEq] at hz
          subst hz
          obtain ⟨d, hd, rfl⟩ := hvals _ (Strata.Util.HMap.find?_mem_values _ hm)
          exact (hds d hd).1
        | none =>
          rw [hm] at hz
          simp only [Option.none_or] at hz
          exact h.mono z tz (by simp only [hΓ, Strata.Util.HMaps.find?, hs]; exact hz)
  · intro v hv n hn
    simp only [TContext.knownTypeVars, List.mem_flatMap] at hv
    obtain ⟨ty, hty, hvty⟩ := hv
    rcases Strata.Util.HMaps.mem_values_addInNewest _ _ _ hty with hold | hnew
    · exact h.fresh v (List.mem_flatMap.mpr ⟨ty, hold, hvty⟩) n hn
    · obtain ⟨d, hd, rfl⟩ := hvals _ hnew
      exact (hds d hd).2 v hvty n hn

/-- A well-formed environment whose generator is at or past the base environment's, with its
    context replaced by a block-start context, is well formed. -/
private theorem ScopeOK.updateContext_TEnvWF {Env E : TEnv Unit} {Γ : TContext Unit}
    (h : ScopeOK Env Γ) (heEnv : LExpr.TEnvWF (T := CoreLParams) Env)
    (heE : LExpr.TEnvWF (T := CoreLParams) E)
    (hgen : Env.genEnv.genState.tyGen ≤ E.genEnv.genState.tyGen) :
    LExpr.TEnvWF (T := CoreLParams) (E.updateContext Γ) := by
  refine ⟨?_, heE.substFreshForGen, ?_, ?_, ?_⟩
  · intro a ha
    exact heEnv.aliasesWF a (h.aliases ▸ ha)
  · intro v hv n hn
    exact h.fresh v hv n (Nat.le_trans hgen hn)
  · intro y ty hy
    rw [h.mono y ty hy]
    exact List.nodup_nil
  · intro y ty hy v hv
    rw [h.mono y ty hy] at hv
    cases hv

/-- Every type the context `Γ` gives a variable is, with its aliases resolved, registered in
    `ks`. -/
private def ScopeKnown (ks : Lambda.KnownTypes) (Γ : TContext Unit) : Prop :=
  ∀ x vs mty, Γ.types.find? x = some (.forAll vs mty) →
    LMonoTy.knownInstance (Γ.resolveTy mty) ks = true

/-- An environment whose context's types are registered has registered ambient types. -/
private theorem ScopeKnown.ambient {ks : Lambda.KnownTypes} {E : TEnv Unit}
    (h : ScopeKnown ks E.context) : AmbientTypesKnown ks E := h

/-- Adding declarations at registered monotypes to the newest scope keeps a context's types
    registered, when no alias is named after a registered type. -/
private theorem ScopeKnown.addInNewest {ks : Lambda.KnownTypes} {Γ : TContext Unit}
    {ds : List (Expression.Ident × LTy)} (h : ScopeKnown ks Γ)
    (hAN : ∀ al ∈ Γ.aliases, ks.containsName al.name = false)
    (hds : ∀ d ∈ ds, LMonoTy.knownInstance d.2.toMonoTypeUnsafe ks = true) :
    ScopeKnown ks { Γ with types := Γ.types.addInNewest (Strata.Util.HMap.ofList ds) } := by
  have hvals : ∀ ty ∈ (Strata.Util.HMap.ofList ds).values, ∃ d ∈ ds, d.2 = ty := by
    intro ty hty
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (Strata.Util.HMap.mem_values_ofList ds ty hty)
    exact ⟨d, hd, rfl⟩
  intro z vs mty hz
  rw [TContext.resolveTy_congr (T := CoreLParams)
    (Γ := { Γ with types := Γ.types.addInNewest (Strata.Util.HMap.ofList ds) }) (Γ' := Γ) rfl]
  cases hΓ : Γ.types with
  | nil =>
    rw [hΓ] at hz
    simp only [Strata.Util.HMaps.addInNewest, Strata.Util.HMaps.find?] at hz
    cases hm : (Strata.Util.HMap.ofList ds).find? z with
    | none =>
      rw [hm] at hz
      cases hz
    | some v =>
      rw [hm] at hz
      simp only [Option.some.injEq] at hz
      subst hz
      obtain ⟨d, hd, hdz⟩ := hvals _ (Strata.Util.HMap.find?_mem_values _ hm)
      have hk := hds d hd
      rw [hdz] at hk
      change LMonoTy.knownInstance mty ks = true at hk
      rw [TContext.resolveTy_of_knownInstance (T := CoreLParams) hAN hk]
      exact hk
  | cons scope rest =>
    simp only [hΓ, Strata.Util.HMaps.find?_addInNewest] at hz
    cases hs : scope.find? z with
    | some v =>
      rw [hs] at hz
      simp only [Option.some_or, Option.some.injEq] at hz
      subst hz
      exact h z vs mty (by simp only [hΓ, Strata.Util.HMaps.find?, hs])
    | none =>
      rw [hs] at hz
      simp only [Option.none_or] at hz
      cases hm : (Strata.Util.HMap.ofList ds).find? z with
      | some v =>
        rw [hm] at hz
        simp only [Option.some_or, Option.some.injEq] at hz
        subst hz
        obtain ⟨d, hd, hdz⟩ := hvals _ (Strata.Util.HMap.find?_mem_values _ hm)
        have hk := hds d hd
        rw [hdz] at hk
        change LMonoTy.knownInstance mty ks = true at hk
        rw [TContext.resolveTy_of_knownInstance (T := CoreLParams) hAN hk]
        exact hk
      | none =>
        rw [hm] at hz
        simp only [Option.none_or] at hz
        exact h z vs mty (by simp only [hΓ, Strata.Util.HMaps.find?, hs]; exact hz)

/-! ### Steps between environments -/

/-- `E'` is reached from `E` by steps that keep the environment well formed, keep every lookup
    and the aliases of the context, never decrease the generator, and only extend the
    substitution. -/
private def EnvStep (C : LContext CoreLParams) (E E' : TEnv Unit) : Prop :=
  LExpr.TEnvWF (T := CoreLParams) E → FactorySigWF C.functions →
    LExpr.TEnvWF (T := CoreLParams) E' ∧ TContext.FindEq (T := CoreLParams) E'.context E.context ∧
      E.genEnv.genState.tyGen ≤ E'.genEnv.genState.tyGen ∧
      Subst.absorbs E'.stateSubstInfo.subst E.stateSubstInfo.subst

/-- `EnvStep` is reflexive. -/
private theorem EnvStep.refl (C : LContext CoreLParams) (E : TEnv Unit) : EnvStep C E E :=
  fun he _ => ⟨he, TContext.FindEq.refl _, Nat.le_refl _,
      Subst.absorbs_refl _ E.stateSubstInfo.isWF⟩

/-- `EnvStep` is transitive. -/
private theorem EnvStep.trans {C : LContext CoreLParams} {E1 E2 E3 : TEnv Unit}
    (h12 : EnvStep C E1 E2) (h23 : EnvStep C E2 E3) : EnvStep C E1 E3 := by
  intro he hf
  obtain ⟨he2, hc2, hg2, ha2⟩ := h12 he hf
  obtain ⟨he3, hc3, hg3, ha3⟩ := h23 he2 hf
  exact ⟨he3, hc3.trans hc2, Nat.le_trans hg2 hg3, Subst.absorbs_trans _ _ _ ha2 ha3⟩

/-- Resolving a source expression is an `EnvStep` from the environment it starts in. -/
private theorem EnvStep.resolve {C : LContext CoreLParams} {E E' : TEnv Unit}
    {e : Expression.Expr} {ea : LExprT CoreLParams.mono}
    (h : SourceExpr.resolve C E e = .ok (ea, E')) : EnvStep C E E' := fun he hf =>
  ⟨SourceExpr.resolve_TEnvWF C E E' e ea h he hf, SourceExpr.resolve_context_FindEq C E E' e ea h,
    SourceExpr.resolve_genState_tyGen_mono C E E' e ea h, resolveSource_absorbs e ea C E E' h he hf⟩

/-- Unifying the type of an expression just resolved into `E` with `bool`, and recording the
    unifier, is an `EnvStep` from `E`. -/
private theorem EnvStep.unifyBool {C : LContext CoreLParams} {E0 E : TEnv Unit}
    {e : Expression.Expr} {ea : LExprT CoreLParams.mono} {boolS : SubstInfo}
    (hres : SourceExpr.resolve C E0 e = .ok (ea, E))
    (hu : Constraints.unify [(ea.toLMonoTy, LMonoTy.bool)] E.stateSubstInfo = .ok boolS)
    (he0 : LExpr.TEnvWF (T := CoreLParams) E0) (hf : FactorySigWF C.functions) :
    EnvStep C E (E.updateSubst boolS) := by
  intro he _
  have hfresh := resolveSource_result_type_fresh e ea C E0 E hres he0 hf
  refine ⟨LExpr.TEnvWF_updateSubst_of_unify (T := CoreLParams) E _ boolS he hu ?_,
      TContext.FindEq.refl _, Nat.le_refl _,
    Constraints.unify_absorbs _ _ _ hu⟩
  intro v hv n hn
  simp only [Constraints.freeVars, Constraint.freeVars, List.append_nil, List.mem_append] at hv
  rcases hv with hv | hv
  · exact hfresh v hv n hn
  · simp [LMonoTy.freeVars, LMonoTys.freeVars] at hv

/-- Resolving an expression and recording the unifier of its type with `bool` keeps a registered
    substitution range registered, when function arrows, Booleans and literal types are
    registered. -/
private theorem resolve_unifyBool_RangeKnown {C : LContext CoreLParams} {E E' : TEnv Unit}
    {e : Expression.Expr} {ea : LExprT CoreLParams.mono} {b : SubstInfo}
    (hres : SourceExpr.resolve C E e = .ok (ea, E'))
    (hu : Constraints.unify [(ea.toLMonoTy, LMonoTy.bool)] E'.stateSubstInfo = .ok b)
    (he : LExpr.TEnvWF (T := CoreLParams) E) (hf : FactorySigWF C.functions)
    (h_arrow : C.knownTypes["arrow"]? = some 2) (h_bool : C.knownTypes["bool"]? = some 0)
    (h_lit : LExpr.LiteralTysKnown C)
    (hR : Subst.RangeKnown E.stateSubstInfo.subst C.knownTypes) :
    Subst.RangeKnown (E'.updateSubst b).stateSubstInfo.subst C.knownTypes := by
  obtain ⟨hR', hk⟩ := SourceExpr.resolve_RangeKnown C E E' e ea hres he hf h_arrow h_bool h_lit hR
  refine Constraints.unify_RangeKnown C.knownTypes _ _ _ hu hR' ?_
  intro c hc
  rw [List.mem_singleton] at hc
  subst hc
  exact ⟨hk, knownInstance_nullary _ _ h_bool⟩

/-- With the substitution `S` applied, the commands of the block `g` store only registered types,
    and the binder and operator annotations of its guard and of the expressions of its metadata
    are registered. -/
private def BlockKnown (C : LContext CoreLParams) (S : Subst)
    (g : BasicBlock String Command Expression) : Prop :=
  (∀ c ∈ g.cmds, CmdStoredTysKnown C (Statement.Command.subst S c)) ∧
  (∀ p lt lf md, g.transfer = .condGoto p lt lf md →
    AnnotsKnown C (LExpr.applyTypeSubst p S)) ∧
  ∀ e ∈ g.md.exprs, AnnotsKnown C (LExpr.applyTypeSubst e S)

/-- With the substitution `S` applied, the commands of the block `g` are typed from the
    alias-resolved context `Γ`, ending in the scopes of some context `Γout`; its guard is a
    boolean in those scopes, each of its loop invariants is a boolean in `Γ`'s scopes, and the
    expressions of its metadata have registered annotations and datatype values built from ground
    constructors. -/
private def BlockTypedAt (C : LContext CoreLParams) (P : Program) (Γ : TContext Unit) (S : Subst)
    (g : BasicBlock String Command Expression) : Prop :=
  ∃ (ts' : TypeScopes) (Γout : TContext Unit),
      CmdExtsWellTyped C P (TContext.subst Γ.dealias S).types
      (g.cmds.map (Statement.Command.subst S)) ts' ∧
    (∀ x, ts'.find? x = (TContext.subst Γout.dealias S).types.find? x) ∧
    (∀ p lt lf md, g.transfer = .condGoto p lt lf md →
      ExprWellTyped C ts' (LExpr.applyTypeSubst p S) LMonoTy.bool) ∧
    (∀ e, .expr e ∈ g.md.loopInvariantValues →
      ExprWellTyped C (TContext.subst Γ.dealias S).types (LExpr.applyTypeSubst e S)
        LMonoTy.bool) ∧
    ∀ e ∈ g.md.exprs,
      AnnotsKnown C (LExpr.applyTypeSubst e S) ∧ LExpr.CtorsIn C.functions e

/-- `BlockTypedAt` restated for the block with `S` applied, typed from the `S`-applied,
    alias-resolved `Γ`: its commands end in some `Γout`'s scopes, its guard is a boolean there,
    its loop invariants are booleans in `Γ`'s scopes, and its metadata's expressions have
    registered annotations and datatype values built from ground constructors. -/
private theorem BlockTypedAt.subst_block {C : LContext CoreLParams} {P : Program}
    {Γ : TContext Unit} {S : Subst} {g : BasicBlock String Command Expression}
    (h : BlockTypedAt C P Γ S g) :
    ∃ (ts' : TypeScopes) (Γout : TContext Unit),
      CmdExtsWellTyped C P (TContext.subst Γ.dealias S).types
        (Statement.BasicBlock.subst S g).cmds ts' ∧
      (∀ x, ts'.find? x = (TContext.subst Γout.dealias S).types.find? x) ∧
      (∀ p lt lf md, (Statement.BasicBlock.subst S g).transfer = .condGoto p lt lf md →
        ExprWellTyped C ts' p LMonoTy.bool) ∧
      (∀ e, .expr e ∈ (Statement.BasicBlock.subst S g).md.loopInvariantValues →
        ExprWellTyped C (TContext.subst Γ.dealias S).types e LMonoTy.bool) ∧
      ∀ e ∈ (Statement.BasicBlock.subst S g).md.exprs,
        AnnotsKnown C e ∧ LExpr.CtorsIn C.functions e := by
  obtain ⟨ts', Γout, hts', hfind, hguard, hmd, hmdK⟩ := h
  refine ⟨ts', Γout, hts', hfind, ?_, ?_, ?_⟩
  · intro p lt lf md htr
    simp only [Statement.BasicBlock.subst] at htr
    cases hb : g.transfer with
    | condGoto p0 lt0 lf0 md0 =>
      rw [hb, TransferCmd.mapGuard_condGoto, TransferCmd.condGoto.injEq] at htr
      obtain ⟨rfl, -, -, -⟩ := htr
      exact hguard p0 lt0 lf0 md0 hb
    | finish md0 => rw [hb] at htr; cases htr
    | nondetGoto lt0 lf0 md0 => rw [hb] at htr; cases htr
  · intro e he
    simp only [Statement.BasicBlock.subst, MetaData.loopInvariantValues_mapExprs, List.mem_map] at he
    obtain ⟨v, hv, hve⟩ := he
    cases v with
    | expr e0 =>
      simp only [MetaDataElem.Value.expr.injEq] at hve
      subst hve
      exact hmd e0 hv
    | _ => simp at hve
  · intro e he
    simp only [Statement.BasicBlock.subst, MetaData.exprs_mapExprs, List.mem_map] at he
    obtain ⟨e0, he0, rfl⟩ := he
    exact ⟨(hmdK e0 he0).1,
      fun c hc => (hmdK e0 he0).2 c (by rwa [getConsts_applyTypeSubst] at hc)⟩

/-! ### The block scopes the checker computes -/

/-- A block's starting context from its immediate dominator's, `Γ`, and that dominator's
    declarations `ds`: `ds` added to the newest scope of `Γ`. -/
private def extScope (ds : List (Expression.Ident × Expression.Ty)) (Γ : TContext Unit) :
    TContext Unit :=
  match ds with
  | [] => Γ
  | ds => { Γ with types := Γ.types.addInNewest (Strata.Util.HMap.ofList ds) }

/-- What the checker knows of a declaration `(x, ty)` it records for block `lbl`: `ty` is a
    monotype with type variables fresh for `Env`'s generator and body registered in `ks`, and
    some `init` in input block `lbl` declares `x` at a monotype `m0` such that `ty` is `m0`
    alias-resolved against `Env`'s context, with `Env`'s substitution applied. -/
private def DeclFacts (ks : Lambda.KnownTypes) (cfg : DetCFG) (Env : TEnv Unit)
    (x : Expression.Ident)
    (ty : LTy) (lbl : String) : Prop :=
  (LTy.boundVars ty = [] ∧ ∀ v, v ∈ LTy.freeVars ty → ∀ n, n ≥ Env.genEnv.genState.tyGen →
      v ≠ TState.tyPrefix ++ toString n) ∧
  LMonoTy.knownInstance ty.toMonoTypeUnsafe ks = true ∧
  ∃ m0 e md blkIn, (lbl, blkIn) ∈ cfg.blocks ∧
    CmdExt.cmd (Cmd.init x (.forAll [] m0) e md) ∈ blkIn.cmds ∧
    ty = .forAll [] (LMonoTy.subst Env.stateSubstInfo.subst (Env.context.resolveTy m0))

/-- A loop over a duplicate-free list that sets each `l` to `base` if `l` is `root`, else to
    `F (par l)` of the current value of `par l`, where `par l` comes before `l`, ends in a map
    `res` in which every listed label satisfies that equation with `res` as the current map. -/
private theorem forIn_scope_rec {β ε : Type} (root : String) (base : β) (par : String → String)
    (F : String → β → β) (f : String → Std.HashMap String β → Except ε
      (ForInStep (Std.HashMap String β)))
    (hf : ∀ l m, f l m = .ok (.yield (m.insert l
      (if l == root then base else F (par l) (m.getD (par l) base)))))
    (rpo : List String) (hnd : rpo.Nodup)
    (hpar : ∀ q ∈ rpo, q ≠ root → par q ∈ rpo ∧ rpo.idxOf (par q) < rpo.idxOf q)
    {res : Std.HashMap String β} (h : forIn rpo ∅ f = .ok res) :
    ∀ q ∈ rpo, res.getD q base = if q == root then base else F (par q) (res.getD (par q) base) := by
  -- The value an element gets from a map `m`.
  let G := fun (m : Std.HashMap String β) (l : String) =>
    if l == root then base else F (par l) (m.getD (par l) base)
  have hparIn : ∀ done L q, rpo = done ++ L → q ∈ done → q ≠ root → par q ∈ done := by
    intro done L q hrpo hq hroot
    obtain ⟨hpm, hlt⟩ := hpar q (hrpo ▸ List.mem_append_left _ hq) hroot
    rw [hrpo, List.idxOf_append, List.idxOf_append, ite_eq_left hq] at hlt
    split at hlt
    · assumption
    · have := List.idxOf_lt_length_of_mem hq
      omega
  have aux : ∀ (L done : List String) (m : Std.HashMap String β), rpo = done ++ L →
      (∀ q, m.contains q = true → q ∈ done) → (∀ q ∈ done, m.getD q base = G m q) →
      forIn L m f = .ok res → ∀ q ∈ rpo, res.getD q base = G res q := by
    intro L
    induction L with
    | nil =>
      intro done m hrpo _ hrec h
      rw [List.forIn_nil] at h
      cases h
      intro q hq
      exact hrec q (by simpa [hrpo] using hq)
    | cons a L ih =>
      intro done m hrpo hkeys hrec h
      rw [List.forIn_cons, hf] at h
      simp only [bind, Except.bind] at h
      have hrpo' : rpo = (done ++ [a]) ++ L := by simp [hrpo]
      have hnd' := hrpo ▸ hnd
      have ha : a ∉ done := by
        intro had
        exact (List.nodup_append.mp hnd').2.2 a had a List.mem_cons_self rfl
      have hpa : a ≠ root → par a ∈ done := by
        intro hroot
        obtain ⟨-, hlt⟩ := hpar a (by rw [hrpo]; simp) hroot
        rw [hrpo, List.idxOf_append, List.idxOf_append, ite_eq_right ha,
          List.idxOf_cons_self] at hlt
        split at hlt
        · assumption
        · omega
      have hGeq : ∀ q, (q ≠ root → par q ≠ a) → G (m.insert a (G m a)) q = G m q := by
        intro q hq
        simp only [G]
        split
        · rfl
        · rename_i hqr
          have hne : (a == par q) = false := beq_false_of_ne (Ne.symm (hq (by simpa using hqr)))
          simp only [Std.HashMap.getD_insert, hne, Bool.false_eq_true, ↓reduceIte]
      refine ih (done ++ [a]) _ hrpo' ?_ ?_ h
      · intro q hq
        rw [Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq] at hq
        rcases hq with rfl | hq
        · simp
        · exact List.mem_append_left _ (hkeys q hq)
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · have hqa : q ≠ a := fun h => ha (h ▸ hq)
          simp only [Std.HashMap.getD_insert, beq_false_of_ne (Ne.symm hqa), Bool.false_eq_true,
            ↓reduceIte]
          rw [hrec q hq, hGeq q (fun hr hp => ha (hp ▸ hparIn done (a :: L) q hrpo hq hr))]
        · obtain rfl : q = a := by simpa using hq
          rw [Std.HashMap.getD_insert_self, hGeq q (fun hr hp => ha (hp ▸ hpa hr))]
  exact aux rpo [] ∅ rfl (fun q hq => by simp at hq) (fun _ h => absurd h List.not_mem_nil) h

/-! ### Block metadata -/

/-- What the CFG checker establishes of a returned block metadata element that is an expression
    `e`, in the environment `E` reached from the block's start environment `E0`: for any `S`
    absorbing `E`'s substitution, `e`'s binder and operator annotations are registered once `S` is
    applied (if `S`'s range is registered), its datatype values are built from ground constructors
    of `C`, and if the element is a loop invariant and its annotations are registered, `e` with `S`
    applied is a boolean in the `S`-applied, alias-resolved scopes of `E0`. -/
private def MdElemOK (C : LContext CoreLParams) (E0 E : TEnv Unit) (y : MetaDataElem Expression) :
    Prop :=
  ∀ e, y.value = .expr e →
    (∀ S, Subst.absorbs S E.stateSubstInfo.subst → Subst.RangeKnown S C.knownTypes →
      AnnotsKnown C (LExpr.applyTypeSubst e S)) ∧
    LExpr.CtorsIn C.functions e ∧
    (y.fld = .label MetaData.loopInvariantKey →
      ∀ S, Subst.absorbs S E.stateSubstInfo.subst → AnnotsKnown C (LExpr.applyTypeSubst e S) →
        ExprWellTyped C (TContext.subst E0.context.dealias S).types (LExpr.applyTypeSubst e S)
          LMonoTy.bool)

/-- `MdElemOK` carries over to an environment whose substitution absorbs the original's. -/
private theorem MdElemOK.mono {C : LContext CoreLParams} {E0 E E' : TEnv Unit}
    {y : MetaDataElem Expression}
    (habs : Subst.absorbs E'.stateSubstInfo.subst E.stateSubstInfo.subst) (h : MdElemOK C E0 E y) :
    MdElemOK C E0 E' y := fun e hv =>
  ⟨fun S hS hR => (h e hv).1 S (Subst.absorbs_trans _ _ _ habs hS) hR, (h e hv).2.1,
    fun hf S hS hk => (h e hv).2.2 hf S (Subst.absorbs_trans _ _ _ habs hS) hk⟩

/-! ### The checker's run -/

/-- Under the hypotheses of `CFG.typeCheck_sound_output` other than `AnalysesCorrectFor` and
    closed base types, a successful CFG checker run starts each block in a block-start context
    `scope lbl`, and the entry in the base context. Under the final substitution, every reachable
    block of the result has its commands typed from `scope lbl`, ending in the scopes of some
    context, and its guard is a boolean in those scopes. Moreover:
    * if the reverse postorder has no repeats and lists each label's immediate dominator before
      it, every listed non-entry label's scope is `extScope` of its immediate dominator's locals
      `decl` and scope;
    * every local recorded in `decl` comes from an `init` of its block (`DeclFacts`);
    * no block declares a variable twice;
    * every reachable block of the result stores its declarations as `InitStored` says, and stores
      only registered types;
    * the final substitution absorbs the base environment's;
    * every loop invariant of a reachable block is a boolean in `scope lbl` with the final
      substitution applied;
    * every expression of the metadata of a block of the result has registered annotations and
      datatype values built from ground constructors;
    * every unreachable block of the returned graph is typed the same way from the base context,
      under a substitution of its own, loop invariants and metadata included. -/
private theorem typeCheck_reachable_blocks_sound {C : Expression.TyContext} {Env : Expression.TyEnv}
    {P : Program} {proc : Procedure} {cfg : DetCFG} {sourceLoc : Strata.FileRange}
    {res : DetCFG × Expression.TyEnv}
    (hrun : CFG.typeCheck C Env P proc cfg sourceLoc = .ok res)
    (he : LExpr.TEnvWF (T := CoreLParams) Env) (hf : FactorySigWF C.functions)
    (hr : TContext.AliasesResolved Env.context) (hne : Env.context.types ≠ [])
    (hmono : MonoScope (IDMeta := Unit) Env.context)
    (hAN : ∀ al ∈ Env.context.aliases, C.knownTypes.containsName al.name = false)
    (hsigs : FactorySigsFixed Env.context.aliases C.functions)
    (h_arrow : C.knownTypes["arrow"]? = some 2) (h_bool : C.knownTypes["bool"]? = some 0)
    (h_lit : LExpr.LiteralTysKnown C)
    (h_range : Subst.RangeKnown Env.stateSubstInfo.subst C.knownTypes)
    (h_known : AmbientTypesKnown C.knownTypes Env) :
    ∃ (scope : String → TContext Unit) (decl : String → List (Expression.Ident × Expression.Ty)),
      (∀ l, ScopeOK Env (scope l)) ∧
      scope cfg.entry = Env.context ∧
      (cfg.computeIdoms.1.Nodup →
        (∀ q ∈ cfg.computeIdoms.1, q ≠ cfg.entry →
          cfg.computeIdoms.2.getD q cfg.entry ∈ cfg.computeIdoms.1 ∧
          cfg.computeIdoms.1.idxOf (cfg.computeIdoms.2.getD q cfg.entry) <
            cfg.computeIdoms.1.idxOf q) →
        ∀ q ∈ cfg.computeIdoms.1, q ≠ cfg.entry →
          scope q = extScope (decl (cfg.computeIdoms.2.getD q cfg.entry))
            (scope (cfg.computeIdoms.2.getD q cfg.entry))) ∧
      (∀ q, ∀ d ∈ decl q, DeclFacts C.knownTypes cfg Env d.1 d.2 q) ∧
      (∀ lb ∈ cfg.blocks, (WF.blockInitVars lb.2).Nodup) ∧
      (∀ q bq, (CFG.reachableLabels cfg).contains q = true → res.1.blocks.lookup q = some bq →
        (∃ blkIn cs, (q, blkIn) ∈ cfg.blocks ∧
          List.Rel₂ (InitStored Env.context res.2.stateSubstInfo.subst) blkIn.cmds cs ∧
          bq.cmds = cs.map (Statement.Command.subst res.2.stateSubstInfo.subst)) ∧
        ∀ c ∈ bq.cmds, CmdStoredTysKnown C c) ∧
      Subst.absorbs res.2.stateSubstInfo.subst Env.stateSubstInfo.subst ∧
      (∀ lbl blk, (CFG.reachableLabels cfg).contains lbl = true → res.1.blocks.lookup lbl = some
          blk →
        ∃ (ts' : TypeScopes) (Γout : TContext Unit),
          CmdExtsWellTyped C (P.resolveSigs Env.context.aliases)
            (TContext.subst (scope lbl).dealias res.2.stateSubstInfo.subst).types blk.cmds ts' ∧
          (∀ x, ts'.find? x =
            (TContext.subst Γout.dealias res.2.stateSubstInfo.subst).types.find? x) ∧
          (∀ p lt lf md,
              blk.transfer = .condGoto p lt lf md → ExprWellTyped C ts' p LMonoTy.bool) ∧
          (∀ e, .expr e ∈ blk.md.loopInvariantValues →
            ExprWellTyped C (TContext.subst (scope lbl).dealias res.2.stateSubstInfo.subst).types e
              LMonoTy.bool) ∧
          ∀ e ∈ blk.md.exprs, AnnotsKnown C e ∧ LExpr.CtorsIn C.functions e) ∧
      ∀ lbl blk, (CFG.reachableLabels cfg).contains lbl = false → res.1.blocks.lookup lbl = some
          blk →
        ∃ (Su : Subst) (ts' : TypeScopes),
          CmdExtsWellTyped C (P.resolveSigs Env.context.aliases)
            (TContext.subst Env.context.dealias Su).types blk.cmds ts' ∧
          (∀ p lt lf md,
              blk.transfer = .condGoto p lt lf md → ExprWellTyped C ts' p LMonoTy.bool) ∧
          (∀ e, .expr e ∈ blk.md.loopInvariantValues →
            ExprWellTyped C (TContext.subst Env.context.dealias Su).types e LMonoTy.bool) ∧
          ∀ e ∈ blk.md.exprs, AnnotsKnown C e ∧ LExpr.CtorsIn C.functions e := by
  unfold CFG.typeCheck at hrun
  obtain ⟨-, hrun⟩ := Except.seq_guard_ok_iff.mp hrun
  iterate 2 (obtain ⟨-, hrun⟩ := Except.seq_guard_ok_iff.mp hrun)
  obtain ⟨hbin, hrun⟩ := Except.seq_guard_ok_iff.mp hrun
  have hbinNd : ∀ lb ∈ cfg.blocks, (WF.blockInitVars lb.2).Nodup := by
    unfold Procedure.checkBlockInitsNodup at hbin
    have hc := (Except.ite_error_else_eq_ok.mp hbin).1
    unfold Procedure.blockInitsNodupB at hc
    intro lb hlb
    exact List.nodup_of_nodupB (List.all_eq_true.mp hc lb hlb)
  iterate 6 (obtain ⟨-, hrun⟩ := Except.seq_guard_ok_iff.mp hrun)
  rw [Except.bind_is_ok] at hrun
  obtain ⟨r1, hr1, hrun⟩ := hrun
  have hdecl1 : r1.2 = Env ∧ ∀ d ∈ r1.1, DeclFacts C.knownTypes cfg Env d.1 d.2.1 d.2.2 := by
    refine List.forIn_yield_inv
      (fun s => s.2 = Env ∧ ∀ d ∈ s.1, DeclFacts C.knownTypes cfg Env d.1 d.2.1 d.2.2)
      _ _ ?_ _ _ ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩ hr1
    rintro ⟨x, ty, lbl⟩ hmem st r ⟨hst2, hst⟩ h
    dsimp only at h
    simp only [bind, Except.bind] at h
    elim_err h with v1 h1
    obtain ⟨ty1, e1⟩ := v1
    elim_err h with v2 h2
    obtain ⟨ty2, e2⟩ := v2
    have hpre := Except.mapError_ok_h' h1
    have hpost := Except.mapError_ok_h' h2
    have he1 : e1 = Env := (CmdType.preprocess_env_eq C _ _ _ _ hpre).trans hst2
    obtain ⟨-, hfr1⟩ := CmdType.preprocess_mono_fresh C _ _ _ _ hpre
    rw [he1] at hfr1 hpost
    obtain ⟨he2, hbv2, hfr2⟩ := CmdType.postprocess_mono_fresh C _ _ _ _ hpost he hfr1
    rw [he2] at hfr2
    have hyield : ∃ E, r = .yield ((x, ty2, lbl) :: st.1, E) ∧ E = Env := by
      split at h <;> (simp only [pure, Except.pure, Except.ok.injEq] at h)
      · exact ⟨_, h.symm, he2⟩
      · exact ⟨_, h.symm, hst2⟩
    obtain ⟨E, rfl, hE⟩ := hyield
    refine ⟨_, rfl, hE, fun d hd => ?_⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · obtain ⟨blkIn, e, md, hbIn, hcIn⟩ := CFG.mem_initDeclTypes hmem
      obtain ⟨m1', mtyP', -, hty1, hsrc⟩ := preprocess_ok_inv C _ _ _ _ hpre
      obtain ⟨m1, mtyP, rfl, rfl, -, -, hwfS⟩ := CmdType.preprocess_inv C _ _ _ _ hpre
      cases hty1
      have hkP := (LMonoTy.typeCheckSource_ok_inv _ _ C _ _ _ hsrc).2.2
      obtain ⟨rfl, -⟩ := CmdType.postprocess_inv C _ _ _ _ hpost
      refine ⟨⟨hbv2, hfr2⟩, knownInstance_subst _ _ _ h_range hkP, m1, e, md, blkIn, hbIn, hcIn,
        ?_⟩
      rw [SourceTyResolves.unique hwfS.hresolve
        (TContext.resolveTy_sourceTyResolves (T := CoreLParams) _ m1), hst2]
    · exact hst d hd
  obtain ⟨hr1env, hdecl1⟩ := hdecl1
  obtain ⟨-, hrun⟩ := Except.seq_guard_ok_iff.mp hrun
  dsimp only at hrun
  rw [Except.bind_is_ok] at hrun
  obtain ⟨r2, hr2, hrun⟩ := hrun
  have hdecl2 : ∀ lbl, ∀ d ∈ r2.getD lbl [], DeclFacts C.knownTypes cfg Env d.1 d.2 lbl := by
    refine List.forIn_yield_inv (fun (m : Std.HashMap String (List (Expression.Ident ×
        Expression.Ty)))
      => ∀ lbl, ∀ d ∈ m.getD lbl [], DeclFacts C.knownTypes cfg Env d.1 d.2 lbl) _ _ ?_ _ _ ?_ hr2
    · rintro ⟨x, ty, lbl⟩ hmem m r hm h
      have hx := hdecl1 _ (List.mem_reverse.mp hmem)
      split at h
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        refine ⟨_, rfl, fun l d hd => ?_⟩
        rw [Std.HashMap.getD_insert] at hd
        split at hd
        · rename_i heq
          have hl : lbl = l := by simpa using heq
          subst hl
          rcases List.mem_cons.mp hd with rfl | hd
          · exact hx
          · exact hm _ _ hd
        · exact hm _ _ hd
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact ⟨_, rfl, hm⟩
    · intro lbl d hd
      simp at hd
  rw [Except.bind_is_ok] at hrun
  obtain ⟨r3, hr3, hrun⟩ := hrun
  have hscope : ∀ lbl, ScopeOK Env (r3.getD lbl Env.context) := by
    refine List.forIn_yield_inv (fun (m : Std.HashMap String (Lambda.TContext Unit)) =>
      ∀ lbl, ScopeOK Env (m.getD lbl Env.context)) _ _ ?_ _ _ ?_ hr3
    · intro lbl _ m r hm h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      refine ⟨_, rfl, fun k => ?_⟩
      rw [Std.HashMap.getD_insert]
      split
      · split
        · exact ScopeOK.base he hne hmono
        · split
          · exact hm _
          · exact (hm _).addInNewest (fun d hd => (hdecl2 _ d hd).1)
      · exact hm k
    · intro lbl
      simp only [Std.HashMap.getD_empty]
      exact ScopeOK.base he hne hmono
  have hscopeK : ∀ lbl, ScopeKnown C.knownTypes (r3.getD lbl Env.context) := by
    refine fun lbl => (List.forIn_yield_inv (fun (m : Std.HashMap String (Lambda.TContext Unit)) =>
      ∀ lbl, ScopeKnown C.knownTypes (m.getD lbl Env.context) ∧
        (m.getD lbl Env.context).aliases = Env.context.aliases) _ _ ?_ _ _ ?_ hr3 lbl).1
    · intro lbl _ m r hm h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      refine ⟨_, rfl, fun k => ?_⟩
      rw [Std.HashMap.getD_insert]
      split
      · split
        · exact ⟨h_known, rfl⟩
        · split
          · exact hm _
          · exact ⟨(hm _).1.addInNewest (fun al hal => hAN al ((hm _).2 ▸ hal))
              (fun d hd => (hdecl2 _ d hd).2.1), (hm _).2⟩
      · exact hm k
    · intro lbl
      simp only [Std.HashMap.getD_empty, and_true]
      exact h_known
  have hentry : r3.getD cfg.entry Env.context = Env.context := by
    refine List.forIn_yield_inv (fun (m : Std.HashMap String (Lambda.TContext Unit)) =>
      m.getD cfg.entry Env.context = Env.context) _ _ ?_ _ _ ?_ hr3
    · intro lbl _ m r hm h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      refine ⟨_, rfl, ?_⟩
      rw [Std.HashMap.getD_insert]
      split
      · rename_i heq
        have : lbl = cfg.entry := by simpa using heq
        subst this
        simp
      · exact hm
    · simp only [Std.HashMap.getD_empty]
  have hrec : cfg.computeIdoms.1.Nodup →
      (∀ q ∈ cfg.computeIdoms.1, q ≠ cfg.entry →
        cfg.computeIdoms.2.getD q cfg.entry ∈ cfg.computeIdoms.1 ∧
        cfg.computeIdoms.1.idxOf (cfg.computeIdoms.2.getD q cfg.entry) <
          cfg.computeIdoms.1.idxOf q) →
      ∀ q ∈ cfg.computeIdoms.1, q ≠ cfg.entry →
        r3.getD q Env.context = extScope (r2.getD (cfg.computeIdoms.2.getD q cfg.entry) [])
          (r3.getD (cfg.computeIdoms.2.getD q cfg.entry) Env.context) := by
    intro hnd hpar q hq hqe
    have := forIn_scope_rec cfg.entry Env.context (fun l => cfg.computeIdoms.2.getD l cfg.entry)
      (fun p c => extScope (r2.getD p []) c) _ (fun l m => rfl) _ hnd hpar hr3 q hq
    simpa [hqe] using this
  rw [Except.bind_is_ok] at hrun
  obtain ⟨r4, hloop, hrun⟩ := hrun
  have hmain : LExpr.TEnvWF (T := CoreLParams) r4.2 ∧
      Env.genEnv.genState.tyGen ≤ r4.2.genEnv.genState.tyGen ∧
      (∀ k g, r4.1[k]? = some g → (CFG.reachableLabels cfg).contains k = true →
        ∀ S, Subst.absorbs S r4.2.stateSubstInfo.subst → BlockKnown C S g →
          BlockTypedAt C (P.resolveSigs Env.context.aliases) (r3.getD k Env.context) S g) ∧
      (∀ k g, r4.1[k]? = some g → (CFG.reachableLabels cfg).contains k = true →
        ∃ blkIn, (k, blkIn) ∈ cfg.blocks ∧
          List.Rel₂ (InitStored Env.context r4.2.stateSubstInfo.subst) blkIn.cmds g.cmds) ∧
      Subst.absorbs r4.2.stateSubstInfo.subst Env.stateSubstInfo.subst ∧
      Subst.RangeKnown r4.2.stateSubstInfo.subst C.knownTypes ∧
      (∀ k g, r4.1[k]? = some g → (CFG.reachableLabels cfg).contains k = true →
        ∀ S, Subst.absorbs S r4.2.stateSubstInfo.subst → Subst.RangeKnown S C.knownTypes →
          BlockKnown C S g) ∧
      (∀ k g, r4.1[k]? = some g → (CFG.reachableLabels cfg).contains k = false →
        ∃ Su g0, g = Statement.BasicBlock.subst Su g0 ∧
          BlockTypedAt C (P.resolveSigs Env.context.aliases) Env.context Su g0) := by
    refine List.forIn_yield_inv
      (fun (st : Std.HashMap String (BasicBlock String Command Expression) × TEnv Unit) =>
        LExpr.TEnvWF (T := CoreLParams) st.2 ∧
        Env.genEnv.genState.tyGen ≤ st.2.genEnv.genState.tyGen ∧
        (∀ k g, st.1[k]? = some g → (CFG.reachableLabels cfg).contains k = true →
          ∀ S, Subst.absorbs S st.2.stateSubstInfo.subst → BlockKnown C S g →
            BlockTypedAt C (P.resolveSigs Env.context.aliases) (r3.getD k Env.context) S g) ∧
        (∀ k g, st.1[k]? = some g → (CFG.reachableLabels cfg).contains k = true →
          ∃ blkIn, (k, blkIn) ∈ cfg.blocks ∧
            List.Rel₂ (InitStored Env.context st.2.stateSubstInfo.subst) blkIn.cmds g.cmds) ∧
        Subst.absorbs st.2.stateSubstInfo.subst Env.stateSubstInfo.subst ∧
        Subst.RangeKnown st.2.stateSubstInfo.subst C.knownTypes ∧
        (∀ k g, st.1[k]? = some g → (CFG.reachableLabels cfg).contains k = true →
          ∀ S, Subst.absorbs S st.2.stateSubstInfo.subst → Subst.RangeKnown S C.knownTypes →
            BlockKnown C S g) ∧
        (∀ k g, st.1[k]? = some g → (CFG.reachableLabels cfg).contains k = false →
          ∃ Su g0, g = Statement.BasicBlock.subst Su g0 ∧
            BlockTypedAt C (P.resolveSigs Env.context.aliases) Env.context Su g0))
      _ _ ?_ _ _ ?_ hloop
    · rintro ⟨lbl, blk⟩ hx ⟨ann, carry⟩ r ⟨hwf, hgen, hent, hin, hEabs, hRc, hknc, hunr⟩ h
      rw [Except.bind_is_ok] at h
      obtain ⟨s0, hmdloop, h⟩ := h
      rw [← Array.forIn_toList] at hmdloop
      dsimp only at hmdloop h
      -- The environment the block starts in is well formed.
      have he0 : LExpr.TEnvWF (T := CoreLParams)
          (if (CFG.reachableLabels cfg).contains lbl = true then
            carry.updateContext (r3.getD lbl (TEnv.context Env))
          else (carry.updateContext (TEnv.context Env)).updateSubst Env.stateSubstInfo) := by
        split
        · exact (hscope lbl).updateContext_TEnvWF he hwf hgen
        · exact he.baseRestart hgen
      have hne0 : (if (CFG.reachableLabels cfg).contains lbl = true then
            carry.updateContext (r3.getD lbl (TEnv.context Env))
          else (carry.updateContext (TEnv.context Env)).updateSubst
              Env.stateSubstInfo).context.types
            ≠ [] := by
        split
        · exact (hscope lbl).types_ne
        · exact hne
      -- Its substitution range and its context's types are registered.
      have hR0 : Subst.RangeKnown (if (CFG.reachableLabels cfg).contains lbl = true then
            carry.updateContext (r3.getD lbl (TEnv.context Env))
          else (carry.updateContext (TEnv.context Env)).updateSubst
              Env.stateSubstInfo).stateSubstInfo.subst C.knownTypes := by
        split
        · exact hRc
        · exact h_range
      have hA0 : AmbientTypesKnown C.knownTypes
          (if (CFG.reachableLabels cfg).contains lbl = true then
            carry.updateContext (r3.getD lbl (TEnv.context Env))
          else (carry.updateContext (TEnv.context Env)).updateSubst Env.stateSubstInfo) := by
        split
        · exact ScopeKnown.ambient (hscopeK lbl)
        · exact h_known
      have hM0 : MonoScope (IDMeta := Unit) (if (CFG.reachableLabels cfg).contains lbl = true then
            carry.updateContext (r3.getD lbl (TEnv.context Env))
          else (carry.updateContext (TEnv.context Env)).updateSubst
            Env.stateSubstInfo).context := by
        split
        · exact (hscope lbl).mono
        · exact hmono
      generalize hE0 : (if (CFG.reachableLabels cfg).contains lbl = true then
            carry.updateContext (r3.getD lbl (TEnv.context Env))
          else (carry.updateContext (TEnv.context Env)).updateSubst Env.stateSubstInfo) = E0
        at hmdloop he0 hne0 hR0 hA0 hM0
      -- The block's start context has the base environment's aliases.
      have hal00 : E0.context.aliases = Env.context.aliases := by
        rw [← hE0]
        split
        · exact (hscope lbl).aliases
        · rfl
      -- What the checker needs of a context reached from the block's start context.
      have hctxStep : ∀ E : TEnv Unit, EnvStep C E0 E →
          LExpr.TEnvWF (T := CoreLParams) E ∧
          TContext.FindEq (T := CoreLParams) E.context E0.context ∧
          TContext.AliasesResolved E.context ∧ MonoScope (IDMeta := Unit) E.context ∧
          FactorySigsFixed E.context.aliases C.functions := by
        intro E hE
        obtain ⟨hwfE, hfindE, -, -⟩ := hE he0 hf
        have halE : E.context.aliases = Env.context.aliases := hfindE.2.trans hal00
        refine ⟨hwfE, hfindE, fun a ha => ?_, MonoScope_of_findEq hfindE hM0, halE ▸ hsigs⟩
        rw [halE] at ha ⊢
        exact hr a ha
      -- The metadata loop only takes steps, each expression it resolves has registered
      -- annotations and no datatype value, and each loop invariant it checks is a boolean in the
      -- block's start scopes.
      have hmdSpec := List.forIn_yield_inv
        (fun (st : TEnv Unit × List (MetaDataElem Expression)) =>
          (EnvStep C E0 st.1 ∧ st.1.context.types ≠ [] ∧
            Subst.RangeKnown st.1.stateSubstInfo.subst C.knownTypes) ∧
          ∀ y ∈ st.2, MdElemOK C E0 st.1 y)
        _ blk.md.toList ?mdbody _ s0
        ⟨⟨EnvStep.refl C E0, hne0, hR0⟩, fun _ h => absurd h List.not_mem_nil⟩ hmdloop
      case mdbody =>
        intro elem _ st rr ⟨⟨hst, hstne, hstR⟩, hys⟩ hrr
        rcases elem with ⟨fld, value⟩
        cases value with
        | expr e =>
          dsimp only at hrr
          rw [Except.bind_is_ok] at hrr
          obtain ⟨v, hv, hrr⟩ := hrr
          have hres : SourceExpr.resolve C st.fst e = .ok v :=
            Except.mapError_ok_h' (SourceExpr.orFreeVarError_eq_ok.mp (Except.mapError_ok_h' hv))
          have hstep1 : EnvStep C E0 v.2 := hst.trans (EnvStep.resolve hres)
          have hne' : v.2.context.types ≠ [] :=
            SourceExpr.resolve_context_types_ne C _ _ _ _ hres
          have hR' : Subst.RangeKnown v.2.stateSubstInfo.subst C.knownTypes :=
            (SourceExpr.resolve_RangeKnown C _ _ _ _ hres (hst he0 hf).1 hf h_arrow h_bool h_lit
              hstR).1
          obtain ⟨hwfSt, hfindSt, hrSt, hmonoSt, hsigsSt⟩ := hctxStep st.1 hst
          have habsV : Subst.absorbs v.2.stateSubstInfo.subst st.1.stateSubstInfo.subst :=
            ((EnvStep.resolve hres) hwfSt hf).2.2.2
          -- A checked loop invariant: what `MdElemOK` asks of it, after unifying with `bool`.
          have hinv : ∀ b, Constraints.unify [(v.1.toLMonoTy, LMonoTy.bool)] v.2.stateSubstInfo
                = .ok b →
              MdElemOK C E0 (v.2.updateSubst b) { fld := fld, value := .expr v.1.unresolved } := by
            intro b hu e' hv'
            cases hv'
            refine ⟨fun S hS hRS => SourceExpr.resolve_annotsKnown C st.1 v.2 e v.1 hres
                hwfSt hf S (Subst.absorbs_trans _ _ _ (Constraints.unify_absorbs _ _ _ hu) hS) hRS,
              SourceExpr.resolve_ctorsIn hres _, fun _ S hS hk => ?_⟩
            exact (cfgGuard_sound_output C st.1 v.2 e v.1 b S hres hu hwfSt hf hrSt hmonoSt
              hsigsSt hS hk).of_find?
                (fun x =>
                  ((TContext.FindEq.subst_subst S (TContext.FindEq.dealias hfindSt)).1 x).symm)
          -- The unifying step, with what it gives the new element.
          have hU : ∀ b, Constraints.unify [(v.1.toLMonoTy, LMonoTy.bool)] v.2.stateSubstInfo
                = .ok b → ∀ y : MetaDataElem Expression,
              MdElemOK C E0 (v.2.updateSubst b) y →
              ∃ y' s', ForInStep.yield (v.2.updateSubst b, y :: st.2) = .yield s' ∧
                ((EnvStep C E0 s'.1 ∧ s'.1.context.types ≠ [] ∧
                  Subst.RangeKnown s'.1.stateSubstInfo.subst C.knownTypes) ∧
                  ∀ y ∈ s'.2, MdElemOK C E0 s'.1 y) ∧ y' = y := by
            intro b hu y hy
            have hstepB := hstep1.trans (EnvStep.unifyBool hres hu ((hst he0 hf).1) hf)
            have habsB : Subst.absorbs (v.2.updateSubst b).stateSubstInfo.subst
                st.1.stateSubstInfo.subst :=
              Subst.absorbs_trans _ _ _ habsV (Constraints.unify_absorbs _ _ _ hu)
            refine ⟨y, _, rfl, ⟨⟨hstepB, hne', resolve_unifyBool_RangeKnown hres hu (hst he0 hf).1
              hf h_arrow h_bool h_lit hstR⟩, fun y' hy' => ?_⟩, rfl⟩
            rcases List.mem_cons.mp hy' with rfl | hy'
            · exact hy
            · exact (hys y' hy').mono habsB
          by_cases hlik : fld = .label MetaData.loopInvariantKey
          · subst hlik
            simp only [beq_self_eq_true, ↓reduceIte] at hrr
            rw [Except.bind_is_ok] at hrr
            obtain ⟨b, hb, hrr⟩ := hrr
            simp only [pure, Except.pure, Except.ok.injEq] at hrr
            subst hrr
            have hu := Except.mapError_ok_h' hb
            obtain ⟨-, s', hs', hI, -⟩ := hU b hu _ (hinv b hu)
            exact ⟨s', hs', hI⟩
          · -- Any other key: the element's annotations are registered and it has no datatype
            -- value, as the expression was resolved.
            have hnot : ∀ E : TEnv Unit,
                Subst.absorbs E.stateSubstInfo.subst v.2.stateSubstInfo.subst →
                MdElemOK C E0 E { fld := fld, value := .expr v.1.unresolved } := by
              intro E hE e' hv'
              cases hv'
              exact ⟨fun S hS hRS => SourceExpr.resolve_annotsKnown C st.1 v.2 e v.1 hres
                hwfSt hf S (Subst.absorbs_trans _ _ _ hE hS) hRS, SourceExpr.resolve_ctorsIn hres _,
                fun hfld => absurd hfld hlik⟩
            split at hrr <;> split at hrr
            all_goals first
              | (rw [Except.bind_is_ok] at hrr
                 obtain ⟨b, hb, hrr⟩ := hrr
                 simp only [pure, Except.pure, Except.ok.injEq] at hrr
                 subst hrr
                 have hu := Except.mapError_ok_h' hb
                 obtain ⟨-, s', hs', hI, -⟩ :=
                   hU b hu _ (hnot _ (Constraints.unify_absorbs _ _ _ hu))
                 exact ⟨s', hs', hI⟩)
              | (simp only [pure, Except.pure, Except.ok.injEq] at hrr
                 subst hrr
                 refine ⟨_, rfl, ⟨hstep1, hne', hR'⟩, fun y hy => ?_⟩
                 rcases List.mem_cons.mp hy with rfl | hy
                 · exact hnot _ (Subst.absorbs_refl _ v.2.stateSubstInfo.isWF)
                 · exact (hys y hy).mono habsV)
        | _ =>
          simp only [pure, Except.pure, Except.ok.injEq] at hrr
          subst hrr
          refine ⟨_, rfl, ⟨hst, hstne, hstR⟩, fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · intro e' hv'
            cases hv'
          · exact hys y hy
      obtain ⟨⟨hst0, hne1, hRs0⟩, hmdOK⟩ := hmdSpec
      obtain ⟨hwf0, hfind0, hgen0, habs0⟩ := hst0 he0 hf
      have hal0 : s0.1.context.aliases = Env.context.aliases := by
        rw [hfind0.2, ← hE0]
        split
        · exact (hscope lbl).aliases
        · rfl
      have hr0 : TContext.AliasesResolved s0.1.context := by
        intro a ha
        rw [hal0] at ha ⊢
        exact hr a ha
      rw [Except.bind_is_ok] at h
      obtain ⟨s1, hinner, h⟩ := h
      obtain ⟨⟨hwf1, hr1, hne1', hal1, habs1, hgen1⟩, cs', hcs', hcsInit, hcsTyped⟩ :=
        cfgCmds_sound_output C P [] blk.cmds s0.1 [] s1 hinner hwf0 hf hr0 hne1
      rw [List.append_nil] at hcs'
      -- The block's commands store only registered types.
      obtain ⟨hRs1, -, -, -, csK, hcsK, hcsKnown⟩ :=
        cfgCmds_storedTysKnown C P hf h_arrow h_bool h_lit blk.cmds s0.1 [] s1 hinner hwf0
          (MonoScope_of_findEq hfind0 hM0) (fun al hal => hAN al (hal0 ▸ hal)) hRs0
          (AmbientTypesKnown.of_findEq hfind0 (fun _ _ h => h) hA0)
      rw [List.append_nil] at hcsK
      rw [List.reverse_inj.mp (hcsK.symm.trans hcs')] at hcsKnown
      -- What every block contributes, once its end environment `Eend` is known: it is typed from
      -- its start context.
      have hgood : ∀ (Eend : TEnv Unit) (blk' : BasicBlock String Command Expression),
          Subst.absorbs Eend.stateSubstInfo.subst s1.1.stateSubstInfo.subst →
          blk'.cmds = s1.2.reverse → blk'.md = s0.2.reverse.toArray →
          (∀ p' lt' lf' md', blk'.transfer = .condGoto p' lt' lf' md' → ∀ S,
            Subst.absorbs S Eend.stateSubstInfo.subst →
            AnnotsKnown C (LExpr.applyTypeSubst p' S) →
            MonoScope (IDMeta := Unit) s1.1.context →
            ExprWellTyped C (TContext.subst s1.1.context.dealias S).types
              (LExpr.applyTypeSubst p' S) LMonoTy.bool) →
          ∀ S, Subst.absorbs S Eend.stateSubstInfo.subst → BlockKnown C S blk' →
            BlockTypedAt C (P.resolveSigs Env.context.aliases) E0.context S blk' := by
        intro Eend blk' habsE hcmds hmd hguard S habsS hknown
        have habsS1 : Subst.absorbs S s1.1.stateSubstInfo.subst :=
          Subst.absorbs_trans _ _ _ habsE habsS
        have hmono0 : MonoScope (IDMeta := Unit) s0.1.context := MonoScope_of_findEq hfind0 hM0
        obtain ⟨-, cs2, hcs2, -, hT⟩ :=
          cfgCmds_sound_output C P S blk.cmds s0.1 [] s1 hinner hwf0 hf hr0 hne1
        rw [List.append_nil] at hcs2
        have hcs_eq : cs2 = cs' := by
          have := hcs2.symm.trans hcs'
          exact List.reverse_inj.mp this
        subst hcs_eq
        have hcmds' : blk'.cmds = cs2 := by rw [hcmds, hcs2, List.reverse_reverse]
        obtain ⟨hmono1, ts', hts', hfind'⟩ :=
          hT hmono0 (hal0 ▸ hAN) (hal0 ▸ hsigs) habsS1 (hcmds' ▸ hknown.1)
        rw [hal0] at hts'
        have hfindΓ : ∀ x, (TContext.subst E0.context.dealias S).types.find? x =
            (TContext.subst s0.1.context.dealias S).types.find? x := fun x =>
          ((TContext.FindEq.subst_subst S (TContext.FindEq.dealias hfind0)).1 x).symm
        obtain ⟨tsOut, hOut, hfindOut⟩ := hts'.of_findEq hfindΓ
        refine ⟨tsOut, s1.1.context, hcmds' ▸ hOut, fun x => (hfindOut x).trans (hfind' x), ?_, ?_,
          ?_⟩
        · intro p' lt' lf' md' htr'
          exact (hguard p' lt' lf' md' htr' S habsS (hknown.2.1 p' lt' lf' md' htr')
            hmono1).of_find? (fun x => (hfindOut x).trans (hfind' x))
        · intro e he
          have he' := he
          rw [hmd] at he'
          simp only [MetaData.loopInvariantValues, List.mem_filterMap,
            List.mem_reverse, Option.ite_none_right_eq_some, Option.some.injEq] at he'
          obtain ⟨y, hy, hfld, hval⟩ := he'
          exact (hmdOK y hy e hval).2.2 ((MetaDataElem.Field.beq_eq _ _).mp hfld) S
            (Subst.absorbs_trans _ _ _ habs1 habsS1)
            (hknown.2.2 e (MetaData.mem_exprs_of_loopInvariant he))
        · intro e he
          refine ⟨hknown.2.2 e he, ?_⟩
          rw [hmd] at he
          obtain ⟨y, hy, hval'⟩ := MetaData.mem_exprs_iff.mp he
          replace hy : y ∈ s0.2 := by simpa using hy
          exact (hmdOK y hy e hval').2.1
      -- A reachable block starts in the context the checker computes for its label.
      have hgoodR : ∀ (Eend : TEnv Unit) (blk' : BasicBlock String Command Expression),
          (CFG.reachableLabels cfg).contains lbl = true →
          Subst.absorbs Eend.stateSubstInfo.subst s1.1.stateSubstInfo.subst →
          blk'.cmds = s1.2.reverse → blk'.md = s0.2.reverse.toArray →
          (∀ p' lt' lf' md', blk'.transfer = .condGoto p' lt' lf' md' → ∀ S,
            Subst.absorbs S Eend.stateSubstInfo.subst →
            AnnotsKnown C (LExpr.applyTypeSubst p' S) →
            MonoScope (IDMeta := Unit) s1.1.context →
            ExprWellTyped C (TContext.subst s1.1.context.dealias S).types
              (LExpr.applyTypeSubst p' S) LMonoTy.bool) →
          ∀ S, Subst.absorbs S Eend.stateSubstInfo.subst → BlockKnown C S blk' →
            BlockTypedAt C (P.resolveSigs Env.context.aliases) (r3.getD lbl Env.context)
                S blk' := by
        intro Eend blk' hre habsE hcmds hmd hguard S habsS hknown
        have hctx0 : E0.context = r3.getD lbl Env.context := by
          rw [← hE0]
          simp only [hre, ↓reduceIte]
          rfl
        rw [← hctx0]
        exact hgood Eend blk' habsE hcmds hmd hguard S habsS hknown
      -- The carried environment only grows, and the block's generator only advances.
      have hgen0' : carry.genEnv.genState.tyGen ≤ s0.1.genEnv.genState.tyGen := by
        have : E0.genEnv.genState.tyGen = carry.genEnv.genState.tyGen := by
          rw [← hE0]; split <;> rfl
        rw [← this]; exact hgen0
      have habsC : ∀ (Eend : TEnv Unit),
          (CFG.reachableLabels cfg).contains lbl = true →
          Subst.absorbs Eend.stateSubstInfo.subst s1.1.stateSubstInfo.subst →
          Subst.absorbs Eend.stateSubstInfo.subst carry.stateSubstInfo.subst := by
        intro Eend hre habsE
        have hsub : E0.stateSubstInfo.subst = carry.stateSubstInfo.subst := by
          rw [← hE0]; simp only [hre, ↓reduceIte]; rfl
        rw [← hsub]
        exact Subst.absorbs_trans _ _ _ habs0 (Subst.absorbs_trans _ _ _ habs1 habsE)
      -- The entries of other labels keep their property as the carried substitution grows.
      have hkeep : ∀ (Eend : TEnv Unit) (blk' : BasicBlock String Command Expression),
          Subst.absorbs Eend.stateSubstInfo.subst carry.stateSubstInfo.subst →
          (CFG.reachableLabels cfg).contains lbl = true →
          (∀ S, Subst.absorbs S Eend.stateSubstInfo.subst → BlockKnown C S blk' →
            BlockTypedAt C (P.resolveSigs Env.context.aliases) (r3.getD lbl Env.context) S blk') →
          ∀ k g, (ann.insert lbl blk')[k]? = some g → (CFG.reachableLabels cfg).contains k = true →
            ∀ S, Subst.absorbs S Eend.stateSubstInfo.subst → BlockKnown C S g →
              BlockTypedAt C (P.resolveSigs Env.context.aliases) (r3.getD k Env.context) S g := by
        intro Eend blk' habsE _ hnew k g hk hkre S habsS hknown
        rw [Std.HashMap.getElem?_insert] at hk
        split at hk
        · rename_i heq
          have hk' : lbl = k := by simpa using heq
          subst hk'
          simp only [Option.some.injEq] at hk
          subst hk
          exact hnew S habsS hknown
        · exact hent k g hk hkre S (Subst.absorbs_trans _ _ _ habsE habsS) hknown
      -- An unreachable block's entry does not matter, and the carried substitution is unchanged.
      have hkeepU : ∀ (blk' : BasicBlock String Command Expression),
          (CFG.reachableLabels cfg).contains lbl = false →
          ∀ k g, (ann.insert lbl blk')[k]? = some g → (CFG.reachableLabels cfg).contains k = true →
            ∀ S, Subst.absorbs S carry.stateSubstInfo.subst → BlockKnown C S g →
              BlockTypedAt C (P.resolveSigs Env.context.aliases) (r3.getD k Env.context) S g := by
        intro blk' hre k g hk hkre S habsS hknown
        rw [Std.HashMap.getElem?_insert] at hk
        split at hk
        · rename_i heq
          have hk' : lbl = k := by simpa using heq
          subst hk'
          rw [hre] at hkre
          cases hkre
        · exact hent k g hk hkre S habsS hknown
      -- Every reachable entry stores only registered types, as the carried substitution grows.
      have hkeepK : ∀ (Eend : TEnv Unit) (blk' : BasicBlock String Command Expression),
          Subst.absorbs Eend.stateSubstInfo.subst carry.stateSubstInfo.subst →
          (∀ S, Subst.absorbs S Eend.stateSubstInfo.subst → Subst.RangeKnown S C.knownTypes →
            BlockKnown C S blk') →
          ∀ k g, (ann.insert lbl blk')[k]? = some g → (CFG.reachableLabels cfg).contains k = true →
            ∀ S, Subst.absorbs S Eend.stateSubstInfo.subst → Subst.RangeKnown S C.knownTypes →
              BlockKnown C S g := by
        intro Eend blk' habsE hnew k g hk hkre S habsS hRS
        rw [Std.HashMap.getElem?_insert] at hk
        split at hk
        · rename_i heq
          have hk' : lbl = k := by simpa using heq
          subst hk'
          simp only [Option.some.injEq] at hk
          subst hk
          exact hnew S habsS hRS
        · exact hknc k g hk hkre S (Subst.absorbs_trans _ _ _ habsE habsS) hRS
      have hkeepKU : ∀ (blk' : BasicBlock String Command Expression),
          (CFG.reachableLabels cfg).contains lbl = false →
          ∀ k g, (ann.insert lbl blk')[k]? = some g → (CFG.reachableLabels cfg).contains k = true →
            ∀ S, Subst.absorbs S carry.stateSubstInfo.subst → Subst.RangeKnown S C.knownTypes →
              BlockKnown C S g := by
        intro blk' hre k g hk hkre S habsS hRS
        rw [Std.HashMap.getElem?_insert] at hk
        split at hk
        · rename_i heq
          have hk' : lbl = k := by simpa using heq
          subst hk'
          rw [hre] at hkre
          cases hkre
        · exact hknc k g hk hkre S habsS hRS
      -- The declarations each reachable block stores, as the carried substitution grows.
      have hinU : ∀ (blk' : BasicBlock String Command Expression),
          (CFG.reachableLabels cfg).contains lbl = false →
          ∀ k g, (ann.insert lbl blk')[k]? = some g → (CFG.reachableLabels cfg).contains k = true →
            ∃ blkIn, (k, blkIn) ∈ cfg.blocks ∧
              List.Rel₂ (InitStored Env.context carry.stateSubstInfo.subst) blkIn.cmds g.cmds := by
        intro blk' hre k g hk hkre
        rw [Std.HashMap.getElem?_insert] at hk
        split at hk
        · rename_i heq
          have hk' : lbl = k := by simpa using heq
          subst hk'
          rw [hre] at hkre
          cases hkre
        · exact hin k g hk hkre
      have hinR : ∀ (Eend : TEnv Unit) (blk' : BasicBlock String Command Expression),
          Subst.absorbs Eend.stateSubstInfo.subst s1.1.stateSubstInfo.subst →
          Subst.absorbs Eend.stateSubstInfo.subst carry.stateSubstInfo.subst →
          blk'.cmds = s1.2.reverse →
          ∀ k g, (ann.insert lbl blk')[k]? = some g → (CFG.reachableLabels cfg).contains k = true →
            ∃ blkIn, (k, blkIn) ∈ cfg.blocks ∧
              List.Rel₂ (InitStored Env.context Eend.stateSubstInfo.subst) blkIn.cmds g.cmds := by
        intro Eend blk' habs1E habsCE hcmds k g hk hkre
        rw [Std.HashMap.getElem?_insert] at hk
        split at hk
        · rename_i heq
          have hk' : lbl = k := by simpa using heq
          subst hk'
          simp only [Option.some.injEq] at hk
          subst hk
          refine ⟨blk, hx, ?_⟩
          rw [hcmds, hcs', List.reverse_reverse]
          exact hcsInit.imp fun _ _ h => (h.congr hal0).mono habs1E
        · obtain ⟨blkIn, hbIn, hrel⟩ := hin k g hk hkre
          exact ⟨blkIn, hbIn, hrel.imp fun _ _ h => h.mono habsCE⟩
      -- The unreachable entries keep their property when a reachable block is added.
      have hunrR : ∀ (blk' : BasicBlock String Command Expression),
          (CFG.reachableLabels cfg).contains lbl = true →
          ∀ k g, (ann.insert lbl blk')[k]? = some g → (CFG.reachableLabels cfg).contains k = false →
            ∃ Su g0, g = Statement.BasicBlock.subst Su g0 ∧
              BlockTypedAt C (P.resolveSigs Env.context.aliases) Env.context Su g0 := by
        intro blk' hre k g hk hkre
        rw [Std.HashMap.getElem?_insert] at hk
        split at hk
        · rename_i heq
          have hk' : lbl = k := by simpa using heq
          subst hk'
          rw [hre] at hkre
          cases hkre
        · exact hunr k g hk hkre
      -- An unreachable block is stored with its own substitution applied, typed from the base
      -- context.
      have hunrU : ∀ (Eend : TEnv Unit) (blk' : BasicBlock String Command Expression),
          (CFG.reachableLabels cfg).contains lbl = false →
          BlockTypedAt C (P.resolveSigs Env.context.aliases) Env.context
            Eend.stateSubstInfo.subst blk' →
          ∀ k g, (ann.insert lbl (Statement.BasicBlock.subst Eend.stateSubstInfo.subst blk'))[k]?
              = some g → (CFG.reachableLabels cfg).contains k = false →
            ∃ Su g0, g = Statement.BasicBlock.subst Su g0 ∧
              BlockTypedAt C (P.resolveSigs Env.context.aliases) Env.context Su g0 := by
        intro Eend blk' _ htyped k g hk hkre
        rw [Std.HashMap.getElem?_insert] at hk
        split at hk
        · rename_i heq
          have hk' : lbl = k := by simpa using heq
          subst hk'
          simp only [Option.some.injEq] at hk
          exact ⟨_, _, hk.symm, htyped⟩
        · exact hunr k g hk hkre
      -- The start context of an unreachable block is the base context.
      have hctxU : (CFG.reachableLabels cfg).contains lbl = false → E0.context = Env.context := by
        intro hre
        rw [← hE0]
        simp only [hre, Bool.false_eq_true, ↓reduceIte]
        rfl
      -- The expressions of the block's metadata have registered binder and operator annotations.
      have hknownMd : ∀ S, Subst.absorbs S s1.1.stateSubstInfo.subst →
          Subst.RangeKnown S C.knownTypes →
          ∀ e ∈ MetaData.exprs (P := Expression) s0.2.reverse.toArray,
            AnnotsKnown C (LExpr.applyTypeSubst e S) := by
        intro S hS hRS e he
        obtain ⟨y, hy, hval'⟩ := MetaData.mem_exprs_iff.mp he
        replace hy : y ∈ s0.2 := by simpa using hy
        exact (hmdOK y hy e hval').1 S (Subst.absorbs_trans _ _ _ habs1 hS) hRS
      cases htr : blk.transfer with
      | condGoto p lt lf md =>
        rw [htr] at h
        rw [Except.bind_is_ok] at h
        obtain ⟨v, hv, h⟩ := h
        have hres : SourceExpr.resolve C s1.1 p = .ok v :=
          Except.mapError_ok_h' (SourceExpr.orFreeVarError_eq_ok.mp (Except.mapError_ok_h' hv))
        rw [Except.bind_is_ok] at h
        obtain ⟨b, hb, h⟩ := h
        have hu := Except.mapError_ok_h' hb
        obtain ⟨hwfv, -, hgenv, habsv⟩ := EnvStep.resolve hres hwf1 hf
        obtain ⟨hwfb, -, -, habsb⟩ := EnvStep.unifyBool hres hu hwf1 hf hwfv hf
        simp only [pure, Except.pure, bind, Except.bind] at h
        have habsE1 : Subst.absorbs (v.2.updateSubst b).stateSubstInfo.subst
            s1.1.stateSubstInfo.subst := Subst.absorbs_trans _ _ _ habsv habsb
        have hRb := resolve_unifyBool_RangeKnown hres hu hwf1 hf h_arrow h_bool h_lit hRs1
        -- The block, once its commands, guard and metadata are checked.
        have hknownB : ∀ blk' : BasicBlock String Command Expression, blk'.cmds = s1.2.reverse →
            blk'.transfer = .condGoto (LExpr.unresolved v.1) lt lf md →
            blk'.md = s0.2.reverse.toArray →
            ∀ S, Subst.absorbs S (v.2.updateSubst b).stateSubstInfo.subst →
            Subst.RangeKnown S C.knownTypes → BlockKnown C S blk' := by
          intro blk' hcmdsB htrB hmdB S habsS hRS
          refine ⟨fun c hc => hcsKnown S (Subst.absorbs_trans _ _ _ habsE1 habsS) hRS c ?_, ?_,
            hmdB ▸ hknownMd S (Subst.absorbs_trans _ _ _ habsE1 habsS) hRS⟩
          · rwa [hcmdsB, hcs', List.reverse_reverse] at hc
          · intro p' lt' lf' md' htr'
            rw [htrB] at htr'
            simp only [TransferCmd.condGoto.injEq] at htr'
            obtain ⟨rfl, -, -, -⟩ := htr'
            exact SourceExpr.resolve_annotsKnown C s1.1 v.2 p v.1 hres hwf1 hf S
              (Subst.absorbs_trans _ _ _ (Constraints.unify_absorbs _ _ _ hu) habsS) hRS
        have hguardB : ∀ p' lt' lf' md',
            TransferCmd.condGoto v.1.unresolved lt lf md = .condGoto p' lt' lf' md' → ∀ S,
            Subst.absorbs S (v.2.updateSubst b).stateSubstInfo.subst →
            AnnotsKnown C (LExpr.applyTypeSubst p' S) →
            MonoScope (IDMeta := Unit) s1.1.context →
            ExprWellTyped C (TContext.subst s1.1.context.dealias S).types
              (LExpr.applyTypeSubst p' S) LMonoTy.bool := by
          intro p' lt' lf' md' htr' S habsS hknownG hmono1
          simp only [TransferCmd.condGoto.injEq] at htr'
          obtain ⟨rfl, -, -, -⟩ := htr'
          exact cfgGuard_sound_output C s1.1 v.2 p v.1 b S hres hu hwf1 hf hr1 hmono1
            (hal1.trans hal0 ▸ hsigs) habsS hknownG
        cases hre : (CFG.reachableLabels cfg).contains lbl
        · simp only [hre, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
          subst h
          refine ⟨_, rfl, hwf.genBump ?_, ?_, hkeepU _ hre, hinU _ hre, hEabs, hRc,
            hkeepKU _ hre, hunrU (v.2.updateSubst b)
              (⟨s1.2.reverse, .condGoto (LExpr.unresolved v.1) lt lf md, s0.2.reverse.toArray⟩ :
                BasicBlock String Command Expression) hre ?_⟩
          · exact Nat.le_trans hgen0' (Nat.le_trans hgen1 hgenv)
          · exact Nat.le_trans hgen (Nat.le_trans hgen0' (Nat.le_trans hgen1 hgenv))
          · have hkB : BlockKnown C (v.2.updateSubst b).stateSubstInfo.subst
                (⟨s1.2.reverse, .condGoto (LExpr.unresolved v.1) lt lf md, s0.2.reverse.toArray⟩ :
                  BasicBlock String Command Expression) :=
              hknownB _ rfl rfl rfl _ (Subst.absorbs_refl _ (v.2.updateSubst b).stateSubstInfo.isWF)
                hRb
            have hB := hgood _ _ habsE1 rfl rfl hguardB _
              (Subst.absorbs_refl _ (v.2.updateSubst b).stateSubstInfo.isWF) hkB
            rwa [hctxU hre] at hB
        · simp only [hre, ↓reduceIte, Except.ok.injEq] at h
          subst h
          exact ⟨_, rfl, hwfb, Nat.le_trans hgen (Nat.le_trans hgen0' (Nat.le_trans hgen1 hgenv)),
            hkeep _ _ (habsC _ hre habsE1) hre (hgoodR _ _ hre habsE1 rfl rfl hguardB),
            hinR _ _ habsE1 (habsC _ hre habsE1) rfl,
            Subst.absorbs_trans _ _ _ hEabs (habsC _ hre habsE1), hRb,
            hkeepK _ _ (habsC _ hre habsE1) (hknownB _ rfl rfl rfl), hunrR _ hre⟩
      | finish md =>
        rw [htr] at h
        simp only [pure, Except.pure, bind, Except.bind] at h
        have habsE1 : Subst.absorbs s1.1.stateSubstInfo.subst s1.1.stateSubstInfo.subst :=
          Subst.absorbs_refl _ s1.1.stateSubstInfo.isWF
        have hknownB : ∀ blk' : BasicBlock String Command Expression, blk'.cmds = s1.2.reverse →
            blk'.transfer = .finish md → blk'.md = s0.2.reverse.toArray →
            ∀ S, Subst.absorbs S s1.1.stateSubstInfo.subst →
            Subst.RangeKnown S C.knownTypes → BlockKnown C S blk' := by
          intro blk' hcmdsB htrB hmdB S habsS hRS
          refine ⟨fun c hc => hcsKnown S (Subst.absorbs_trans _ _ _ habsE1 habsS) hRS c ?_,
            fun p' lt' lf' md' htr' => (by rw [htrB] at htr'; cases htr'),
            hmdB ▸ hknownMd S (Subst.absorbs_trans _ _ _ habsE1 habsS) hRS⟩
          rwa [hcmdsB, hcs', List.reverse_reverse] at hc
        have hguardB : ∀ p' lt' lf' md',
            (TransferCmd.finish md : TransferCmd String Expression) =
              .condGoto p' lt' lf' md' → ∀ S,
            Subst.absorbs S s1.1.stateSubstInfo.subst →
            AnnotsKnown C (LExpr.applyTypeSubst p' S) →
            MonoScope (IDMeta := Unit) s1.1.context →
            ExprWellTyped C (TContext.subst s1.1.context.dealias S).types
              (LExpr.applyTypeSubst p' S) LMonoTy.bool := by
          intro p' lt' lf' md' htr'
          cases htr'
        cases hre : (CFG.reachableLabels cfg).contains lbl
        · simp only [hre, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
          subst h
          refine ⟨_, rfl, hwf.genBump (Nat.le_trans hgen0' hgen1),
            Nat.le_trans hgen (Nat.le_trans hgen0' hgen1), hkeepU _ hre, hinU _ hre, hEabs, hRc,
            hkeepKU _ hre, hunrU s1.1
              (⟨s1.2.reverse, .finish md, s0.2.reverse.toArray⟩ :
                BasicBlock String Command Expression) hre ?_⟩
          have hkB : BlockKnown C s1.1.stateSubstInfo.subst
              (⟨s1.2.reverse, .finish md, s0.2.reverse.toArray⟩ :
                BasicBlock String Command Expression) := hknownB _ rfl rfl rfl _ habsE1 hRs1
          have hB := hgood _ _ habsE1 rfl rfl hguardB _ habsE1 hkB
          rwa [hctxU hre] at hB
        · simp only [hre, ↓reduceIte, Except.ok.injEq] at h
          subst h
          exact ⟨_, rfl, hwf1, Nat.le_trans hgen (Nat.le_trans hgen0' hgen1),
            hkeep _ _ (habsC _ hre habsE1) hre (hgoodR _ _ hre habsE1 rfl rfl hguardB),
            hinR _ _ habsE1 (habsC _ hre habsE1) rfl,
            Subst.absorbs_trans _ _ _ hEabs (habsC _ hre habsE1), hRs1,
            hkeepK _ _ (habsC _ hre habsE1) (hknownB _ rfl rfl rfl), hunrR _ hre⟩
      | nondetGoto lt lf md =>
        rw [htr] at h
        simp only [pure, Except.pure, bind, Except.bind] at h
        have habsE1 : Subst.absorbs s1.1.stateSubstInfo.subst s1.1.stateSubstInfo.subst :=
          Subst.absorbs_refl _ s1.1.stateSubstInfo.isWF
        have hknownB : ∀ blk' : BasicBlock String Command Expression, blk'.cmds = s1.2.reverse →
            blk'.transfer = .nondetGoto lt lf md → blk'.md = s0.2.reverse.toArray →
            ∀ S, Subst.absorbs S s1.1.stateSubstInfo.subst →
            Subst.RangeKnown S C.knownTypes → BlockKnown C S blk' := by
          intro blk' hcmdsB htrB hmdB S habsS hRS
          refine ⟨fun c hc => hcsKnown S (Subst.absorbs_trans _ _ _ habsE1 habsS) hRS c ?_,
            fun p' lt' lf' md' htr' => (by rw [htrB] at htr'; cases htr'),
            hmdB ▸ hknownMd S (Subst.absorbs_trans _ _ _ habsE1 habsS) hRS⟩
          rwa [hcmdsB, hcs', List.reverse_reverse] at hc
        have hguardB : ∀ p' lt' lf' md',
            (TransferCmd.nondetGoto lt lf md : TransferCmd String Expression) =
              .condGoto p' lt' lf' md' → ∀ S,
            Subst.absorbs S s1.1.stateSubstInfo.subst →
            AnnotsKnown C (LExpr.applyTypeSubst p' S) →
            MonoScope (IDMeta := Unit) s1.1.context →
            ExprWellTyped C (TContext.subst s1.1.context.dealias S).types
              (LExpr.applyTypeSubst p' S) LMonoTy.bool := by
          intro p' lt' lf' md' htr'
          cases htr'
        cases hre : (CFG.reachableLabels cfg).contains lbl
        · simp only [hre, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
          subst h
          refine ⟨_, rfl, hwf.genBump (Nat.le_trans hgen0' hgen1),
            Nat.le_trans hgen (Nat.le_trans hgen0' hgen1), hkeepU _ hre, hinU _ hre, hEabs, hRc,
            hkeepKU _ hre, hunrU s1.1
              (⟨s1.2.reverse, .nondetGoto lt lf md, s0.2.reverse.toArray⟩ :
                BasicBlock String Command Expression) hre ?_⟩
          have hkB : BlockKnown C s1.1.stateSubstInfo.subst
              (⟨s1.2.reverse, .nondetGoto lt lf md, s0.2.reverse.toArray⟩ :
                BasicBlock String Command Expression) := hknownB _ rfl rfl rfl _ habsE1 hRs1
          have hB := hgood _ _ habsE1 rfl rfl hguardB _ habsE1 hkB
          rwa [hctxU hre] at hB
        · simp only [hre, ↓reduceIte, Except.ok.injEq] at h
          subst h
          exact ⟨_, rfl, hwf1, Nat.le_trans hgen (Nat.le_trans hgen0' hgen1),
            hkeep _ _ (habsC _ hre habsE1) hre (hgoodR _ _ hre habsE1 rfl rfl hguardB),
            hinR _ _ habsE1 (habsC _ hre habsE1) rfl,
            Subst.absorbs_trans _ _ _ hEabs (habsC _ hre habsE1), hRs1,
            hkeepK _ _ (habsC _ hre habsE1) (hknownB _ rfl rfl rfl), hunrR _ hre⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hr1env]
        exact (ScopeOK.base he hne hmono).updateContext_TEnvWF he he (Nat.le_refl _)
      · rw [hr1env]
        exact Nat.le_refl _
      · intro k g hk
        simp at hk
      · intro k g hk
        simp at hk
      · rw [hr1env]
        exact Subst.absorbs_refl _ Env.stateSubstInfo.isWF
      · rw [hr1env]
        exact h_range
      · intro k g hk
        simp at hk
      · intro k g hk
        simp at hk
  obtain ⟨-, -, hent, hin, hEabs, hRfin, hknfin, hunrFin⟩ := hmain
  iterate 2 (obtain ⟨-, hrun⟩ := Except.seq_guard_ok_iff.mp hrun)
  simp only [pure, Except.pure, Except.ok.injEq] at hrun
  subst hrun
  -- The final substitution's range is registered, so every reachable block stores only
  -- registered types.
  have hknownFin : ∀ k g, r4.1[k]? = some g → (CFG.reachableLabels cfg).contains k = true →
      BlockKnown C r4.2.stateSubstInfo.subst g := fun k g hg hre =>
    hknfin k g hg hre _ (Subst.absorbs_refl _ r4.2.stateSubstInfo.isWF) hRfin
  refine ⟨fun l => r3.getD l Env.context, fun q => r2.getD q [], hscope, hentry, hrec,
    hdecl2, hbinNd, ?_, hEabs, ?_⟩
  · intro q bq hre hlk
    dsimp only at hlk
    have hget := Std.HashMap.get?_of_lookup_filterMap _ q bq cfg.blocks hlk
    rw [Std.HashMap.get?_eq_getElem?] at hget
    obtain ⟨g, hg, rfl⟩ :=
      Option.map_eq_some_iff.mp ((Std.HashMap.getElem?_fold_insert r4.1 _ _).symm.trans hget)
    obtain ⟨blkIn, hbIn, hrel⟩ := hin q g hg hre
    simp only [hre, ↓reduceIte]
    refine ⟨⟨blkIn, g.cmds, hbIn, hrel, rfl⟩, ?_⟩
    intro c hc
    simp only [Statement.BasicBlock.subst, List.mem_map] at hc
    obtain ⟨c0, hc0, rfl⟩ := hc
    exact (hknownFin q g hg hre).1 c0 hc0
  refine ⟨?_, ?_⟩
  · intro lbl blk hre hlk
    dsimp only at hlk
    have hget := Std.HashMap.get?_of_lookup_filterMap _ lbl blk cfg.blocks hlk
    rw [Std.HashMap.get?_eq_getElem?] at hget
    obtain ⟨g, hg, rfl⟩ :=
      Option.map_eq_some_iff.mp ((Std.HashMap.getElem?_fold_insert r4.1 _ _).symm.trans hget)
    simp only [hre, ↓reduceIte]
    exact (hent lbl g hg hre _ (Subst.absorbs_refl _ r4.2.stateSubstInfo.isWF)
      (hknownFin lbl g hg hre)).subst_block
  · intro lbl blk hre hlk
    dsimp only at hlk
    have hget := Std.HashMap.get?_of_lookup_filterMap _ lbl blk cfg.blocks hlk
    rw [Std.HashMap.get?_eq_getElem?] at hget
    obtain ⟨g, hg, rfl⟩ :=
      Option.map_eq_some_iff.mp ((Std.HashMap.getElem?_fold_insert r4.1 _ _).symm.trans hget)
    simp only [hre, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨Su, g0, rfl, htyped⟩ := hunrFin lbl g hg hre
    obtain ⟨ts', -, hts', -, hguard, hmd, hmdK⟩ := htyped.subst_block
    exact ⟨Su, ts', hts', hguard, hmd, hmdK⟩

/-! ### The specification the checker establishes -/

/-- Lookup in `extScope ds Γ`, for a nonempty `Γ` with newest scope `sc` above `rest`: `sc`'s
    binding, else the binding `ds` gives, else `rest`'s. -/
private theorem extScope_find? {ds : List (Expression.Ident × Expression.Ty)} {Γ : TContext Unit}
    (hne : Γ.types ≠ []) (x : Expression.Ident) :
    ∃ (sc : Strata.Util.HMap Expression.Ident LTy) (rest : Strata.Util.HMaps Expression.Ident LTy),
      Γ.types = sc :: rest ∧
      (extScope ds Γ).types.find? x =
        (sc.find? x).or (((Strata.Util.HMap.ofList ds).find? x).or (rest.find? x)) ∧
      Γ.types.find? x = (sc.find? x).or (rest.find? x) := by
  cases hΓ : Γ.types with
  | nil => exact absurd hΓ hne
  | cons sc rest =>
    refine ⟨sc, rest, rfl, ?_, Strata.Util.HMaps.find?_cons sc rest x⟩
    cases ds with
    | nil =>
      rw [Strata.Util.HMap.find?_ofList_of_not_mem (by simp), Option.none_or]
      show Γ.types.find? x = _
      rw [hΓ, Strata.Util.HMaps.find?_cons]
    | cons d ds =>
      show (Γ.types.addInNewest _).find? x = _
      rw [hΓ, Strata.Util.HMaps.find?_addInNewest]

/-- Three facts about `o1.or (o2.or o3)` when `o2` is empty whenever `o1.or o3` is not: it has
    every value of `o1.or o3` and of `o2`, and only those. -/
private theorem or3_facts {o1 o2 o3 : Option LTy} (hD : (o1.or o3).isSome = true → o2 = none) :
    (∀ v, o1.or o3 = some v → o1.or (o2.or o3) = some v) ∧
    (∀ t, o2 = some t → o1.or (o2.or o3) = some t) ∧
    (∀ v, o1.or (o2.or o3) = some v → o1.or o3 = some v ∨ o2 = some v) := by
  cases o1 <;> cases o2 <;> cases o3 <;> simp_all

/-- **The CFG checker establishes the CFG typing.** A successful `CFG.typeCheck` run returns a
    graph typed by `CFGWellTypedWith` from the alias-resolved base scopes under the final
    substitution, with the input's `CFG.reachableLabels` as `R`, for some block scopes `Γ` (the
    checker's own, under the same substitution). It assumes the hypotheses of
    `Statement.typeCheckCmd_sound_output`, registered substitution range and variable types, and
    registered function arrows, Booleans and literal types. It also assumes:
    * closed base types, so the unreachable blocks, checked on their own, are typed from the same
      base scopes;
    * `AnalysesCorrectFor cfg`: the checker gives a block its immediate dominator's scope, so
      that scope holds at every jump only if the dominator tree is right; and no declaring block
      is on a cycle, nor reaches another declarer of the same local, only if the checker's cycle
      and same-local searches are right. -/
theorem CFG.typeCheck_sound_output {C : Expression.TyContext} {Env : Expression.TyEnv}
    {P : Program} {proc : Procedure} {cfg : DetCFG} {sourceLoc : Strata.FileRange}
    {res : DetCFG × Expression.TyEnv}
    (hana : AnalysesCorrectFor cfg)
    (hrun : CFG.typeCheck C Env P proc cfg sourceLoc = .ok res)
    (he : LExpr.TEnvWF (T := CoreLParams) Env) (hf : FactorySigWF C.functions)
    (hr : TContext.AliasesResolved Env.context) (hne : Env.context.types ≠ [])
    (hmono : MonoScope (IDMeta := Unit) Env.context)
    (hAN : ∀ al ∈ Env.context.aliases, C.knownTypes.containsName al.name = false)
    (hsigs : FactorySigsFixed Env.context.aliases C.functions)
    (h_arrow : C.knownTypes["arrow"]? = some 2) (h_bool : C.knownTypes["bool"]? = some 0)
    (h_lit : LExpr.LiteralTysKnown C)
    (h_range : Subst.RangeKnown Env.stateSubstInfo.subst C.knownTypes)
    (h_known : AmbientTypesKnown C.knownTypes Env)
    (h_closed : LExpr.checkContextTypesClosed (T := CoreLParams) Env) :
    ∃ Γ : String → TypeScopes,
      CFGWellTypedWith (P.resolveSigs Env.context.aliases) (C.resolveTable Env.context.aliases)
        (TContext.subst Env.context.dealias res.2.stateSubstInfo.subst).types res.1
        (fun l => (CFG.reachableLabels cfg).contains l = true) Γ := by
  rw [LContext.resolveTable_eq_self hsigs]
  obtain ⟨scope, decl, hscopeOK, hentry, hrec, hdecl, hbin, hinit, habsEnv, hblocks, hunr⟩ :=
    typeCheck_reachable_blocks_sound hrun he hf hr hne hmono hAN hsigs h_arrow h_bool h_lit h_range
      h_known
  have hwf := typeCheck_establishes_wfcfg hrun
  obtain ⟨hentryEq, hrel⟩ := typeCheck_blocksRel_aliases (fun _ _ => True) (fun _ _ => True)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) hrun
  have hnd : (cfg.blocks.map (·.1)).Nodup := hwf.uniqueLabels
  have hentryKey : (cfg.blocks.lookup cfg.entry).isSome = true :=
    List.lookup_isSome_of_mem_map_fst hwf.entryExists
  have hroot : (Imperative.CFG.succMap cfg).contains cfg.entry = true := by
    rw [Imperative.CFG.succMap_contains]; exact hentryKey
  -- An edge leaves a block of the graph and lands on one.
  have hedge : ∀ u t, Imperative.CFG.Edge (Imperative.CFG.succMap cfg) u t →
      ∃ b, cfg.blocks.lookup u = some b ∧ t ∈ b.transfer.targets := by
    intro u t hu
    change t ∈ (Imperative.CFG.succMap cfg).getD u [] at hu
    rw [Imperative.CFG.succMap_getD hnd] at hu
    cases hlu : cfg.blocks.lookup u with
    | none => rw [hlu] at hu; simp at hu
    | some b => rw [hlu] at hu; exact ⟨b, rfl, hu⟩
  have hkeyOf : ∀ t, (CFG.reachableLabels cfg).contains t = true →
      (cfg.blocks.lookup t).isSome = true := by
    intro t ht
    rcases ReflTrans.eq_or_step (Imperative.CFG.reflTrans_of_reachableLabels_contains hnd ht) with
      rfl | ⟨u, hu⟩
    · exact hentryKey
    · obtain ⟨b, hb, htb⟩ := hedge u t hu
      exact List.lookup_isSome_of_mem_map_fst
        (hwf.targetsInRange u b (List.mem_of_lookup_eq_some hb) t htb)
  -- The dominator tree.
  obtain ⟨hrpo, hmemR, hcontR, hanc, hparR⟩ := hana.1 hnd hwf.entryExists
  have hndR : cfg.computeIdoms.1.Nodup := hrpo ▸ Imperative.CFG.reversePostorderFrom_nodup hroot
  have hrec' := hrec hndR hparR
  have hreach : ∀ l, (CFG.reachableLabels cfg).contains l = true ↔ l ∈ cfg.computeIdoms.1 := by
    intro l
    rw [hmemR l]
    refine ⟨fun h => ⟨?_, Imperative.CFG.Walk.of_reflTrans
        (Imperative.CFG.reflTrans_of_reachableLabels_contains hnd h) _ (.refl _)⟩,
      fun ⟨_, _, hw⟩ => Imperative.CFG.reachableLabels_contains_of_reflTrans hnd
        (Imperative.CFG.Walk.reflTrans hw)⟩
    obtain ⟨p, hp, hpl⟩ := List.lookup_isSome_iff.mp (hkeyOf l h)
    have : l = p.1 := by simpa using hpl
    exact this ▸ List.mem_map_of_mem hp
  have hout : ∀ l, (CFG.reachableLabels cfg).contains l = true →
      ∃ bq, res.1.blocks.lookup l = some bq := fun l hl =>
    Option.isSome_iff_exists.mp ((DetCFG.BlocksRel.lookup ⟨hentryEq, hrel⟩ l).2 (hkeyOf l hl))
  -- The typed scopes are the raw ones with the resolution and the substitution applied.
  let f : LTy → LTy := fun t => LTy.subst res.2.stateSubstInfo.subst (Env.context.resolveScheme t)
  have hT : ∀ l x, (TContext.subst (scope l).dealias res.2.stateSubstInfo.subst).types.find? x =
      ((scope l).types.find? x).map f := by
    intro l x
    rw [TContext.subst_dealias_find?,
      TContext.resolveScheme_congr (T := CoreLParams) (hscopeOK l).aliases]
  -- A reachable block declares nothing already in its scope.
  have hns : ∀ q bq, (CFG.reachableLabels cfg).contains q = true →
      res.1.blocks.lookup q = some bq → ∀ x, ((scope q).types.find? x).isSome = true →
        cmdsInitTy x bq.cmds = none := by
    intro q bq hq hb x hx
    obtain ⟨ts', -, hcs, -, -, -⟩ := hblocks q bq hq hb
    exact hcs.cmdsInitTy_none (by rw [hT, Option.isSome_map]; exact hx)
  -- A reachable block declares each local the checker records for it, at the type recorded.
  have hdc : ∀ q bq, (CFG.reachableLabels cfg).contains q = true →
      res.1.blocks.lookup q = some bq → ∀ x t,
        (Strata.Util.HMap.ofList (decl q)).find? x = some t →
          cmdsInitTy x bq.cmds = some (f t) := by
    intro q bq hq hb x t hfind
    obtain ⟨-, -, m0, e, md, blkIn, hbIn, hcIn, rfl⟩ :=
      hdecl q _ (Strata.Util.HMap.mem_of_find?_ofList hfind)
    obtain ⟨⟨blkIn', cs, hbIn', hrelc, hcs⟩, hknown⟩ := hinit q bq hq hb
    obtain rfl : blkIn = blkIn' := Option.some.inj
      ((List.lookup_of_mem_nodup _ hnd _ _ hbIn).symm.trans
        (List.lookup_of_mem_nodup _ hnd _ _ hbIn'))
    obtain ⟨c', hc'mem, hc'⟩ := hrelc.exists_of_mem_left hcIn
    obtain ⟨σ, e', md', hσ, rfl⟩ := hc'.2 x m0 e md rfl
    have hkS : LMonoTy.knownInstance
        (LMonoTy.subst res.2.stateSubstInfo.subst (Env.context.resolveTy m0)) C.knownTypes
          = true := by
      have := knownInstance_of_stored_init C res.2.stateSubstInfo.subst x _ e' md'
        (hknown _ (hcs ▸ List.mem_map_of_mem hc'mem))
      rwa [LMonoTy.subst_absorbs _ σ _ hσ] at this
    have hkE : LMonoTy.knownInstance
        (LMonoTy.subst Env.stateSubstInfo.subst (Env.context.resolveTy m0)) C.knownTypes = true :=
      knownInstance_of_subst _ res.2.stateSubstInfo.subst _
        (by rwa [LMonoTy.subst_absorbs _ _ _ habsEnv])
    rw [hcs, cmdsInitTy_of_initStored (Subst.absorbs_refl _ res.2.stateSubstInfo.isWF) hrelc
      (hbin _ hbIn) hcIn]
    simp only [f, TContext.resolveScheme_forAll,
      TContext.resolveTy_of_knownInstance (T := CoreLParams) hAN hkE]
    change some (LTy.forAll []
        (LMonoTy.subst res.2.stateSubstInfo.subst (Env.context.resolveTy m0)))
      = some (LTy.forAll [] (LMonoTy.subst res.2.stateSubstInfo.subst
          (LMonoTy.subst Env.stateSubstInfo.subst (Env.context.resolveTy m0))))
    rw [LMonoTy.subst_absorbs _ _ _ habsEnv]
  -- One step down the dominator tree keeps every binding and adds the parent's locals.
  have hstep : ∀ q ∈ cfg.computeIdoms.1, ∀ x,
      (∀ v, (scope q).types.find? x = some v →
        (extScope (decl q) (scope q)).types.find? x = some v) ∧
      (∀ t, (Strata.Util.HMap.ofList (decl q)).find? x = some t →
        (extScope (decl q) (scope q)).types.find? x = some t) ∧
      (∀ v, (extScope (decl q) (scope q)).types.find? x = some v →
        (scope q).types.find? x = some v ∨
          (Strata.Util.HMap.ofList (decl q)).find? x = some v) := by
    intro q hq x
    have hqR := (hreach q).mpr hq
    obtain ⟨bq, hbq⟩ := hout q hqR
    obtain ⟨sc, rest, -, hE, hC⟩ := extScope_find? (ds := decl q) (hscopeOK q).types_ne x
    rw [hE, hC]
    refine or3_facts fun hs => ?_
    cases hm : (Strata.Util.HMap.ofList (decl q)).find? x with
    | none => rfl
    | some t =>
      have h1 := hns q bq hqR hbq x (by rw [hC]; exact hs)
      rw [hdc q bq hqR hbq x t hm] at h1
      cases h1
  -- Going down the dominator tree from `a` to `l` keeps `a`'s bindings, and adds `a`'s locals
  -- when `a` is above `l`.
  have hchain : ∀ l a, Imperative.CFG.Anc cfg.computeIdoms.2 cfg.entry l a →
      l ∈ cfg.computeIdoms.1 →
      (∀ x v, (scope a).types.find? x = some v → (scope l).types.find? x = some v) ∧
      (a ≠ l → ∀ x t, (Strata.Util.HMap.ofList (decl a)).find? x = some t →
        (scope l).types.find? x = some t) := by
    intro l a hla
    induction hla with
    | refl => exact fun _ => ⟨fun _ _ h => h, fun hne => absurd rfl hne⟩
    | @up l a hle _ ih =>
      intro hl
      have hpe : cfg.computeIdoms.2.getD l l = cfg.computeIdoms.2.getD l cfg.entry :=
        Std.HashMap.getD_eq_of_contains ((hcontR l).mpr hl)
      rw [hpe] at ih
      have hpm := (hparR l hl hle).1
      obtain ⟨ih1, ih2⟩ := ih hpm
      rw [hrec' l hl hle]
      refine ⟨fun x v h => (hstep _ hpm x).1 v (ih1 x v h), fun hne x t h => ?_⟩
      by_cases hap : a = cfg.computeIdoms.2.getD l cfg.entry
      · subst hap
        exact (hstep _ hpm x).2.1 t h
      · exact (hstep _ hpm x).1 t (ih2 hap x t h)
  -- Every label in the tree is below the entry.
  have hancEntry : ∀ l ∈ cfg.computeIdoms.1, Imperative.CFG.Anc cfg.computeIdoms.2 cfg.entry l
      cfg.entry := fun l hl => (hanc l hl cfg.entry).mpr fun _ hw => hw.start_mem
  -- What is in scope at a block a reachable block jumps to is in scope at the jump.
  have hjump : ∀ l b0 bq t, (CFG.reachableLabels cfg).contains l = true →
      cfg.blocks.lookup l = some b0 → res.1.blocks.lookup l = some bq →
      t ∈ b0.transfer.targets → (CFG.reachableLabels cfg).contains t = true →
      ∀ x v, (scope t).types.find? x = some v →
        (scope l).types.find? x = some v ∨ cmdsInitTy x bq.cmds = some (f v) := by
    intro l b0 bq t hlR hb0 hbq htg htR x v hx
    have hl := (hreach l).mp hlR
    have ht := (hreach t).mp htR
    by_cases hte : t = cfg.entry
    · subst hte
      rw [hentry] at hx
      rw [← hentry] at hx
      exact .inl ((hchain l _ (hancEntry l hl) hl).1 x v hx)
    · have hpm := (hparR t ht hte)
      rw [hrec' t ht hte] at hx
      have hedge : Imperative.CFG.Edge (Imperative.CFG.succMap cfg) l t := by
        show t ∈ (Imperative.CFG.succMap cfg).getD l []
        rw [Imperative.CFG.succMap_getD hnd, hb0]
        exact htg
      have hpt : cfg.computeIdoms.2.getD t cfg.entry ≠ t := by
        intro h
        have := hpm.2
        rw [h] at this
        exact Nat.lt_irrefl _ this
      have hAnct : Imperative.CFG.Anc cfg.computeIdoms.2 cfg.entry t
          (cfg.computeIdoms.2.getD t cfg.entry) :=
        .up hte (by rw [Std.HashMap.getD_eq_of_contains ((hcontR t).mpr ht)]; exact .refl _)
      have hdomL : Imperative.CFG.WalkDominates (Imperative.CFG.succMap cfg) cfg.entry
          (cfg.computeIdoms.2.getD t cfg.entry) l := by
        intro ls hw
        have := (hanc t ht _).mp hAnct (t :: ls) (.step hw hedge)
        exact (List.mem_cons.mp this).resolve_left hpt
      have hAncl := (hanc l hl _).mpr hdomL
      rcases (hstep _ hpm.1 x).2.2 v hx with hold | hnew
      · exact .inl ((hchain l _ hAncl hl).1 x v hold)
      · by_cases hpl : cfg.computeIdoms.2.getD t cfg.entry = l
        · rw [hpl] at hnew
          exact .inr (hdc l bq hlR hbq x v hnew)
        · exact .inl ((hchain l _ hAncl hl).2 hpl x v hnew)
  -- Every variable in a block's scope is in the base context or is a local some block records.
  have hback : ∀ n l, cfg.computeIdoms.1.idxOf l = n → l ∈ cfg.computeIdoms.1 → ∀ x v,
      (scope l).types.find? x = some v →
        Env.context.types.find? x = some v ∨ ∃ a, ∃ d ∈ decl a, d.1 = x := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro l hn hl x v hx
      by_cases hle : l = cfg.entry
      · subst hle
        rw [hentry] at hx
        exact .inl hx
      · have hpm := hparR l hl hle
        rw [hrec' l hl hle] at hx
        rcases (hstep _ hpm.1 x).2.2 v hx with hold | hnew
        · exact ih _ (hn ▸ hpm.2) _ rfl hpm.1 x v hold
        · exact .inr ⟨_, _, Strata.Util.HMap.mem_of_find?_ofList hnew, rfl⟩
  -- Every variable in a block's scope is in the base context or is a local some strict ancestor
  -- of the block in the dominator tree declares.
  have hbackA : ∀ n l, cfg.computeIdoms.1.idxOf l = n → l ∈ cfg.computeIdoms.1 → ∀ x v,
      (scope l).types.find? x = some v →
        Env.context.types.find? x = some v ∨ ∃ a, ∃ d ∈ decl a, d.1 = x ∧
          Imperative.CFG.Anc cfg.computeIdoms.2 cfg.entry l a ∧
          cfg.computeIdoms.1.idxOf a < cfg.computeIdoms.1.idxOf l := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro l hn hl x v hx
      by_cases hle : l = cfg.entry
      · subst hle
        rw [hentry] at hx
        exact .inl hx
      · have hpm := hparR l hl hle
        have hup : ∀ a, Imperative.CFG.Anc cfg.computeIdoms.2 cfg.entry
            (cfg.computeIdoms.2.getD l cfg.entry) a →
            Imperative.CFG.Anc cfg.computeIdoms.2 cfg.entry l a := fun a ha =>
          .up hle (by rw [Std.HashMap.getD_eq_of_contains ((hcontR l).mpr hl)]; exact ha)
        rw [hrec' l hl hle] at hx
        rcases (hstep _ hpm.1 x).2.2 v hx with hold | hnew
        · rcases ih _ (hn ▸ hpm.2) _ rfl hpm.1 x v hold with hb | ⟨a, d, hd, hdx, hA, hlt⟩
          · exact .inl hb
          · exact .inr ⟨a, d, hd, hdx, hup a hA, Nat.lt_trans hlt hpm.2⟩
        · exact .inr ⟨_, _, Strata.Util.HMap.mem_of_find?_ofList hnew, rfl, hup _ (.refl _),
            hpm.2⟩
  -- The checker keeps the locals each block declares.
  have hdefEq : HasVarsImp.definedVars (P := Expression) res.1 false =
      HasVarsImp.definedVars (P := Expression) cfg false :=
    DetCFG.CmdsRel.flatMap_eq _ (fun _ _ hq => hq)
      (CFG.typeCheck_cmdsRel (fun x y => Command.definedVars y = Command.definedVars x)
        (fun _ _ _ _ hc => (Statement.typeCheckCmd_vars_eq _ _ _ _ _ _ hc).2)
        (fun _ y S hq => (Command.definedVars_subst S y).trans hq) hrun)
  -- Substituting into the base scopes changes nothing: their types are closed.
  have hbaseFind : ∀ S x, (TContext.subst Env.context.dealias S).types.find? x =
      Env.context.dealias.types.find? x := fun S x =>
    subst_dealias_find?_of_closed S Env Env.context (TContext.FindEq.refl _) he.aliasesWF h_closed
      hmono x
  -- The returned graph jumps as the input does, and its blocks declare the same locals.
  have hrelD := typeCheck_blocksRel_aliases
    (fun x y => Command.definedVars y = Command.definedVars x) (fun _ _ => True)
    (fun _ _ _ _ _ hc => (Statement.typeCheckCmd_vars_eq _ _ _ _ _ _ hc).2)
    (fun _ y S hq => (Command.definedVars_subst S y).trans hq) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) hrun
  have htg : res.1.blocks.map (fun lb => (lb.1, lb.2.transfer.targets)) =
      cfg.blocks.map (fun lb => (lb.1, lb.2.transfer.targets)) :=
    (List.Rel₂.map_eq
      (fun _ _ h => Prod.ext h.1 (DetCFG.TransferRel.targets_eq h.2.2.1)) hrelD.2).symm
  have hj : Imperative.CFG.Jump res.1 = Imperative.CFG.Jump cfg := DetCFG.jump_congr htg
  have hbinit : ∀ t b', res.1.blocks.lookup t = some b' →
      ∃ b, cfg.blocks.lookup t = some b ∧ WF.blockInitVars b' = WF.blockInitVars b := by
    intro t b' hb'
    obtain ⟨b, hb, hcs, -⟩ := (DetCFG.BlocksRel.lookup hrelD t).1 b' hb'
    exact ⟨b, hb, (List.Rel₂.flatMap_eq (fun _ _ hxy => hxy.symm) hcs).symm⟩
  -- No reachable declaring block of the input reaches a declarer of the same local: not itself,
  -- since the cycle search finds no such block on a cycle, and not another, since the same-local
  -- search rejects that; both searches are correct (`hana`).
  have honceIn : CFGInitsOnce cfg (fun l => (CFG.reachableLabels cfg).contains l = true) := by
    intro t u bt bu x ht hu hbt hbu hxt hxu v hv hback
    by_cases htu : t = u
    · subst htu
      have hmem := List.mem_of_lookup_eq_some hbt
      have hnc := hwf.noLoopInits t bt hmem ht (List.ne_nil_of_mem hxt)
      have hc := hana.2.1 t (List.mem_map.mpr ⟨_, hmem, rfl⟩) v
        ((Imperative.CFG.edge_iff_jump hnd).2 hv) (Imperative.CFG.Reaches.of_jumps hnd hback)
      rw [hnc] at hc
      cases hc
    · exact hana.2.2 (CFG.typeCheck_initsNotReachableB hrun) x t u
        (Procedure.mem_cfgInitDeclBlocks_of_blockInitVars (List.mem_of_lookup_eq_some hbt) hxt)
        (Procedure.mem_cfgInitDeclBlocks_of_blockInitVars (List.mem_of_lookup_eq_some hbu) hxu)
        ht hu htu v ((Imperative.CFG.edge_iff_jump hnd).2 hv)
        (Imperative.CFG.Reaches.of_jumps hnd hback)
  refine ⟨fun l => (TContext.subst (scope l).dealias res.2.stateSubstInfo.subst).types,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hout, honceIn.transfer hj hbinit,
    fun t ht => by
      rw [hj, hentryEq]
      exact (Imperative.CFG.reflTrans_of_reachableLabels_contains hnd ht).mono
        (fun _ _ he => (Imperative.CFG.edge_iff_jump hnd).1 he),
    targetsExist_of_targets_eq htg
      (fun lb hlb t ht => hwf.targetsInRange lb.1 lb.2 hlb t ht), ?_⟩
  · show (CFG.reachableLabels cfg).contains res.1.entry = true
    rw [hentryEq]
    exact Imperative.CFG.reachableLabels_contains_of_reflTrans hnd (.refl _)
  · intro x ty hx
    rw [hentryEq, hentry] at hx
    exact hx
  · intro t ht x ty hx
    rw [← hentry, hT] at hx
    rw [hT]
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hx
    rw [(hchain t _ (hancEntry t ((hreach t).mp ht)) ((hreach t).mp ht)).1 x v hv]
    rfl
  · intro t b ht hb
    obtain ⟨ts', -, hcs, -, hguard, -⟩ := hblocks t b ht hb
    refine ⟨ts', hcs, ?_⟩
    obtain ⟨b0, hb0, -, htrRel, -⟩ := (DetCFG.BlocksRel.lookup ⟨hentryEq, hrel⟩ t).1 b hb
    -- Each target's scopes are in the scopes the block's commands end in.
    have hflow : ∀ l, l ∈ b0.transfer.targets → (CFG.reachableLabels cfg).contains l = true →
        ∀ x ty, (TContext.subst (scope l).dealias res.2.stateSubstInfo.subst).types.find? x =
          some ty → ts'.find? x = some ty := by
      intro l hl hlR x ty hx
      rw [CmdExtsWellTyped.find?_eq hcs x, hT]
      rw [hT] at hx
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hx
      rcases hjump t b0 b l ht hb0 hb hl hlR x v hv with hold | hnew
      · rw [hns t b ht hb x (by rw [hold]; rfl), hold]
        rfl
      · rw [hnew]
        rfl
    have hR : ∀ l, l ∈ b0.transfer.targets → (CFG.reachableLabels cfg).contains l = true := by
      intro l hl
      refine Imperative.CFG.reachableLabels_contains_of_reflTrans hnd
        (ReflTrans_Transitive _ _ _ _ (Imperative.CFG.reflTrans_of_reachableLabels_contains hnd ht)
          (.step _ _ _ ?_ (.refl _)))
      show l ∈ (Imperative.CFG.succMap cfg).getD t []
      rw [Imperative.CFG.succMap_getD hnd, hb0]
      exact hl
    cases htr : b.transfer with
    | finish md => exact .finish md
    | nondetGoto lt lf md =>
      cases htr0 : b0.transfer with
      | finish md0 => rw [htr0, htr] at htrRel; exact htrRel.elim
      | condGoto _ _ _ _ => rw [htr0, htr] at htrRel; exact htrRel.elim
      | nondetGoto lt0 lf0 md0 =>
        rw [htr0, htr] at htrRel
        obtain ⟨rfl, rfl, -⟩ := htrRel
        have hlt : lt0 ∈ b0.transfer.targets := htr0 ▸ TransferCmd.mem_targets_goto.1
        have hlf : lf0 ∈ b0.transfer.targets := htr0 ▸ TransferCmd.mem_targets_goto.2
        exact .nondetGoto lt0 lf0 md (hR _ hlt) (hR _ hlf)
          (hflow lt0 hlt (hR _ hlt)) (hflow lf0 hlf (hR _ hlf))
    | condGoto p lt lf md =>
      cases htr0 : b0.transfer with
      | finish md0 => rw [htr0, htr] at htrRel; exact htrRel.elim
      | nondetGoto _ _ _ => rw [htr0, htr] at htrRel; exact htrRel.elim
      | condGoto p0 lt0 lf0 md0 =>
        rw [htr0, htr] at htrRel
        obtain ⟨-, rfl, rfl, -⟩ := htrRel
        have hlt : lt0 ∈ b0.transfer.targets := htr0 ▸ TransferCmd.mem_targets_goto.1
        have hlf : lf0 ∈ b0.transfer.targets := htr0 ▸ TransferCmd.mem_targets_goto.2
        exact .condGoto p lt0 lf0 md (hguard p lt0 lf0 md htr) (hR _ hlt) (hR _ hlf)
          (hflow lt0 hlt (hR _ hlt)) (hflow lf0 hlf (hR _ hlf))

  · -- The labels are distinct.
    have hlab : res.1.blocks.map (·.1) = cfg.blocks.map (·.1) :=
      (List.Rel₂.map_eq (fun _ _ h => h.1) hrel).symm
    rw [hlab]
    exact hnd
  · -- A block's scopes hold body variables and the graph's locals.
    intro t ht x ty hx
    rw [hT] at hx
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hx
    rcases hback _ t rfl ((hreach t).mp ht) x v hv with hbase | ⟨a, d, hd, rfl⟩
    · refine .inl ?_
      rw [← hentry, hT, hentry, hbase]
      rfl
    · refine .inr ?_
      obtain ⟨-, -, m0, e, md, blkIn, hbIn, hcIn, -⟩ := hdecl a d hd
      rw [hdefEq]
      simp only [HasVarsImp.definedVars, List.mem_flatMap]
      exact ⟨(a, blkIn), hbIn, _, hcIn, by simp [CmdExt.definedVars, Cmd.definedVars]⟩
  · -- A block outside `R` types from the body scopes.
    intro t b ht hb
    have hre : (CFG.reachableLabels cfg).contains t = false := by simpa using ht
    obtain ⟨Su, ts', hcs, hguard, -, -⟩ := hunr t b hre hb
    obtain ⟨tsOut, hOut, hfindOut⟩ := hcs.of_findEq
      (fun x => (hbaseFind _ x).trans (hbaseFind Su x).symm)
    exact ⟨tsOut, hOut, fun p lt lf md htr => (hguard p lt lf md htr).of_find? hfindOut⟩
  · -- Every loop invariant is a boolean in the block's start scopes.
    intro t b hb e he
    refine ⟨fun ht => ?_, fun ht => ?_⟩
    · obtain ⟨-, -, -, -, -, hmd, -⟩ := hblocks t b ht hb
      exact hmd e he
    · have hre : (CFG.reachableLabels cfg).contains t = false := by simpa using ht
      obtain ⟨Su, -, -, -, hmd, -⟩ := hunr t b hre hb
      exact (hmd e he).of_find? (fun x => (hbaseFind _ x).trans (hbaseFind Su x).symm)
  · -- The expressions of every block's metadata have registered annotations and datatype
    -- values built from ground constructors.
    intro t b hb e he
    by_cases ht : (CFG.reachableLabels cfg).contains t = true
    · obtain ⟨-, -, -, -, -, -, hmdK⟩ := hblocks t b ht hb
      exact hmdK e he
    · obtain ⟨-, -, -, -, -, hmdK⟩ := hunr t b (by simpa using ht) hb
      exact hmdK e he
  · -- A local in a block's scope is declared by a strict ancestor in the dominator tree, which
    -- dominates the block (`hana`).
    intro t ht x ty hx
    rw [hT] at hx
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hx
    rcases hbackA _ t rfl ((hreach t).mp ht) x v hv with hbase | ⟨a, d, hd, rfl, hA, hlt⟩
    · refine .inl ?_
      rw [← hentry, hT, hentry, hbase]
      rfl
    · refine .inr ?_
      obtain ⟨-, -, m0, e, md, blkIn, hbIn, hcIn, -⟩ := hdecl a d hd
      have hlkIn : cfg.blocks.lookup a = some blkIn :=
        List.lookup_of_mem_nodup cfg.blocks hnd a blkIn hbIn
      obtain ⟨bd, hbd⟩ := Option.isSome_iff_exists.mp
        ((DetCFG.BlocksRel.lookup ⟨hentryEq, hrel⟩ a).2 (by rw [hlkIn]; rfl))
      obtain ⟨b, hb, hbv⟩ := hbinit a bd hbd
      rw [hlkIn] at hb
      cases hb
      refine ⟨a, bd, hbd, ?_, fun h => Nat.lt_irrefl _ (h ▸ hlt), ?_⟩
      · rw [hbv]
        exact List.mem_flatMap.2 ⟨_, hcIn, by simp [CmdExt.definedVars, Cmd.definedVars]⟩
      · rw [DetCFG.succMap_congr htg, hentryEq]
        exact (hanc t ((hreach t).mp ht) a).mp hA
/-! ### What the checker keeps -/

/-- **The CFG checker keeps the procedures a graph calls.** -/
theorem CFG.typeCheck_calledProcedureNames_eq {C : Expression.TyContext} {Env : Expression.TyEnv}
    {P : Program} {proc : Procedure} {cfg : DetCFG} {sourceLoc : Strata.FileRange}
    {res : DetCFG × Expression.TyEnv} (o : Bool)
    (hrun : CFG.typeCheck C Env P proc cfg sourceLoc = .ok res) :
    Procedure.Body.calledProcedureNames (.cfg res.1 o) =
      Procedure.Body.calledProcedureNames (.cfg cfg o) := by
  rw [Procedure.Body.calledProcedureNames_cfg, Procedure.Body.calledProcedureNames_cfg]
  exact DetCFG.CmdsRel.flatMap_eq CmdExt.calledProcedureNames (fun _ _ h => h)
    (CFG.typeCheck_cmdsRel
      (fun x y => CmdExt.calledProcedureNames y = CmdExt.calledProcedureNames x)
      (fun _ _ _ _ h => Statement.typeCheckCmd_calledProcedureNames_eq _ _ _ _ _ _ h)
      (fun _ y S h => (CmdExt.calledProcedureNames_subst S y).trans h) hrun)

/-- Related metadata arrays have the same images of their expressions under a map that
    identifies related expressions. -/
private theorem metaData_rel_exprs_flatMap_eq {β : Type}
    {G : Expression.Expr → Expression.Expr → Prop} (f : Expression.Expr → List β)
    (hf : ∀ p q, G p q → f q = f p) {md md' : MetaData Expression}
    (h : MetaData.Rel G md md') : md'.exprs.flatMap f = md.exprs.flatMap f := by
  rcases md with ⟨l⟩
  rcases md' with ⟨l'⟩
  unfold MetaData.Rel at h
  unfold MetaData.exprs
  change List.Rel₂ _ l l' at h
  show List.flatMap f (List.filterMap _ l') = List.flatMap f (List.filterMap _ l)
  induction h with
  | nil => rfl
  | @cons e e' _ _ hee _ ih =>
    obtain ⟨-, hval⟩ := hee
    rcases e with ⟨fld, v⟩
    rcases e' with ⟨fld', v'⟩
    cases v <;> cases v' <;>
      simp_all only [MetaDataElem.Value.Rel, Option.some.injEq, List.filterMap_cons_some,
        List.filterMap_cons_none, List.flatMap_cons, List.append_cancel_right_eq, reduceCtorEq]
    exact hf _ _ hval

/-- **The CFG checker keeps the type names of the literals of a graph**: those of its
    commands, guards and block metadata. -/
theorem CFG.typeCheck_litTyNames_eq {C : Expression.TyContext} {Env : Expression.TyEnv}
    {P : Program} {proc : Procedure} {cfg : DetCFG} {sourceLoc : Strata.FileRange}
    {res : DetCFG × Expression.TyEnv} (o : Bool)
    (hrun : CFG.typeCheck C Env P proc cfg sourceLoc = .ok res) :
    bodyCollect exprLitTyNames (fun _ => []) (.cfg res.1 o) =
      bodyCollect exprLitTyNames (fun _ => []) (.cfg cfg o) := by
  obtain ⟨-, hrel⟩ := CFG.typeCheck_blocksRel_aliases
    (fun x y => (Statement.cmdExprs y).flatMap exprLitTyNames =
      (Statement.cmdExprs x).flatMap exprLitTyNames)
    (fun pr q => exprLitTyNames q = exprLitTyNames pr)
    (fun _ _ _ _ _ h => Statement.typeCheckCmd_litTyNames_eq _ _ _ _ _ _ h)
    (fun _ y S h => (Command.cmdExprs_litTyNames_subst S y).trans h)
    (fun _ _ _ _ h => by
      unfold exprLitTyNames
      rw [Lambda.LExpr.Proofs.getConsts_unresolved, SourceExpr.resolve_getConsts_eq _ _ _ _ _ h])
    (fun _ q S h => by
      unfold exprLitTyNames at h ⊢
      rw [getConsts_applyTypeSubst, h])
    hrun
  simp only [bodyCollect]
  refine (List.Rel₂.flatMap_eq (fun lb lb' hlb => ?_) hrel).symm
  obtain ⟨-, hcmds, htr, hmd⟩ := hlb
  have hcc : cmdCollect exprLitTyNames (fun _ => []) =
      fun c => (Statement.cmdExprs c).flatMap exprLitTyNames :=
    funext (cmdCollect_of_ft_nil exprLitTyNames)
  have hc : lb'.2.cmds.flatMap (cmdCollect exprLitTyNames (fun _ => [])) =
      lb.2.cmds.flatMap (cmdCollect exprLitTyNames (fun _ => [])) := by
    rw [hcc]
    exact (List.Rel₂.flatMap_eq (fun _ _ h => h.symm) hcmds).symm
  have hm : lb'.2.md.exprs.flatMap exprLitTyNames = lb.2.md.exprs.flatMap exprLitTyNames :=
    metaData_rel_exprs_flatMap_eq exprLitTyNames (fun _ _ h => h) hmd
  rw [hm, hc]
  congr 1
  cases h1 : lb.2.transfer <;> cases h2 : lb'.2.transfer <;> rw [h1, h2] at htr <;>
    simp_all [DetCFG.TransferRel]

/-! ### Deskolemizing a typed control-flow graph -/

/-- A command list well typed with `σ`'s skolem constants stays well typed, deskolemized, from any
    deskolemization of its input scopes, ending in a deskolemization of its output scopes. -/
private theorem CmdExtsWellTyped.deskolemize (σ : RigidNames) (hpfx : RigidNamesPrefixed σ)
    {P : Program} {Csk Crig : LContext CoreLParams}
    (hamb : AmbientDeskol σ Csk Crig) (hwf : FactorySigWF (T := CoreLParams) Csk.functions)
    (hsafe : FactorySigDeskolSafe σ Csk.functions) :
    ∀ {ts tsOut ts' : TypeScopes} {cs : List Command}, CmdExtsWellTyped Csk P ts cs tsOut →
      DeskolemizesScope σ { types := ts } { types := ts' } →
      (∀ c ∈ cs, CalledProcedureSignaturesFixed σ P c) →
      (∀ c ∈ cs, ∀ e ∈ Statement.cmdExprs c, ConstTysFixed σ e) →
      ∃ tsOut', CmdExtsWellTyped Crig P ts' (cs.map (mapCmdTys (deskolemizeTy σ))) tsOut' ∧
        DeskolemizesScope σ { types := tsOut } { types := tsOut' }
  | _, _, ts', _, .nil _ _ hEqv, hsc, _, _ =>
    ⟨ts', .nil _ _ (Strata.Util.HMaps.Equiv.refl _), DeskolemizesScope.of_equiv_types hEqv hsc⟩
  | _, _, _, _, .cons _ _ _ _ _ hc hcs, hsc, hcalls, hlit => by
    obtain ⟨ts1', hc', hsc1⟩ := TypeSpec.CmdExtWellTyped.deskolemize σ hpfx hamb hwf hsafe hsc
      (hcalls _ List.mem_cons_self) (hlit _ List.mem_cons_self) hc
    obtain ⟨tsOut', hcs', hscOut⟩ := CmdExtsWellTyped.deskolemize σ hpfx hamb hwf hsafe hcs hsc1
      (fun c hc => hcalls c (List.mem_cons_of_mem _ hc))
      (fun c hc => hlit c (List.mem_cons_of_mem _ hc))
    exact ⟨tsOut', .cons _ _ _ _ _ hc' hcs', hscOut⟩

/-- If every declaration of the scopes `a` is one of `b` at the same type, the same holds of their
    deskolemizations `a'` and `b'`. -/
private theorem ScopeExtends.deskolemize {σ : RigidNames} {a b a' b' : TypeScopes}
    (h : ScopeExtends a b) (ha : DeskolemizesScope σ { types := a } { types := a' })
    (hb : DeskolemizesScope σ { types := b } { types := b' }) : ScopeExtends a' b' := by
  intro x ty hx
  rw [ha.2 x] at hx
  obtain ⟨ty0, hty0, rfl⟩ := Option.map_eq_some_iff.mp hx
  show b'.find? x = _
  rw [hb.2 x, h x ty0 hty0]
  rfl

/-- The scopes with `σ` deskolemized in every type deskolemize the scopes. -/
private theorem deskolemizesScope_mapValues (σ : RigidNames) (ts : TypeScopes) :
    DeskolemizesScope σ { types := ts }
      { types := Strata.Util.HMaps.mapValues (mapLTyTys (deskolemizeTy σ)) ts } :=
  ⟨rfl, fun x => Strata.Util.HMaps.find?_mapValues _ ts x⟩

/-- **A typed control-flow graph stays typed when deskolemized.** Let a graph be typed by
    `CFGWellTypedWith` in a context with `σ`'s skolem constants, with its blocks calling only
    procedures with skolem-free signatures and its expressions having skolem-free constant types.
    Then, with `σ` deskolemized in its commands and guards, it is typed in a context where `σ`'s
    names are rigid, from any deskolemization of the body scopes, with the block scopes
    deskolemized. -/
theorem CFGWellTypedWith.deskolemize (σ : RigidNames) (hpfx : RigidNamesPrefixed σ)
    {P : Program} {Csk Crig : LContext CoreLParams}
    (hamb : AmbientDeskol σ Csk Crig) (hwf : FactorySigWF (T := CoreLParams) Csk.functions)
    (hsafe : FactorySigDeskolSafe σ Csk.functions)
    {ts ts' : TypeScopes} {g : DetCFG} {R : String → Prop} {Γ : String → TypeScopes}
    (h : CFGWellTypedWith P Csk ts g R Γ)
    (hsc : DeskolemizesScope σ { types := ts } { types := ts' })
    (hcalls : ∀ t b, g.blocks.lookup t = some b →
      ∀ c ∈ b.cmds, CalledProcedureSignaturesFixed σ P c)
    (hlit : ∀ t b, g.blocks.lookup t = some b →
      (∀ c ∈ b.cmds, ∀ e ∈ Statement.cmdExprs c, ConstTysFixed σ e) ∧
      (∀ p lt lf md, b.transfer = .condGoto p lt lf md → ConstTysFixed σ p) ∧
      ∀ e, .expr e ∈ b.md.loopInvariantValues → ConstTysFixed σ e) :
    CFGWellTypedWith P Crig ts'
      (DetCFG.mapCmdsGuards g (mapCmdTys (deskolemizeTy σ)) (mapExprTys (deskolemizeTy σ))) R
      (fun l => Strata.Util.HMaps.mapValues (mapLTyTys (deskolemizeTy σ)) (Γ l)) where
  entryReachable := h.entryReachable
  entryScope := ScopeExtends.deskolemize h.entryScope (deskolemizesScope_mapValues σ _) hsc
  scopesKeepBody t ht :=
    ScopeExtends.deskolemize (h.scopesKeepBody t ht) hsc (deskolemizesScope_mapValues σ _)
  blocksTyped t b' ht hb' := by
    simp only [DetCFG.mapCmdsGuards] at hb'
    obtain ⟨b, hb, rfl⟩ := List.lookup_map_snd_eq_some _ t g.blocks b' hb'
    obtain ⟨tsB, hcs, htr⟩ := h.blocksTyped t b ht hb
    obtain ⟨hlitC, hlitG, -⟩ := hlit t b hb
    obtain ⟨tsB', hcs', hscB⟩ := CmdExtsWellTyped.deskolemize σ hpfx hamb hwf hsafe hcs
      (deskolemizesScope_mapValues σ _) (hcalls t b hb) hlitC
    refine ⟨tsB', hcs', ?_⟩
    cases hbt : b.transfer with
    | finish md => exact .finish md
    | nondetGoto lt lf md =>
      rw [hbt] at htr
      cases htr with
      | nondetGoto _ _ _ hlt hlf hextT hextF =>
        exact .nondetGoto lt lf md hlt hlf
          (ScopeExtends.deskolemize hextT (deskolemizesScope_mapValues σ _) hscB)
          (ScopeExtends.deskolemize hextF (deskolemizesScope_mapValues σ _) hscB)
    | condGoto p lt lf md =>
      rw [hbt] at htr
      cases htr with
      | condGoto _ _ _ _ hp hlt hlf hextT hextF =>
        have hp' := TypeSpec.ExprWellTyped.deskolemize σ hpfx hamb (Γ := { types := tsB })
          (Γ' := { types := tsB' }) hscB hwf hsafe (hlitG p lt lf md hbt) hp
        rw [deskolemizeTy_bool hpfx] at hp'
        exact .condGoto _ lt lf md hp' hlt hlf
          (ScopeExtends.deskolemize hextT (deskolemizesScope_mapValues σ _) hscB)
          (ScopeExtends.deskolemize hextF (deskolemizesScope_mapValues σ _) hscB)
  labelsNodup := by
    simpa only [DetCFG.mapCmdsGuards, List.map_map, Function.comp_def] using h.labelsNodup
  scopesBounded t ht x ty hx := by
    rw [Strata.Util.HMaps.find?_mapValues] at hx
    obtain ⟨ty0, hty0, rfl⟩ := Option.map_eq_some_iff.mp hx
    rcases h.scopesBounded t ht x ty0 hty0 with hbody | hdef
    · refine .inl ?_
      show ts'.find? x = _
      rw [hsc.2 x]
      show (ts.find? x).map _ = _
      rw [hbody]
      rfl
    · refine .inr ?_
      simp only [HasVarsImp.definedVars, DetCFG.mapCmdsGuards, List.flatMap_map,
        List.mem_flatMap] at hdef ⊢
      obtain ⟨lb, hlb, c, hc, hxc⟩ := hdef
      refine ⟨lb, hlb, c, hc, ?_⟩
      have hdv : CmdExt.definedVars (mapCmdTys (deskolemizeTy σ) c) = CmdExt.definedVars c :=
        Command.definedVars_mapCmdTys _ c
      rw [hdv]
      exact hxc
  othersTyped t b' ht hb' := by
    simp only [DetCFG.mapCmdsGuards] at hb'
    obtain ⟨b, hb, rfl⟩ := List.lookup_map_snd_eq_some _ t g.blocks b' hb'
    obtain ⟨tsB, hcs, hg⟩ := h.othersTyped t b ht hb
    obtain ⟨hlitC, hlitG, -⟩ := hlit t b hb
    obtain ⟨tsB', hcs', hscB⟩ := CmdExtsWellTyped.deskolemize σ hpfx hamb hwf hsafe hcs hsc
      (hcalls t b hb) hlitC
    refine ⟨tsB', hcs', fun p' lt lf md htr => ?_⟩
    cases hbt : b.transfer with
    | finish md0 => rw [hbt] at htr; cases htr
    | nondetGoto _ _ _ => rw [hbt] at htr; cases htr
    | condGoto p lt0 lf0 md0 =>
      rw [hbt] at htr
      simp only [TransferCmd.mapGuard_condGoto, TransferCmd.condGoto.injEq] at htr
      obtain ⟨rfl, -, -, -⟩ := htr
      have hp' := TypeSpec.ExprWellTyped.deskolemize σ hpfx hamb (Γ := { types := tsB })
        (Γ' := { types := tsB' }) hscB hwf hsafe (hlitG p lt0 lf0 md0 hbt) (hg p lt0 lf0 md0 hbt)
      rwa [deskolemizeTy_bool hpfx] at hp'
  invariantsTyped t b' hb' e he := by
    simp only [DetCFG.mapCmdsGuards] at hb'
    obtain ⟨b, hb, rfl⟩ := List.lookup_map_snd_eq_some _ t g.blocks b' hb'
    simp only [MetaData.loopInvariantValues_mapExprs, List.mem_map] at he
    obtain ⟨v, hv, hve⟩ := he
    cases v with
    | expr e0 =>
      simp only [MetaDataElem.Value.expr.injEq] at hve
      subst hve
      obtain ⟨-, -, hlitM⟩ := hlit t b hb
      refine ⟨fun ht => ?_, fun ht => ?_⟩
      · have he' := TypeSpec.ExprWellTyped.deskolemize σ hpfx hamb (Γ := { types := Γ t })
          (Γ' := { types := Strata.Util.HMaps.mapValues (mapLTyTys (deskolemizeTy σ)) (Γ t) })
          (deskolemizesScope_mapValues σ _) hwf hsafe (hlitM e0 hv)
          ((h.invariantsTyped t b hb e0 hv).1 ht)
        rwa [deskolemizeTy_bool hpfx] at he'
      · have he' := TypeSpec.ExprWellTyped.deskolemize σ hpfx hamb (Γ := { types := ts })
          (Γ' := { types := ts' }) hsc hwf hsafe (hlitM e0 hv)
          ((h.invariantsTyped t b hb e0 hv).2 ht)
        rwa [deskolemizeTy_bool hpfx] at he'
    | _ => simp at hve
  metadataKnown t b' hb' e he := by
    simp only [DetCFG.mapCmdsGuards] at hb'
    obtain ⟨b, hb, rfl⟩ := List.lookup_map_snd_eq_some _ t g.blocks b' hb'
    simp only [MetaData.exprs_mapExprs, List.mem_map] at he
    obtain ⟨e0, he0, rfl⟩ := he
    obtain ⟨hk, hc⟩ := h.metadataKnown t b hb e0 he0
    refine ⟨annotsKnown_deskolemize
      (knownTypes_contains_of_getElem?_addSkolemTypes hamb.knownTypes_eq) e0 hk,
      fun c hcm => ?_⟩
    rw [getConsts_mapExprTys] at hcm
    exact LConst.ctorsIn_mono hamb.ctors c (hc c hcm)
  blocksExist t ht := by
    obtain ⟨b, hb⟩ := h.blocksExist t ht
    exact DetCFG.lookup_mapCmdsGuards_isSome hb
  initsOnce := h.initsOnce.transfer (DetCFG.jump_mapCmdsGuards _ _ _)
    (DetCFG.lookup_mapCmdsGuards_initVars (Command.definedVars_mapCmdTys _))
  scopesReachable t ht :=
    by rw [DetCFG.jump_mapCmdsGuards]; exact h.scopesReachable t ht
  targetsExist := targetsExist_of_targets_eq (DetCFG.mapCmdsGuards_targets _ _ _) h.targetsExist
  scopesDominated t ht x ty hx := by
    rw [Strata.Util.HMaps.find?_mapValues] at hx
    obtain ⟨ty0, hty0, rfl⟩ := Option.map_eq_some_iff.mp hx
    rcases h.scopesDominated t ht x ty0 hty0 with hbody | hd
    · refine .inl ?_
      show ts'.find? x = _
      rw [hsc.2 x]
      show (ts.find? x).map _ = _
      rw [hbody]
      rfl
    · exact .inr (hd.mapCmdsGuards (Command.definedVars_mapCmdTys _))

end -- public section

end Core
