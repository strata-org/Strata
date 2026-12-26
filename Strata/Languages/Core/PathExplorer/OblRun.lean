/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.SymExecTreeProps
public import Strata.Languages.Core.PathExplorer.RefSimCmd
public import Strata.Languages.Core.StatementSemantics
public import Strata.Transform.Passive.Simulation
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import Strata.DL.Imperative.BigStep.SemProps
import all Strata.DL.Lambda.LTy
import all Strata.Languages.Core.PathExplorerProps
import Strata.Util.ListUtilsProps

/-! # Running what the tree program writes on the way to an obligation

The commands the tree program writes on the way to an obligation's check (`EntryChunks`) run
(`BigStep.BRun`) under any valuation `V` of the obligation's symbols at their sorts that makes
its path condition and definitions true, from a store that gives the symbols the program does
not define their `V` values (`chunks_run`): each definition's `init` evaluates its value to the
symbol's `V` value, and each `assume` emits a condition that holds. When `V` makes the
obligation's condition fail, the tree program reaches (`BigStep.BReach`) a failure of its check
(`oblCheck_run`, in the shape of the passive VC generator's `PassiveVC.reach_obligation`). This
needs the tree's points to be scoped (`PtScoped`): a point's path-condition entries and
definition values mention a name the program defines only after it is defined.
-/

namespace Core.SymExec

open Imperative Lambda

@[expose] public section

/-- The point `Y` is scoped for the names `D` the program defines: each definition's symbol is
    an annotated free variable whose name is in `D`, no two definitions have one name, each
    definition's value mentions names in `D` only among the older definitions' symbols, and each
    path-condition entry only among the point's definitions' symbols. -/
structure PtScoped (D : CoreIdent → Prop) (Y : Snap) : Prop where
  defSym : ∀ d ∈ Y.2, ∃ m x ty, d.sym = .read m x (some ty) ∧ D x
  defsNodup : (Y.2.filterMap Def.symName?).Nodup
  defVals : ∀ (newer older : List Def) (d : Def), Y.2 = newer ++ d :: older →
    ∀ x ty, (x, ty) ∈ d.value.freeVars → D x → x ∈ older.filterMap Def.symName?
  pcEntries : ∀ p ∈ Y.1, ∀ x ty, (x, ty) ∈ p.2.1.freeVars → D x → x ∈ Y.2.filterMap Def.symName?

/-- The store `σ` binds the names in `D` that the definitions `defs` define to their `V` values,
    no other name in `D`, and every name outside `D` as `σ0` does. -/
def DefsAgree (D : CoreIdent → Prop) [DecidablePred D] (V σ0 : SemanticStore Expression)
    (defs : List Def) (σ : SemanticStore Expression) : Prop :=
  ∀ x, σ x = if D x then (if x ∈ defs.filterMap Def.symName? then V x else none) else σ0 x

/-- Under a store that `DefsAgree`s, an expression whose names in `D` are among the definitions'
    symbols, and whose other names `σ0` binds as `V` does, evaluates as under `V`. -/
private theorem denoteEval_agree {D : CoreIdent → Prop} [DecidablePred D]
    {V σ0 σ : SemanticStore Expression}
    {defs : List Def} {F : Expression.Factory} {e : Expression.Expr} (hσ : DefsAgree D V σ0 defs σ)
    (hD : ∀ x ty, (x, ty) ∈ e.freeVars → D x → x ∈ defs.filterMap Def.symName?)
    (h0 : ∀ x ty, (x, ty) ∈ e.freeVars → ¬ D x → σ0 x = V x) :
    e.denoteEval F σ = e.denoteEval F V :=
  LExpr.denoteEval_congr e fun x ty hx => by
    rw [hσ x]
    by_cases hd : D x
    · simp [hd, hD x ty hx hd]
    · simp [hd, h0 x ty hx hd]

/-- The names the definitions `d :: S` define are `d`'s and those of `S`. -/
private theorem mem_filterMap_cons {d : Def} {S : List Def} {x y : CoreIdent}
    (hd : d.symName? = some x) : y ∈ (d :: S).filterMap Def.symName? ↔ y = x ∨
      y ∈ S.filterMap Def.symName? := by
  simp [hd, eq_comm]

/-- The `init` of a definition whose symbol is a name in `D` not yet defined, and whose value
    mentions names in `D` only among the definitions already made, runs from a store that
    `DefsAgree`s, under a valuation `V` that makes the definition true, and leaves a store that
    `DefsAgree`s with the definition added. -/
private theorem def_run {D : CoreIdent → Prop} [DecidablePred D] {V σ0 σ : SemanticStore Expression}
    {F : Expression.Factory} {S : List Def} {d : Def}
    (hσ : DefsAgree D V σ0 S σ) (hsym : ∃ m x ty, d.sym = .read m x (some ty) ∧ D x)
    (hnew : ∀ x, d.symName? = some x → x ∉ S.filterMap Def.symName?)
    (hval : ∀ x ty, (x, ty) ∈ d.value.freeVars → D x → x ∈ S.filterMap Def.symName?)
    (h0 : ∀ x ty, (x, ty) ∈ d.value.freeVars → ¬ D x → σ0 x = V x)
    (hsorted : SortedTerm F V d.sym)
    (htrue : ∃ w, d.value.denoteEval F V = some w ∧ d.sym.denoteEval F V = some w)
    (hwf : WellFormedSemanticEvalVar (P := Expression) F) :
    ∃ σ', BigStep.BRun F ((defCmds d).map Stmt.cmd) σ [] (.normal σ') ∧
      DefsAgree D V σ0 (d :: S) σ' := by
  obtain ⟨m, x, ty, hs, hDx⟩ := hsym
  obtain ⟨w, hv, hsy⟩ := htrue
  have hname : d.symName? = some x := by simp [Def.symName?, hs]
  obtain ⟨s', w', hty, hVx, htc, hsort⟩ := hsorted x (some ty) (by simp [hs])
  have hst : s' = ty := (Option.some.inj hty).symm
  subst hst
  have hw : w = w' := by
    rw [hs, LExpr.denoteEval_fvar hVx htc] at hsy
    exact (Option.some.inj hsy).symm
  subst hw
  have hσx : σ x = none := by
    rw [hσ x]; simp [hDx, hnew x hname]
  let σ' : SemanticStore Expression := fun y => if y = x then some w else σ y
  have heval : Expression.eval F σ d.value = some w := by
    show d.value.denoteEval F σ = some w
    rw [denoteEval_agree hσ hval h0, hv]
  have hinit : InitState Expression σ x w σ' :=
    .init hσx (by simp [σ']) (fun y hy => by simp [σ', Ne.symm hy])
  have hvt : HasVal.valueOfTy (P := Expression) F w (Lambda.LTy.forAll [] s') :=
    ⟨htc, by simp [Lambda.LTy.toMonoType?, hsort]⟩
  refine ⟨σ', ?_, fun y => ?_⟩
  · have hcmds : defCmds d =
        [CmdExt.cmd (Cmd.init x (Lambda.LTy.forAll [] s') (.det d.value) #[])] := by
      simp [defCmds, hs]
    rw [hcmds]
    exact .cons_normal (evs1 := []) (.cmd (EvalCmdE.eval_init heval hinit hvt hwf)) .nil
  · by_cases hyx : y = x
    · subst hyx
      simp [σ', hDx, (mem_filterMap_cons (S := S) (y := y) hname).2 (Or.inl rfl), hVx]
    · have := hσ y
      simp only [σ', hyx, ite_false, this, mem_filterMap_cons (S := S) (y := y) hname, false_or]

/-- The definitions `a`, newest first, above definitions `S` already made, at a scoped point whose
    definitions end with `a ++ S`, run oldest first from a store that `DefsAgree`s with `S`, under a
    valuation that makes them true, and leave a store that `DefsAgree`s with `a ++ S`. -/
private theorem defs_run {D : CoreIdent → Prop} [DecidablePred D] {V σ0 : SemanticStore Expression}
    {F : Expression.Factory} {Y : Snap} (hY : PtScoped D Y)
    (hwf : WellFormedSemanticEvalVar (P := Expression) F) :
    ∀ (a S newer : List Def), Y.2 = newer ++ a ++ S → ∀ σ, DefsAgree D V σ0 S σ →
      (∀ d ∈ a, SortedTerm F V d.sym ∧
        ∃ w, d.value.denoteEval F V = some w ∧ d.sym.denoteEval F V = some w) →
      (∀ d ∈ a, ∀ x ty, (x, ty) ∈ d.value.freeVars → ¬ D x → σ0 x = V x) →
      ∃ σ', BigStep.BRun F ((a.reverse.flatMap defCmds).map Stmt.cmd) σ [] (.normal σ') ∧
        DefsAgree D V σ0 (a ++ S) σ'
  | [], S, _, _, σ, hσ, _, _ => ⟨σ, .nil, by simpa using hσ⟩
  | d :: a, S, newer, hY2, σ, hσ, hd, h0 => by
    obtain ⟨σ1, hr1, hσ1⟩ := defs_run hY hwf a S (newer ++ [d]) (by simp [hY2]) σ hσ
      (fun d' h => hd d' (List.mem_cons_of_mem _ h)) (fun d' h => h0 d' (List.mem_cons_of_mem _ h))
    have hY2' : Y.2 = newer ++ d :: (a ++ S) := by simp [hY2]
    obtain ⟨σ2, hr2, hσ2⟩ := def_run (d := d) hσ1
      (hY.defSym d (by rw [hY2']; simp))
      (fun x hx hmem => by
        have hnd := hY.defsNodup
        rw [hY2', List.filterMap_append, List.filterMap_cons, hx] at hnd
        exact (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1 hmem)
      (hY.defVals newer (a ++ S) d hY2')
      (h0 d (by simp)) (hd d (by simp)).1 (hd d (by simp)).2 hwf
    refine ⟨σ2, ?_, by simpa using hσ2⟩
    have := BigStep.brun_append hr1 hr2
    simpa [List.reverse_cons, List.flatMap_append] using this

/-- `assume`s of the entries `ps` run without changing the store, emitting an assumption of
    each entry at that store. -/
theorem assumes_run {σ : SemanticStore Expression} {F : Expression.Factory} :
    ∀ ps : List PCEntry,
      BigStep.BRun F ((ps.map fun (l, e, md) => CmdExt.cmd (Cmd.assume l e md)).map Stmt.cmd) σ
        (ps.map fun (l, e, md) => Event.assume
          { factory := F, store := σ, label := l, expr := e, metadata := md }) (.normal σ)
  | [] => .nil
  | _ :: ps => .cons_normal (evs1 := [_]) (.cmd EvalCmdE.eval_assume) (assumes_run ps)

/-- The obligation `o` has the free-variable occurrence `(x, t)`: in its condition, a
    path-condition entry or a definition's value. -/
def OblOccurs (o : Obl) (x : CoreIdent) (t : Option LMonoTy) : Prop :=
  (x, t) ∈ o.cond.freeVars ∨ (∃ p ∈ o.pc, (x, t) ∈ p.2.1.freeVars) ∨
    ∃ d ∈ o.defs, (x, t) ∈ d.value.freeVars

/-- The obligation `o` mentions the name `x`: it has a free-variable occurrence of `x`
    (`OblOccurs`), at some annotation. -/
def OblMentions (o : Obl) (x : CoreIdent) : Prop :=
  ∃ t, OblOccurs o x t

/-- What the chunk run needs of the obligation `o` and the valuation `V`: `V` gives `o`'s terms
    values of `F`'s model at their sorts and makes its path condition and definitions true, and
    the store `σ0` binds each name outside `D` that `o` mentions as `V` does. -/
structure OblModel (D : CoreIdent → Prop) (F : Expression.Factory)
    (V σ0 : SemanticStore Expression) (o : Obl) : Prop where
  sorted : OblSorted F V o
  pc : PCTrue F V o.pc
  defs : DefsTrue F V o.defs
  outside : ∀ x, ¬ D x → OblMentions o x → σ0 x = V x

/-- EntryChunks from `W` to `X` end at a point that extends `W`. -/
private theorem EntryChunks.ext {Q : Snap → Prop} {W X : Snap} {pre : List Command}
    (h : EntryChunks Q W pre X) :
    SnapExt W X := by
  induction h with
  | nil => exact SnapExt.refl _
  | entries hext _ _ ih => exact hext.trans ih
  | check _ _ ih => exact ih

/-- A term whose names `o` mentions has its names outside `D` bound by `σ0` as by `V`. -/
private theorem outside_of_mentions {D : CoreIdent → Prop} {F : Expression.Factory}
    {V σ0 : SemanticStore Expression} {o : Obl} (ho : OblModel D F V σ0 o) {e : Expression.Expr}
    (hm : ∀ x ty, (x, ty) ∈ e.freeVars → OblMentions o x) :
    ∀ x ty, (x, ty) ∈ e.freeVars → ¬ D x → σ0 x = V x :=
  fun x ty hx hD => ho.outside x hD (hm x ty hx)

/-- **The chunks on the way to an obligation run.** Under a valuation `V` that `OblModel`
    describes, from a store that `DefsAgree`s with the written point's definitions, the commands of
    chunks of scoped points up to `o`'s point run, every assumption they emit holds
    (`Trace.AssumptionsHold`), and they
    leave a store that `DefsAgree`s with `o`'s definitions. -/
theorem chunks_run {D : CoreIdent → Prop} [DecidablePred D] {Q : Snap → Prop}
    {F : Expression.Factory} {V σ0 : SemanticStore Expression}
    {o : Obl} (hQ : ∀ Y, Q Y → PtScoped D Y) (ho : OblModel D F V σ0 o)
    (hwf : WellFormedSemanticEvalVar (P := Expression) F) {W : Snap} {pre : List Command}
    (h : EntryChunks Q W pre o.snap) :
    ∀ σ, DefsAgree D V σ0 W.2 σ → ∃ σ' evs,
      BigStep.BRun F (pre.map Stmt.cmd) σ evs (.normal σ') ∧ DefsAgree D V σ0 o.defs σ' ∧
        Trace.AssumptionsHold Expression (BigStep.evalInterp (P := Expression)) () evs := by
  generalize hX : o.snap = X at h
  induction h with
  | nil =>
    intro σ hσ
    subst hX
    exact ⟨σ, [], .nil, hσ, fun _ h => by cases h⟩
  | @entries W Y X rest hext hq hrest ih =>
    intro σ hσ
    subst hX
    have hYo := hrest.ext
    have hY := hQ Y hq
    have hsplit := List.eq_take_append_of_suffix hext.2
    obtain ⟨σ1, hr1, hσ1⟩ := defs_run hY hwf (Y.2.take (Y.2.length - W.2.length)) W.2 []
      (by simpa using hsplit) σ hσ
      (fun d hd => by
        have hdo : d ∈ o.defs := hYo.2.subset (List.mem_of_mem_take hd)
        exact ⟨(ho.sorted.2.2 d hdo).1, ho.defs d hdo⟩)
      (fun d hd => by
        have hdo : d ∈ o.defs := hYo.2.subset (List.mem_of_mem_take hd)
        exact outside_of_mentions ho fun x ty hx => ⟨ty, Or.inr (Or.inr ⟨d, hdo, hx⟩)⟩)
    rw [← hsplit] at hσ1
    let ps := (Y.1.take (Y.1.length - W.1.length)).reverse
    have hr2 := assumes_run (σ := σ1) (F := F) ps
    obtain ⟨σ', evs, hr3, hσ', hA⟩ := ih rfl σ1 hσ1
    refine ⟨σ', [] ++ ps.map (fun (l, e, md) => Event.assume
      { factory := F, store := σ1, label := l, expr := e, metadata := md }) ++ evs, ?_, hσ', ?_⟩
    · have := BigStep.brun_append (BigStep.brun_append hr1 hr2) hr3
      simpa [entryCmds, ps, List.map_append, List.append_assoc] using this
    intro a ha
    simp only [List.nil_append, List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨⟨l, e, md⟩, hp, hpe⟩ := List.mem_map.1 ha
      simp only [Event.assume.injEq] at hpe
      subst hpe
      have hpY : (l, e, md) ∈ Y.1 := List.mem_of_mem_take (List.mem_reverse.1 hp)
      have hpo : (l, e, md) ∈ o.pc := hYo.1.subset hpY
      show Expression.eval F σ1 e = some (HasBool.ttVal F)
      show e.denoteEval F σ1 = some (HasBool.ttVal F)
      rw [denoteEval_agree hσ1 (hY.pcEntries (l, e, md) hpY)
        (outside_of_mentions ho fun x ty hx => ⟨ty, Or.inr (Or.inl ⟨(l, e, md), hpo, hx⟩)⟩)]
      exact ho.pc (l, e, md) hpo
    · exact hA a ha
  | @check W X c rest hc hrest ih =>
    intro σ hσ
    subst hX
    obtain ⟨σ', evs, hr, hσ', hA⟩ := ih rfl σ hσ
    obtain ⟨o', rfl⟩ := hc
    unfold checkCmd OblKind.checkCmd
    cases o'.kind with
    | assert =>
      refine ⟨σ', _, .cons_normal (.cmd (EvalCmdE.eval_check (f := F) (σ := σ)
        (label := o'.label) (e := o'.cond) (md := checkMd o'))) hr, hσ', fun a ha => ?_⟩
      simp only [List.cons_append, List.nil_append, List.mem_cons, reduceCtorEq, false_or] at ha
      exact hA a ha
    | cover =>
      refine ⟨σ', _, .cons_normal (.cmd (EvalCmdE.eval_cover (f := F) (σ := σ)
        (label := o'.label) (e := o'.cond) (md := checkMd o'))) hr, hσ', fun a ha => ?_⟩
      simp only [List.cons_append, List.nil_append, List.mem_cons, reduceCtorEq, false_or] at ha
      exact hA a ha

/-- **The tree program reaches a failure of each obligation's check** (in the shape of
    `PassiveVC.reach_obligation`). Under the conditions on the tree (`TreeShaped`, `PtScoped`),
    from a store `σ0` that binds no name in `D`: every obligation of the tree and every valuation
    that gives its data values at their sorts, makes its path condition and definitions true,
    agrees with `σ0` on the names outside `D` the obligation mentions, and makes its condition
    fail, has a reach of the tree program from `σ0` claiming a failure of the obligation's check,
    with its label and the metadata the tree writes (`checkMd`). -/
theorem oblCheck_run {D : CoreIdent → Prop} [DecidablePred D] {r : Result}
    {F : Expression.Factory} (hs : TreeShaped r.nodes)
    (hnc : NoCont r.nodes)
    (hscoped : ∀ Y, IsTreePoint r.nodes Y → PtScoped D Y)
    (hcond : ∀ (i : Nat) (n : Node), r.nodes[i]? = some n → ∀ o ∈ n.obls.toList,
      ∀ x ty, (x, ty) ∈ o.cond.freeVars → D x → x ∈ o.defs.filterMap Def.symName?)
    (hwf : WellFormedSemanticEvalVar (P := Expression) F)
    {σ0 : SemanticStore Expression} (hnone : ∀ x, D x → σ0 x = none) :
    ∀ (i : Nat) (n : Node), r.nodes[i]? = some n → ∀ o ∈ n.obls.toList,
      ∀ V : SemanticStore Expression, OblSorted F V o → PCTrue F V o.pc → DefsTrue F V o.defs →
      (∀ x, ¬ D x → OblMentions o x → σ0 x = V x) →
      o.cond.denoteEval F V =
        some (if o.kind == .cover then HasBool.ttVal F else HasBool.ffVal F) →
      ∃ tr, BigStep.BReach F r.treeStmts σ0 tr ∧
        WP.ClaimK (o.kind == .cover) ⟨o.label, checkMd o⟩ o.cond tr := by
  intro i n hn o ho V hsorted hpc hdefs hagree hfail
  have hmodel : OblModel D F V σ0 o := ⟨hsorted, hpc, hdefs, hagree⟩
  have hσ0 : DefsAgree D V σ0 [] σ0 := fun x => by by_cases hx : D x <;> simp [hx, hnone x]
  obtain ⟨pre, hreach, hch⟩ := treeStmts_reaches hs hnc hn ho
  obtain ⟨σ', evs, hrun, hσ', hA⟩ := chunks_run hscoped hmodel hwf hch σ0 hσ0
  have heq : Expression.eval F σ' o.cond = o.cond.denoteEval F V :=
    denoteEval_agree hσ' (hcond i n hn o ho)
      (outside_of_mentions hmodel fun x ty hx => ⟨ty, Or.inl hx⟩)
  let a : EventArg Expression := ⟨F, σ', o.label, o.cond, checkMd o⟩
  let ev : Event Expression := if o.kind == .cover then .cover a else .check a
  have hc : BigStep.EvalE F σ' (checkCmd o) σ' [ev] := by
    unfold checkCmd OblKind.checkCmd ev
    cases o.kind
    · exact EvalCmdE.eval_check
    · exact EvalCmdE.eval_cover
  refine ⟨evs ++ [ev], hreach F σ0 _ ?_, evs, ev, rfl, hA, ?_, ?_⟩
  · rw [List.map_append]
    exact BigStep.breach_append_run hrun (.here (.cmd hc (by simp)))
  · cases hk : o.kind <;> simp only [ev, hk] at hfail ⊢ <;> exact ⟨rfl, rfl, rfl, heq.trans hfail⟩
  · cases hk : o.kind <;> simp only [ev, hk] <;> rfl

end -- public section

end Core.SymExec
