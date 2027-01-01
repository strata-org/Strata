/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.Typing
public import Strata.Languages.Core.PathExplorer.OblDecls
public import Strata.Languages.Core.PathExplorer.OblProc
public import Strata.Transform.Passive.CoreTyped
import all Strata.Languages.Core.PathExplorer.OblDecls
import all Strata.Languages.Core.SymExecTreeProps
import all Strata.Languages.Core.PathExplorer.OblRun
import all Strata.DL.Lambda.LTy
import Strata.DL.Imperative.StmtSemanticsProps
import Strata.DL.Imperative.BigStep.SemProps
import all Strata.Transform.PassiveVCGenCoreProgramProps

/-! # The obligation procedure's body runs to its end

The commands and `if *`s of an obligation body never block, except a definition's `init`, which
needs its value to evaluate. When every definition of the tree is typed at its symbol's
annotation (`NodesT`), the body has a run (`BigStep.BRun`) to its end, in the shape of the
passive VC generator's `target_terminates`: it declares the names it reads and does not define
(`PassiveVC.run_decls`), picks the first branch of its nested `if *`s (`nestBranches_first`), and
in the tree program follows a path to a leaf, each definition's value evaluating to a value of
its type (`Core.eval_of_typed`, `oblProcBody_terminates`). On that path the tree program runs to
its end whenever the commands it writes do (`treeStmts_finishes`).
-/

namespace Core.SymExec

open Imperative Lambda

public section

/-! ## Runs of commands -/

/-- A run of the commands `a ++ b` to its end runs `a`, then `b`. -/
private theorem brun_cmds_split {F : Expression.Factory} :
    ∀ (a : List Command) {b : List Command} {σ σ' : SemanticStore Expression}
      {evs : List (Event Expression)},
      BigStep.BRun F ((a ++ b).map Stmt.cmd) σ evs (.normal σ') →
      ∃ σ1 e1 e2, BigStep.BRun F (a.map Stmt.cmd) σ e1 (.normal σ1) ∧
        BigStep.BRun F (b.map Stmt.cmd) σ1 e2 (.normal σ') ∧ evs = e1 ++ e2
  | [], _, σ, _, evs, h => ⟨σ, [], evs, .nil, h, rfl⟩
  | c :: a, _, _, _, _, h => by
    cases h with
    | cons_normal h1 h2 =>
      obtain ⟨σ1, e1, e2, h3, h4, rfl⟩ := brun_cmds_split a h2
      exact ⟨σ1, _, e2, .cons_normal h1 h3, h4, by simp⟩

/-- Commands before statements that run to their end whenever `pre` does run first. -/
private theorem finishes_cmds {F : Expression.Factory} {ss : List Statement} {pre : List Command}
    (h : ∀ σ evs σ', BigStep.BRun F (pre.map Stmt.cmd) σ evs (.normal σ') →
      ∃ σ'', BigStep.BRun F ss σ evs (.normal σ''))
    (cs : List Command) :
    ∀ σ evs σ', BigStep.BRun F ((cs ++ pre).map Stmt.cmd) σ evs (.normal σ') →
      ∃ σ'', BigStep.BRun F (cs.map Stmt.cmd ++ ss) σ evs (.normal σ'') := by
  intro σ evs σ' hr
  obtain ⟨σ1, e1, e2, h1, h2, rfl⟩ := brun_cmds_split cs hr
  obtain ⟨σ'', h3⟩ := h σ1 e2 σ' h2
  exact ⟨σ'', BigStep.brun_append h1 h3⟩

/-- An `if *` whose `else` branch runs to its end whenever `pre` does, as the last statement,
    runs to its end whenever `pre` does. -/
private theorem finishes_else {F : Expression.Factory} {t e : List Statement}
    {md : MetaData Expression} {pre : List Command}
    (h : ∀ σ evs σ', BigStep.BRun F (pre.map Stmt.cmd) σ evs (.normal σ') →
      ∃ σ'', BigStep.BRun F e σ evs (.normal σ'')) :
    ∀ σ evs σ', BigStep.BRun F (pre.map Stmt.cmd) σ evs (.normal σ') →
      ∃ σ'', BigStep.BRun F [.ite .nondet t e md] σ evs (.normal σ'') := by
  intro σ evs σ' hr
  obtain ⟨σ'', h1⟩ := h σ evs σ' hr
  have h2 := BigStep.BRun.cons_normal (rest := []) (BigStep.BRunS.ite_nondet_false (tss := t)
    (md := md) h1) BigStep.BRun.nil
  exact ⟨_, by simpa [BigStep.Outcome.proj] using h2⟩

/-! ## Typed definitions run -/

/-- The store `σ` binds the names outside `D` as `σ0` does, no name in `D` that the definitions
    `S` do not define, and the symbol of each definition of `S` to a value of its annotated
    type. -/
@[expose] def DefStoreTyped (F : Expression.Factory) (D : CoreIdent → Prop)
    (σ0 : SemanticStore Expression)
    (S : List Def) (σ : SemanticStore Expression) : Prop :=
  (∀ y, ¬ D y → σ y = σ0 y) ∧ (∀ y, D y → y ∉ S.filterMap Def.symName? → σ y = none) ∧
    ∀ d ∈ S, ∀ m y τ, d.sym = .read m y (some τ) →
      ∃ v, σ y = some v ∧ HasVal.valueOfTy (P := Expression) F v (.forAll [] τ)

/-- A definition is typed: its symbol is an annotated free variable whose annotation is ground,
    and its value has that type, with ground annotations. -/
private def DefOK (d : Def) : Prop :=
  ∃ m x τ, d.sym = .read m x (some τ) ∧ LExpr.HasTypeA [] d.value τ ∧ τ.IsGround ∧
    ∀ y τ?, (y, τ?) ∈ d.value.freeVars → ∃ τy, τ? = some τy ∧ τy.IsGround

/-- The `init` of a typed definition whose symbol is a name in `D` not yet defined runs from a
    store that is `DefStoreTyped`, when each name its value mentions has a value of its annotated
    type, and leaves a store that is `DefStoreTyped` with the definition added. -/
private theorem def_run_typed {D : CoreIdent → Prop} {F : Expression.Factory}
    {σ0 σ : SemanticStore Expression} {S : List Def} {d : Def}
    (hσ : DefStoreTyped F D σ0 S σ) (hok : DefOK d) (hD : ∀ x, d.symName? = some x → D x)
    (hnew : ∀ x, d.symName? = some x → x ∉ S.filterMap Def.symName?)
    (hvals : ∀ y τy, (y, some τy) ∈ d.value.freeVars →
      ∃ v, σ y = some v ∧ HasVal.valueOfTy (P := Expression) F v (.forAll [] τy))
    (hwf : WellFormedSemanticEvalVar (P := Expression) F) :
    ∃ σ', BigStep.BRun F ((defCmds d).map Stmt.cmd) σ [] (.normal σ') ∧
      DefStoreTyped F D σ0 (d :: S) σ' := by
  obtain ⟨m, x, τ, hs, hty, hg, hann⟩ := hok
  have hname : d.symName? = some x := by simp [Def.symName?, hs]
  have hT : Expression.Typed d.value (.forAll [] τ) := ⟨τ, rfl, hg, hann, hty⟩
  obtain ⟨w, he, hw⟩ := Core.eval_of_typed F σ hT hvals
  have hσx : σ x = none := hσ.2.1 x (hD x hname) (hnew x hname)
  let σ' : SemanticStore Expression := fun y => if y = x then some w else σ y
  have hinit : InitState Expression σ x w σ' :=
    .init hσx (by simp [σ']) (fun y hy => by simp [σ', Ne.symm hy])
  have hcmds : defCmds d =
      [CmdExt.cmd (Cmd.init x (Lambda.LTy.forAll [] τ) (.det d.value) #[])] := by
    simp [defCmds, hs]
  refine ⟨σ', ?_, ⟨fun y hy => ?_, fun y hy hy' => ?_, fun d' hd' m' y τ' hs' => ?_⟩⟩
  · rw [hcmds]
    exact .cons_normal (evs1 := []) (.cmd (EvalCmdE.eval_init he hinit hw hwf)) .nil
  · have hyx : y ≠ x := fun h => hy (h ▸ hD x hname)
    simp only [σ', hyx, ite_false]
    exact hσ.1 y hy
  · have hyx : y ≠ x := fun h => hy' (by simp [hname, h])
    simp only [σ', hyx, ite_false]
    exact hσ.2.1 y hy (fun h => hy' (by simp [hname, h]))
  · rcases List.mem_cons.1 hd' with rfl | hd'
    · rw [hs] at hs'
      cases hs'
      exact ⟨w, by simp [σ'], hw⟩
    · have hyS : y ∈ S.filterMap Def.symName? :=
        List.mem_filterMap.2 ⟨d', hd', by simp [Def.symName?, hs']⟩
      have hyx : y ≠ x := fun h => hnew x hname (h ▸ hyS)
      simp only [σ', hyx, ite_false]
      exact hσ.2.2 d' hd' m' y τ' hs'

/-- What the run of a definition needs of the names its value mentions: each is in `Good`, and
    one outside `D` has, in `σ0`, a value of its annotated type. -/
private def ValOK (F : Expression.Factory) (D : CoreIdent → Prop) (Good : NameSet)
    (σ0 : SemanticStore Expression) (e : Expression.Expr) : Prop :=
  ∀ p ∈ e.freeVars, Good p ∧ (¬ D p.1 → ∀ τ, p.2 = some τ →
    ∃ v, σ0 p.1 = some v ∧ HasVal.valueOfTy (P := Expression) F v (.forAll [] τ))

/-- The definitions `a`, newest first, above definitions `S` already made, at a scoped point
    whose definitions end with `a ++ S` and are `DefTy` with their symbols in `Good`, which gives
    each name one ground annotation, run oldest first from a store that is `DefStoreTyped` for `S`,
    when their values are `ValOK`, and leave a store that is `DefStoreTyped` for `a ++ S`. -/
private theorem defs_run_typed {D : CoreIdent → Prop} {F : Expression.Factory} {Good : NameSet}
    {σ0 : SemanticStore Expression} {Y : Snap}
    (hY : PtScoped D Y) (hok : ∀ d ∈ Y.2, DefTy d ∧ ∀ p ∈ d.sym.freeVars, Good p)
    (hK : KnownFunctional Good) (hwf : WellFormedSemanticEvalVar (P := Expression) F) :
    ∀ (a S newer : List Def), Y.2 = newer ++ a ++ S → ∀ σ, DefStoreTyped F D σ0 S σ →
      (∀ d ∈ a, ValOK F D Good σ0 d.value) →
      ∃ σ', BigStep.BRun F ((a.reverse.flatMap defCmds).map Stmt.cmd) σ [] (.normal σ') ∧
        DefStoreTyped F D σ0 (a ++ S) σ'
  | [], S, _, _, σ, hσ, _ => ⟨σ, .nil, by simpa using hσ⟩
  | d :: a, S, newer, hY2, σ, hσ, hv => by
    obtain ⟨σ1, hr1, hσ1⟩ := defs_run_typed hY hok hK hwf a S (newer ++ [d]) (by simp [hY2]) σ hσ
      (fun d' h => hv d' (List.mem_cons_of_mem _ h))
    have hY2' : Y.2 = newer ++ d :: (a ++ S) := by simp [hY2]
    have hdY : d ∈ Y.2 := by rw [hY2']; simp
    have hdok : DefOK d := by
      obtain ⟨m, x, τ, hs, hty⟩ := (hok d hdY).1
      obtain ⟨τ', h1, h2⟩ := hK.2 _ ((hok d hdY).2 (x, some τ) (by simp [hs]))
      cases h1
      exact ⟨m, x, τ, hs, hty, h2, fun y τ? hy => hK.2 _ (hv d (by simp) _ hy).1⟩
    obtain ⟨σ2, hr2, hσ2⟩ := def_run_typed (d := d) hσ1 hdok
      (fun x hx => by
        obtain ⟨m, x', ty, hs, hDx⟩ := hY.defSym d hdY
        simp only [Def.symName?, hs, Option.some.injEq] at hx
        exact hx ▸ hDx)
      (fun x hx hmem => by
        have hnd := hY.defsNodup
        rw [hY2', List.filterMap_append, List.filterMap_cons, hx] at hnd
        exact (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1 hmem)
      (fun y τy hy => by
        have hgy := (hv d (by simp) _ hy).1
        by_cases hDy : D y
        · have hmem := hY.defVals newer (a ++ S) d hY2' y (some τy) hy hDy
          obtain ⟨d', hd', hsn⟩ := List.mem_filterMap.1 hmem
          simp only [Def.symName?] at hsn
          split at hsn
          · rename_i m y' τ' hs'
            cases hsn
            obtain ⟨v, hv1, hv2⟩ := hσ1.2.2 d' hd' m y τ' hs'
            have hd'Y : d' ∈ Y.2 := by rw [hY2']; simp [hd']
            have hg' : Good (y, some τ') :=
              (hok d' hd'Y).2 (y, some τ') (by simp [hs'])
            obtain rfl : τy = τ' := Option.some.inj (hK.1 y _ _ hgy hg')
            exact ⟨v, hv1, hv2⟩
          · cases hsn
        · rw [hσ1.1 y hDy]
          exact (hv d (by simp) _ hy).2 hDy τy rfl)
      hwf
    refine ⟨σ2, ?_, by simpa using hσ2⟩
    have := BigStep.brun_append hr1 hr2
    simpa [List.reverse_cons, List.flatMap_append] using this

/-- **The chunks of a typed tree run.** Under `Good`, which gives each name one ground
    annotation, chunks of scoped points whose definitions are `DefTy`, with their symbols in
    `Good`, run from a store that is `DefStoreTyped` for the written point's definitions, when the
    values the chunks' `init`s define are `ValOK`, and leave a store that is `DefStoreTyped` for the
    last point's definitions.
    -/
private theorem chunks_run_typed {D : CoreIdent → Prop} {Q : Snap → Prop} {F : Expression.Factory}
    {Good : NameSet} {σ0 : SemanticStore Expression}
    (hQ : ∀ Y, Q Y → PtScoped D Y ∧ ∀ d ∈ Y.2, DefTy d ∧ ∀ p ∈ d.sym.freeVars, Good p)
    (hK : KnownFunctional Good) (hwf : WellFormedSemanticEvalVar (P := Expression) F) {W X : Snap}
    {pre : List Command}
    (h : EntryChunks Q W pre X)
    (hpre : ∀ c ∈ pre, ∀ e ∈ Statement.cmdExprs c, ValOK F D Good σ0 e) :
    ∀ σ, DefStoreTyped F D σ0 W.2 σ → ∃ σ' evs,
      BigStep.BRun F (pre.map Stmt.cmd) σ evs (.normal σ') ∧ DefStoreTyped F D σ0 X.2 σ' := by
  induction h with
  | nil => intro σ hσ; exact ⟨σ, [], .nil, hσ⟩
  | @entries W Y X rest hext hq hrest ih =>
    intro σ hσ
    obtain ⟨hY, hok⟩ := hQ Y hq
    have hsplit : Y.2 = Y.2.take (Y.2.length - W.2.length) ++ W.2 := by
      obtain ⟨t, ht⟩ := hext.2
      rw [← ht]
      simp
    obtain ⟨σ1, hr1, hσ1⟩ := defs_run_typed hY hok hK hwf
      (Y.2.take (Y.2.length - W.2.length)) W.2 [] (by simpa using hsplit) σ hσ
      (fun d hd => by
        obtain ⟨m, x, τ, hs, -⟩ := (hok d (List.mem_of_mem_take hd)).1
        refine hpre (CmdExt.cmd (Cmd.init x (Lambda.LTy.forAll [] τ) (.det d.value) #[]))
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2
            ⟨d, List.mem_reverse.2 hd, by simp [defCmds, hs]⟩))) d.value ?_
        simp [Statement.cmdExprs, Cmd.readExprs, ExprOrNondet.toList])
    rw [← hsplit] at hσ1
    let ps := (Y.1.take (Y.1.length - W.1.length)).reverse
    have hr2 := assumes_run (σ := σ1) (F := F) ps
    obtain ⟨σ', evs, hr3, hσ'⟩ := ih (fun c hc => hpre c (List.mem_append_right _ hc)) σ1 hσ1
    have := BigStep.brun_append (BigStep.brun_append hr1 hr2) hr3
    exact ⟨σ', _, by simpa [entryCmds, ps, List.map_append, List.append_assoc] using this, hσ'⟩
  | @check W X c rest hc hrest ih =>
    intro σ hσ
    obtain ⟨σ', evs, hr, hσ'⟩ := ih (fun c' hc' => hpre c' (List.mem_cons_of_mem _ hc')) σ hσ
    obtain ⟨o', rfl⟩ := hc
    unfold checkCmd OblKind.checkCmd
    cases o'.kind with
    | assert =>
      exact ⟨σ', _, .cons_normal (.cmd (EvalCmdE.eval_check (f := F) (σ := σ)
        (label := o'.label) (e := o'.cond) (md := checkMd o'))) hr, hσ'⟩
    | cover =>
      exact ⟨σ', _, .cons_normal (.cmd (EvalCmdE.eval_cover (f := F) (σ := σ)
        (label := o'.label) (e := o'.cond) (md := checkMd o'))) hr, hσ'⟩

/-! ## The tree program finishes -/

/-- In the nested `if *`s `nodeStmts` writes a node's children as, a run can go into the
    innermost branch: the nested `if *`s run to their end whenever the commands `pre` do, when the
    branch does. -/
private theorem fold_finishes {F : Expression.Factory} (branch : Nat → List Statement)
    {pre : List Command} :
    ∀ (js : List Nat) (acc : List Statement),
      (∀ σ evs σ', BigStep.BRun F (pre.map Stmt.cmd) σ evs (.normal σ') →
        ∃ σ'', BigStep.BRun F acc σ evs (.normal σ'')) →
      ∀ σ evs σ', BigStep.BRun F (pre.map Stmt.cmd) σ evs (.normal σ') →
        ∃ σ'', BigStep.BRun F (js.foldl (fun acc j' => [Stmt.ite .nondet (branch j') acc #[]]) acc)
          σ evs (.normal σ'')
  | [], _, h => h
  | _ :: js, _, h => fold_finishes branch js _ (finishes_else h)

/-- A command of the innermost branch of the nested `if *`s `nodeStmts` writes a node's
    children as is one of the nested `if *`s. -/
private theorem fold_deepIn (branch : Nat → List Statement) {c : Command} :
    ∀ (js : List Nat) (acc : List Statement), CmdDeepIn c acc →
      CmdDeepIn c (js.foldl (fun acc j' => [Stmt.ite .nondet (branch j') acc #[]]) acc)
  | [], _, h => h
  | _ :: js, _, h => fold_deepIn branch js _ (.elseB h)

/-- A fork's statements run to their end whenever its branches do: the run takes the first
    alternative. -/
private theorem forkAlts_finishes {F : Expression.Factory} {pre : List Command}
    {b : List Statement} {k : Option (List Statement)}
    (h : ∀ σ evs σ', BigStep.BRun F (pre.map Stmt.cmd) σ evs (.normal σ') →
      ∃ σ'', BigStep.BRun F b σ evs (.normal σ'')) :
    ∀ σ evs σ', BigStep.BRun F (pre.map Stmt.cmd) σ evs (.normal σ') →
      ∃ σ'', BigStep.BRun F (forkAlts b k) σ evs (.normal σ'') := by
  intro σ evs σ' hr
  obtain ⟨σ'', h'⟩ := h σ evs σ' hr
  cases k with
  | none => exact ⟨σ'', h'⟩
  | some cs =>
    have h1 : BigStep.BRunS F (Stmt.ite .nondet b cs #[]) σ evs (.normal (projectStore σ σ'')) :=
      .ite_nondet_true h'
    exact ⟨_, by simpa [forkAlts] using BigStep.BRun.cons_normal h1 BigStep.BRun.nil⟩

/-- In a shaped tree, the statements of the node `i`, written from a point `W` that its start
    extends, run to their end whenever commands `pre` written in them do, which are chunks of the
    tree's points from `W`, with checks between, given fuel past the tree. -/
private theorem node_finishes {r : Result} (hs : TreeShaped r.nodes) :
    ∀ (fuel i : Nat) (W : Snap), r.nodes.size ≤ i + fuel →
      (∀ n, r.nodes[i]? = some n → SnapExt W n.startSnap) →
      ∃ pre X, (∀ c ∈ pre, CmdDeepIn c (nodeStmts r (childrenArr r) fuel i W.1.length W.2.length)) ∧
        (∀ (F : Expression.Factory) σ evs σ',
          BigStep.BRun F (pre.map Stmt.cmd) σ evs (.normal σ') → ∃ σ'',
            BigStep.BRun F (nodeStmts r (childrenArr r) fuel i W.1.length W.2.length) σ evs
              (.normal σ'')) ∧
        EntryChunks (IsTreePoint r.nodes) W pre X := by
  intro fuel
  induction fuel with
  | zero =>
    intro i W hsz _
    have hn : r.nodes[i]? = none := Array.getElem?_eq_none (by omega)
    refine ⟨[], W, by simp, fun F σ evs σ' h => ?_, EntryChunks.nil⟩
    rw [nodeStmts.eq_def, hn]
    cases h
    exact ⟨_, BigStep.BRun.nil⟩
  | succ fuel ih =>
    intro i W hsz hW
    cases hn : r.nodes[i]? with
    | none =>
      refine ⟨[], W, by simp, fun F σ evs σ' h => ?_, EntryChunks.nil⟩
      rw [nodeStmts.eq_def, hn]
      cases h
      exact ⟨_, BigStep.BRun.nil⟩
    | some n =>
      have hW := hW n hn
      have hchain := zip_ext hW (L := n.obls.toList.map Obl.snap)
        (fun a b h => hs.inNode i n hn a b h)
      obtain ⟨hall, -⟩ := oblCmds_chunks (Q := IsTreePoint r.nodes) n.obls.toList W hchain
        (fun o' h => ⟨i, n, hn, Or.inr ⟨o', h, rfl⟩⟩)
      rw [nodeStmts.eq_def, hn]
      dsimp only
      rw [foldl_oblStep_eq_oblCmds (fun _ _ _ _ => rfl)]
      generalize hcs : ((childrenArr r)[i]?.getD []).reverse = cs
      cases cs with
      | nil =>
        refine ⟨oblCmds W n.obls.toList, _, fun c hc => ?_, fun F σ evs σ' hr => ?_, hall⟩
        · exact CmdDeepIn.append_iff.2 (Or.inl (CmdDeepIn.cmds_iff.2 hc))
        · exact finishes_cmds (pre := [])
            (forkAlts_finishes (fun σ evs σ' h => by cases h; exact ⟨_, BigStep.BRun.nil⟩))
            (oblCmds W n.obls.toList) σ evs σ' (by simpa using hr)
      | cons j js =>
        have hmem : j ∈ (childrenArr r)[i]?.getD [] :=
          List.mem_reverse.1 (by rw [hcs]; exact List.mem_cons_self ..)
        have hpar := parent_of_mem_childrenArr hmem
        cases hj : r.nodes[j]? with
        | none => rw [hj] at hpar; cases hpar
        | some c =>
          rw [hj] at hpar
          have hpj : c.parent = some i := hpar
          obtain ⟨hij, np, hnp, hext⟩ := hs.parent j c i hj hpj
          rw [show np = n from Option.some.inj (hnp.symm.trans hn)] at hext
          have hlast : SnapExt (lastPt W n.obls.toList) c.startSnap := by
            rw [lastPt_eq]
            have hl : n.lastSnap = (n.obls.toList.getLast?.map Obl.snap).getD n.startSnap := by
              rw [Array.getLast?_toList]; rfl
            rw [hl] at hext
            cases hg : n.obls.toList.getLast? with
            | none => rw [hg] at hext; exact hW.trans hext
            | some o' => rw [hg] at hext; exact hext
          obtain ⟨preJ, XJ, hdJ, hfJ, hchJ⟩ := ih j c.startSnap (by omega)
            (fun c' hc' => by rw [hj] at hc'; cases hc'; exact SnapExt.refl _)
          refine ⟨oblCmds W n.obls.toList ++
              (entryCmds c.startPc (lastPt W n.obls.toList).1.length c.startDefs
                (lastPt W n.obls.toList).2.length ++ preJ), XJ, fun c' hc' => ?_,
            fun F σ evs σ' hr => ?_,
            EntryChunks.append hall (EntryChunks.entries hlast ⟨j, c, hj, Or.inl rfl⟩ hchJ)⟩
          · rcases List.mem_append.1 hc' with h | h
            · exact CmdDeepIn.append_iff.2 (Or.inl (CmdDeepIn.cmds_iff.2 h))
            · refine CmdDeepIn.append_iff.2 (Or.inr (forkAlts_deepIn (fold_deepIn _ js _ ?_)))
              simp only [hj, newEntries_eq]
              rcases List.mem_append.1 h with h | h
              · exact CmdDeepIn.append_iff.2 (Or.inl (CmdDeepIn.cmds_iff.2 h))
              · exact CmdDeepIn.append_iff.2 (Or.inr (hdJ c' h))
          · refine finishes_cmds (forkAlts_finishes (fold_finishes _ js _ ?_)) _ σ evs σ' hr
            simp only [hj, newEntries_eq]
            exact finishes_cmds (hfJ F) _

/-- **The tree program finishes**: in a shaped tree, with an empty root start, `Result.treeStmts`
    runs to its end whenever commands `pre` written in it do, which are chunks of the tree's points
    from the empty point. -/
private theorem treeStmts_finishes {r : Result} (hs : TreeShaped r.nodes)
    (hroot : ∀ n, r.nodes[0]? = some n → n.startSnap = ([], [])) :
    ∃ pre X, (∀ c ∈ pre, CmdDeepIn c r.treeStmts) ∧
      (∀ (F : Expression.Factory) σ evs σ',
        BigStep.BRun F (pre.map Stmt.cmd) σ evs (.normal σ') →
          ∃ σ'', BigStep.BRun F r.treeStmts σ evs (.normal σ'')) ∧
      EntryChunks (IsTreePoint r.nodes) ([], []) pre X := by
  obtain ⟨pre, X, hd, hf, hch⟩ := node_finishes hs r.nodes.size 0 ([], []) (by omega)
    (fun n hn => by rw [hroot n hn]; exact SnapExt.refl _)
  exact ⟨pre, X, by rw [treeStmts_eq]; exact hd, by rw [treeStmts_eq]; exact hf, hch⟩

/-! ## The obligation body runs to its end -/

/-- **The obligation procedure's body runs to its end** (in the shape of the passive VC generator's
    `target_terminates`). For a run whose tree is shaped, with an empty root start, scoped for the
    names its definitions define (`TreeD`), typed (`RunTyped`), and with typed definitions
    (`NodesT`), and axioms without free variables: under every factory with a well-formed evaluator
    of variables, the obligation procedure's body (`oblProcBody`), with one block per check no path
    reached, has a run from the empty store to its end. -/
theorem oblProcBody_terminates {pre : String} {r : Result} {pn : String}
    (hts : TreeShaped r.nodes) (hroot : ∀ n, r.nodes[0]? = some n → n.startSnap = ([], []))
    (hscoped : ∀ Y, IsTreePoint r.nodes Y → PtScoped (TreeD r.nodes) Y)
    (hty : RunTyped pre r.nodes r.unreached) (hnt : NodesT r.nodes) (axioms : List PCEntry)
    (hcl : ∀ a ∈ axioms, LExpr.freeVars a.2.1 = []) {F : Expression.Factory}
    (hwf : WellFormedSemanticEvalVar (P := Expression) F) :
    ∃ σf evs, BigStep.BRun F (oblProcBody pn r axioms (symExecRestBlocks axioms r))
        (fun _ => none) evs (.normal σf) := by
  let axA : List Statement := axioms.map (fun (l, e, md) => Statement.assume l e md)
  let rest := symExecRestBlocks axioms r
  obtain ⟨vars, hdecls, htv, hok⟩ := tree_blockVarDecls pn hts hroot hty axioms hcl
  have hok := hok F
  obtain ⟨preT, X, hdT, hfT, hchT⟩ := treeStmts_finishes hts hroot
  obtain ⟨Good, hK, hGe, hGd⟩ := htv.good
  let ss := ((axA ++ r.treeStmts) :: rest).flatten
  -- The declarations run, then the axioms' `assume`s.
  obtain ⟨σv, hD, hkeep, hset, -, hra⟩ :=
    declsAxioms_run hwf (fun _ => none) hok.nodup hok.inhabited axioms
  -- The tree program's commands run.
  have hTS : DefStoreTyped F (TreeD r.nodes) σv [] σv := by
    refine ⟨fun _ _ => rfl, fun y hy _ => ?_, fun d hd => by cases hd⟩
    exact hkeep y fun hm => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
      exact hok.notD p hp hy
  have hQ : ∀ Y, IsTreePoint r.nodes Y → PtScoped (TreeD r.nodes) Y ∧
      ∀ d ∈ Y.2, DefTy d ∧ ∀ p ∈ d.sym.freeVars, Good p := by
    intro Y hY
    refine ⟨hscoped Y hY, fun d hd => ?_⟩
    obtain ⟨i, n, hi, hY'⟩ := hY
    have htd : TreeDef r.nodes d := by
      rcases hY' with rfl | ⟨o, ho, rfl⟩
      · exact ⟨i, n, hi, Or.inl hd⟩
      · exact ⟨i, n, hi, Or.inr ⟨o, ho, hd⟩⟩
    refine ⟨?_, hGd d htd⟩
    rcases hY' with rfl | ⟨o, ho, rfl⟩
    · exact (hnt i n hi).1 d hd
    · exact (hnt i n hi).2 o ho d hd
  have hpre : ∀ c ∈ preT, ∀ e ∈ Statement.cmdExprs c, ValOK F (TreeD r.nodes) Good σv e := by
    intro c hc e he q hq
    have hdeep : CmdDeepIn c ss := by
      show CmdDeepIn c ((axA ++ r.treeStmts) ++ rest.flatten)
      exact CmdDeepIn.append_iff.2 (Or.inl (CmdDeepIn.append_iff.2 (Or.inr (hdT c hc))))
    have hcol := CmdDeepIn.collect hdeep e he
    refine ⟨hGe e hcol q hq, fun hD τ hτ => ?_⟩
    have hnd : q.1 ∉ Block.definedVars ss false := fun h => hD (htv.definedTree _ h)
    obtain ⟨ty, hmem⟩ := htv.covers e hcol q hq hnd
    obtain ⟨e', he', hocc⟩ := htv.occurs _ hmem
    have h1 := hK.1 q.1 _ _ (hGe e hcol q hq) (hGe e' he' _ hocc)
    rw [hτ] at h1
    cases h1
    exact hset _ hmem
  obtain ⟨σT, evsT, hrT, -⟩ := chunks_run_typed hQ hK hwf hchT hpre σv hTS
  obtain ⟨σ'', hrTree⟩ := hfT F σv evsT σT hrT
  have hfirst := BigStep.brun_append hra hrTree
  obtain ⟨σf, hnest⟩ := (nestBranches_first rest).2 hfirst
  have hbody := BigStep.brun_append hD hnest
  rw [← hdecls] at hbody
  exact ⟨σf, _, hbody⟩

end -- public section

end Core.SymExec
