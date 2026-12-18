/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.RefSemEntry
public import Strata.Transform.PassiveVCOverapproxSpec
import Strata.DL.Imperative.MetaDataProps
import all Strata.Languages.Core.PathExplorer.RefSimCmd
public import Strata.Languages.Core.PathExplorer.CmdRuns
import all Strata.Languages.Core.PathExplorer.RefSimStructured
import all Strata.Languages.Core.PathExplorer.RefSimStart
import all Strata.Languages.Core.PathExplorer.RefSemEntry
import all Strata.Languages.Core.PathExplorer.RefSemTyping
import all Strata.Languages.Core.PathExplorer.FactorySwap
public import Strata.Languages.Core.PathExplorer.OblRun
public import Strata.Languages.Core.PathExplorer.OblProc
public import Strata.Languages.Core.PathExplorer.FactorySwap
import all Strata.Languages.Core.PathExplorerObligations
import Strata.DL.Imperative.Logic.TraceInterpProps
import Strata.DL.Imperative.StmtSemanticsProps
import Strata.DL.Imperative.StmtCFGCallSemanticsProps
import Strata.DL.Imperative.CmdSemanticsProps
import Strata.Languages.Core.PathExplorerProps
import Strata.DL.Imperative.StmtProps

/-! # The path explorer's obligation procedure over-approximates the checked body's traces

The source of a procedure `q` with a structured body `body`, as the passive VC generator states
it (`PassiveVC.verifyStmts`): the declarations of the parameters and of the in-out parameters'
`old` snapshots, then the body wrapped in its contract. This module relates its runs to the
explorer's runs of `q` and to runs of `q`'s obligation procedure.

Key result: `verifyStmts_claim`: a run of `verifyStmts` from the empty store that claims a
failure (`WP.ClaimK`) has a reach (`BigStep.BReach`) of the obligation procedure's body from the
empty store claiming the same failure, up to metadata. On the way (privately): a run of
`verifyStmts` runs the declarations, emitting nothing, then the wrapped body
(`contractWrapped_eq`) from an environment that binds the parameters and the snapshots, which
from the empty store is the explorer's entry configuration (`structuredEntryConfig`); and a run
of the wrapped body that claims a failure has such a reach.

Also key, and shared by every body shape: `decls_entry`, the declarations of `verifyStmts` from
the empty store end in an entry store; `FailureMatched`, a failure of a trace is matched in the
explorer's tree; and `claim_of_matched`, a matched failure has a reach of the obligation
procedure's body claiming it.
-/

namespace Core.SymExec

open Imperative Lambda

public section

/-- The text check `stmtTextOK` of the statements a run of `p` executes, for a procedure without
    type parameters that type checks, from `stmtOpsOK`: the run's symbol prefix avoids the
    procedure's names, and the annotations are ground. -/
private theorem wrapped_textOK {cfg : ExploreCfg} {p : Procedure} {extraNames : List String}
    {tag : String} {free : Bool} (hfree : ProcNamesFree free p) {body : List Statement}
    {opq : Bool} (hb : p.body = .structured body opq)
    {F : Lambda.Factory CoreLParams}
    (hgr : Block.allSubstmts stmtAnnGround (p.contractWrapped body) = true)
    (hops : Block.allSubstmts (stmtOpsOK F) (p.contractWrapped body) = true) :
    Block.allSubstmts (stmtTextOK (procCfg cfg p extraNames tag free).pre F)
      (p.contractWrapped body) = true := by
  have hown := Block.allSubstmts_of2
    (h := fun s => stmtAnnGround s && stmtOpsOK F s) (fun s ha hb => by simp [ha, hb]) _ hgr hops
  refine Block.allSubstmts_of2 (fun s hn ho => ?_) _
    (wrapped_noSym_procSymPrefix (extraNames := extraNames) (tag := tag) hfree hb) hown
  unfold stmtTextOK
  simp only [stmtAnnGround, stmtOpsOK, Bool.and_eq_true, List.all_eq_true] at ho ⊢
  exact ⟨hn, fun e he => ⟨ho.1 e he, ho.2 e he⟩⟩

/-- An obligation on the way to a node is one of some node's obligations. -/
theorem mem_chainObls {nodes : Array Node} :
    ∀ (i : Nat) (o : Obl), o ∈ chainObls nodes i →
      ∃ (j : Nat) (n : Node), nodes[j]? = some n ∧ o ∈ n.obls.toList := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro o ho
    rw [chainObls] at ho
    split at ho
    · cases ho
    · rename_i n hn
      rcases List.mem_append.1 ho with ho | ho
      · split at ho
        · split at ho
          · exact ih _ (by assumption) o ho
          · cases ho
        · cases ho
      · exact ⟨i, n, hn, ho⟩

/-- The parameter declarations of `verifyStmts` are nondeterministic `init`s. -/
theorem paramInits_eq (h : Procedure.Header) : ProcBodyVerify.paramInits h =
    (h.inputs.toList ++ h.getOutputOnlyParams.toList).map
      (fun (x, ty) => Statement.init x (Lambda.LTy.forAll [] ty) .nondet #[]) := rfl

/-- The snapshot declarations of `verifyStmts` are `oldInit`s. -/
theorem oldInits_eq (h : Procedure.Header) :
    ProcBodyVerify.oldInits h = h.getInoutParams.toList.map oldInit := rfl

/-- **A run of `verifyStmts` runs the declarations, then the wrapped body.** A run of the
    statements checking `p`'s body `body` against its contract (`PassiveVC.verifyStmts`) emits
    nothing while it declares the parameters and snapshots; past them, it is a run of the body
    wrapped in the contract (`Procedure.contractWrapped`) from the environment a terminating run
    of the declarations, emitting nothing, ends in. -/
private theorem verifyStmts_run {π : String → Option Procedure} {p : Procedure}
    {body : List Statement}
    {ρ₀ : Imperative.Env Expression} {tr : Trace Expression} {cfg : Config Expression Command}
    (h : StepStmtStarE Expression (EvalCommandE π) (.stmts (PassiveVC.verifyStmts p body) ρ₀) tr
      cfg) :
    tr = [] ∨ ∃ ρ₁ : Imperative.Env Expression,
      StepStmtStarE Expression (EvalCommandE π)
        (.stmts (ProcBodyVerify.paramInits p.header ++ ProcBodyVerify.oldInits p.header) ρ₀) []
        (.terminal ρ₁) ∧
      ∃ cfg', StepStmtStarE Expression (EvalCommandE π)
        (.stmts (p.contractWrapped body) ρ₁) tr cfg' := by
  have hall : ∀ s ∈ ProcBodyVerify.paramInits p.header ++ ProcBodyVerify.oldInits p.header,
      ∃ x ty e md, s = Stmt.cmd (CmdExt.cmd (Cmd.init x ty e md)) := by
    intro s hs
    rw [paramInits_eq, oldInits_eq] at hs
    rcases List.mem_append.1 hs with hs | hs <;> obtain ⟨⟨x, ty⟩, -, rfl⟩ := List.mem_map.1 hs
    · exact ⟨_, _, _, _, rfl⟩
    · exact ⟨_, _, _, _, rfl⟩
  rcases stmts_append_prefixE _ _ ρ₀ h with ⟨_, h1⟩ | ⟨ρ₁, tr₁, tr₂, htr, h1, h2⟩
  · exact .inl (inits_run_nil _ hall h1)
  have htr₁ : tr₁ = [] := inits_run_nil _ hall h1
  subst htr₁
  simp only [List.nil_append] at htr
  subst htr
  exact .inr ⟨ρ₁, h1, h2⟩

/-- **The declarations of `verifyStmts` from the empty store end in an entry store.** A
    terminating run of the declarations of `p`'s parameters and snapshots from the empty store
    under the factory `F` ends in the entry store (`procEntryStore`) of some entry values meeting
    `EntryValuesOK`, under `F`. Given well-formed formals (`hwf : ProcFormalsOK p`: distinct
    input names, distinct output names, none named `old x`) and distinct snapshot names, none a
    parameter's name. -/
theorem decls_entry {π : String → Option Procedure} {p : Procedure}
    (hwf : ProcFormalsOK p)
    (hnd : (p.header.getInoutParams.toList.map fun q => CoreIdent.mkOld q.1.name).Nodup)
    (hdis : ∀ q ∈ p.header.getInoutParams.toList, ∀ q' ∈ p.header.getInoutParams.toList,
      CoreIdent.mkOld q.1.name ≠ q'.1)
    {F : Expression.Factory} {ρ₁ : Imperative.Env Expression} {tr : Trace Expression}
    (h : StepStmtStarE Expression (EvalCommandE π)
      (.stmts (ProcBodyVerify.paramInits p.header ++ ProcBodyVerify.oldInits p.header)
        { store := fun _ => none, factory := F }) tr (.terminal ρ₁)) :
    ∃ ent, EntryValuesOK F p ent ∧ ρ₁ = { store := procEntryStore p ent, factory := F } := by
  rcases stmts_append_doneE (EvalCommandE π) _ _ _ ρ₁ (.inl h) with
    ⟨_, hx⟩ | ⟨ρa, ta, tb, -, ha, hb⟩
  · exact absurd hx (inits_no_exit _ (fun s hs => by
      rw [paramInits_eq] at hs
      obtain ⟨⟨x, ty⟩, -, rfl⟩ := List.mem_map.1 hs
      exact ⟨_, _, _, _, rfl⟩))
  -- The snapshot declarations do not exit.
  replace hb := hb.resolve_right fun ⟨_, hb⟩ => by
    rw [oldInits_eq] at hb
    exact inits_no_exit _ (fun s hs => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hs
      exact ⟨_, _, _, _, rfl⟩) hb
  rw [paramInits_eq] at ha
  rw [oldInits_eq] at hb
  obtain ⟨hfa, -, hoa, hta⟩ := nondetInits_terminal _ ha
  obtain ⟨hfb, heb, hob, htb⟩ := oldInits_terminal _ (fun q hq => by
      have hqi : q ∈ p.header.inputs.toList := by
        simp only [Procedure.Header.getInoutParams, Core.getInoutParams, ListMap.toList] at hq
        exact (List.mem_filter.1 hq).1
      obtain ⟨w, hw, hwt⟩ := hta q (List.mem_append_left _ hqi)
      exact ⟨w, hw, by rw [hfa]; exact hwt.1⟩) hnd hdis hb
  have hf : ρ₁.factory = F := hfb.trans hfa
  -- The formals are bound to values of their types.
  have hdef : ∀ x ∈ procFormals p, ∃ v, ρ₁.store x.1 = some v ∧
      HasVal.valueOfTy (P := Expression) F v (Lambda.LTy.forAll [] x.2) := by
    intro x hx
    obtain ⟨v, hv, hvt⟩ := hta x (by
      unfold procFormals at hx
      unfold Procedure.Header.getOutputOnlyParams
      rcases List.mem_append.1 hx with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ h)
    exact ⟨v, heb _ _ hv, hvt⟩
  -- The entry values are the values the declarations bind the formals to.
  let ent : CoreIdent → SemValue :=
    fun x => (ρ₁.store x).getD (SemValue.ofBool F.model.tcInterp true)
  have hent : EntryValuesOK F p ent := by
    intro x hx
    obtain ⟨v, hv, hvt⟩ := hdef x hx
    have hs := ty_eq_of_valueOfTy hvt
    simp only [Lambda.LTy.forAll.injEq, true_and] at hs
    simp only [ent, hv, Option.getD_some]
    exact ⟨hvt.1, hs.symm⟩
  have hinout : ∀ g, g ∈ p.header.inputs.keys → p.header.outputs.keys.contains g = true →
      ∃ q ∈ p.header.getInoutParams.toList, q.1 = g := by
    intro g hg hgo
    rw [ListMap.keys_eq_map_fst] at hg
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hg
    exact ⟨q, List.mem_filter.2 ⟨hq, hgo⟩, rfl⟩
  -- After the declarations from the empty store, the store is the entry store of `ent`.
  have hst : ρ₁.store = procEntryStore p ent := by
    funext y
    cases hy : procEntryStore p ent y with
    | some w =>
      rcases procEntryStore_lookup' hwf hy with ⟨hx', rfl⟩ | ⟨g, hg, hgo, rfl, rfl⟩
      · obtain ⟨⟨y, t⟩, hyt, rfl⟩ := List.mem_map.1 hx'
        obtain ⟨v, hv, -⟩ := hdef (y, t) hyt
        simp [ent, hv]
      · obtain ⟨q, hq, rfl⟩ := hinout g hg hgo
        obtain ⟨b, hb', hbq⟩ := input_formal hg
        obtain ⟨v, hv, -⟩ := hdef b hb'
        rw [hbq] at hv
        rw [htb q hq, ← hob q.1 (fun h => by
          obtain ⟨q', hq', he⟩ := List.mem_map.1 h
          exact hdis q' hq' q hq he)]
        simp [ent, hv]
    | none =>
      by_cases hyo : y ∈ p.header.getInoutParams.toList.map (fun q => CoreIdent.mkOld q.1.name)
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hyo
        have hqi := (List.mem_filter.1 hq)
        have hg : q.1 ∈ p.header.inputs.keys := by
          rw [ListMap.keys_eq_map_fst]; exact List.mem_map_of_mem hqi.1
        rw [procEntryStore_old hwf hg hqi.2] at hy
        cases hy
      · rw [hob y hyo]
        by_cases hyf : y ∈ (p.header.inputs.toList ++ p.header.getOutputOnlyParams.toList).map
            (·.1)
        · rw [procEntryStore_formal hwf (by
            unfold procFormals
            unfold Procedure.Header.getOutputOnlyParams at hyf
            exact hyf)] at hy
          cases hy
        · rw [hoa y hyf]
  refine ⟨ent, hent, ?_⟩
  cases ρ₁
  simp only at hf hst
  rw [hf, hst]

/-- The metadata the tree writes for an obligation's check (`checkMd`) is the obligation's
    metadata followed by some entries. -/
private theorem checkMd_ext (o : Obl) : ∃ ext, checkMd o = o.md ++ ext := by
  unfold checkMd
  suffices h : ∀ (l : List (CoreIdent × CoreIdent)) (md : MetaData Expression), ∃ ext,
      l.foldl (fun md (x, s) => md.pushElem
        (.label s!"{Imperative.PassiveVCGen.varAtPrefix}{x.name}") (.msg s.name)) md =
        md ++ ext from
    h _ _
  intro l
  induction l with
  | nil => exact fun md => ⟨#[], by simp⟩
  | cons p l ih =>
    intro md
    obtain ⟨ext, hext⟩ := ih (md.pushElem
      (.label s!"{Imperative.PassiveVCGen.varAtPrefix}{p.1.name}") (.msg p.2.name))
    simp only [List.foldl_cons]
    rw [hext, MetaData.pushElem_eq_append, Array.append_assoc]
    exact ⟨_, rfl⟩

/-- An obligation of a node of a run's result is one of its obligations. -/
theorem mem_obligations_of_node {r : Result} {j : Nat} {n : Node} {o : Obl}
    (hj : r.nodes[j]? = some n) (ho : o ∈ n.obls.toList) : o ∈ r.obligations :=
  List.mem_flatMap.2 ⟨n, Array.mem_toList_iff.2 (Array.mem_of_getElem? hj), ho⟩

/-- A failure of `trace`, a trace over `F`, is matched in the tree `N` under `Mx`: whenever
    `trace` is events whose assumptions hold, read under `Mx`, then a check, some obligation on the
    way to some node of `N` matches the check, read under `Mx`, under some values of its symbols
    (`ObMatches`). -/
@[expose] def FailureMatched (F Mx : Expression.Factory) (N : Array Node)
    (trace : Trace Expression) : Prop :=
  ∀ evs0 ev, trace = evs0 ++ [ev] →
    Trace.AssumptionsHold Expression (BigStep.evalInterp (P := Expression)) ()
      (evs0.map (Event.mapFactory (swapFactory F Mx))) →
    (∀ a, Event.mapFactory (swapFactory F Mx) ev ≠ .assume a) →
    ∃ i, ∃ o ∈ chainObls N i, ∃ V, ObMatches Mx V o (Event.mapFactory (swapFactory F Mx) ev)

/-- **A matched failure has a reach of the obligation procedure claiming it, up to metadata.**
    For a factory `Mx` that evaluates as `F`, the tree `N` with its obligations' metadata extended
    by `mark` into `r'`, shaped without merged continuations and scoped for the names `D`, and a
    trace over `F` that claims a failure of `t` at a check of kind `k` (`WP.ClaimK`) and whose
    failure is matched in `N` under `Mx` (`FailureMatched`): the obligation procedure's body has a
    reach from the empty store over `Mx` claiming a failure of `t` with its metadata followed by
    some entries, at the check of one of `r'`'s obligations. -/
theorem claim_of_matched {F Mx : Expression.Factory} (hMx : SameEval F Mx)
    {N : Array Node}
    {r' : Result} {pn : String} {mark : String → MetaData Expression → MetaData Expression}
    (hr' : r'.nodes = N.map fun n =>
      { n with obls := n.obls.map fun o => { o with md := mark o.label o.md } })
    (hmark : ∀ l md, ∃ ext, mark l md = md ++ ext)
    {D : CoreIdent → Prop} [DecidablePred D]
    (hshape : TreeShaped r'.nodes)
    (hnocont : NoCont r'.nodes)
    (hscoped : ∀ Y, IsTreePoint r'.nodes Y → PtScoped D Y)
    (hcond : ∀ (i : Nat) (n : Node), r'.nodes[i]? = some n →
      ∀ o ∈ n.obls.toList, ∀ x ty, (x, ty) ∈ o.cond.freeVars → D x →
        x ∈ o.defs.filterMap Def.symName?)
    (hwfv : WellFormedSemanticEvalVar (P := Expression) Mx)
    {axioms : List PCEntry} {rest : List (List Statement)}
    {vars : List (CoreIdent × LMonoTy)}
    (hdecls : blockVarDecls pn ((axioms.map (fun (l, e, md) => Statement.assume l e md) ++
      r'.treeStmts) :: rest).flatten = vars.map PassiveVC.obVarDecl)
    (hdeclsOK : OblDeclsOK D Mx r' vars)
    (hax : ∀ a ∈ axioms, ∀ σ, Expression.eval Mx σ a.2.1 = some (HasBool.ttVal Mx))
    {trace : Trace Expression} (hfev : ∀ e ∈ trace, e.condition.factory = F)
    (hm : FailureMatched F Mx N trace)
    {k : Bool} {t : AssertId Expression} {e : Expression.Expr}
    (hclm : WP.ClaimK k t e trace) :
    ∃ (o' : Obl) (ext : MetaData Expression) (e' : Expression.Expr) (tr : Trace Expression),
      o' ∈ r'.obligations ∧
      BigStep.BReach Mx (oblProcBody pn r' axioms rest) (fun _ => none) tr ∧
      WP.ClaimK k { t with md := t.md ++ ext } e' tr := by
  obtain ⟨evs0, a0, rfl, hA, hf, -⟩ := hclm
  generalize hev0 : (if k then Event.cover a0 else Event.assert a0) = ev at hfev hm hf
  have hev : ∀ a, ev ≠ .assume a := by
    intro a h; subst h; cases k <;> simp at hev0
  have hφ := hMx.preserves
  have hevM : ∀ a, Event.mapFactory (swapFactory F Mx) ev ≠ .assume a := by
    intro a h
    cases ev with
    | assume a' => exact hev a' rfl
    | assert _ => cases h
    | cover _ => cases h
  -- The assumptions before the check hold, read under `Mx`.
  have hA' : Trace.AssumptionsHold Expression (BigStep.evalInterp (P := Expression)) ()
      (evs0.map (Event.mapFactory (swapFactory F Mx))) :=
    (Trace.AssumptionsHold.mapFactory_iff fun e _ =>
      (evalInterp_holds_mapFactory hφ e.condition).symm).1 hA
  obtain ⟨i, o, ho, V, hmo⟩ := hm evs0 ev rfl hA' hevM
  obtain ⟨j, n, hj, hon⟩ := mem_chainObls i o ho
  have hj' : r'.nodes[j]? = some { n with obls := n.obls.map fun o =>
      { o with md := mark o.label o.md } } := by
    rw [hr', Array.getElem?_map, hj]; rfl
  let o' : Obl := { o with md := mark o.label o.md }
  have ho' : o' ∈ ({ n with obls := n.obls.map fun o =>
      { o with md := mark o.label o.md } } : Node).obls.toList :=
    Array.mem_toList_iff.2 (Array.mem_map.2 ⟨o, Array.mem_toList_iff.1 hon, rfl⟩)
  have hfa : ev.condition.factory = F := hfev ev (by simp)
  obtain ⟨ext, hext⟩ := hmark o.label o.md
  obtain ⟨ext', hext'⟩ := checkMd_ext o'
  cases ev with
  | assume a => exact absurd rfl (hev a)
  | assert a =>
    obtain rfl : k = false := by cases k <;> simp_all
    obtain ⟨-, hk, hl, hmd, hpc, hdf, hso, hce⟩ := hmo
    obtain ⟨hfl, hfm, -, hfe⟩ := hf
    have hk' : o'.kind = .assert := hk
    obtain ⟨tr, hreach, hclaim⟩ := oblProc_check_run hshape hnocont hscoped hcond hwfv hdecls
      hdeclsOK hax j _ hj' o' ho' V hso hpc hdf (by
        rw [hk']
        show o.cond.denoteEval Mx V = some (HasBool.ffVal Mx)
        rw [hce]
        simp only [EventArg.mapFactory, show a.factory = F from hfa, swapFactory_self]
        rw [show a.factory = F from hfa] at hfe
        exact (hMx.eval _ _).symm.trans (hfe.trans (congrArg some hMx.ffVal)))
    refine ⟨o', ext ++ ext', o'.cond, tr, mem_obligations_of_node hj' ho', hreach, ?_⟩
    have hid : ({ t with md := t.md ++ (ext ++ ext') } : AssertId Expression) =
        ⟨o'.label, checkMd o'⟩ := by
      rw [hext']
      show _ = ({ label := o.label, md := mark o.label o.md ++ ext' } : AssertId Expression)
      rw [hext, hmd, hl, Array.append_assoc]
      cases t
      simp_all [EventArg.mapFactory]
    rw [hid]
    rwa [hk', show (OblKind.assert == OblKind.cover) = false from rfl] at hclaim
  | cover a =>
    obtain rfl : k = true := by cases k <;> simp_all
    obtain ⟨-, hk, hl, hmd, hpc, hdf, hso, hce⟩ := hmo
    obtain ⟨hfl, hfm, -, hfe⟩ := hf
    have hk' : o'.kind = .cover := hk
    obtain ⟨tr, hreach, hclaim⟩ := oblProc_check_run hshape hnocont hscoped hcond hwfv hdecls
      hdeclsOK hax j _ hj' o' ho' V hso hpc hdf (by
        rw [hk']
        show o.cond.denoteEval Mx V = some (HasBool.ttVal Mx)
        rw [hce]
        simp only [EventArg.mapFactory, show a.factory = F from hfa, swapFactory_self]
        rw [show a.factory = F from hfa] at hfe
        exact (hMx.eval _ _).symm.trans (hfe.trans (congrArg some hMx.ttVal)))
    refine ⟨o', ext ++ ext', o'.cond, tr, mem_obligations_of_node hj' ho', hreach, ?_⟩
    have hid : ({ t with md := t.md ++ (ext ++ ext') } : AssertId Expression) =
        ⟨o'.label, checkMd o'⟩ := by
      rw [hext']
      show _ = ({ label := o.label, md := mark o.label o.md ++ ext' } : AssertId Expression)
      rw [hext, hmd, hl, Array.append_assoc]
      cases t
      simp_all [EventArg.mapFactory]
    rw [hid]
    rwa [hk', show (OblKind.cover == OblKind.cover) = true from rfl] at hclaim

/-- **A failing check of a run of a procedure's wrapped body has a matching obligation.** For a
    procedure `p` with a structured body, typed as `PassiveVC.StructuredPre` asks, entry values
    `ent` of `F` of the formals' types and a factory `Mx` that evaluates as `F`: the events of a run
    of the procedure's entry configuration (`structuredEntryConfig`) are over `F`, and its failure
    is matched under `Mx` (`FailureMatched`) in the tree of the explorer's run over `Mx`. -/
private theorem structured_proc_matched {σ : Type} (cfg : ExploreCfg) (maxSteps runFuel : Nat)
    (p : Procedure) (cl : ExplorerClient σ) (start? : Option σ) (extraNames : List String)
    (tag : String) {body : List Statement} {opq : Bool}
    (hb : p.body = .structured body opq) {π : String → Option Procedure}
    (hwt : Statements.WellTyped (fun _ => none)
      (PassiveVC.typeOldSnapshots (PassiveVC.verifyStmts p body)))
    (hsnap : PassiveVC.typeOldSnapshots body = body)
    (hag : Block.allSubstmts stmtAnnGround (p.contractWrapped body) = true)
    (hwf : ProcFormalsOK p)
    {F : Expression.Factory} {ent : CoreIdent → SemValue}
    (hent : EntryValuesOK F p ent)
    {Mx : Expression.Factory} (hMx : SameEval F Mx)
    (hF : ExplorerFactoryOK Mx.factory) {free : Bool} (hfree : ProcNamesFree free p)
    (hops : Block.allSubstmts (stmtOpsOK Mx.factory) (p.contractWrapped body) = true)
    (hc : (exploreProcWith cfg maxSteps runFuel Mx.factory p cl start? extraNames tag
      (pol := .never) (procNamesFree := free)).result.completeness = .complete)
    {trace : Trace Expression} {c : Config Expression Command}
    (hrun : StepStmtStarE Expression (EvalCommandE π)
      (structuredEntryConfig F p body ent) trace c) :
    (∀ e ∈ trace, e.condition.factory = F) ∧ FailureMatched F Mx
      (exploreProcWith cfg maxSteps runFuel Mx.factory p cl start? extraNames tag
        (pol := .never) (procNamesFree := free)).result.nodes trace := by
  refine ⟨starE_events_factory (fac := fun ev => ev.condition.factory)
    (fun h => EvalCmdExtE.events_factory h) hrun, fun evs0 ev htr hA' hevM => ?_⟩
  subst htr
  have hφ := hMx.preserves
  have hrun2 := StepStmtStarE.mapFactory hφ (fun _ _ _ _ _ h => EvalCmdExtE.mapFactory hφ h) hrun
  rw [show (structuredEntryConfig F p body ent).mapFactory (swapFactory F Mx) =
      structuredEntryConfig Mx p body ent by
    simp [structuredEntryConfig, Config.mapFactory, Env.mapFactory],
    List.map_append, List.map_singleton] at hrun2
  exact structured_proc_failure_matched cfg maxSteps runFuel Mx p cl
    start? extraNames tag hb hwt hsnap hwf hF hfree
    (fun x hx => ⟨(hent x hx).1.trans hMx.tc, (hent x hx).2⟩)
    (wrapped_textOK hfree hb hag hops)
    hrun2 hc rfl hA' hevM

/-- **A failing check of a run of `verifyStmts` has a matching obligation.** As
    `structured_proc_matched`, for a run of the statements checking `p`'s body against its contract
    (`PassiveVC.verifyStmts`) from the empty store under the factory `F`, given distinct snapshot
    names, none a parameter's name: past the declarations, the store is the entry store of the
    values they bind the formals to. -/
private theorem verifyStmts_matched {σ : Type} (cfg : ExploreCfg) (maxSteps runFuel : Nat)
    (p : Procedure) (cl : ExplorerClient σ) (start? : Option σ) (extraNames : List String)
    (tag : String) {body : List Statement} {opq : Bool}
    (hb : p.body = .structured body opq) {π : String → Option Procedure}
    (hwt : Statements.WellTyped (fun _ => none)
      (PassiveVC.typeOldSnapshots (PassiveVC.verifyStmts p body)))
    (hsnap : PassiveVC.typeOldSnapshots body = body)
    (hag : Block.allSubstmts stmtAnnGround (p.contractWrapped body) = true)
    (hwf : ProcFormalsOK p)
    {F : Expression.Factory}
    (hnd : (p.header.getInoutParams.toList.map fun q => CoreIdent.mkOld q.1.name).Nodup)
    (hdis : ∀ q ∈ p.header.getInoutParams.toList, ∀ q' ∈ p.header.getInoutParams.toList,
      CoreIdent.mkOld q.1.name ≠ q'.1)
    {Mx : Expression.Factory} (hMx : SameEval F Mx)
    (hF : ExplorerFactoryOK Mx.factory) {free : Bool} (hfree : ProcNamesFree free p)
    (hops : Block.allSubstmts (stmtOpsOK Mx.factory) (p.contractWrapped body) = true)
    (hc : (exploreProcWith cfg maxSteps runFuel Mx.factory p cl start? extraNames tag
      (pol := .never) (procNamesFree := free)).result.completeness = .complete)
    {trace : Trace Expression} {c : Config Expression Command}
    (hrun : StepStmtStarE Expression (EvalCommandE π)
      (.stmts (PassiveVC.verifyStmts p body) { store := fun _ => none, factory := F }) trace c) :
    (∀ e ∈ trace, e.condition.factory = F) ∧ FailureMatched F Mx
      (exploreProcWith cfg maxSteps runFuel Mx.factory p cl start? extraNames tag
        (pol := .never) (procNamesFree := free)).result.nodes trace := by
  rcases verifyStmts_run hrun with hnil | ⟨ρ₁, h1, cw, hw⟩
  · subst hnil
    exact ⟨fun _ h => by simp at h, fun evs0 ev h => absurd h.symm (by simp)⟩
  obtain ⟨ent, hent, hρ₁⟩ := decls_entry hwf hnd hdis h1
  have hw2 : StepStmtStarE Expression (EvalCommandE π) (structuredEntryConfig F p body ent)
      trace cw := by
    unfold structuredEntryConfig
    rw [← hρ₁]; exact hw
  exact structured_proc_matched cfg maxSteps runFuel p cl start? extraNames tag hb hwt hsnap hag
    hwf hent hMx hF hfree hops hc hw2

/-- **A failing check of a run of `verifyStmts` has a reach of the obligation procedure claiming
    the same failure, up to metadata.** For a run of the statements checking `p`'s body against its
    contract (`PassiveVC.verifyStmts`) from the empty store under the factory `F`, with `p` as
    `verifyStmts_matched` asks, and the explorer's run over `Mx` with its obligations' metadata
    extended by `mark` into `r'`, whose tree is shaped without merged continuations and scoped for
    the names `D`: a run that claims a failure of `t` at a check of kind `k` (`WP.ClaimK`) has a
    reach of the obligation procedure's body from the empty store over `Mx` claiming a failure of
    `t` with its metadata followed by some entries, at the check of one of `r'`'s obligations. -/
theorem verifyStmts_claim {σ : Type} (cfg : ExploreCfg) (maxSteps runFuel : Nat)
    (p : Procedure) (cl : ExplorerClient σ) (start? : Option σ) (extraNames : List String)
    (tag : String) {body : List Statement} {opq : Bool}
    (hb : p.body = .structured body opq) {π : String → Option Procedure}
    (hwt : Statements.WellTyped (fun _ => none)
      (PassiveVC.typeOldSnapshots (PassiveVC.verifyStmts p body)))
    (hsnap : PassiveVC.typeOldSnapshots body = body)
    (hag : Block.allSubstmts stmtAnnGround (p.contractWrapped body) = true)
    (hwf : ProcFormalsOK p)
    {F : Expression.Factory}
    (hnd : (p.header.getInoutParams.toList.map fun q => CoreIdent.mkOld q.1.name).Nodup)
    (hdis : ∀ q ∈ p.header.getInoutParams.toList, ∀ q' ∈ p.header.getInoutParams.toList,
      CoreIdent.mkOld q.1.name ≠ q'.1)
    {Mx : Expression.Factory} (hMx : SameEval F Mx)
    (hF : ExplorerFactoryOK Mx.factory) {free : Bool} (hfree : ProcNamesFree free p)
    (hops : Block.allSubstmts (stmtOpsOK Mx.factory) (p.contractWrapped body) = true)
    (hc : (exploreProcWith cfg maxSteps runFuel Mx.factory p cl start? extraNames tag
      (pol := .never) (procNamesFree := free)).result.completeness = .complete)
    {r' : Result} {pn : String} {mark : String → MetaData Expression → MetaData Expression}
    (hr' : r'.nodes = (exploreProcWith cfg maxSteps runFuel Mx.factory p cl start?
      extraNames tag (pol := .never) (procNamesFree := free)).result.nodes.map fun n =>
        { n with obls := n.obls.map fun o => { o with md := mark o.label o.md } })
    (hmark : ∀ l md, ∃ ext, mark l md = md ++ ext)
    {D : CoreIdent → Prop} [DecidablePred D]
    (hshape : TreeShaped r'.nodes)
    (hnocont : NoCont r'.nodes)
    (hscoped : ∀ Y, IsTreePoint r'.nodes Y → PtScoped D Y)
    (hcond : ∀ (i : Nat) (n : Node), r'.nodes[i]? = some n →
      ∀ o ∈ n.obls.toList, ∀ x ty, (x, ty) ∈ o.cond.freeVars → D x →
        x ∈ o.defs.filterMap Def.symName?)
    (hwfv : WellFormedSemanticEvalVar (P := Expression) Mx)
    {axioms : List PCEntry} {rest : List (List Statement)}
    {vars : List (CoreIdent × LMonoTy)}
    (hdecls : blockVarDecls pn ((axioms.map (fun (l, e, md) => Statement.assume l e md) ++
      r'.treeStmts) :: rest).flatten = vars.map PassiveVC.obVarDecl)
    (hdeclsOK : OblDeclsOK D Mx r' vars)
    (hax : ∀ a ∈ axioms, ∀ σ, Expression.eval Mx σ a.2.1 = some (HasBool.ttVal Mx))
    {trace : Trace Expression} {c : Config Expression Command}
    (hrun : StepStmtStarE Expression (EvalCommandE π)
      (.stmts (PassiveVC.verifyStmts p body) { store := fun _ => none, factory := F }) trace c)
    {k : Bool} {t : AssertId Expression} {e : Expression.Expr}
    (hclm : WP.ClaimK k t e trace) :
    ∃ (o' : Obl) (ext : MetaData Expression) (e' : Expression.Expr) (tr : Trace Expression),
      o' ∈ r'.obligations ∧
      BigStep.BReach Mx (oblProcBody pn r' axioms rest) (fun _ => none) tr ∧
      WP.ClaimK k { t with md := t.md ++ ext } e' tr := by
  obtain ⟨hfev, hm⟩ := verifyStmts_matched cfg maxSteps runFuel p cl start? extraNames tag hb hwt
    hsnap hag hwf hnd hdis hMx hF hfree hops hc hrun
  exact claim_of_matched hMx hr' hmark hshape hnocont hscoped hcond hwfv hdecls hdeclsOK hax hfev
    hm hclm

end -- public section

end Core.SymExec
