/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.OblRun
public import Strata.Languages.Core.Verifier
public import Strata.Languages.Core.Analysis.DeductiveVerification
import all Strata.DL.Lambda.LTy
import all Strata.Languages.Core.PathExplorerProps
import Strata.Util.RelationsProps
import Strata.DL.Imperative.BigStep.SemProps
import Strata.Transform.Passive.SimulationProps
public import Strata.Transform.PassiveVCGenCoreProgramProps
import all Strata.Transform.PassiveVCGenCoreProgramProps

/-! # The obligation procedure of a procedure

The obligation procedure `toSymExecObligationProgram` builds for a procedure, for a run with
obligations (`oblProcBody`, as `obligationProcBody` writes it), declares the symbols its blocks
read (`blockVars`, as `PassiveVC.obVarDecl`s, when `obligationBlockVars` finds them; the phase
fails otherwise), then has its blocks as the branches of nested `if *`s (`nestBranches`), the
first being the axioms' `assume`s followed by the run's tree program. `oblProc_check_run`, in
the shape of the passive VC generator's `PassiveVC.reach_obligation`: when the declarations declare,
at their annotated types, the names the obligations mention outside the names the program defines
(`OblDeclsOK`) and the axioms hold, every obligation of the tree and every valuation making its path
condition and definitions true and its condition fail have a reach (`BigStep.BReach`) of the
procedure's body from the empty store claiming the failure of the obligation's check. The
declarations run as the passive VC generator's do (`PassiveVC.run_decls`), from a store that
`declStore_exists` gives, and then the axioms' `assume`s (`declsAxioms_run`); a run of the first
block is one of the nested `if *`s (`nestBranches_first`).
-/

namespace Core.SymExec

open Imperative Lambda

@[expose] public section

/-- The variables `obligationBlockVars` finds for `ss` in the procedure named `pn`, the ones the
    obligation procedure of the procedure declares; none when `obligationBlockVars` fails. -/
def blockVars (pn : String) (ss : List Statement) : List (CoreIdent × LMonoTy) :=
  match obligationBlockVars pn ss with
  | .ok vars => vars
  | .error _ => []

/-- The declarations of the variables `blockVars` finds for `ss` in the procedure named `pn`,
    each unconstrained at its type (`PassiveVC.obVarDecl`). -/
def blockVarDecls (pn : String) (ss : List Statement) : List Statement :=
  (blockVars pn ss).map PassiveVC.obVarDecl

/-- The declarations `vars` suit the tree of `r` over the factory `F` and the defined names `D`:
    distinct names outside `D`, covering every name outside `D` an obligation mentions, each at
    the type every occurrence of it in an obligation is annotated with, each type with a value
    in `F`'s model. -/
structure OblDeclsOK (D : CoreIdent → Prop) (F : Expression.Factory) (r : Result)
    (vars : List (CoreIdent × LMonoTy)) : Prop where
  nodup : (vars.map (·.1)).Nodup
  notD : ∀ p ∈ vars, ¬ D p.1
  covers : ∀ (i : Nat) (n : Node), r.nodes[i]? = some n → ∀ o ∈ n.obls.toList, ∀ x,
    ¬ D x → OblMentions o x → ∃ ty, (x, ty) ∈ vars
  typed : ∀ p ∈ vars, ∀ (i : Nat) (n : Node), r.nodes[i]? = some n → ∀ o ∈ n.obls.toList,
    ∀ s, OblOccurs o p.1 (some s) → s = p.2
  inhabited : ∀ p ∈ vars, ∃ v, HasVal.valueOfTy (P := Expression) F v (Lambda.LTy.forAll [] p.2)

/-- **In the nested `if *`s of `nestBranches`, a run can go into the first block**: a reach of
    the first block is one of the nested `if *`s, and so is a run of it to its end. -/
theorem nestBranches_first {F : Expression.Factory} {b : List Statement}
    {σ : SemanticStore Expression} {tr : List (Event Expression)} (rest : List (List Statement)) :
    (BigStep.BReach F b σ tr → BigStep.BReach F (nestBranches (b :: rest)) σ tr) ∧
      ∀ {σ'}, BigStep.BRun F b σ tr (.normal σ') →
        ∃ σ'', BigStep.BRun F (nestBranches (b :: rest)) σ tr (.normal σ'') := by
  cases rest with
  | nil => exact ⟨id, fun h => ⟨_, h⟩⟩
  | cons b' rest =>
    simp only [nestBranches]
    have : ∀ (l : List (List Statement)) (acc : List Statement),
        (BigStep.BReach F acc σ tr →
          BigStep.BReach F (l.foldl
              (fun acc block => [Imperative.Stmt.ite .nondet acc block .empty])
            acc) σ tr) ∧
        ∀ {σ'}, BigStep.BRun F acc σ tr (.normal σ') → ∃ σ'', BigStep.BRun F
          (l.foldl (fun acc block => [Imperative.Stmt.ite .nondet acc block .empty]) acc) σ tr
          (.normal σ'') := by
      intro l
      induction l with
      | nil => exact fun _ => ⟨id, fun h => ⟨_, h⟩⟩
      | cons blk l ih =>
        intro acc
        refine ⟨fun h => (ih _).1 (.here (.ite_nondet_true h)), fun h => ?_⟩
        have h1 := BigStep.BRun.cons_normal (rest := []) (BigStep.BRunS.ite_nondet_true
          (ess := blk) (md := .empty) h) .nil
        exact (ih _).2 (by simpa [BigStep.Outcome.proj] using h1)
    exact this (b' :: rest) b

/-- **A store for the declarations of distinct names of inhabited types**: one that gives each
    a value of its type, the `V` value of its name where that is one. -/
private theorem declStore_exists {F : Expression.Factory} (V : SemanticStore Expression)
    {vars : List (CoreIdent × LMonoTy)} (hnd : (vars.map (·.1)).Nodup)
    (hinh : ∀ p ∈ vars, ∃ v, HasVal.valueOfTy (P := Expression) F v (Lambda.LTy.forAll [] p.2)) :
    ∃ σ : SemanticStore Expression,
      (∀ p ∈ vars, ∃ v, σ p.1 = some v ∧
        HasVal.valueOfTy (P := Expression) F v (Lambda.LTy.forAll [] p.2)) ∧
      ∀ p ∈ vars, ∀ w, V p.1 = some w →
        HasVal.valueOfTy (P := Expression) F w (Lambda.LTy.forAll [] p.2) → σ p.1 = some w := by
  classical
  have huniq : ∀ p ∈ vars, ∀ q ∈ vars, p.1 = q.1 → p = q := by
    intro p hp q hq hpq
    induction vars with
    | nil => cases hp
    | cons x l ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.1 hp with rfl | hp' <;> rcases List.mem_cons.1 hq with rfl | hq'
      · rfl
      · exact absurd (hpq ▸ List.mem_map_of_mem hq') hnd.1
      · exact absurd (hpq.symm ▸ List.mem_map_of_mem hp') hnd.1
      · exact ih hnd.2 (fun p hp => hinh p (List.mem_cons_of_mem _ hp)) hp' hq'
  let σ : SemanticStore Expression := fun x =>
    if h : ∃ ty, (x, ty) ∈ vars then
      if hV : ∃ w, V x = some w ∧
          HasVal.valueOfTy (P := Expression) F w (Lambda.LTy.forAll [] h.choose) then V x
      else some (hinh (x, h.choose) h.choose_spec).choose
    else none
  have hσ : ∀ p (hp : p ∈ vars), σ p.1 = if ∃ w, V p.1 = some w ∧
      HasVal.valueOfTy (P := Expression) F w (Lambda.LTy.forAll [] p.2) then V p.1
      else some (hinh p hp).choose := by
    intro p hp
    have h : ∃ ty, (p.1, ty) ∈ vars := ⟨p.2, hp⟩
    have hc : h.choose = p.2 := (Prod.ext_iff.1 (huniq _ h.choose_spec p hp rfl)).2
    simp only [σ, h, ↓reduceDIte]
    split <;> split <;> simp_all
  refine ⟨σ, fun p hp => ?_, fun p hp w hw hwt => ?_⟩
  · rw [hσ p hp]
    split
    · rename_i hV
      obtain ⟨w, hw, hwt⟩ := hV
      exact ⟨w, hw, hwt⟩
    · exact ⟨_, rfl, (hinh p hp).choose_spec⟩
  · rw [hσ p hp]
    split
    · exact hw
    · rename_i hn
      exact absurd ⟨w, hw, hwt⟩ hn

/-- The body of the obligation procedure of the procedure named `pn` (`obligationProcBody`), for
    a run `r` with obligations under the axioms `axioms`, with the further blocks `rest` (those of
    the checks no path reached):
    the declarations of the names the blocks read and do not define (`blockVars`), then the
    blocks as nested `if *`s, the first being the axioms' `assume`s and the tree program. -/
def oblProcBody (pn : String) (r : Result) (axioms : List PCEntry)
    (rest : List (List Statement)) : List Statement :=
  let bs := (axioms.map (fun (l, e, md) => Statement.assume l e md) ++ r.treeStmts) :: rest
  obligationProcBody (blockVars pn bs.flatten) bs

/-- `oblProcBody` as the declarations `blockVarDecls` of its blocks, then its blocks as nested
    `if *`s. -/
theorem oblProcBody_eq (pn : String) (r : Result) (axioms : List PCEntry)
    (rest : List (List Statement)) :
    oblProcBody pn r axioms rest =
      blockVarDecls pn ((axioms.map (fun (l, e, md) => Statement.assume l e md) ++ r.treeStmts) ::
        rest).flatten ++
      nestBranches ((axioms.map (fun (l, e, md) => Statement.assume l e md) ++ r.treeStmts) ::
        rest) := rfl

/-- **The leading declarations and the axioms' `assume`s of an obligation procedure run** from
    the empty store, under a factory with a well-formed evaluator of variables: for declarations
    `vars` with distinct names at inhabited types and any valuation `V`, the declarations
    (`PassiveVC.obVarDecl`) run to a store `σ1` that binds only the declared names, each to a
    value of its type, `V`'s value where that has the type; the axioms' `assume`s then run in
    `σ1`, leave it unchanged and emit one assumption per axiom. -/
theorem declsAxioms_run {F : Expression.Factory}
    (hwf : WellFormedSemanticEvalVar (P := Expression) F) (V : SemanticStore Expression)
    {vars : List (CoreIdent × LMonoTy)} (hnd : (vars.map (·.1)).Nodup)
    (hinh : ∀ p ∈ vars, ∃ v, HasVal.valueOfTy (P := Expression) F v (Lambda.LTy.forAll [] p.2))
    (axioms : List PCEntry) :
    ∃ σ1 : SemanticStore Expression,
      BigStep.BRun F (vars.map PassiveVC.obVarDecl) (fun _ => none) [] (.normal σ1) ∧
      (∀ y, y ∉ vars.map (·.1) → σ1 y = none) ∧
      (∀ p ∈ vars, ∃ v, σ1 p.1 = some v ∧
        HasVal.valueOfTy (P := Expression) F v (Lambda.LTy.forAll [] p.2)) ∧
      (∀ p ∈ vars, ∀ w, V p.1 = some w →
        HasVal.valueOfTy (P := Expression) F w (Lambda.LTy.forAll [] p.2) → σ1 p.1 = some w) ∧
      BigStep.BRun F (axioms.map (fun (l, e, md) => Statement.assume l e md)) σ1
        (axioms.map fun (l, e, md) => Event.assume
          { factory := F, store := σ1, label := l, expr := e, metadata := md }) (.normal σ1) := by
  obtain ⟨σ, htv, hset⟩ := declStore_exists (F := F) V hnd hinh
  have hD := PassiveVC.run_decls hwf vars [] hnd (fun _ _ h => nomatch h) htv
  rw [show PassiveVC.rstr σ [] = fun _ => none from funext fun y => by simp [PassiveVC.rstr],
    List.nil_append] at hD
  have haxs : axioms.map (fun (l, e, md) => Statement.assume l e md) =
      (axioms.map fun (l, e, md) => CmdExt.cmd (Cmd.assume l e md)).map Stmt.cmd := by
    simp only [List.map_map]; rfl
  refine ⟨PassiveVC.rstr σ (vars.map (·.1)), hD, fun y hy => by simp [PassiveVC.rstr, hy],
    fun p hp => ?_, fun p hp w hw hwt => ?_, by rw [haxs]; exact assumes_run axioms⟩
  · have hpv : p.1 ∈ vars.map (·.1) := List.mem_map_of_mem hp
    simpa [PassiveVC.rstr, hpv] using htv p hp
  · have hpv : p.1 ∈ vars.map (·.1) := List.mem_map_of_mem hp
    simpa [PassiveVC.rstr, hpv] using hset p hp w hw hwt

/-- An occurrence of a name an obligation mentions, in a term a valuation gives values at sorts,
    has the valuation's value of the name, at the occurrence's annotated sort. -/
private theorem mentions_sorted {F : Expression.Factory} {V : SemanticStore Expression} {o : Obl}
    (hs : OblSorted F V o) {x : CoreIdent} (hm : OblMentions o x) :
    ∃ s w, OblOccurs o x (some s) ∧ V x = some w ∧ w.tc = F.model.tcInterp ∧
      w.sort.toMonoTy = s := by
  obtain ⟨ty, hocc⟩ := hm
  obtain ⟨s, w, rfl, hw, htc, hsort⟩ : ∃ s w, ty = some s ∧ V x = some w ∧
      w.tc = F.model.tcInterp ∧ w.sort.toMonoTy = s := by
    rcases hocc with hx | ⟨p, hp, hx⟩ | ⟨d, hd, hx⟩
    · exact hs.1 x ty hx
    · exact hs.2.1 p hp x ty hx
    · exact (hs.2.2 d hd).2 x ty hx
  exact ⟨s, w, hocc, hw, htc, hsort⟩

/-- **The obligation procedure's body reaches a failure of each obligation's check** (in the
    shape of `PassiveVC.reach_obligation`). When the tree is shaped (`TreeShaped`) without
    continuations, its points are scoped by `D` (`PtScoped`), each obligation's free names in `D`
    are defined on its way, the leading declarations declare the names in `vars` the obligations
    need (`OblDeclsOK`), and the axioms hold under `F`: every obligation of the tree and every
    valuation that gives its data values at their sorts, makes its path condition and
    definitions true and makes its condition fail has a reach of the obligation procedure's body
    from the empty store claiming a failure of the obligation's check, with its label and the
    metadata the tree writes (`checkMd`). -/
theorem oblProc_check_run {D : CoreIdent → Prop} [DecidablePred D] {r : Result} {pn : String}
    {F : Expression.Factory} (hs : TreeShaped r.nodes)
    (hnc : NoCont r.nodes)
    (hscoped : ∀ Y, IsTreePoint r.nodes Y → PtScoped D Y)
    (hcond : ∀ (i : Nat) (n : Node), r.nodes[i]? = some n → ∀ o ∈ n.obls.toList,
      ∀ x ty, (x, ty) ∈ o.cond.freeVars → D x → x ∈ o.defs.filterMap Def.symName?)
    (hwf : WellFormedSemanticEvalVar (P := Expression) F)
    {axioms : List PCEntry} {rest : List (List Statement)}
    {vars : List (CoreIdent × LMonoTy)}
    (hdecls : blockVarDecls pn
      ((axioms.map (fun (l, e, md) => Statement.assume l e md) ++ r.treeStmts) :: rest).flatten =
        vars.map PassiveVC.obVarDecl)
    (hok : OblDeclsOK D F r vars)
    (hax : ∀ a ∈ axioms, ∀ σ, Expression.eval F σ a.2.1 = some (HasBool.ttVal F)) :
    ∀ (i : Nat) (n : Node), r.nodes[i]? = some n → ∀ o ∈ n.obls.toList,
      ∀ V : SemanticStore Expression, OblSorted F V o → PCTrue F V o.pc → DefsTrue F V o.defs →
      o.cond.denoteEval F V =
        some (if o.kind == .cover then HasBool.ttVal F else HasBool.ffVal F) →
      ∃ tr, BigStep.BReach F (oblProcBody pn r axioms rest) (fun _ => none) tr ∧
        WP.ClaimK (o.kind == .cover) ⟨o.label, checkMd o⟩ o.cond tr := by
  intro i n hn o ho V hsorted hpc hdefs hfail
  obtain ⟨σ1, hD, hnone, -, hset, hra⟩ := declsAxioms_run hwf V hok.nodup hok.inhabited axioms
  obtain ⟨tr, hreach, hclaim⟩ := oblCheck_run hs hnc hscoped hcond hwf (σ0 := σ1)
    (fun x hx => hnone x fun h => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      exact hok.notD p hp hx)
    i n hn o ho V hsorted hpc hdefs (fun x hx hm => by
      obtain ⟨ty, hxty⟩ := hok.covers i n hn o ho x hx hm
      obtain ⟨s, w, hocc, hw, htc, hsort⟩ := mentions_sorted hsorted hm
      have hst : s = ty := hok.typed (x, ty) hxty i n hn o ho s hocc
      subst hst
      rw [hset (x, s) hxty w hw ⟨htc, by simp [Lambda.LTy.toMonoType?, hsort]⟩, hw]) hfail
  have hA : Trace.AssumptionsHold Expression (BigStep.evalInterp (P := Expression)) ()
      (axioms.map fun (l, e, md) => Event.assume
        { factory := F, store := σ1, label := l, expr := e, metadata := md }) := by
    intro a ha
    obtain ⟨⟨l, e⟩, hle, hev⟩ := List.mem_map.1 ha
    simp only [Event.assume.injEq] at hev
    subst hev
    exact hax (l, e) hle σ1
  refine ⟨[] ++ (_ ++ tr), ?_, by simpa using WP.claimK_prepend hA hclaim⟩
  rw [oblProcBody_eq, hdecls]
  refine BigStep.breach_append_run hD ((nestBranches_first rest).1 ?_)
  exact BigStep.breach_append_run hra hreach

end -- public section

end Core.SymExec
