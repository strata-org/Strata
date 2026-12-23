/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeTraces
import all Strata.DL.Lambda.FactoryProps
import all Strata.Languages.Core.Program
import all Strata.Languages.Core.Procedure
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.Transform.SeqTotalize
import all Strata.DL.Lambda.LExprWF
import all Strata.Languages.Core.Statement
import all Strata.DL.Imperative.Cmd
import Strata.Languages.Core.StatementProps
import Strata.Languages.Core.ProcedureProps
import Strata.Languages.Core.ProgramFactProps
import Strata.DL.Lambda.LTyUnify
import Strata.DL.Imperative.StmtProps
import Strata.Util.ListMapProps
import all Strata.Languages.Core.Logic.ContractToHoareTriple
import all Strata.Languages.Core.Analysis.ProcedureCorrectness
import all Strata.Languages.Core.Analysis.DeductiveVerification
import all Strata.Languages.Core.DeclFormulas
import Strata.DL.Imperative.Logic.TraceRelationsProps
import all Strata.Util.ListMap

/-! # `seqTotalize` carries specifications back

The totalized program has the declarations of the program, each totalized (`totDecl`), with the
same kinds, names and procedure headers, so it finds under each name the totalization of the
procedure the program finds, after the totalizations of the declarations before it
(`findProc_tot`, `declsBefore_tot`). Over a state ready for totalization (`TotReady`: the state's
factory has the sequence built-ins and annotates the checked sequence operations of its
functions, the program's expressions annotate theirs, the bodies are call-free and not CFGs, and
the contracts of every instance are typed), the runtime factory of the totalized declarations is
a rewrite of the program's in every model over it (`runtimeFactory_reframesAt`), and each run of
the program corresponds, event by event, to a run of the totalized program. So a contract or a
lemma valid in the totalized program is valid in the program.

## Key definitions

`TotReady`, `ProcTot`, `AxFold`.

## Key theorems

- `findProc_tot`, `declsBefore_tot`: procedure lookup and the declarations before a procedure
  in the totalized program.
- `tot_procSpec`: each procedure's contract is carried back.
- `tot_declsSpec`: the declarations entry's specification is carried back.
- `tot_routesSpecs`: specifications are carried back along `idRoute`, keeping every lemma.
- `findProc_mem`, `axiomsBefore_eq`: a procedure a program finds is one of its declarations,
  and the axioms before a procedure are `AxFold` over the declarations before it.
-/

public section

namespace Core.SeqTotalize

open Core Imperative Lambda Core.Specification.Analysis Core.Specification.Analysis.WPPipeline

/-! ## The totalized program -/

/-- Totalization keeps the header of a procedure. -/
theorem totProc_header (q : Procedure) : (totProc q).header = q.header := by
  unfold totProc
  dsimp only
  split <;> rfl

/-- Totalization keeps the kind and the name of a declaration. -/
theorem totDecl_kind_name (d : Decl) : (totDecl d).kind = d.kind ∧ (totDecl d).name = d.name := by
  rcases d with _ | _ | _ | _ | ⟨q, _⟩ | _ | ⟨_ | _, _⟩ <;>
    simp [totDecl, Decl.kind, Decl.name, totProc_header, totFn]

/-- The procedure search over totalized declarations finds the totalization of what the search
    over the declarations finds. -/
private theorem find_go_tot (x : Expression.Ident) :
    ∀ ds : List Decl, Program.find?.go .proc x (ds.map totDecl) =
      (Program.find?.go .proc x ds).map totDecl
  | [] => rfl
  | d :: ds => by
    simp only [List.map_cons, Program.find?.go, (totDecl_kind_name d).1, (totDecl_kind_name d).2]
    split
    · rfl
    · exact find_go_tot x ds

/-- **The totalized program finds, under each name, the totalization of the procedure the
    program finds.** -/
theorem findProc_tot (p : Program) (n : String) :
    ({ p with decls := p.decls.map totDecl } : Program).findProcByString? n =
      (p.findProcByString? n).map totProc := by
  simp only [Program.findProcByString?, Program.find?, find_go_tot]
  cases Program.find?.go .proc ⟨n, ()⟩ p.decls with
  | none => rfl
  | some d => cases d <;> rfl

/-- A procedure the search finds under the name `x` is a declaration of the list. -/
private theorem find_go_mem (x : Expression.Ident) :
    ∀ {ds : List Decl} {d : Decl}, Program.find?.go .proc x ds = some d → d ∈ ds
  | [], _, h => by simp [Program.find?.go] at h
  | d :: ds, d', h => by
    simp only [Program.find?.go] at h
    split at h
    · cases h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (find_go_mem x h)

/-- A procedure a program finds under a name is one of its declarations. -/
theorem findProc_mem {p : Program} {n : String} {q : Procedure}
    (h : p.findProcByString? n = some q) : ∃ md, Decl.proc q md ∈ p.decls := by
  simp only [Program.findProcByString?, Program.find?] at h
  obtain ⟨d, hd, hq⟩ := Option.bind_eq_some_iff.1 h
  have hm := find_go_mem _ hd
  cases d <;> simp only [Decl.getProc?, Option.some.injEq, reduceCtorEq] at hq
  subst hq
  exact ⟨_, hm⟩

/-- **The declarations before a procedure of the totalized program are the totalizations of
    those before it in the program.** -/
theorem declsBefore_tot (p : Program) (n : String) :
    ({ p with decls := p.decls.map totDecl } : Program).declsBeforeProcedure n =
      (p.declsBeforeProcedure n).map totDecl := by
  simp only [Program.declsBeforeProcedure, List.takeWhile_map]
  congr 2
  funext d
  cases d <;> simp [totDecl, totProc_header]

/-! ## The runtime factories -/

section Runtime

variable {tc : TyConstrInterp} {op : OpInterp tc}

/-- Rewritten definitions keep names. -/
private theorem reframesAt_name :
    ∀ g g' : LFunc CoreLParams, g.ReframesAt tc op g' → g'.name.name = g.name.name :=
  fun _ _ r => r.name

/-- A program function whose body and axioms annotate the checked operations is rewritten by
    totalization, in an interpretation identifying them with their twins. -/
private theorem toLFunc_totFn (hag : SeqAgree tc op) (f : Function)
    (ha : ∀ e ∈ f.exprs, CheckedAnn e) : f.toLFunc.ReframesAt tc op (totFn f).toLFunc :=
  totFn_reframesAt hag f.toLFunc
    (fun b hb => ha b (by simp [Strata.DL.Util.Func.exprs, LFuncDefined.toLFunc] at hb ⊢; simp [hb]))
    (fun ax hax => ha ax (by simp [Strata.DL.Util.Func.exprs, LFuncDefined.toLFunc] at hax ⊢; simp [hax]))

/-- **Adding a declaration and its totalization to factories related function by function keeps
    them related**, when the declaration's functions annotate the checked operations. -/
private theorem addToRuntimeFactory_tot (hag : SeqAgree tc op) {F F' : Lambda.Factory CoreLParams}
    {d : Decl} (hd : d.kind ≠ .proc → ∀ e ∈ d.ownExprs, CheckedAnn e)
    (h : List.Rel₂ (LFuncG.ReframesAt (T := CoreLParams) tc op) F.toArray.toList F'.toArray.toList) :
    List.Rel₂ (LFuncG.ReframesAt (T := CoreLParams) tc op) (d.addToRuntimeFactory F).toArray.toList
      ((totDecl d).addToRuntimeFactory F').toArray.toList := by
  cases d with
  | type t md =>
    cases t with
    | data block =>
      simp only [totDecl, Decl.addToRuntimeFactory]
      split
      · simp only [FactoryG.append, ← Array.foldl_toList]
        exact FactoryG.forall₂_foldl_pushIfNew reframesAt_name (LFuncG.ReframesAt.refl (T := CoreLParams) tc op) _ h
      · exact h
    | _ => exact h
  | func f md =>
    exact FactoryG.forall₂_pushIfNew reframesAt_name h
      (toLFunc_totFn hag f (hd (by simp [Decl.kind])))
  | recFuncBlock fs md =>
    simp only [totDecl, Decl.addToRuntimeFactory, Decl.addFunctionsToFactory]
    have hfs : ∀ f ∈ fs, ∀ e ∈ f.exprs, CheckedAnn e := fun f hf e he =>
      hd (by simp [Decl.kind]) e (by simp only [Decl.ownExprs, List.mem_flatMap]; exact ⟨f, hf, he⟩)
    clear hd
    induction fs generalizing F F' with
    | nil => exact h
    | cons f fs ih =>
      simp only [List.foldl_cons, List.map_cons]
      exact ih (FactoryG.forall₂_pushIfNew reframesAt_name h
        (toLFunc_totFn hag f (hfs f List.mem_cons_self)))
        (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
  | _ => exact h

/-- **The factory a list of declarations gives, and that its totalization gives, are related
    function by function**, from related factories, when the declarations' functions annotate
    the checked operations. -/
private theorem runtimeFactoryOf_tot (hag : SeqAgree tc op) {F F' : Lambda.Factory CoreLParams} :
    ∀ {ds : List Decl}, (∀ d ∈ ds, d.kind ≠ .proc → ∀ e ∈ d.ownExprs, CheckedAnn e) →
    List.Rel₂ (LFuncG.ReframesAt (T := CoreLParams) tc op) F.toArray.toList F'.toArray.toList →
    List.Rel₂ (LFuncG.ReframesAt (T := CoreLParams) tc op) (runtimeFactoryOf F ds).toArray.toList
      (runtimeFactoryOf F' (ds.map totDecl)).toArray.toList
  | [], _, h => h
  | d :: ds, hds, h => by
    simp only [runtimeFactoryOf, List.foldl_cons, List.map_cons] at *
    exact runtimeFactoryOf_tot hag (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd'))
      (addToRuntimeFactory_tot hag (hds d List.mem_cons_self) h)

/-- **The state's factory and its totalization are related function by function**, when every
    function that is not a Core built-in annotates the checked operations. -/
private theorem totalizeFactory_rel (hag : SeqAgree tc op) (F : Lambda.Factory CoreLParams)
    (hF : ∀ f ∈ F.toArray, f.name.name ∉ Core.Factory →
      (∀ b, f.body = some b → CheckedAnn b) ∧ ∀ ax ∈ f.axioms, CheckedAnn ax) :
    List.Rel₂ (LFuncG.ReframesAt (T := CoreLParams) tc op) F.toArray.toList (totalizeFactory F).toArray.toList := by
  rw [totalizeFactory_toArray, Array.toList_map]
  have key : ∀ l : List (LFunc CoreLParams), (∀ f ∈ l, f ∈ F.toArray) →
      List.Rel₂ (LFuncG.ReframesAt (T := CoreLParams) tc op) l (l.map totLF) := by
    intro l hl
    induction l with
    | nil => exact .nil
    | cons f l ih =>
      exact .cons (totLF_reframesAt hag f (hF f (hl f List.mem_cons_self)))
        (ih fun g hg => hl g (List.mem_cons_of_mem _ hg))
  exact key _ fun f hf => Array.mem_toList_iff.1 hf

/-- A program function is a rewrite of its totalization, the converse of `toLFunc_totFn`. -/
private theorem toLFunc_totFn_rev (hag : SeqAgree tc op) (f : Function)
    (ha : ∀ e ∈ f.exprs, CheckedAnn e) : (totFn f).toLFunc.ReframesAt tc op f.toLFunc :=
  totFn_reframesAt_rev hag f.toLFunc
    (fun b hb => ha b (by
      simp [Strata.DL.Util.Func.exprs, LFuncDefined.toLFunc] at hb ⊢; simp [hb]))
    (fun ax hax => ha ax (by
      simp [Strata.DL.Util.Func.exprs, LFuncDefined.toLFunc] at hax ⊢; simp [hax]))

/-- The converse of `addToRuntimeFactory_tot`: adding the totalization of a declaration and the
    declaration to related factories keeps them related. -/
private theorem addToRuntimeFactory_tot_rev (hag : SeqAgree tc op)
    {F F' : Lambda.Factory CoreLParams} {d : Decl}
    (hd : d.kind ≠ .proc → ∀ e ∈ d.ownExprs, CheckedAnn e)
    (h : List.Rel₂ (LFuncG.ReframesAt (T := CoreLParams) tc op) F'.toArray.toList
      F.toArray.toList) :
    List.Rel₂ (LFuncG.ReframesAt (T := CoreLParams) tc op)
      ((totDecl d).addToRuntimeFactory F').toArray.toList
      (d.addToRuntimeFactory F).toArray.toList := by
  cases d with
  | type t md =>
    cases t with
    | data block =>
      simp only [totDecl, Decl.addToRuntimeFactory]
      split
      · simp only [FactoryG.append, ← Array.foldl_toList]
        exact FactoryG.forall₂_foldl_pushIfNew reframesAt_name
          (LFuncG.ReframesAt.refl (T := CoreLParams) tc op) _ h
      · exact h
    | _ => exact h
  | func f md =>
    exact FactoryG.forall₂_pushIfNew reframesAt_name h
      (toLFunc_totFn_rev hag f (hd (by simp [Decl.kind])))
  | recFuncBlock fs md =>
    simp only [totDecl, Decl.addToRuntimeFactory, Decl.addFunctionsToFactory]
    have hfs : ∀ f ∈ fs, ∀ e ∈ f.exprs, CheckedAnn e := fun f hf e he =>
      hd (by simp [Decl.kind]) e
        (by simp only [Decl.ownExprs, List.mem_flatMap]; exact ⟨f, hf, he⟩)
    clear hd
    induction fs generalizing F F' with
    | nil => exact h
    | cons f fs ih =>
      simp only [List.foldl_cons, List.map_cons]
      exact ih (FactoryG.forall₂_pushIfNew reframesAt_name h
        (toLFunc_totFn_rev hag f (hfs f List.mem_cons_self)))
        (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
  | _ => exact h

/-- **The factory the totalization of a list of declarations gives, and that the list gives, are
    related function by function**, the converse of `runtimeFactoryOf_tot`. -/
theorem runtimeFactoryOf_tot_rev (hag : SeqAgree tc op) {F F' : Lambda.Factory CoreLParams} :
    ∀ {ds : List Decl}, (∀ d ∈ ds, d.kind ≠ .proc → ∀ e ∈ d.ownExprs, CheckedAnn e) →
    List.Rel₂ (LFuncG.ReframesAt (T := CoreLParams) tc op) F'.toArray.toList F.toArray.toList →
    List.Rel₂ (LFuncG.ReframesAt (T := CoreLParams) tc op)
      (runtimeFactoryOf F' (ds.map totDecl)).toArray.toList (runtimeFactoryOf F ds).toArray.toList
  | [], _, h => h
  | d :: ds, hds, h => by
    simp only [runtimeFactoryOf, List.foldl_cons, List.map_cons] at *
    exact runtimeFactoryOf_tot_rev hag (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd'))
      (addToRuntimeFactory_tot_rev hag (hds d List.mem_cons_self) h)

/-- **The totalization of the state's factory and the factory are related function by
    function**, the converse of `totalizeFactory_rel`. -/
theorem totalizeFactory_rel_rev (hag : SeqAgree tc op) (F : Lambda.Factory CoreLParams)
    (hF : ∀ f ∈ F.toArray, f.name.name ∉ Core.Factory →
      (∀ b, f.body = some b → CheckedAnn b) ∧ ∀ ax ∈ f.axioms, CheckedAnn ax) :
    List.Rel₂ (LFuncG.ReframesAt (T := CoreLParams) tc op) (totalizeFactory F).toArray.toList
      F.toArray.toList := by
  rw [totalizeFactory_toArray, Array.toList_map]
  have key : ∀ l : List (LFunc CoreLParams), (∀ f ∈ l, f ∈ F.toArray) →
      List.Rel₂ (LFuncG.ReframesAt (T := CoreLParams) tc op) (l.map totLF) l := by
    intro l hl
    induction l with
    | nil => exact .nil
    | cons f l ih =>
      exact .cons (totLF_reframesAt_rev hag f (hF f (hl f List.mem_cons_self)))
        (ih fun g hg => hl g (List.mem_cons_of_mem _ hg))
  exact key _ fun f hf => Array.mem_toList_iff.1 hf

end Runtime

/-- **The runtime factory keeps the checked sequence operations of its base.** -/
theorem seqBuiltins_runtimeFactoryOf {F : Lambda.Factory CoreLParams} (hF : SeqBuiltins F)
    (ds : List Decl) : SeqBuiltins (runtimeFactoryOf F ds) := by
  have he := runtimeFactoryOf_extends F ds
  exact ⟨he _ _ hF.1, he _ _ hF.2.1, he _ _ hF.2.2.1, he _ _ hF.2.2.2⟩

/-! ## Instances of procedures -/

/-- `tot` commutes with mapping the type annotations. -/
theorem mapExprTys_tot (f : LMonoTy → LMonoTy) (e : Expression.Expr) :
    mapExprTys f (tot e) = tot (mapExprTys f e) := by
  induction e with
  | op m o ty =>
    simp only [tot, mapExprTys, LExpr.replaceUserProvidedType]
    split <;> simp
  | _ => simp_all [tot, mapExprTys]

/-- An instance of a checked operation's signature stays one under a type substitution. -/
private theorem sigOK_subst (S : Subst) {n : String} {τ : LMonoTy} (hn : ∃ t, twin? n = some t)
    (h : SigOK n τ) : SigOK n (LMonoTy.subst S τ) := by
  obtain ⟨t, ht⟩ := hn
  unfold twin? at ht
  split at ht <;> cases ht <;> obtain ⟨a, rfl⟩ := h <;>
    exact ⟨LMonoTy.subst S a, by
      simp [LMonoTy.arrow, LMonoTy.int, LMonoTy.subst_tcons, LMonoTys.subst_eq_map]⟩

/-- **A type substitution keeps the checked operations annotated.** -/
private theorem checkedAnn_mapExprTys (S : Subst) {e : Expression.Expr} (h : CheckedAnn e) :
    CheckedAnn (mapExprTys (LMonoTy.subst S) e) := by
  induction e with
  | op m o ty =>
    simp only [mapExprTys, LExpr.replaceUserProvidedType]
    intro t ht
    obtain ⟨τ, rfl, hs⟩ := h t ht
    exact ⟨_, rfl, sigOK_subst S ⟨t, ht⟩ hs⟩
  | _ => simp_all [CheckedAnn, mapExprTys]

/-- A command and its counterpart stay related under a type substitution. -/
private theorem CmdTot.mapTys (S : Subst) {c c' : Command} (h : CmdTot c c') :
    CmdTot (mapCmdTys (LMonoTy.subst S) c) (mapCmdTys (LMonoTy.subst S) c') := by
  cases h with
  | initDet ha =>
    simp only [mapCmdTys, mapCmdWith, ExprOrNondet.map, mapExprTys_tot]
    exact .initDet (checkedAnn_mapExprTys S ha)
  | setDet ha =>
    simp only [mapCmdTys, mapCmdWith, ExprOrNondet.map, mapExprTys_tot]
    exact .setDet (checkedAnn_mapExprTys S ha)
  | assert ha =>
    simp only [mapCmdTys, mapCmdWith, mapExprTys_tot]
    exact .assert (checkedAnn_mapExprTys S ha)
  | check ha =>
    simp only [mapCmdTys, mapCmdWith, mapExprTys_tot]
    exact .check (checkedAnn_mapExprTys S ha)
  | assume ha =>
    simp only [mapCmdTys, mapCmdWith, mapExprTys_tot]
    exact .assume (checkedAnn_mapExprTys S ha)
  | cover ha =>
    simp only [mapCmdTys, mapCmdWith, mapExprTys_tot]
    exact .cover (checkedAnn_mapExprTys S ha)
  | initNondet =>
    simp only [mapCmdTys, mapCmdWith, ExprOrNondet.map]
    exact .initNondet
  | setNondet =>
    simp only [mapCmdTys, mapCmdWith, ExprOrNondet.map]
    exact .setNondet

mutual
/-- **A statement and its counterpart stay related under a type substitution.** -/
theorem StmtTot.mapTys (S : Subst) : ∀ {s s' : Statement}, StmtTot s s' →
    StmtTot (mapStmtTys (LMonoTy.subst S) s) (mapStmtTys (LMonoTy.subst S) s')
  | _, _, .cmd h => by
    rw [mapStmtTys_cmd, mapStmtTys_cmd]
    exact .cmd (h.mapTys S)
  | _, _, .block h => by
    rw [mapStmtTys_block, mapStmtTys_block]
    exact .block (BlockTot.mapTys S h)
  | _, _, .iteDet ha ht he => by
    rw [mapStmtTys_ite, mapStmtTys_ite]
    simp only [ExprOrNondet.map, mapExprTys_tot]
    exact .iteDet (checkedAnn_mapExprTys S ha) (BlockTot.mapTys S ht) (BlockTot.mapTys S he)
  | _, _, .iteNondet ht he => by
    rw [mapStmtTys_ite, mapStmtTys_ite]
    exact .iteNondet (BlockTot.mapTys S ht) (BlockTot.mapTys S he)
  | _, _, .loopDet (m := m) (inv := inv) ha hb => by
    rw [mapStmtTys_loop, mapStmtTys_loop]
    have hm : (m.map tot).map (mapExprTys (LMonoTy.subst S) ·) =
        (m.map (mapExprTys (LMonoTy.subst S) ·)).map tot := by
      cases m <;> simp [mapExprTys_tot]
    have hi : (inv.map fun (l, e) => (l, tot e)).map
          (fun (l, e) => (l, mapExprTys (LMonoTy.subst S) e)) =
        (inv.map fun (l, e) => (l, mapExprTys (LMonoTy.subst S) e)).map
          (fun (l, e) => (l, tot e)) := by
      simp [mapExprTys_tot]
    simp only [ExprOrNondet.map, mapExprTys_tot, hm, hi]
    exact .loopDet (checkedAnn_mapExprTys S ha) (BlockTot.mapTys S hb)
  | _, _, .loopNondet (m := m) (inv := inv) hb => by
    rw [mapStmtTys_loop, mapStmtTys_loop]
    have hm : (m.map tot).map (mapExprTys (LMonoTy.subst S) ·) =
        (m.map (mapExprTys (LMonoTy.subst S) ·)).map tot := by
      cases m <;> simp [mapExprTys_tot]
    have hi : (inv.map fun (l, e) => (l, tot e)).map
          (fun (l, e) => (l, mapExprTys (LMonoTy.subst S) e)) =
        (inv.map fun (l, e) => (l, mapExprTys (LMonoTy.subst S) e)).map
          (fun (l, e) => (l, tot e)) := by
      simp [mapExprTys_tot]
    simp only [ExprOrNondet.map, hm, hi]
    exact .loopNondet (BlockTot.mapTys S hb)
  | _, _, .exit => by
    rw [mapStmtTys_exit]
    exact .exit

/-- `StmtTot.mapTys` for lists. -/
theorem BlockTot.mapTys (S : Subst) : ∀ {ss ss' : Statements}, BlockTot ss ss' →
    BlockTot (mapStmtsTys (LMonoTy.subst S) ss) (mapStmtsTys (LMonoTy.subst S) ss')
  | _, _, .nil => by
    rw [mapStmtsTys_nil]
    exact .nil
  | _, _, .cons hs hr => by
    rw [mapStmtsTys_cons, mapStmtsTys_cons]
    exact .cons (StmtTot.mapTys S hs) (BlockTot.mapTys S hr)
end

mutual
/-- **A statement related to a counterpart, and its counterpart, make no call.** -/
theorem StmtTot.noCalls : ∀ {s s' : Statement}, StmtTot s s' →
    Stmt.allSubstmts Statement.isNotCall s = Bool.true ∧
      Stmt.allSubstmts Statement.isNotCall s' = Bool.true
  | _, _, .cmd h => by
    rw [Stmt.allSubstmts_cmd, Stmt.allSubstmts_cmd]
    cases h <;> exact ⟨rfl, rfl⟩
  | _, _, .block h => by
    rw [Stmt.allSubstmts_block, Stmt.allSubstmts_block]
    obtain ⟨h₁, h₂⟩ := BlockTot.noCalls h
    simp only [Statements.noCalls] at h₁ h₂
    simp [Statement.isNotCall, h₁, h₂]
  | _, _, .iteDet _ ht he => by
    rw [Stmt.allSubstmts_ite, Stmt.allSubstmts_ite]
    obtain ⟨t₁, t₂⟩ := BlockTot.noCalls ht
    obtain ⟨e₁, e₂⟩ := BlockTot.noCalls he
    simp only [Statements.noCalls] at t₁ t₂ e₁ e₂
    simp [Statement.isNotCall, t₁, t₂, e₁, e₂]
  | _, _, .iteNondet ht he => by
    rw [Stmt.allSubstmts_ite, Stmt.allSubstmts_ite]
    obtain ⟨t₁, t₂⟩ := BlockTot.noCalls ht
    obtain ⟨e₁, e₂⟩ := BlockTot.noCalls he
    simp only [Statements.noCalls] at t₁ t₂ e₁ e₂
    simp [Statement.isNotCall, t₁, t₂, e₁, e₂]
  | _, _, .loopDet _ hb => by
    rw [Stmt.allSubstmts_loop, Stmt.allSubstmts_loop]
    obtain ⟨b₁, b₂⟩ := BlockTot.noCalls hb
    simp only [Statements.noCalls] at b₁ b₂
    simp [Statement.isNotCall, b₁, b₂]
  | _, _, .loopNondet hb => by
    rw [Stmt.allSubstmts_loop, Stmt.allSubstmts_loop]
    obtain ⟨b₁, b₂⟩ := BlockTot.noCalls hb
    simp only [Statements.noCalls] at b₁ b₂
    simp [Statement.isNotCall, b₁, b₂]
  | _, _, .exit => by
    rw [Stmt.allSubstmts_exit]
    exact ⟨rfl, rfl⟩

/-- `StmtTot.noCalls` for lists. -/
theorem BlockTot.noCalls : ∀ {ss ss' : Statements}, BlockTot ss ss' →
    Statements.noCalls ss = Bool.true ∧ Statements.noCalls ss' = Bool.true
  | _, _, .nil => ⟨Block.allSubstmts_nil _, Block.allSubstmts_nil _⟩
  | _, _, .cons hs hr => by
    simp only [Statements.noCalls, Block.allSubstmts_cons, Bool.and_eq_true]
    obtain ⟨s₁, s₂⟩ := StmtTot.noCalls hs
    obtain ⟨r₁, r₂⟩ := BlockTot.noCalls hr
    exact ⟨⟨s₁, r₁⟩, ⟨s₂, r₂⟩⟩
end

/-- The contract clauses of a procedure with their conditions replaced by `tot`. -/
@[expose] def totChecks (cs : ListMap CoreLabel Procedure.Check) :
    ListMap CoreLabel Procedure.Check :=
  cs.map fun lc => (lc.1, { lc.2 with expr := tot lc.2.expr })

/-- **A procedure and its counterpart**: the same header; the contract clauses replaced by
    `tot`; and either structured bodies related by `BlockTot`, whose contract clauses annotate
    the checked sequence operations, or two abstract bodies. -/
structure ProcTot (q q' : Procedure) : Prop where
  header : q'.header = q.header
  pre : q'.spec.preconditions = totChecks q.spec.preconditions
  post : q'.spec.postconditions = totChecks q.spec.postconditions
  body : (∃ ss ss' o, q.body = .structured ss o ∧ q'.body = .structured ss' o ∧
      BlockTot ss ss' ∧ (∀ lc ∈ q.spec.preconditions.toList, CheckedAnn lc.2.expr) ∧
      ∀ lc ∈ q.spec.postconditions.toList, CheckedAnn lc.2.expr) ∨
    (q.body = .abstract ∧ q'.body = .abstract)

/-- **A procedure with a structured or abstract body is related to its totalization**, when its
    body is call-free and its structured body and contract annotate the checked operations. -/
theorem procTot_totProc (q : Procedure)
    (hb : ∀ ss o, q.body = .structured ss o → Statements.noCalls ss = Bool.true ∧
      ∀ e ∈ Statements.allExprs ss ++ q.spec.preconditions.values.map (·.expr) ++
        q.spec.postconditions.values.map (·.expr), CheckedAnn e)
    (hc : ∀ g o, q.body ≠ .cfg g o) : ProcTot q (totProc q) := by
  have hq : totProc q = q.mapExprs totalize := by
    unfold totProc
    dsimp only
    rcases h : q.body with ⟨ss, o⟩ | ⟨g, o⟩ | _
    · simp [Procedure.mapExprs, h]
    · exact absurd h (hc g o)
    · simp [Procedure.mapExprs, h]
  rw [hq]
  refine ⟨rfl, by simp [Procedure.mapExprs, totChecks, totalize_fun]; rfl,
    by simp [Procedure.mapExprs, totChecks, totalize_fun]; rfl, ?_⟩
  rcases h : q.body with ⟨ss, o⟩ | ⟨g, o⟩ | _
  · obtain ⟨hn, ha⟩ := hb ss o h
    refine .inl ⟨ss, _, o, rfl, by simp [Procedure.mapExprs, h], blockTot_mapExprs ss
      (fun e he => ha e (by simp [he])) hn, fun lc hlc => ha _ ?_, fun lc hlc => ha _ ?_⟩
    · simp only [List.mem_append, List.mem_map]
      exact .inl (.inr ⟨lc.2, by rw [ListMap.values_eq_map_snd]; exact List.mem_map_of_mem hlc, rfl⟩)
    · simp only [List.mem_append, List.mem_map]
      exact .inr ⟨lc.2, by rw [ListMap.values_eq_map_snd]; exact List.mem_map_of_mem hlc, rfl⟩
  · exact absurd h (hc g o)
  · exact .inr ⟨rfl, by simp [Procedure.mapExprs, h]⟩

/-- A procedure and its counterpart declare variables at the same types. -/
private theorem ProcTot.initTypesMono {q q' : Procedure} (h : ProcTot q q') :
    q'.initTypesMono = q.initTypesMono := by
  rcases h.body with ⟨ss, ss', o, hq, hq', hr, -⟩ | ⟨hq, hq'⟩
  · simp only [Procedure.initTypesMono, hq, hq', (BlockTot.struct hr).2.2.2.2.2.1]
  · simp only [Procedure.initTypesMono, hq, hq']

/-- Contract clauses with conditions replaced by `tot` commute with a type substitution. -/
private theorem totChecks_mapTys (S : Subst) (cs : ListMap CoreLabel Procedure.Check) :
    (totChecks cs).map (fun p => (p.1, { p.2 with expr := mapExprTys (LMonoTy.subst S) p.2.expr })) =
      totChecks (cs.map fun p => (p.1, { p.2 with expr := mapExprTys (LMonoTy.subst S) p.2.expr })) := by
  unfold totChecks
  induction cs with
  | nil => rfl
  | cons p cs ih => simp only [List.map_cons, ih, mapExprTys_tot]

/-- **A procedure and its counterpart have related instances.** -/
theorem ProcTot.instantiate {q q' qi : Procedure} {tys : List Expression.Ty} (h : ProcTot q q')
    (hi : q.instantiateTypes tys = some qi) :
    ∃ qi', q'.instantiateTypes tys = some qi' ∧ ProcTot qi qi' := by
  unfold Procedure.instantiateTypes at hi ⊢
  rw [h.header, h.initTypesMono]
  split at hi
  · rename_i hta
    simp only [hta]
    split at hi
    · cases hi
      rename_i htys
      exact ⟨q', by simp [htys], h⟩
    · cases hi
  · rename_i hta
    simp only [hta]
    split at hi
    · cases hi
    · rename_i hlen
      simp only [hlen, ↓reduceIte]
      split at hi
      · cases hi
      · rename_i hmono
        simp only [hmono]
        obtain ⟨ms, hms, rfl⟩ := Option.map_eq_some_iff.1 hi
        refine ⟨_, by rw [hms]; rfl, ?_⟩
        refine ⟨by simp [Procedure.mapTys, h.header], ?_, ?_, ?_⟩
        · simp only [Procedure.mapTys, h.pre, totChecks_mapTys]
        · simp only [Procedure.mapTys, h.post, totChecks_mapTys]
        · rcases h.body with ⟨ss, ss', o, hq, hq', hr, hpre, hpost⟩ | ⟨hq, hq'⟩
          · refine .inl ⟨_, _, o, by simp [Procedure.mapTys, hq], by simp [Procedure.mapTys, hq'],
              BlockTot.mapTys (Strata.Util.HMaps.ofScopes [q.header.typeArgs.zip ms]) hr,
              fun lc hlc => ?_, fun lc hlc => ?_⟩
            · obtain ⟨lc₀, hm, rfl⟩ := List.mem_map.1 hlc
              exact checkedAnn_mapExprTys _ (hpre lc₀ hm)
            · obtain ⟨lc₀, hm, rfl⟩ := List.mem_map.1 hlc
              exact checkedAnn_mapExprTys _ (hpost lc₀ hm)
          · exact .inr ⟨by simp [Procedure.mapTys, hq], by simp [Procedure.mapTys, hq']⟩

/-! ## Contracts across factories -/

/-- **A contract clause holds of an entry exactly when its totalization holds of the entry with
    its runtime factory carried**, read over `F` and over `G`, when the clause annotates the
    checked operations and the entry's model identifies them with their twins. -/
private theorem checkAsPredicate_tot {F G : Lambda.Factory CoreLParams} {ρ : Imperative.Env Expression}
    (hF : ρ.factory.factory = F) (h : FactoryReframesAt ρ.factory G) (hagr : TotAgree ρ.factory)
    (l : CoreLabel) (c : Procedure.Check) (ha : CheckedAnn c.expr) :
    Logic.Hoare.Procedure.checkAsPredicate G { ρ with factory := ρ.factory.reframeAt h } l
        { c with expr := tot c.expr } ↔
      Logic.Hoare.Procedure.checkAsPredicate F ρ l c := by
  have hG : ((ρ.factory.reframeAt h) : Lambda.ModeledFactory CoreLParams).factory = G := rfl
  have he : BigStep.evalInterp.holds ()
      (⟨ρ.factory.reframeAt h, ρ.store, l, tot c.expr, c.md⟩ : EventArg Expression) ↔
      BigStep.evalInterp.holds () (⟨ρ.factory, ρ.store, l, c.expr, c.md⟩ : EventArg Expression) := by
    show Expression.eval (ρ.factory.reframeAt h) ρ.store (tot c.expr) =
        some (HasBool.ttVal (ρ.factory.reframeAt h)) ↔
      Expression.eval ρ.factory ρ.store c.expr = some (HasBool.ttVal ρ.factory)
    rw [eval_reframeAt, hagr _ _ ha]
    exact Iff.rfl
  constructor
  · intro H w
    exact (Logic.evalInterp_holds_iff_denoteBasedInterp w _ hF).1
      (he.1 ((Logic.evalInterp_holds_iff_denoteBasedInterp ⟨fun _ => True⟩ _ hG).2 (H _)))
  · intro H w
    exact (Logic.evalInterp_holds_iff_denoteBasedInterp w _ hG).1
      (he.2 ((Logic.evalInterp_holds_iff_denoteBasedInterp ⟨fun _ => True⟩ _ hF).2 (H _)))

/-- What the axioms and `distinct` declarations of `ds` assume at `ρ`, as
    `AxiomsBeforeProcedureDecl` reads them. -/
@[expose] def AxFold (ρ : Imperative.Env Expression) (ds : List Decl) : Prop :=
  ds.foldr
    (fun d acc =>
      match d with
      | .ax a _ =>
          Expression.eval ρ.factory ρ.store a.e = some (HasBool.ttVal ρ.factory) ∧ acc
      | .distinct _ es _ =>
          List.Pairwise (fun e₁ e₂ =>
            Expression.eval ρ.factory ρ.store e₁ ≠ Expression.eval ρ.factory ρ.store e₂) es ∧ acc
      | _ => acc)
    True

/-- **The axioms and `distinct` declarations a list assumes at an entry, their totalizations
    assume at the entry with its runtime factory carried**, when they annotate the checked
    operations. -/
private theorem axFold_tot {G : Lambda.Factory CoreLParams} {ρ : Imperative.Env Expression}
    (h : FactoryReframesAt ρ.factory G) (hagr : TotAgree ρ.factory) :
    ∀ ds : List Decl, (∀ d ∈ ds, d.kind ≠ .proc → ∀ e ∈ d.ownExprs, CheckedAnn e) →
      AxFold ρ ds → AxFold { ρ with factory := ρ.factory.reframeAt h } (ds.map totDecl)
  | [], _, _ => trivial
  | d :: ds, hd, hf => by
    have ih := axFold_tot h hagr ds fun d' hd' => hd d' (List.mem_cons_of_mem _ hd')
    have hval : ∀ e, CheckedAnn e → Expression.eval (ρ.factory.reframeAt h) ρ.store (totalize e) =
        Expression.eval ρ.factory ρ.store e := fun e he => by
      rw [eval_reframeAt, totalize_eq, hagr _ _ he]
    cases d with
    | ax a md =>
      obtain ⟨ha, hf⟩ := hf
      refine ⟨?_, ih hf⟩
      exact (hval a.e (hd _ List.mem_cons_self (by simp [Decl.kind]) _ (by simp [Decl.ownExprs]))).trans ha
    | distinct n es md =>
      obtain ⟨ha, hf⟩ := hf
      refine ⟨?_, ih hf⟩
      have hes : ∀ e ∈ es, Expression.eval (ρ.factory.reframeAt h) ρ.store (totalize e) =
          Expression.eval ρ.factory ρ.store e := fun e he =>
        hval e (hd _ List.mem_cons_self (by simp [Decl.kind]) e (by simpa [Decl.ownExprs] using he))
      exact List.pairwise_map.2 (ha.imp_of_mem fun h1 h2 hne => by rwa [hes _ h1, hes _ h2])
    | _ => exact ih hf

/-! ## The procedures' contracts -/

/-- **What totalization needs of its input**, in the state `s`: the state's factory resolves the
    checked sequence operations to Core's built-ins; the state's functions that are not
    built-ins, the declarations other than procedures, and the structured bodies and contracts
    of the procedures annotate them; every structured body is call-free and no body is a CFG;
    and every instance of every procedure has typed contract clauses. -/
structure TotReady (s : Transform.CoreTransformState) (p : Program) : Prop where
  builtins : SeqBuiltins s.factory
  state : ∀ f ∈ s.factory.toArray, f.name.name ∉ Core.Factory →
    (∀ b, f.body = some b → CheckedAnn b) ∧ ∀ ax ∈ f.axioms, CheckedAnn ax
  decls : ∀ d ∈ p.decls, d.kind ≠ .proc → ∀ e ∈ d.ownExprs, CheckedAnn e
  procs : ∀ q md ss o, Decl.proc q md ∈ p.decls → q.body = .structured ss o →
    Statements.noCalls ss = Bool.true ∧
    ∀ e ∈ Statements.allExprs ss ++ q.spec.preconditions.values.map (·.expr) ++
      q.spec.postconditions.values.map (·.expr), CheckedAnn e
  noCfg : ∀ q md, Decl.proc q md ∈ p.decls → ∀ g o, q.body ≠ .cfg g o
  contractsTyped : ∀ q md, Decl.proc q md ∈ p.decls → ∀ tys qi,
    q.instantiateTypes tys = some qi → Core.Logic.Hoare.Procedure.contractChecksTyped qi

/-- **The runtime factory of the totalized declarations is a rewrite of the program's**, in the
    model of every runtime factory over the program's. -/
theorem runtimeFactory_reframesAt {s : Transform.CoreTransformState} {p : Program}
    (hR : TotReady s p) {ds : List Decl} (hds : ∀ d ∈ ds, d ∈ p.decls)
    (M : Lambda.ModeledFactory CoreLParams) (hM : M.factory = runtimeFactoryOf s.factory ds) :
    FactoryReframesAt M (runtimeFactoryOf (totalizeFactory s.factory) (ds.map totDecl)) := by
  obtain ⟨F, model, tv⟩ := M
  simp only at hM
  subst hM
  have hag := seqAgree_of_interp model (seqBuiltins_runtimeFactoryOf hR.builtins ds)
  exact runtimeFactoryOf_tot hag (fun d hd => hR.decls d (hds d hd))
    (totalizeFactory_rel hag s.factory hR.state)

/-- What the axioms and `distinct` declarations before procedure `n` of `p` assume at `ρ`
(each axiom evaluates to true and the values of each `distinct` list differ) is `AxFold` over
the declarations before `n`. -/
theorem axiomsBefore_eq (n : String) (p : Program) (ρ : Imperative.Env Expression) :
    Core.Specification.AxiomsBeforeProcedureDecl n p ρ = AxFold ρ (p.declsBeforeProcedure n) :=
  rfl

/-- **Totalization carries each procedure's contract back**, from a program without `assert`
    (`Program.noAsserts`). -/
theorem tot_procSpec {s : Transform.CoreTransformState} {p : Program} (hR : TotReady s p)
    (hna : p.noAsserts) (n : String) (k k' : AssertId Expression → Prop) :
    EntrySpecHolds k' (totalizeFactory s.factory) { p with decls := p.decls.map totDecl } (.proc n) →
      EntrySpecHolds k s.factory p (.proc n) := by
  intro hT q hq params
  obtain ⟨md, hmem⟩ := findProc_mem hq
  have hq' : ({ p with decls := p.decls.map totDecl } : Program).findProcByString? n =
      some (totProc q) := by
    rw [findProc_tot, hq]
    rfl
  obtain ⟨_, hf', hT'⟩ := hT _ hq' params
  cases hq'.symm.trans hf'
  have hpt : ProcTot q (totProc q) := procTot_totProc q (fun ss o hb => hR.procs q md ss o hmem hb)
    (hR.noCfg q md hmem)
  refine ⟨q, hq, fun tys qi hinst => ?_⟩
  obtain ⟨qi', hinst', hpt'⟩ := hpt.instantiate hinst
  obtain ⟨-, hT''⟩ := hT' tys qi' hinst'
  refine ⟨hR.contractsTyped q md hmem tys qi hinst, ?_⟩
  have hdb : ∀ d ∈ p.declsBeforeProcedure n, d ∈ p.decls := fun d hd =>
    (List.takeWhile_sublist _).subset hd
  rcases hpt'.body with ⟨ss, ss', o, hqb, hqb', hr, hpre, hpost⟩ | ⟨hqb, hqb'⟩
  · simp only [hqb]
    simp only [hqb'] at hT''
    have hnc := (BlockTot.noCalls hr).1
    have hnc' := (BlockTot.noCalls hr).2
    rw [declsBefore_tot] at hT''
    refine triple_wrap_of_overapprox hnc hnc'
      (instantiateTypes_noAsserts (fun _ _ hb => Program.allStatements_of_proc hna hmem hb)
        hinst hqb)
      (tot_overapproximatesTraces p.findProcByString? params
        (seqBuiltins_runtimeFactoryOf hR.builtins _) hr hnc) rfl
      (totTrace_lastAssertReflected _ _) (fun _ _ h => totTrace_reachable h) ?_ ?_ ?_ hT''
    · rintro ρ ⟨⟨hpreP, hfac, hold, hin, hout⟩, hax, hstd⟩
      have h := runtimeFactory_reframesAt hR hdb ρ.factory hfac
      have hagr : TotAgree ρ.factory := fun σ e ha =>
        eval_tot (seqAgree_of_interp ρ.factory.model
          (hfac ▸ seqBuiltins_runtimeFactoryOf hR.builtins _)) σ ha
      refine ⟨{ ρ with factory := ρ.factory.reframeAt h }, ⟨hfac, h, rfl⟩,
        ⟨fun l c hm => ?_, rfl, ?_, ?_, ?_⟩, ?_, hstd⟩
      · rw [hpt'.pre] at hm
        obtain ⟨⟨l₀, c₀⟩, hm₀, he⟩ := List.mem_map.1 hm
        cases he
        exact (checkAsPredicate_tot hfac h hagr l₀ c₀ (hpre _ hm₀)).2 (hpreP l₀ c₀ hm₀)
      · intro x hx
        rw [hpt'.header] at hx
        exact hold x hx
      · intro x ty hx
        rw [hpt'.header] at hx
        exact hin x ty hx
      · intro x ty hx
        rw [hpt'.header] at hx
        exact hout x ty hx
      · rw [axiomsBefore_eq, declsBefore_tot]
        exact axFold_tot h hagr _ (fun d hd => hR.decls d (hdb d hd)) hax
    · rintro ρ₀ ρ₀' ρ ρ' ⟨-, h₀, rfl⟩ ⟨hF, h, rfl⟩
      exact ⟨hF, h, rfl⟩
    · rintro ρ ρ' ⟨hF, h, rfl⟩ hP l c hm hattr
      have hagr : TotAgree ρ.factory := fun σ e ha =>
        eval_tot (seqAgree_of_interp ρ.factory.model
          (hF ▸ seqBuiltins_runtimeFactoryOf hR.builtins _)) σ ha
      refine (checkAsPredicate_tot hF h hagr l c (hpost _ hm)).1 (hP l _ ?_ hattr)
      rw [hpt'.post]
      exact List.mem_map.2 ⟨(l, c), hm, rfl⟩
  · simp only [hqb]

/-! ## The lemmas -/

/-- Lists mapped pointwise by related functions are related element by element. -/
private theorem rel₂_map {α β : Type _} {R : β → β → Prop} {f g : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, R (f x) (g x)) → List.Rel₂ R (l.map f) (l.map g)
  | [], _ => .nil
  | x :: _, h =>
    .cons (h x List.mem_cons_self) (rel₂_map fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- **The events a declaration raises at an entry, and those its totalization raises at the entry
    with its runtime factory carried, correspond one by one**, each holding exactly when the
    source's does, when the declaration annotates the checked operations. -/
private theorem declEvents_tot {G : Lambda.Factory CoreLParams} {ρ : Imperative.Env Expression}
    (h : FactoryReframesAt ρ.factory G) (hagr : TotAgree ρ.factory) {d : Decl}
    (hd : d.kind ≠ .proc → ∀ e ∈ d.ownExprs, CheckedAnn e) :
    List.Rel₂ (Event.WeakensAssume BigStep.evalInterp) (declEvents ρ d)
      (declEvents { ρ with factory := ρ.factory.reframeAt h } (totDecl d)) := by
  have hval : ∀ e, CheckedAnn e → Expression.eval (ρ.factory.reframeAt h) ρ.store (totalize e) =
      Expression.eval ρ.factory ρ.store e := fun e he => by
    rw [eval_reframeAt, totalize_eq, hagr _ _ he]
  have htt : HasBool.ttVal (P := Expression) (ρ.factory.reframeAt h) =
      HasBool.ttVal (P := Expression) ρ.factory := rfl
  cases d with
  | lemma l md =>
    have he := hval l.e (hd (by simp [Decl.kind]) _ (by simp [Decl.ownExprs]))
    have he' : LExpr.denoteEval (ρ.factory.reframeAt h) ρ.store (totalize l.e) =
        LExpr.denoteEval ρ.factory ρ.store l.e := he
    simp only [declEvents, totDecl]
    simp only [he']
    split
    · refine .cons ⟨rfl, rfl, fun _ => ?_⟩ .nil
      change Expression.eval ρ.factory ρ.store l.e = some (HasBool.ttVal ρ.factory) ↔
        Expression.eval (ρ.factory.reframeAt h) ρ.store (totalize l.e) =
          some (HasBool.ttVal (ρ.factory.reframeAt h))
      rw [he, htt]
    · exact .nil
  | ax a md =>
    have he := hval a.e (hd (by simp [Decl.kind]) _ (by simp [Decl.ownExprs]))
    refine .cons ⟨rfl, rfl, fun _ hh => ?_⟩ .nil
    change Expression.eval (ρ.factory.reframeAt h) ρ.store (totalize a.e) =
      some (HasBool.ttVal (ρ.factory.reframeAt h))
    rw [he, htt]
    exact hh
  | distinct n es md =>
    simp only [declEvents, declAssumes, totDecl, List.orderedPairs_map, List.map_map]
    refine rel₂_map fun ⟨a, b⟩ hab => ⟨rfl, rfl, fun _ hh => ?_⟩
    obtain ⟨ha, hb⟩ := List.mem_orderedPairs hab
    have hda := hd (by simp [Decl.kind]) a (by simpa [Decl.ownExprs] using ha)
    have hdb := hd (by simp [Decl.kind]) b (by simpa [Decl.ownExprs] using hb)
    have hp : distinctPairExpr (totalize a) (totalize b) = tot (distinctPairExpr a b) := by
      simp [distinctPairExpr, totalize_eq, tot]
    change Expression.eval (ρ.factory.reframeAt h) ρ.store
      (distinctPairExpr (totalize a) (totalize b)) = some (HasBool.ttVal (ρ.factory.reframeAt h))
    rw [hp, eval_reframeAt, hagr _ _ (by simp [distinctPairExpr, CheckedAnn, hda, hdb]), htt]
    exact hh
  | _ => exact .nil

/-- **A run of the declarations entry has one of the totalized declarations from the entry with
    its factory carried**, with events corresponding one by one. -/
private theorem raises_tot {G : Lambda.Factory CoreLParams} {ρ : Imperative.Env Expression}
    (h : FactoryReframesAt ρ.factory G) (hagr : TotAgree ρ.factory) :
    ∀ (k : Nat) (ds : List Decl) (t : Trace Expression) (cfg : DeclsCfg),
      (∀ d ∈ ds, d.kind ≠ .proc → ∀ e ∈ d.ownExprs, CheckedAnn e) →
      ReflTransTraceN DeclsStep k (.run ρ ds) t cfg →
      ∃ cfg' t', ReflTransTraceN DeclsStep k
          (.run { ρ with factory := ρ.factory.reframeAt h } (ds.map totDecl)) t' cfg' ∧
        List.Rel₂ (Event.WeakensAssume BigStep.evalInterp) t t'
  | 0, _, _, _, _, hc => by
    obtain ⟨-, rfl⟩ := hc
    exact ⟨_, [], ⟨rfl, rfl⟩, .nil⟩
  | k + 1, ds, t, cfg, hds, hc => by
    rcases hc with ⟨rfl, rfl⟩ | ⟨e, y, rest, hs, hrest, rfl⟩
    · exact ⟨_, [], .inl ⟨rfl, rfl⟩, .nil⟩
    cases hs with
    | @decl _ d ds =>
      obtain ⟨cfg', t', hc', hr⟩ := raises_tot h hagr k ds rest cfg
        (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd')) hrest
      exact ⟨cfg', _, .inr ⟨_, _, _, .decl, hc', rfl⟩,
        (declEvents_tot h hagr (hds d List.mem_cons_self)).append hr⟩
    | done =>
      cases k with
      | zero =>
        obtain ⟨-, rfl⟩ := hrest
        exact ⟨_, [], .inr ⟨[], _, [], .done, ⟨rfl, rfl⟩, rfl⟩, .nil⟩
      | succ k =>
        rcases hrest with ⟨-, rfl⟩ | ⟨_, _, _, h, _, _⟩
        · exact ⟨_, [], .inr ⟨[], _, [], .done, .inl ⟨rfl, rfl⟩, rfl⟩, .nil⟩
        · cases h

/-- **Totalization carries the declarations entry's specification back**: every lemma the
    totalized program's declarations entry keeps valid, the program's keeps valid. -/
theorem tot_declsSpec {s : Transform.CoreTransformState} {p : Program} (hR : TotReady s p)
    (k k' : AssertId Expression → Prop) (hk : ∀ a, k a → k' a) :
    EntrySpecHolds k' (totalizeFactory s.factory) { p with decls := p.decls.map totDecl } .decls →
      EntrySpecHolds k s.factory p .decls := by
  rintro hT a ρ₀ ⟨hfac, hst⟩ hstd ha m t ⟨cfg, hr⟩
  have h := runtimeFactory_reframesAt hR (fun d hd => hd) ρ₀.factory hfac
  have hagr : TotAgree ρ₀.factory := fun σ e he =>
    eval_tot (seqAgree_of_interp ρ₀.factory.model
      (hfac ▸ seqBuiltins_runtimeFactoryOf hR.builtins _)) σ he
  obtain ⟨cfg', t', hr', hw⟩ := raises_tot h hagr m p.decls t cfg hR.decls hr
  exact (Trace.WeakensAssumes.of_rel₂ hw).assertionValid a
    (hT a { ρ₀ with factory := ρ₀.factory.reframeAt h } ⟨rfl, hst⟩ hstd (hk a ha) m t' ⟨cfg', hr'⟩)

/-- **Totalization carries specifications back along `idRoute`**, keeping every lemma, from a
    program without `assert` (`Program.noAsserts`). -/
theorem tot_routesSpecs {s : Transform.CoreTransformState} {p : Program} (hR : TotReady s p)
    (hna : p.noAsserts) :
    RoutesSpecs s.factory p (totalizeFactory s.factory) { p with decls := p.decls.map totDecl }
      idRoute (fun _ _ => True) := by
  intro n targets hn keep' hspec
  cases hn
  have ht := hspec n List.mem_cons_self
  cases n with
  | proc n => exact tot_procSpec hR hna n _ _ ht
  | decls => exact tot_declsSpec hR _ _ (fun a h => h.2 _ List.mem_cons_self) ht

end Core.SeqTotalize
