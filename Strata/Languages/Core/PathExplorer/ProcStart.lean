/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.PathExplorer.OverapproxProc
import Strata.Languages.Core.PathExplorer.OblEnd
import Strata.Languages.Core.PipelinePhaseProps
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerFresh
import all Strata.Languages.Core.PathExplorer.PhaseRun
import all Strata.Languages.Core.PathExplorer.OverapproxProc
import all Strata.Languages.Core.PathExplorer.RefSemEntry
import Strata.Languages.Core.PathExplorer.RefSemWellTypedAnn
import Strata.Transform.PassiveVCStructuredPreTypeCheck
import Strata.Languages.Core.Typing.Props.TypingSpecProps
import all Strata.Languages.Core.PathExplorer.TreeRun
import all Strata.Languages.Core.PathExplorer.Typing
import all Strata.Languages.Core.Verifier
import Strata.Languages.Core.ProgramFactProps
import Strata.DL.Imperative.StmtProps
import Strata.DL.Imperative.StmtSemanticsProps
import Strata.DL.Imperative.BigStep.Adequacy
import Strata.Languages.Core.Logic.LangDefProps
import Strata.Transform.WP.WPCoreCorrect
import Strata.Transform.CoreSpecificationProps
import Strata.Languages.Core.Typing.Soundness.Core
import Strata.Languages.Core.PathExplorerProps

/-! # The symexec phase's run of one procedure, from its start

Lemmas about one procedure's run of the symexec phase (`--vcgen symexec`, the path explorer):
the formals and the typing of the
explorer's start store from the checked statements (`procStartStore_typed`, `entry_listTy`,
`inout_olds_wf`), the typing of the run's nodes (`symExecProc_nodesT`), the obligation procedure
body running to its end (`symExecProc_terminates`), and the over-approximation of the checked
statements by that body for any entry relation that meets the conditions the proof reads
(`symExecProc_structured_overapproximatesTraces_gen`). The lemmas are private;
`import all` of this module reaches them.
-/

namespace Core.SymExec

open Imperative Lambda

public section

/-- **No formal of a procedure, nor a formal's `old` name, is a symbol's name** in a run of the
    procedure (`TKeys` of `procTypes`, for the run's symbol prefix), when none of the
    procedure's names could be the run's symbols' (`ProcNamesFree`). -/
private theorem tKeys_procTypes (cfg : ExploreCfg) (p : Procedure) (extraNames : List String)
    (tag : String) {free : Bool} (hfree : ProcNamesFree free p) :
    TKeys (procCfg cfg p extraNames tag free).pre (procTypes p) := by
  have hkeys : ∀ (m : ListMap CoreIdent LMonoTy) (x : CoreIdent × LMonoTy), x ∈ m.toList →
      x.1 ∈ m.keys := fun m x hx => by
    rw [ListMap.keys_eq_map_fst]; exact List.mem_map_of_mem hx
  have hform : ∀ xt ∈ procFormals p, xt.1 ∈ p.header.inputs.keys ++ p.header.outputs.keys := by
    intro xt hx
    rcases List.mem_append.1 hx with hx | hx
    · exact List.mem_append_left _ (hkeys _ _ hx)
    · exact List.mem_append_right _ (hkeys _ _ (List.mem_filter.1 hx).1)
  have hx : ∀ xt ∈ procFormals p,
      isSymName (procCfg cfg p extraNames tag free).pre xt.1 = false := fun xt h =>
    procNames_not_sym hfree (by
      unfold procNames
      simp only [List.mem_append, List.mem_map]
      exact Or.inl (Or.inl ⟨xt.1, List.mem_append.1 (hform xt h), rfl⟩))
  have hold : ∀ xt ∈ procFormals p,
      isSymName (procCfg cfg p extraNames tag free).pre (CoreIdent.mkOld xt.1.name) = false :=
    fun xt h => procNames_not_sym hfree (by
      unfold procNames
      simp only [List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨xt.1.name, ⟨xt.1, List.mem_append.1 (hform xt h), rfl⟩, rfl⟩))
  unfold procTypes
  have key : ∀ (fs : List (CoreIdent × LMonoTy)), (∀ xt ∈ fs, xt ∈ procFormals p) →
      ∀ tm : Std.TreeMap CoreIdent LMonoTy identCmp,
      TKeys (procCfg cfg p extraNames tag free).pre tm →
      TKeys (procCfg cfg p extraNames tag free).pre
        (fs.foldl (fun t (x, ty) => (t.insert x ty).insert (CoreIdent.mkOld x.name) ty) tm) := by
    intro fs
    induction fs with
    | nil => intro _ tm h; exact h
    | cons xt fs ih =>
      intro hfs tm htm
      simp only [List.foldl_cons]
      refine ih (fun y hy => hfs y (List.mem_cons_of_mem _ hy)) _ fun y τ hy => ?_
      have hxt := hfs xt List.mem_cons_self
      rw [Std.TreeMap.getElem?_insert] at hy
      split at hy
      · rename_i h
        rw [← Std.LawfulEqCmp.eq_of_compare h]; exact hold xt hxt
      · rw [Std.TreeMap.getElem?_insert] at hy
        split at hy
        · rename_i h
          rw [← Std.LawfulEqCmp.eq_of_compare h]; exact hx xt hxt
        · exact htm y τ hy
  exact key _ (fun _ h => h) _ fun _ _ h => by simp at h

/-- `NodesT` survives replacing each obligation by one with the same definitions. -/
private theorem nodesT_map_obls (f : Obl → Obl) (hf : ∀ o, (f o).defs = o.defs) {nodes : Array Node}
    (h : NodesT nodes) : NodesT (nodes.map fun n => { n with obls := n.obls.map f }) := by
  intro i n hi
  rw [Array.getElem?_map] at hi
  cases hm : nodes[i]? with
  | none => rw [hm] at hi; cases hi
  | some m =>
    rw [hm] at hi
    cases hi
    refine ⟨(h i m hm).1, fun o ho d hd => ?_⟩
    simp only [Array.toList_map, List.mem_map] at ho
    obtain ⟨o', ho', rfl⟩ := ho
    rw [hf] at hd
    exact (h i m hm).2 o' ho' d hd

/-! ## The entry typing from the checked statements -/

/-- Inserting a formal and its `old` name at its type. -/
private abbrev insFormal (t : Std.TreeMap CoreIdent LMonoTy identCmp)
    (xt : CoreIdent × LMonoTy) : Std.TreeMap CoreIdent LMonoTy identCmp :=
  (t.insert xt.1 xt.2).insert (CoreIdent.mkOld xt.1.name) xt.2

/-- Inserting formals and their `old` names other than `y` keeps the type at `y`. -/
private theorem foldl_insFormal_keep (y : CoreIdent) :
    ∀ (l : List (CoreIdent × LMonoTy)) (tm : Std.TreeMap CoreIdent LMonoTy identCmp),
      (∀ xt ∈ l, xt.1 ≠ y ∧ CoreIdent.mkOld xt.1.name ≠ y) →
      (l.foldl insFormal tm)[y]? = tm[y]?
  | [], _, _ => rfl
  | xt :: l, tm, h => by
    simp only [List.foldl_cons]
    rw [foldl_insFormal_keep y l _ fun x hx => h x (List.mem_cons_of_mem _ hx)]
    obtain ⟨h1, h2⟩ := h xt List.mem_cons_self
    simp only [insFormal]
    rw [Std.TreeMap.getElem?_insert, ite_eq_right (mt Std.LawfulEqCmp.eq_of_compare h2),
      Std.TreeMap.getElem?_insert, ite_eq_right (mt Std.LawfulEqCmp.eq_of_compare h1)]

/-- With distinct formal names, none of them an `old` name of a formal, the declared types give
    each formal and its `old` name the formal's type. -/
private theorem foldl_insFormal_lookup :
    ∀ (l : List (CoreIdent × LMonoTy)) (tm : Std.TreeMap CoreIdent LMonoTy identCmp),
      (l.map (·.1)).Nodup → (∀ x ∈ l, ∀ y ∈ l, CoreIdent.mkOld x.1.name ≠ y.1) →
      ∀ xt ∈ l, (l.foldl insFormal tm)[xt.1]? = some xt.2 ∧
        (l.foldl insFormal tm)[CoreIdent.mkOld xt.1.name]? = some xt.2
  | [], _, _, _, _, h => by cases h
  | x0 :: l, tm, hnd, hold, xt, hxt => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hxt with rfl | hxt
    · have hne : ∀ y ∈ l, y.1 ≠ xt.1 := fun y hy h => hnd.1 (h ▸ List.mem_map_of_mem hy)
      refine ⟨?_, ?_⟩
      · rw [foldl_insFormal_keep _ l _ fun y hy =>
          ⟨hne y hy, hold y (List.mem_cons_of_mem _ hy) xt List.mem_cons_self⟩]
        simp only [insFormal]
        rw [Std.TreeMap.getElem?_insert, ite_eq_right (mt Std.LawfulEqCmp.eq_of_compare
          (CoreIdent.ne_mkOld xt.1).symm), Std.TreeMap.getElem?_insert_self]
      · rw [foldl_insFormal_keep _ l _ fun y hy =>
          ⟨(hold xt List.mem_cons_self y (List.mem_cons_of_mem _ hy)).symm, fun h =>
            hne y hy (coreIdent_eq_of_name (CoreIdent.mkOld_injective h))⟩]
        simp only [insFormal, Std.TreeMap.getElem?_insert_self]
    · exact foldl_insFormal_lookup l _ hnd.2
        (fun a ha b hb => hold a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) xt hxt

/-- The declared types of a well-formed procedure give each formal and its `old` name the
    formal's type. -/
private theorem procTypes_lookup {q : Procedure} (hwf : ProcFormalsOK q) :
    ∀ xt ∈ procFormals q, (procTypes q)[xt.1]? = some xt.2 ∧
      (procTypes q)[CoreIdent.mkOld xt.1.name]? = some xt.2 := by
  have hnd := hwf.formalsNodup
  have hold := hwf.formalsNotOld
  have := foldl_insFormal_lookup (procFormals q) {} hnd
    (fun x _ y hy h => hold y hy x.1.name h.symm)
  exact this

/-- The store a run of a well-formed procedure starts from is typed by its declared types. -/
private theorem procStartStore_typed {q : Procedure}
    (hwf : ProcFormalsOK q) (c : ExploreCfg) :
    StoreT (procTypes q) (@IStore.get _ (symLang c) _ (procStartStore c q).1) := by
  letI := symLang c
  have hlk := procTypes_lookup hwf
  have hnotOld := hwf.formalsNotOld
  let I1 : RStore Expression → Prop := fun σ => ∀ y v, σ y = some v →
    ∃ xt ∈ procFormals q, y = xt.1 ∧ LExpr.HasTypeA [] v xt.2
  let I2 : RStore Expression → Prop := fun σ => ∀ y v, σ y = some v →
    ∃ xt ∈ procFormals q, (y = xt.1 ∨ y = CoreIdent.mkOld xt.1.name) ∧ LExpr.HasTypeA [] v xt.2
  unfold procStartStore
  have hf : ∀ (fs : List (CoreIdent × LMonoTy)), (∀ xt ∈ fs, xt ∈ procFormals q) →
      ∀ (σ0 : IStore Expression) (n0 : Nat), I1 σ0.get →
      I1 (fs.foldl (fun x y => (x.1.update y.1 (mkSym c.pre x.2 y.2 y.1.name), x.2 + 1))
        (σ0, n0)).1.get := by
    intro fs
    induction fs with
    | nil => intro _ _ _ h; exact h
    | cons y ys ih =>
      intro hfs σ0 n0 h
      simp only [List.foldl_cons]
      refine ih (fun z hz => hfs z (List.mem_cons_of_mem _ hz)) _ _ fun z v hz => ?_
      rw [IStore.get_update] at hz
      unfold RStore.update at hz
      split at hz
      · rename_i hzy
        cases hz
        exact ⟨y, hfs y List.mem_cons_self, hzy, by
          rw [mkSym_eq]
          exact .read (by intro c hc; simp [Lambda.LocShape.children_identifier] at hc)⟩
      · exact h z v hz
  have h1 := hf (procFormals q) (fun _ h => h) (IStore.ofStore (fun _ => none)) 0
    (fun _ _ h => by rw [IStore.get_ofStore] at h; cases h)
  generalize (procFormals q).foldl _ _ = r at h1
  obtain ⟨σ1, n1⟩ := r
  dsimp only at h1 ⊢
  have hc : ∀ (keys : List CoreIdent) (σ : IStore Expression),
      (∀ x ∈ keys, x ∈ q.header.inputs.keys) → I2 σ.get →
      I2 (keys.foldl (fun σ x =>
        if q.header.outputs.keys.contains x then
          match σ.get x with
          | some v => σ.update (CoreIdent.mkOld x.name) v
          | none => σ
        else σ) σ).get := by
    intro keys
    induction keys with
    | nil => intro _ _ h; exact h
    | cons x xs ih =>
      intro σ hks h
      simp only [List.foldl_cons]
      refine ih _ (fun z hz => hks z (List.mem_cons_of_mem _ hz)) ?_
      split
      · split
        · rename_i v hv
          intro z w hz
          rw [IStore.get_update] at hz
          unfold RStore.update at hz
          split at hz
          · rename_i hzx
            cases hz
            obtain ⟨xt, hxt, hx, hty⟩ := h x v hv
            rcases hx with rfl | hx
            · exact ⟨xt, hxt, Or.inr hzx, hty⟩
            · exfalso
              obtain ⟨xi, hxi, rfl⟩ : ∃ xi ∈ procFormals q, xi.1 = x := by
                have hxk := hks x List.mem_cons_self
                rw [ListMap.keys_eq_map_fst] at hxk
                obtain ⟨xi, hxi, rfl⟩ := List.mem_map.1 hxk
                exact ⟨xi, List.mem_append_left _ hxi, rfl⟩
              exact hnotOld xi hxi _ hx
          · exact h z w hz
        · exact h
      · exact h
  have h2 := hc q.header.inputs.keys σ1 (fun _ h => h)
    (fun y v hy => by
      obtain ⟨xt, hxt, rfl, hty⟩ := h1 y v hy
      exact ⟨xt, hxt, Or.inl rfl, hty⟩)
  intro y v hy
  obtain ⟨xt, hxt, hyx, hty⟩ := h2 y v hy
  rcases hyx with rfl | rfl
  · exact ⟨xt.2, (hlk xt hxt).1, hty⟩
  · exact ⟨xt.2, (hlk xt hxt).2, hty⟩

/-- Right-hand sides typed in a concatenation are typed in its second part after the first's
    declarations. -/
private theorem rhsTyped_split :
    ∀ {Γ : VarTyping Expression} {a b : List Statement},
      Block.rhsTyped Expression.Typed Γ (a ++ b) →
      Block.rhsTyped Expression.Typed (Block.extendTyping Γ a) b
  | _, [], _, h => h
  | Γ, s :: a, b, h =>
    rhsTyped_split (Γ := Γ.extend (Stmt.typedDefinedVars s)) (a := a) (b := b) h.2

/-- The names in scope after the statements `a`, from the names `D`. -/
private def scopeAll (a : List Statement) (D : List Expression.Ident) : List Expression.Ident :=
  a.foldl (fun D s => PassiveVC.Stmt.scopeDefs s ++ D) D

/-- A concatenation that redeclares no name in scope redeclares none in its second part, the
    first part's declarations added to the names in scope. -/
private theorem noShadow_split : ∀ {D : List Expression.Ident} {a b : List Statement},
    PassiveVC.Block.NoShadow D (a ++ b) → PassiveVC.Block.NoShadow (scopeAll a D) b
  | _, [], _, h => h
  | _, _ :: a, _, h => noShadow_split (a := a) h.2

/-- The names a typing after the statements `a` types are in scope after them. -/
private theorem extendTyping_scope : ∀ {Γ : VarTyping Expression} {D : List Expression.Ident}
    (a : List Statement), (∀ y ty, Γ y = some ty → y ∈ D) →
    ∀ y ty, Block.extendTyping Γ a y = some ty → y ∈ scopeAll a D
  | _, _, [], h => h
  | Γ, D, s :: a, h => extendTyping_scope (Γ := Γ.extend (Stmt.typedDefinedVars s))
      (D := PassiveVC.Stmt.scopeDefs s ++ D) a fun y ty hy => by
        rcases extend_cases hy with ⟨p, hp, rfl⟩ | hy
        · exact List.mem_append_left _ (typedDefinedVars_scope s p hp)
        · exact List.mem_append_right _ (h y ty hy)

/-- A type the typing after the statements `a` gives is a declaration of `a`'s, or `Γ`'s. -/
private theorem extendTyping_mem : ∀ {Γ : VarTyping Expression} (a : List Statement) {y ty},
    Block.extendTyping Γ a y = some ty →
      (y, ty) ∈ a.flatMap (Stmt.typedDefinedVars (P := Expression) (C := Command)) ∨
        Γ y = some ty
  | _, [], _, _, h => Or.inr h
  | Γ, s :: a, y, ty, h => by
    rcases extendTyping_mem (Γ := Γ.extend (Stmt.typedDefinedVars s)) a h with h | h
    · exact Or.inl (List.mem_flatMap.2 (by
        obtain ⟨s', hs', h'⟩ := List.mem_flatMap.1 h
        exact ⟨s', List.mem_cons_of_mem _ hs', h'⟩))
    · simp only [VarTyping.extend] at h
      split at h
      · rename_i d hd
        cases h
        have hdy : d.1 = y := by have := List.find?_some hd; simpa using this
        refine Or.inl (List.mem_flatMap.2 ⟨s, List.mem_cons_self, ?_⟩)
        have hm := List.mem_of_find?_eq_some hd
        rw [← hdy]
        exact hm
      · exact Or.inr h

/-- Typing a snapshot's read keeps the names and types a statement declares and puts in
    scope. -/
private theorem typeOldSnapshot_decls (s : Statement) :
    Stmt.typedDefinedVars (P := Expression) (C := Command) (match s with
      | .cmd c => .cmd (PassiveVC.Command.typeOldSnapshot c)
      | s => s) = Stmt.typedDefinedVars s ∧
    PassiveVC.Stmt.scopeDefs (match s with
      | .cmd c => .cmd (PassiveVC.Command.typeOldSnapshot c)
      | s => s) = PassiveVC.Stmt.scopeDefs s := by
  cases s with
  | cmd c =>
    dsimp only
    unfold PassiveVC.Command.typeOldSnapshot
    split
    · split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

/-- Statements whose expressions annotate every free variable have their snapshot reads typed
    already. -/
private theorem typeOldSnapshots_ann : ∀ ss : List Statement,
    Block.allSubstmts stmtAnn ss = true → PassiveVC.typeOldSnapshots ss = ss
  | [], _ => rfl
  | s :: ss, h => by
    simp only [Block.allSubstmts_cons, Bool.and_eq_true] at h
    simp only [PassiveVC.typeOldSnapshots, List.map_cons] at ⊢
    have hrest := typeOldSnapshots_ann ss h.2
    simp only [PassiveVC.typeOldSnapshots] at hrest
    rw [hrest]
    congr 1
    cases s with
    | cmd c =>
      have hc := h.1
      rw [Stmt.allSubstmts_cmd] at hc
      dsimp only
      unfold PassiveVC.Command.typeOldSnapshot
      split
      · rename_i y τ m x md
        exfalso
        simp [stmtAnn, cmdAnn, exprAnn, LExpr.freeVars] at hc
      · rfl
    | _ => rfl

/-- **The entry typing of the checked statements**: for a well-formed procedure `q` whose
    contract-wrapped statements annotate every free variable, the statements checking its body
    satisfying `StructuredPre` give the contract-wrapped statements `StmtsTyped` under the typing
    after the parameter and snapshot declarations, which the declared types of `q`'s formals
    are compatible with. -/
private theorem entry_listTy {q : Procedure} (hwf : ProcFormalsOK q)
    {body : List Statement}
    (hann : Block.allSubstmts stmtAnn (q.contractWrapped body) = true)
    (hSP : PassiveVC.StructuredPre (PassiveVC.verifyStmts q body)) :
    ∃ Γ0 D, StmtsTyped Γ0 D (q.contractWrapped body) ∧ TypingCompat (procTypes q) Γ0 := by
  let A := ProcBodyVerify.paramInits q.header ++ ProcBodyVerify.oldInits q.header
  let W := q.contractWrapped body
  have hv : PassiveVC.verifyStmts q body = A ++ W := by
    simp only [PassiveVC.verifyStmts, A, W, List.append_assoc]
  have hts : PassiveVC.typeOldSnapshots (A ++ W) = PassiveVC.typeOldSnapshots A ++ W := by
    simp only [PassiveVC.typeOldSnapshots, List.map_append] at ⊢
    have := typeOldSnapshots_ann W hann
    simp only [PassiveVC.typeOldSnapshots] at this
    rw [this]
  obtain ⟨-, ⟨⟨hR, -, hA⟩, -⟩, -, hN⟩ := hSP
  rw [hv, hts] at hR hA
  rw [hv] at hN
  -- The declarations the prefix makes, and the names it puts in scope.
  have hdecl : (PassiveVC.typeOldSnapshots A).flatMap
      (Stmt.typedDefinedVars (P := Expression) (C := Command)) =
      A.flatMap (Stmt.typedDefinedVars (P := Expression) (C := Command)) := by
    simp only [PassiveVC.typeOldSnapshots, List.flatMap_map]
    congr 1
    funext s
    exact (typeOldSnapshot_decls s).1
  have hscope : scopeAll (PassiveVC.typeOldSnapshots A) [] = scopeAll A [] := by
    simp only [PassiveVC.typeOldSnapshots, scopeAll, List.foldl_map]
    congr 1
    funext D s
    exact congrArg (· ++ D) (typeOldSnapshot_decls s).2
  refine ⟨Block.extendTyping (fun _ => none) (PassiveVC.typeOldSnapshots A), scopeAll A [],
    ⟨rhsTyped_split hR, ((Block.fvarTypesWellAnnotated_append _ _ _).1 hA).2,
      noShadow_split hN, fun y ty hy => hscope ▸ extendTyping_scope _ (fun _ _ h => by cases h)
        y ty hy⟩, fun y ty hy => ?_⟩
  rcases extendTyping_mem _ hy with hm | hm
  · rw [hdecl] at hm
    obtain ⟨s, hs, hm⟩ := List.mem_flatMap.1 hm
    have hlk := procTypes_lookup hwf
    simp only [A, ProcBodyVerify.paramInits, ProcBodyVerify.oldInits, List.mem_append,
      List.mem_map] at hs
    rcases hs with ⟨⟨x, tx⟩, hx, rfl⟩ | ⟨⟨x, tx⟩, hx, rfl⟩
    · have hd : Stmt.typedDefinedVars (P := Expression) (C := Command)
          (Statement.init x (Lambda.LTy.forAll [] tx) .nondet #[]) =
          [(x, Lambda.LTy.forAll [] tx)] := rfl
      rw [hd, List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      have hxf : (y, tx) ∈ procFormals q := by
        unfold procFormals
        simp only [Procedure.Header.getOutputOnlyParams, ListMap.toList] at hx
        exact List.mem_append.2 hx
      exact ⟨tx, rfl, (hlk _ hxf).1⟩
    · have hd : Stmt.typedDefinedVars (P := Expression) (C := Command)
          (Statement.init (CoreIdent.mkOld x.name) (Lambda.LTy.forAll [] tx)
            (.det (Lambda.LExpr.read (ExprSourceLoc.synthesized "transform") x none)) #[]) =
          [(CoreIdent.mkOld x.name, Lambda.LTy.forAll [] tx)] := rfl
      rw [hd, List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      have hxf : (x, tx) ∈ procFormals q := by
        unfold procFormals
        simp only [Procedure.Header.getInoutParams, Core.getInoutParams] at hx
        exact List.mem_append_left _ (List.mem_filter.1 hx).1
      exact ⟨tx, rfl, (hlk _ hxf).2⟩
  · cases hm

/-- The `old` names of a well-formed procedure's in-out parameters are distinct, and none is an
    in-out parameter's name. -/
private theorem inout_olds_wf {q : Procedure} (hwf : ProcFormalsOK q) :
    (q.header.getInoutParams.toList.map fun x => CoreIdent.mkOld x.1.name).Nodup ∧
      ∀ x ∈ q.header.getInoutParams.toList, ∀ y ∈ q.header.getInoutParams.toList,
        CoreIdent.mkOld x.1.name ≠ y.1 := by
  have hsub : ∀ y ∈ q.header.getInoutParams.toList, y ∈ q.header.inputs.toList := fun y hy => by
    simp only [Procedure.Header.getInoutParams, Core.getInoutParams, ListMap.toList] at hy
    exact (List.mem_filter.1 hy).1
  have hkeys : ∀ y ∈ q.header.inputs.toList, y.1 ∈ q.header.inputs.keys := fun y hy => by
    rw [ListMap.keys_eq_map_fst]; exact List.mem_map_of_mem hy
  refine ⟨?_, fun x _ y hy h => hwf.ioNotOld y.1
    (List.mem_append_left _ (hkeys y (hsub y hy))) x.1.name h.symm⟩
  have hin : (q.header.inputs.toList.map (·.1)).Nodup := by
    have := hwf.inputsNodup
    rw [ListMap.keys_eq_map_fst] at this
    exact this
  have hio : (q.header.getInoutParams.toList.map (·.1)).Nodup := by
    have hs : q.header.getInoutParams.toList.Sublist q.header.inputs.toList := by
      simp only [Procedure.Header.getInoutParams, Core.getInoutParams, ListMap.toList]
      exact List.filter_sublist
    exact (hs.map _).nodup hin
  have : (q.header.getInoutParams.toList.map fun x => CoreIdent.mkOld x.1.name) =
      (q.header.getInoutParams.toList.map (·.1)).map fun y => CoreIdent.mkOld y.name := by
    simp [List.map_map, Function.comp_def]
  rw [this]
  have hinj : ∀ (l : List CoreIdent), l.Nodup → (l.map fun y => CoreIdent.mkOld y.name).Nodup := by
    intro l
    induction l with
    | nil => intro _; exact List.nodup_nil
    | cons a l ih =>
      intro h
      rw [List.nodup_cons] at h
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih h.2⟩
      obtain ⟨b, hb, he⟩ := List.mem_map.1 hm
      exact h.1 (coreIdent_eq_of_name (CoreIdent.mkOld_injective he) ▸ hb)
  exact hinj _ hio

/-- The tree of the symexec phase's run of `q`, with its obligations' metadata extended, has
    typed definitions, for contract-wrapped statements typed under a typing `Γ0` that the
    declared types of `q`'s formals are compatible with, from start stores typed by them, given
    the text facts of `symExecProc_tree`. -/
private theorem symExecProc_nodesT {options : VerifyOptions} {E : Env} {q : Procedure}
    {body : List Statement} {opq : Bool} (hb : q.body = .structured body opq)
    (hfg : ∀ xt ∈ procFormals q, xt.2.IsGround)
    (hann : Block.allSubstmts stmtAnn (q.contractWrapped body) = true)
    (hF : ExplorerFactoryOK E.exprEnv.config.factory)
    (hGT : Block.allSubstmts (stmtGT E.exprEnv.config.factory) (q.contractWrapped body) = true)
    {free : Bool} (hfreeq : ProcNamesFree free q) (idx : Nat)
    (mark : String → MetaData Expression → MetaData Expression) {r' : Result}
    (hr' : r'.nodes = (exploreProcWith (symExecCfg options E.exprEnv.config.fuel)
        symExecMaxSteps symExecRunFuel E.exprEnv.config.factory q .unit none
        (E.exprEnv.config.factory.toArray.toList.map (·.name.name)) s!"{idx}_"
        (pol := .never) (procNamesFree := free)).result.nodes.map (fun n =>
          { n with obls := n.obls.map fun o => { o with md := mark o.label o.md } }))
    {Γ0 : VarTyping Expression} {D : List Expression.Ident}
    (hl : StmtsTyped Γ0 D (q.contractWrapped body))
    (hc : TypingCompat (procTypes q) Γ0)
    (hst : ∀ c : ExploreCfg,
      StoreT (procTypes q) (@IStore.get _ (symLang c) _ (procStartStore c q).1)) :
    NodesT r'.nodes := by
  have h := exploreProcWith_structured_nodesT (symExecCfg options E.exprEnv.config.fuel)
    symExecMaxSteps symExecRunFuel E.exprEnv.config.factory q .unit none
    (E.exprEnv.config.factory.toArray.toList.map (·.name.name)) s!"{idx}_" free hb hF hfreeq
    hfg (blockOKA_of (by
      rw [contractWrapped_eq]; exact (procStart_structured_below _ _ q _ _ hb hF.wf free hfreeq).1)
      hann hGT) hl hc (hst _) (tKeys_procTypes _ q _ _ hfreeq)
  rw [hr']
  exact nodesT_map_obls (fun o => { o with md := mark o.label o.md }) (fun _ => rfl) h

/-- **The symexec phase's obligation procedure body runs to its end.** Under the conditions of
    `symExecProc_structured_gate` on `q` and its run, for contract-wrapped statements of `q` typed
    under a typing `Γ0` (`StmtsTyped`) that the declared types of `q`'s formals and their `old`
    names (`procTypes`) are compatible with, from start stores typed by them: under every factory
    with a well-formed evaluator, `q`'s obligation procedure body, as a block, has a run
    from the empty store to its end. -/
private theorem symExecProc_terminates {options : VerifyOptions}
    {moreFns : Lambda.Factory CoreLParams}
    {p : Program} {q : Procedure} {body : List Statement} {opq : Bool}
    (hb : q.body = .structured body opq)
    (hwt : Statements.WellTyped (fun _ => none)
      (PassiveVC.typeOldSnapshots (PassiveVC.verifyStmts q body)))
    (hsnap : PassiveVC.typeOldSnapshots body = body)
    (hag : Block.allSubstmts stmtAnnGround (q.contractWrapped body) = true)
    (hnc : Statements.noCalls body = true)
    (hcl : ∀ a ∈ axiomsBefore p q, LExpr.freeVars a.2.1 = [])
    {free : Bool} (hfree : ProcNamesFree free q) {E : Env}
    (hE : symExecDeclEnv options p moreFns = some E)
    (hF : ExplorerFactoryOK E.exprEnv.config.factory)
    (hops : Block.allSubstmts (stmtOpsOK E.exprEnv.config.factory) (q.contractWrapped body) = true)
    {r0 : Result} (hr0 : symExecProcRun options p moreFns free q = some r0)
    {mark : String → MetaData Expression → MetaData Expression} {r' : Result}
    (hr' : r'.nodes = r0.nodes.map fun n =>
      { n with obls := n.obls.map fun o => { o with md := mark o.label o.md } })
    (hu' : r'.unreached = r0.unreached.map fun o => { o with md := mark o.label o.md })
    {Γ0 : VarTyping Expression} {D : List Expression.Ident}
    (hl : StmtsTyped Γ0 D (q.contractWrapped body))
    (hc : TypingCompat (procTypes q) Γ0)
    (hst : ∀ c : ExploreCfg,
      StoreT (procTypes q) (@IStore.get _ (symLang c) _ (procStartStore c q).1))
    {πo : String → Option Procedure} {F : Expression.Factory}
    (hwf : WellFormedSemanticEval (P := Expression) F) :
    ∃ ρ'' trace', StepStmtStarE Expression (EvalCommandE πo)
      (.stmts [Stmt.block "" (oblProcBody q.header.name.name r' (axiomsBefore p q)
          (symExecRestBlocks (axiomsBefore p q) r')) #[]]
        { store := fun _ => none, factory := F }) trace' (.terminal ρ'') := by
  have hr0e := symExecProcRun_some hE hr0
  obtain ⟨hfg, hann, hGT⟩ := tree_facts_pre hwt hsnap hnc hag hops
  obtain ⟨hshape, hnocont, hscoped, -, -, -, -, hroot, pre, hty⟩ :=
    symExecProc_tree (options := options) (E := E) hb hfg hann hF hGT hfree
      (symExecProcIndex p q) mark hcl (r' := r') (by rw [hr', ← hr0e]) (by rw [hu', ← hr0e])
  have hnt := symExecProc_nodesT (options := options) (E := E) hb hfg hann hF hGT hfree
    (symExecProcIndex p q) mark (r' := r') (by rw [hr', ← hr0e]) hl hc hst
  obtain ⟨σf, evs, hbr⟩ := oblProcBody_terminates hshape hnocont hroot hscoped hty hnt
    (axiomsBefore p q) hcl hwf.var
  have hblk := BigStep.BRun.cons_normal (rest := []) (BigStep.BRunS.block (l := "") (md := #[])
    hbr) BigStep.BRun.nil
  exact ⟨_, _, Core.Logic.star_core πo (BigStep.brun_star hwf.bool hblk)⟩

open Imperative.Specification.Transform in
/-- **The checked statements of a procedure are over-approximated by its obligation procedure
    body run as a block**: for a procedure `q` with a structured body without calls or loops,
    whose formals meet `ProcFormalsOK`, whose contract-wrapped statements have ground
    annotations and annotate operators at instances of the explored factory's functions, with
    the axioms before it closed, under the environment `E` of `p`'s declarations whose factory
    meets `ExplorerFactoryOK`, and a complete run `r0` of the symexec phase on `q`, marked by
    `mark` (which extends metadata) into `r'`: the statement list checking `q`'s body against its
    contract, when it satisfies `StructuredPre`, is over-approximated, from the empty store where
    the axioms and `distinct` declarations before `q` hold and the extra functions are modeled
    (`SymExecEntry`), by the single statement that runs `r'`'s obligation procedure body as an
    unlabeled block, the source under `π` and the target under `πo`. -/
private theorem symExecProc_structured_overapproximatesTraces_block {options : VerifyOptions}
    {moreFns : Lambda.Factory CoreLParams} {p : Program} {q : Procedure} {body : List Statement}
    {opq : Bool} (hb : q.body = .structured body opq)
    (hsnap : PassiveVC.typeOldSnapshots body = body)
    (hag : Block.allSubstmts stmtAnnGround (q.contractWrapped body) = true)
    (hwfq : ProcFormalsOK q)
    (hnc : Statements.noCalls body = true) (hnl : Block.noLoops body = true)
    (hcl : ∀ a ∈ axiomsBefore p q, LExpr.freeVars a.2.1 = [])
    {free : Bool} (hfree : ProcNamesFree free q) {E : Env}
    (hE : symExecDeclEnv options p moreFns = some E)
    (hF : ExplorerFactoryOK E.exprEnv.config.factory)
    (hops : Block.allSubstmts (stmtOpsOK E.exprEnv.config.factory) (q.contractWrapped body) = true)
    {r0 : Result} (hr0 : symExecProcRun options p moreFns free q = some r0)
    (hc0 : r0.completeness = .complete)
    {mark : String → MetaData Expression → MetaData Expression}
    (hmark : ∀ l md, ∃ ext, mark l md = md ++ ext) {r' : Result}
    (hr' : r'.nodes = r0.nodes.map fun n =>
      { n with obls := n.obls.map fun o => { o with md := mark o.label o.md } })
    (hu' : r'.unreached = r0.unreached.map fun o => { o with md := mark o.label o.md })
    (π πo : String → Option Procedure) (params : Core.Logic.InitEnvWFParams) :
    OverapproximatesTraces2UptoWhen PassiveVC.ClaimReflectedMdExt (fun _ _ => True)
      (SymExecEntry p q E)
      (fun _ _ => True) (Core.Logic.EventLang.coreBlock π) (Core.Logic.EventLang.coreBlock πo)
      (fun _ => some
        [Stmt.block "" (oblProcBody q.header.name.name r' (axiomsBefore p q)
            (symExecRestBlocks (axiomsBefore p q) r')) #[]])
      (fun ss => ss = PassiveVC.verifyStmts q body ∧ PassiveVC.StructuredPre ss)
      params oblEntryParams := by
  obtain ⟨hnd, hdis⟩ := inout_olds_wf hwfq
  intro st st' hT hpre ρ₀ ρ₀' hRin hwf
  cases Option.some.inj hT
  obtain ⟨rfl, hSP⟩ := hpre
  obtain ⟨rfl, hent⟩ := hRin
  have hwf0 : WellFormedSemanticEval (P := Expression) ρ₀.factory :=
    hwf.toWellFormedSemanticEval
  have hρ : ({ ρ₀ with store := fun _ => none } : Imperative.Env Expression) =
      { store := fun _ => none, factory := ρ₀.factory } := by cases ρ₀; rfl
  refine ⟨fun c trace hrun => ?_, fun ρ' trace _ => ?_, fun lbl ρ' trace hrun => ?_, ?_⟩
  · by_cases hcl' : ∃ k a e, WP.ClaimK k a e trace
    · obtain ⟨k, a, e, hk⟩ := hcl'
      obtain ⟨-, c', ext, e', evs', hr, hk'⟩ :=
        symExecProc_structured_failingPrefix (πo := πo) hb hSP.2.1 hsnap hag hwfq hnc hnl hcl hfree
          hE hF hops hr0 hc0 hmark hr' hu' hnd hdis hwf0 hSP.1
        (fun x hx => Option.isNone_iff_eq_none.1 (hwf.defsUndefined x hx)) hent hrun hk
      refine ⟨c', evs', hr, fun k₂ a₂ e₂ hk₂ => ?_⟩
      obtain ⟨rfl, rfl, rfl⟩ := PassiveVC.claimK_unique hk hk₂
      exact ⟨ext, e', hk'⟩
    · exact ⟨_, [], .refl _, fun k a e hk => absurd ⟨k, a, e, hk⟩ hcl'⟩
  · obtain ⟨Γ0, D, hl, hc⟩ := entry_listTy hwfq (stmtAnn_of_structuredPre hSP.2.1 hsnap) hSP
    obtain ⟨ρ'', trace', hr⟩ := symExecProc_terminates (πo := πo) hb hSP.2.1 hsnap hag hnc hcl
      hfree
      hE hF hops hr0 hr' hu' hl hc (procStartStore_typed hwfq) hwf0
    exact ⟨ρ'', trace', hρ ▸ hr, trivial, trivial⟩
  · exact absurd hrun (Core.WP.wp_noExit π hSP.2.2.1 ρ₀ lbl ρ' trace)
  · rw [hρ]
    exact symExecProc_structured_gate hb hSP.2.1 hsnap hag hnc hcl hfree hE hF hops hr0 hr' hu'
      hwf.toWellFormedSemanticEval

/-- **The symexec phase's obligation procedure body has no escaping `exit` and is well formed
    to run from the empty store**: under the conditions of `symExecProc_structured_gate` on `q` and
    its run, `q`'s obligation procedure body has no `exit` that escapes it, and meets
    `BlockInitEnvWF` from the empty store and every factory whose evaluator is well formed, under
    gate parameters with no reserved identifier prefix and every operator declared. -/
private theorem symExecProc_body_facts {options : VerifyOptions}
    {moreFns : Lambda.Factory CoreLParams}
    {p : Program} {q : Procedure} {body : List Statement} {opq : Bool}
    (hb : q.body = .structured body opq)
    (hwt : Statements.WellTyped (fun _ => none)
      (PassiveVC.typeOldSnapshots (PassiveVC.verifyStmts q body)))
    (hsnap : PassiveVC.typeOldSnapshots body = body)
    (hag : Block.allSubstmts stmtAnnGround (q.contractWrapped body) = true)
    (hnc : Statements.noCalls body = true)
    (hcl : ∀ a ∈ axiomsBefore p q, LExpr.freeVars a.2.1 = [])
    {free : Bool} (hfree : ProcNamesFree free q) {E : Env}
    (hE : symExecDeclEnv options p moreFns = some E)
    (hF : ExplorerFactoryOK E.exprEnv.config.factory)
    (hops : Block.allSubstmts (stmtOpsOK E.exprEnv.config.factory) (q.contractWrapped body) = true)
    {r0 : Result} (hr0 : symExecProcRun options p moreFns free q = some r0)
    {mark : String → MetaData Expression → MetaData Expression} {r' : Result}
    (hr' : r'.nodes = r0.nodes.map fun n =>
      { n with obls := n.obls.map fun o => { o with md := mark o.label o.md } })
    (hu' : r'.unreached = r0.unreached.map fun o => { o with md := mark o.label o.md }) :
    Block.exitsCoveredByBlocks [] (oblProcBody q.header.name.name r' (axiomsBefore p q)
        (symExecRestBlocks (axiomsBefore p q) r')) ∧
    ∀ {params : Core.Logic.InitEnvWFParams}, params.prefixIdents = [] →
      params.declaredFuncs = (fun _ => true) →
      ∀ {M : Expression.Factory}, WellFormedSemanticEval (P := Expression) M →
      Core.Logic.BlockInitEnvWF params
        (oblProcBody q.header.name.name r' (axiomsBefore p q)
          (symExecRestBlocks (axiomsBefore p q) r'))
        { store := fun _ => none, factory := M } := by
  have hr0e := symExecProcRun_some hE hr0
  obtain ⟨hfg, hann, hGT⟩ := tree_facts_pre hwt hsnap hnc hag hops
  obtain ⟨hshape, hnocont, -, -, -, -, -, hroot, pre, hty⟩ :=
    symExecProc_tree (options := options) (E := E) hb hfg hann hF hGT hfree
      (symExecProcIndex p q) mark hcl (r' := r') (by rw [hr', ← hr0e]) (by rw [hu', ← hr0e])
  exact ⟨oblProcBody_exitsCovered hshape hnocont hroot hty _ hcl,
    fun hpi hdf _ hM => oblProcBody_initEnvWF hshape hnocont hroot hty _ hcl hpi hdf hM⟩

open Imperative.Specification.Transform in
/-- **The checked statements of a procedure are over-approximated by its obligation procedure
    body**: for a procedure `q` with a structured body without calls or loops, its annotations
    ground and its operators typed under the explored factory `E` (which `ExplorerFactoryOK`
    holds of), its formals well formed and its names free of the explorer's prefix as `free`
    says, the axioms before it closed, the phase's complete run `r0` of it, and `r'` that run
    with each obligation's metadata extended by `mark`, the statement list checking `q`'s body
    against its contract, when it
    satisfies `StructuredPre`, is over-approximated by `r'`'s obligation procedure body itself
    from the empty store where the axioms and `distinct` declarations before `q` hold and the
    extra functions are modeled (`SymExecEntry`), the source under `π` and the target under
    `πo`: every finite run has a finite run of the body reflecting its last failure up to
    metadata, every terminating run a terminating run of the body, there is no exiting run, and
    the body meets `BlockInitEnvWF (PassiveVC.cfgTgtParams params)` there. -/
private theorem symExecProc_structured_overapproximatesTraces_gen {options : VerifyOptions}
    {moreFns : Lambda.Factory CoreLParams} {p : Program} {q : Procedure} {body : List Statement}
    {opq : Bool} (hb : q.body = .structured body opq)
    (hsnap : PassiveVC.typeOldSnapshots body = body)
    (hag : Block.allSubstmts stmtAnnGround (q.contractWrapped body) = true)
    (hwfq : ProcFormalsOK q)
    (hnc : Statements.noCalls body = true) (hnl : Block.noLoops body = true)
    (hcl : ∀ a ∈ axiomsBefore p q, LExpr.freeVars a.2.1 = [])
    {free : Bool} (hfree : ProcNamesFree free q) {E : Env}
    (hE : symExecDeclEnv options p moreFns = some E)
    (hF : ExplorerFactoryOK E.exprEnv.config.factory)
    (hops : Block.allSubstmts (stmtOpsOK E.exprEnv.config.factory) (q.contractWrapped body) = true)
    {r0 : Result} (hr0 : symExecProcRun options p moreFns free q = some r0)
    (hc0 : r0.completeness = .complete)
    {mark : String → MetaData Expression → MetaData Expression}
    (hmark : ∀ l md, ∃ ext, mark l md = md ++ ext) {r' : Result}
    (hr' : r'.nodes = r0.nodes.map fun n =>
      { n with obls := n.obls.map fun o => { o with md := mark o.label o.md } })
    (hu' : r'.unreached = r0.unreached.map fun o => { o with md := mark o.label o.md })
    (π πo : String → Option Procedure) (params : Core.Logic.InitEnvWFParams) :
    OverapproximatesTraces2UptoWhen PassiveVC.ClaimReflectedMdExt (fun _ _ => True)
      (SymExecEntry p q E)
      (fun _ _ => True) (Core.Logic.EventLang.coreBlock π) (Core.Logic.EventLang.coreBlock πo)
      (fun _ => some (oblProcBody q.header.name.name r' (axiomsBefore p q)
        (symExecRestBlocks (axiomsBefore p q) r')))
      (fun ss => ss = PassiveVC.verifyStmts q body ∧ PassiveVC.StructuredPre ss)
      params (PassiveVC.cfgTgtParams params) :=
  Core.Specification.overapproximatesTraces_body_of_block "" #[]
    (symExecProc_structured_overapproximatesTraces_block hb hsnap hag hwfq hnc hnl hcl hfree hE hF
      hops hr0 hc0 hmark hr' hu' π πo params)
    (fun _ _ hT ⟨hst, hSP⟩ => by
      cases Option.some.inj hT
      subst hst
      exact (symExecProc_body_facts hb hSP.2.1 hsnap hag hnc hcl hfree hE hF hops hr0 hr'
        hu').1)
    (fun _ _ _ _ => trivial)
    (fun st _ hT hpre ρ ρ' hR hwf => by
      cases Option.some.inj hT
      obtain ⟨rfl, hSP⟩ := hpre
      obtain ⟨rfl, -, -⟩ := hR
      have hρ : ({ ρ with store := fun _ => none } : Imperative.Env Expression) =
          { store := fun _ => none, factory := ρ.factory } := by cases ρ; rfl
      rw [hρ]
      exact (symExecProc_body_facts hb hSP.2.1 hsnap hag hnc hcl hfree hE hF hops hr0 hr'
        hu').2 rfl rfl hwf.toWellFormedSemanticEval)

end -- public section

end Core.SymExec
