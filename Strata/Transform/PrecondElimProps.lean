/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

module

public import Strata.Transform.PrecondElim
public import Strata.Transform.CoreTransformProps
import all Strata.Transform.PrecondElim
import all Strata.Transform.CoreTransformProps
import all Strata.Languages.Core.NameSets
import Strata.Util.NameProofs
import Strata.Languages.Core.ProgramProps
public import Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenoteSubst
import all Strata.DL.Lambda.LExpr

/-! # Properties of precondition elimination

Key results:

* `precondElim_procNamesUnique` — precondition elimination keeps procedure names unique.
* `lazyGuard_denote` — a lazy guard denotes its precondition. -/

public section

namespace Core
namespace PrecondElim

open Transform

/-- The names of the procedures of `ds`, in order. -/
private def procNames (ds : List Decl) : List String := ds.filterMap Decl.procName?

/-- The procedure names of an append are those of its parts. -/
private theorem procNames_append (a b : List Decl) :
    procNames (a ++ b) = procNames a ++ procNames b := List.filterMap_append

/-- The procedure names of a cons: the head's name, if it is a procedure, then the tail's. -/
private theorem procNames_cons (d : Decl) (l : List Decl) :
    procNames (d :: l) = (Decl.procName? d).toList ++ procNames l := by
  cases h : Decl.procName? d <;> simp [procNames, h]

/-- Without a block tag, `insertBeforeRun` appends. -/
theorem insertBeforeRun_none (acc : Array Decl) (ds : List Decl) :
    insertBeforeRun acc none ds = acc ++ ds.toArray := by simp [insertBeforeRun]

/-- `insertBeforeRun acc tag ds` holds the declarations of `acc` and `ds`, in another order. -/
theorem insertBeforeRun_perm (acc : Array Decl) (tag : Option String) (ds : List Decl) :
    (insertBeforeRun acc tag ds).toList.Perm (acc.toList ++ ds) := by
  have key : ∀ (L : List Decl) (n : Nat), ((L.take n ++ ds) ++ L.drop n).Perm (L ++ ds) :=
    fun L n => by
      rw [List.append_assoc]
      refine (List.Perm.append_left _ List.perm_append_comm).trans ?_
      rw [← List.append_assoc, List.take_append_drop]
  cases tag with
  | none => simp [insertBeforeRun]
  | some _ =>
    simp only [insertBeforeRun, Array.toList_append, Array.toList_extract,
      List.extract_eq_take_drop, List.drop_zero]
    rw [List.take_of_length_le (l := List.drop _ _) (by simp)]
    exact key _ _

/-- A declaration of `insertBeforeRun acc tag ds` is one of `acc` or of `ds`. -/
theorem mem_insertBeforeRun {acc : Array Decl} {tag : Option String} {ds : List Decl}
    {d : Decl} (h : d ∈ (insertBeforeRun acc tag ds).toList) : d ∈ acc.toList ∨ d ∈ ds :=
  List.mem_append.1 ((insertBeforeRun_perm acc tag ds).mem_iff.1 h)

/-- `insertBeforeRun acc tag ds` has the procedure names of `acc`, in order, when `ds` holds no
    procedure. -/
private theorem procNames_insertBeforeRun (acc : Array Decl) (tag : Option String)
    {ds : List Decl} (h : procNames ds = []) :
    procNames (insertBeforeRun acc tag ds).toList = procNames acc.toList := by
  cases tag with
  | none => simp [insertBeforeRun, procNames_append, h]
  | some _ =>
    simp only [insertBeforeRun, Array.toList_append, Array.toList_extract,
      List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero, procNames_append, h,
      List.append_nil]
    rw [List.take_of_length_le (l := List.drop _ _) (by simp), ← procNames_append,
      List.take_append_drop]

/-- The well-formedness lemmas `mkWFLemmas` builds contain no procedure. -/
private theorem procNames_mkWFLemmas (taken : Std.HashSet String) (fns : List Function)
    (typeArgs : List Lambda.TyIdentifier) (binders : List (Expression.Ident × Lambda.LMonoTy))
    (stmts : List Statement) : procNames (mkWFLemmas taken fns typeArgs binders stmts) = [] := by
  unfold mkWFLemmas
  simp only [procNames, List.filterMap_reverse, List.reverse_eq_nil_iff]
  refine List.foldlRecOn (motive := fun (b : List Expression.Expr × Std.HashSet String ×
    List Decl) => b.2.2.filterMap Decl.procName? = []) _ _ rfl
    fun ⟨hyps, names, lemmas⟩ hb s _ => ?_
  simp only [mkWFLemmasStep]
  split <;> simp_all [Decl.procName?]

/-- The function well-formedness lemmas `mkFuncWFLemmas` builds contain no procedure. -/
private theorem procNames_mkFuncWFLemmas (F : @Lambda.Factory CoreLParams)
    (tyTaken taken : Std.HashSet String) (block : List Function) (func : Function)
    (md : Imperative.MetaData Expression) :
    procNames (mkFuncWFLemmas F tyTaken taken block func md) = [] := by
  unfold mkFuncWFLemmas
  split
  · exact procNames_mkWFLemmas ..
  · rfl

/-- The procedures of `ds` have distinct names, all in `taken`. -/
private def Inv (taken : Std.HashSet String) (ds : List Decl) : Prop :=
  (procNames ds).Nodup ∧ ∀ x ∈ procNames ds, x ∈ taken

/-- Precondition elimination keeps procedure names unique, whichever type-variable names
    `tyTaken` it avoids: when no two procedures of `p` share a name, no two procedures of the
    program it returns share a name. -/
theorem precondElim_procNamesUnique (p : Program) (mode : ContractWFMode)
    (tyTaken : Std.HashSet String) (hu : p.ProcNamesUnique) :
    Post (PrecondElim.precondElim p mode tyTaken) (fun r => r.2.ProcNamesUnique) := by
  have hI : Inv (Std.HashSet.ofList p.takenNamesAndFuncs) p.decls := by
    refine ⟨(Program.procNamesUnique_iff p).1 hu, fun x hx => ?_⟩
    obtain ⟨d, hd, hx⟩ := List.mem_filterMap.1 hx
    cases d <;> simp only [Decl.procName?, reduceCtorEq, Option.some.injEq] at hx
    subst hx
    exact Std.HashSet.mem_ofList.2 (List.contains_iff_mem.2 (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem
        (List.mem_flatMap.2 ⟨_, hd, List.mem_singleton_self _⟩))))))
  have htry : ∀ {α : Type} (x : CoreTransformM α) (H : Err → CoreTransformM α) (Q : α → Prop),
      Post x Q → (∀ e, Post (H e) Q) → Post (tryCatch x H) Q := by
    intro α x H Q hx hH σ a σ' hr
    simp only [tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
      ExceptT.tryCatch, ExceptT.mk, bind, StateT.bind] at hr
    rcases hxs : x σ with ⟨_ | b, s⟩ <;> rw [hxs] at hr
    · exact hH _ _ _ _ hr
    · exact (ok_pair_inj hr).1 ▸ hx _ _ _ hxs
  have hfresh : ∀ {F tyTaken taken proc wfProc labels},
      mkContractWFProc F tyTaken taken proc = some (wfProc, labels) →
        wfProc.header.name.name ∉ taken := by
    intro F tyTaken taken proc wfProc labels h
    unfold mkContractWFProc at h
    dsimp only at h
    split at h
    · cases h
    · generalize hf : List.foldl _ (([] : List Statement), taken, ([] : List String)) _ = r at h
      have hsub : ∀ x ∈ taken, x ∈ r.2.1 := by
        rw [← hf]
        refine List.foldlRecOn (motive := fun (b : List Statement × Std.HashSet String ×
          List String) => ∀ x ∈ taken, x ∈ b.2.1) _ _ (fun _ h => h) fun ⟨_, _, _⟩ hb s _ => ?_
        split
        · exact fun x hx => Std.HashSet.mem_insert.2 (.inr (hb x hx))
        · exact hb
      obtain ⟨revStmts, names, revLabels⟩ := r
      cases h
      exact fun hm => Strata.Name.freshName_not_mem names _ (hsub _ hm)
  have hof : ∀ {t t' : Std.HashSet String} {ds ds' : List Decl}, Inv t ds →
      procNames ds' = procNames ds → (∀ x ∈ t, x ∈ t') → Inv t' ds' :=
    fun h he ht => ⟨he ▸ h.1, fun x hx => ht x (h.2 x (he ▸ hx))⟩
  unfold PrecondElim.precondElim
  refine Post.bind (Post.true _) fun _ _ => ?_
  refine Post.bind (Q₁ := fun e => match e with
    | .error r => r.2.ProcNamesUnique | .ok r => r.2.ProcNamesUnique) ?_
    fun e he => by cases e <;> exact Post.pure he
  refine htry _ _ _ (Post.bind (Q₁ := fun r => (procNames r.2.1).Nodup) ?_ fun r hr => ?_)
    fun _ => Post.bind (Post.true _) fun _ _ => Post.bind Post.throw fun _ h => (h : False).elim
  · unfold precondElim.transformDecls
    refine Post.bind (Post.forIn_loop (fun b => Inv b.1 (b.2.1.toList ++ b.2.2.2.2))
      (fun b => (procNames b.2.1.toList).Nodup) (fun b => b.2.2.2.2.length) (by simpa using hI) ?_)
      fun r hr => Post.pure hr
    rintro ⟨taken, acc, changed, wfLabels, _ | ⟨d, rest⟩⟩ hI <;> dsimp only at hI ⊢
    · exact Post.pure (by simpa [Inv] using hI.1)
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, dite_true, List.head_cons, List.tail_cons]
      cases d
      case' type t _ => cases t
      all_goals
        repeat' first
          | (simp only [pure_bind])
          | exact Post.bind Post.throw fun _ h => (h : False).elim
          | (refine Post.bind (Post.true _) fun _ _ => ?_)
          | split
      all_goals refine Post.pure ⟨?_, Nat.lt_succ_self _⟩
      all_goals first
        | exact hof hI (by simp [procNames_append, procNames_cons, Decl.procName?,
            procNames_mkWFLemmas, procNames_mkFuncWFLemmas, mkContractWFLemmas,
            insertBeforeRun_none, procNames_insertBeforeRun]) fun _ hx => by
            first | exact hx | exact Std.HashSet.mem_insertMany_of_mem hx
        | generalize hf : List.foldl _ (([] : List (List Decl)), taken) _ = r
          have hr : procNames r.1.reverse.flatten = [] ∧ ∀ y ∈ taken, y ∈ r.2 := hf ▸
            List.foldlRecOn (motive := fun (b : List (List Decl) × Std.HashSet String) =>
              procNames b.1.reverse.flatten = [] ∧ ∀ y ∈ taken, y ∈ b.2) _ _ ⟨rfl, fun _ h => h⟩
              fun ⟨dss, t⟩ ⟨h1, h2⟩ func _ => ⟨by simp [procNames_append, h1,
                procNames_mkFuncWFLemmas], fun y hy => Std.HashSet.mem_insertMany_of_mem (h2 y hy)⟩
          generalize hg : List.foldl _ (([] : List (Option Function × Function)), r.2) _ = g
          have hgt : ∀ y ∈ r.2, y ∈ g.2 := hg ▸ List.foldlRecOn (motive := fun (b : List
            (Option Function × Function) × Std.HashSet String) => ∀ y ∈ r.2, y ∈ b.2) _ _
            (fun _ h => h) fun ⟨gs, t⟩ h func _ => by
              dsimp only
              split
              · exact fun y hy => Std.HashSet.mem_insert.2 (.inr (h y hy))
              · exact h
          have hu : ∀ (l : List Function) md, procNames (l.map (Decl.func · md)).reverse = [] := by
            simp [procNames, List.filterMap_map, Function.comp_def, Decl.procName?]
          exact hof hI (by simp [procNames_append, procNames_cons, Decl.procName?, hr.1, hu])
            fun y hy => hgt y (hr.2 y hy)
        | have hn := hfresh ‹mkContractWFProc _ _ _ _ = _›
          simp only [Inv, procNames_append, procNames_cons, Decl.procName?, Array.toList_push,
            insertBeforeRun,
            Array.toList_append, Option.toList_some, List.append_assoc,
            List.singleton_append] at hI ⊢
          refine ⟨(List.nodup_cons.2 ⟨fun h => hn (hI.2 _ h), hI.1⟩).perm List.perm_middle.symm,
            fun x hx => Std.HashSet.mem_insertMany_of_mem ?_⟩
          rcases List.mem_cons.1 (List.perm_middle.subset hx) with rfl | h
          · exact Std.HashSet.mem_insert_self
          · exact Std.HashSet.mem_insert.2 (.inr (hI.2 _ h))
  refine Post.bind (Post.true _) fun _ _ => Post.pure ((Program.procNamesUnique_iff _).2 ?_)
  rw [freshenCheckLabels, List.filterMap_map]
  rwa [show Decl.procName? ∘ _ = Decl.procName? from funext fun d => by cases d <;> rfl]

open Lambda in
/-- A lazy guard denotes its precondition: in every interpretation and valuation,
    `forall _ : bool :: pre` (`lazyGuard pre`) has the value of `pre`, since the bound
    variable does not occur in the lifted `pre` and `bool` is nonempty. -/
theorem lazyGuard_denote {tc : TyConstrInterp} {op : OpInterp tc}
    {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal} {Δ : List LMonoTy}
    (bv : BVarVal tc vt Δ) {pre : Expression.Expr} (h : LExpr.HasTypeA Δ pre .bool)
    (h' : LExpr.HasTypeA Δ (lazyGuard pre) .bool) :
    LExpr.denote tc op fv vt bv (lazyGuard pre) .bool h' =
      LExpr.denote tc op fv vt bv pre .bool h := by
  have hq : LExpr.HasTypeA (T := CoreLParams) Δ
      (.quant default .all LExpr.lazyGuardBinder (some .bool)
      (.bvar default 0) (LExpr.liftBVars 1 pre)) .bool := h'
  have hb := (HasTypeA.quant_inv hq).2.2.2
  have key x := liftBVars_denote tc op fv vt (Δ₁ := []) (Δ_insert := [.bool]) h hb .nil
    (.cons x .nil) bv
  cases hp : LExpr.denote tc op fv vt bv pre .bool h
  · exact denote_quant_all_false bv hb hq true ((key true).trans hp)
  · exact denote_quant_all_true bv hb hq fun x => (key x).trans hp

end PrecondElim
end Core

end
