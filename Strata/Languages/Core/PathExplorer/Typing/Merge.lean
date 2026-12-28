/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.Typing.Structured
public import Strata.Languages.Core.PathExplorerFresh
import all Strata.Languages.Core.PathExplorer.Typing.Core
import all Strata.Languages.Core.PathExplorer.Typing.Structured
import all Strata.Languages.Core.PathExplorer.Typing.Loop
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerProps
import all Strata.Languages.Core.PathExplorerMerging
import all Strata.Languages.Core.SymExec
import all Strata.DL.Imperative.InterpreterConfig
import Strata.DL.Imperative.InterpreterConfigProps

/-! # Merges keep a path typed

A merge of the two branches of a structured `if` (`mergeBranches`) keeps what a path still to
run keeps (`LiveT`): the merged path's configuration is typed by its declared types
(`CfgTyped`), its path state is `PathT`, and no declared type is a symbol's
(`structured_mergeBranches_liveT`). For every body shape, a merge of `PathT` branches whose
environments, as each brings them to the merge, are typed by their declared types is `PathT`
with a typed store (`mergeBranches_typed`). The two branches record one declared type for each
variable whose values differ (`mergeBranches_types`), so the merged store holds, for
each variable, the then-branch's value, the `if` of the fork's guard over the two values, or a
symbol of the variable's declared type defined as that `if` (`nameJoinValues`); the merged path
condition holds the branches' entries guarded by the fork's guard, which is Boolean; and the
merged definitions and memo are the branches' and the new symbols'. -/

namespace Core.SymExec

open Imperative Lambda

section Merge

variable {scfg : ExploreCfg}

/-- Recording a definition keeps `MemoTy`: the memo records the definition's symbol at the type
    the symbol carries. -/
private theorem memoTy_insertDef {m : Memo} (h : MemoTy m) (d : Def) :
    MemoTy (m.insertDef d) := by
  unfold Memo.insertDef
  split
  · next _ _ ty hs =>
    exact h.insert (by
      rw [hs]
      exact .read (by intro c hc; simp [Lambda.LocShape.children_identifier] at hc))
  · exact h

/-- Recording a list of definitions keeps `MemoTy`. -/
private theorem memoTy_foldl_insertDef {m : Memo} (h : MemoTy m) :
    ∀ l : List Def, MemoTy (l.foldl Memo.insertDef m) := by
  intro l
  induction l generalizing m with
  | nil => exact h
  | cons d l ih => exact ih (memoTy_insertDef h d)

/-- `true` is Boolean. -/
private theorem true_hasTypeA : LExpr.HasTypeA [] Core.true .bool := by
  rw [LExpr.HasTypeA_iff_typeCheck]
  simp only [Core.true, LExpr.boolConst, LExpr.typeCheck_const, Option.ite_none_right_eq_some,
    Option.some.injEq]
  exact ⟨rfl, rfl⟩

/-- What naming a join's merged values keeps, with the then-branch's declared types `ta`: the
    store is typed by `ta`, every definition is `DefTy`, and every symbol named so far has the
    type it carries. -/
private def NameT (ta : Std.TreeMap CoreIdent LMonoTy identCmp) (acc : NameAcc scfg) : Prop :=
  (letI := symLang scfg; StoreT ta acc.1.get) ∧ (∀ d ∈ acc.2.1, DefTy d) ∧
    ∀ p ∈ acc.2.2.2.2, ∀ ty, symType? p.2 = some ty → LExpr.HasTypeA [] p.2 ty

/-- A symbol `mkSym` gives has the type it carries. -/
private theorem mkSym_hasTypeA (pre : String) (k : Nat) (ty : LMonoTy) (name : String) :
    LExpr.HasTypeA [] (mkSym pre k ty name) ty := by
  rw [mkSym_eq]
  exact .read (by intro c hc; simp [Lambda.LocShape.children_identifier] at hc)

/-- One naming step keeps `NameT`, for a merged value `v` of `x` that has every type both
    branches declare `x` at. -/
private theorem nameJoinStep_typed (ta tb : Std.TreeMap CoreIdent LMonoTy identCmp)
    (acc : NameAcc scfg) (x : CoreIdent) (v : Expression.Expr)
    (hv : ∀ ty, ta[x]? = some ty → tb[x]? = some ty → LExpr.HasTypeA [] v ty)
    (h : NameT ta acc) : NameT ta (nameJoinStep ta tb acc (x, v)) := by
  letI := symLang scfg
  obtain ⟨σ, defs, k, un, named⟩ := acc
  obtain ⟨hs, hd, hn⟩ := h
  simp only [nameJoinStep]
  split
  · exact ⟨hs, hd, hn⟩
  · split
    · next ty ty' hta htb =>
      split
      · next hty =>
        have hty' : ty = ty' := beq_iff_eq.mp hty
        subst hty'
        have hvt := hv ty hta htb
        have hupd : ∀ w, LExpr.HasTypeA [] w ty → StoreT ta (σ.update x w).get := by
          intro w hw
          rw [IStore.get_update]
          exact storeT_update hs (fun τ hτ => by rw [hta] at hτ; cases hτ; exact hw) ⟨ty, hta⟩
        split
        · next p s hf =>
          have hps := List.find?_some hf
          simp only [Bool.and_eq_true, beq_iff_eq] at hps
          exact ⟨hupd s (hn _ (List.mem_of_find?_eq_some hf) ty hps.2), hd, hn⟩
        · refine ⟨hupd _ (mkSym_hasTypeA _ _ _ _), fun d hd' => ?_, fun p hp ty' hp' => ?_⟩
          · rcases List.mem_cons.1 hd' with rfl | hd'
            · exact ⟨_, _, _, mkSym_eq _ _ _ _, hvt⟩
            · exact hd d hd'
          · rcases List.mem_cons.1 hp with rfl | hp
            · simp only [mkSym_eq, symType?, Option.some.injEq] at hp'
              subst hp'
              exact mkSym_hasTypeA _ _ _ _
            · exact hn p hp ty' hp'
      · exact ⟨hs, hd, hn⟩
    · exact ⟨hs, hd, hn⟩

/-- Naming a join's merged values keeps `PathT` and a store typed by the then-branch's declared
    types `ta`, when every merged value has every type both branches declare its variable at. -/
private theorem nameJoinValues_typed (next : Nat) (ta tb : Std.TreeMap CoreIdent LMonoTy identCmp)
    (ds : List (CoreIdent × Expression.Expr)) (env : @IEnv Expression (symLang scfg))
    (st : PathState) (hst : PathT st)
    (hds : ∀ p ∈ ds, ∀ ty, ta[p.1]? = some ty → tb[p.1]? = some ty →
      LExpr.HasTypeA [] p.2 ty)
    (hstore : letI := symLang scfg; StoreT ta env.store.get) :
    PathT (nameJoinValues next ta tb ds env st).2.1 ∧
      (letI := symLang scfg; StoreT ta (nameJoinValues next ta tb ds env st).1.store.get) := by
  letI := symLang scfg
  have hfold : ∀ (l : List (CoreIdent × Expression.Expr)), (∀ p ∈ l, p ∈ ds) →
      ∀ acc : NameAcc scfg, NameT ta acc →
        NameT ta (l.foldl (nameJoinStep (scfg := scfg) ta tb) acc) := by
    intro l
    induction l with
    | nil => intro _ acc h; exact h
    | cons p l ih =>
      intro hl acc h
      exact ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) _
        (nameJoinStep_typed ta tb acc p.1 p.2 (hds p (hl p List.mem_cons_self)) h)
  obtain ⟨h1, h2, -⟩ := hfold ds (fun _ h => h) (env.store, st.defs, next, 0, [])
    ⟨hstore, hst.defs, by simp⟩
  have hms := nameJoinValues_memoSound next ta tb ds env st hst.memoSound
  simp only [nameJoinValues] at hms ⊢
  exact ⟨⟨h2, hst.segment, memoTy_foldl_insertDef hst.memo _, hms, hst.pc⟩, h1⟩

/-- The merged path condition is Boolean when both branches' are. -/
private theorem mergeEnvs_pcT {j : Join} {ea eb em : @IEnv Expression (symLang scfg)}
    {sa sb st : PathState} {ds : List (CoreIdent × Expression.Expr)}
    (h : mergeEnvs j ea eb sa sb = some (em, st, ds))
    (ha : ∀ p ∈ sa.pc, LExpr.HasTypeA [] p.2.1 .bool)
    (hb : ∀ p ∈ sb.pc, LExpr.HasTypeA [] p.2.1 .bool) :
    ∀ p ∈ st.pc, LExpr.HasTypeA [] p.2.1 .bool := by
  obtain ⟨ownA, ownB, base, la, lb, ma, mb, hpa, -, -⟩ := mergeEnvs_shape h
  have hg : LExpr.HasTypeA [] j.guard .bool := ha (la, j.guard, ma) (by rw [hpa]; simp)
  obtain ⟨_, _, _, rfl, -⟩ := mergeEnvs_some h
  intro p hp
  simp only [List.mem_append, guardEntries, List.mem_map] at hp
  rcases hp with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | hp
  · exact .ite hg true_hasTypeA (hb q (List.mem_of_mem_take ((List.dropLast_prefix _).subset hq)))
  · exact .ite hg (ha q (List.mem_of_mem_take ((List.dropLast_prefix _).subset hq))) true_hasTypeA
  · exact ha p (List.mem_of_mem_drop hp)

/-- A merge of two `PathT` path states is `PathT`. -/
private theorem mergeEnvs_pathT {j : Join} {ea eb em : @IEnv Expression (symLang scfg)}
    {sa sb st : PathState} {ds : List (CoreIdent × Expression.Expr)}
    (h : mergeEnvs j ea eb sa sb = some (em, st, ds)) (ha : PathT sa) (hb : PathT sb) :
    PathT st := by
  have hsound := mergeEnvs_memoSound h ha.memoSound
  have hpc := mergeEnvs_pcT h ha.pc hb.pc
  obtain ⟨_, _, _, rfl, -⟩ := mergeEnvs_some h
  refine ⟨fun d hd => (mem_mergeDefs hd).elim (ha.defs d) (hb.defs d), (fun _ h => by cases h),
    ?_, hsound, hpc⟩
  simp only [mergeMemo]
  exact memoTy_foldl_insertDef ha.memo _

/-- The merged store is typed by the then-branch's declared types `ta` when the fork's guard is
    Boolean, both stores are typed (by `ta` and `tb`), and `ta` and `tb` agree on every variable
    the merge reports. -/
private theorem mergeEnvs_storeT {j : Join} {ea eb em : @IEnv Expression (symLang scfg)}
    {sa sb st : PathState} {ds : List (CoreIdent × Expression.Expr)}
    (h : mergeEnvs j ea eb sa sb = some (em, st, ds))
    {ta tb : Std.TreeMap CoreIdent LMonoTy identCmp} (hg : LExpr.HasTypeA [] j.guard .bool)
    (ha : letI := symLang scfg; StoreT ta ea.store.get)
    (hb : letI := symLang scfg; StoreT tb eb.store.get)
    (hty : ∀ p ∈ ds, ta[p.1]? = tb[p.1]?) :
    letI := symLang scfg; StoreT ta em.store.get := by
  letI := symLang scfg
  intro x w hw
  obtain ⟨diffs, -, hem, -, hds⟩ := mergeEnvs_some h
  have hw' : (diffs.foldl (fun σ p => σ.update p.1 p.2) ea.store).get x = some w := by
    rw [hem] at hw; exact hw
  rcases IStore.get_foldl_update hw' with hx | hx
  · exact ha x w hx
  · rw [← hds] at hx
    obtain ⟨va, vb, hva, hvb, he⟩ := mergeEnvs_diffs h _ hx
    simp only at hva hvb he
    subst he
    obtain ⟨τ, hτ, hta⟩ := ha x va hva
    obtain ⟨τ', hτ', htb⟩ := hb x vb hvb
    have e : τ = τ' := Option.some.inj (hτ.symm.trans ((hty _ hx).trans hτ'))
    subst e
    exact ⟨τ, hτ, .ite hg hta htb⟩

/-- The environment of the innermost terminal configuration of a typed configuration is typed. -/
private theorem cfgTyped_storeT_deepest {T : Std.TreeMap CoreIdent LMonoTy identCmp} :
    ∀ {Γo : VarTyping Expression} {k : StmtConfig scfg} {e : @IEnv Expression (symLang scfg)},
      CfgTyped scfg T Γo k → deepest k = @IConfig.terminal _ (symLang scfg) _ e →
      StoreT T (@IStore.get _ (symLang scfg) _ (@IEnv.store _ (symLang scfg) e)) := by
  intro Γo k
  induction k generalizing Γo with
  | terminal ρ => intro e hc hd; cases hd; exact hc.2.1
  | block _ _ _ ih => intro e hc hd; exact ih hc hd
  | seq _ _ ih =>
    intro e hc hd
    obtain ⟨_, _, _, -, -, -, hi, -⟩ := hc
    exact ih hi hd
  | seqs _ _ ih => intro e hc hd; exact ih hc hd
  | _ => intro e _ hd; simp [deepest] at hd

/-- Replacing the innermost terminal configuration of a typed configuration by one with a typed
    environment keeps it typed. -/
private theorem cfgTyped_replaceDeepest {T : Std.TreeMap CoreIdent LMonoTy identCmp}
    {e : @IEnv Expression (symLang scfg)}
    (he : StoreT T (@IStore.get _ (symLang scfg) _ (@IEnv.store _ (symLang scfg) e))) :
    ∀ {Γo : VarTyping Expression} {k : StmtConfig scfg},
      CfgTyped scfg T Γo k → (∃ e0, deepest k = @IConfig.terminal _ (symLang scfg) _ e0) →
      CfgTyped scfg T Γo (replaceDeepest k (@IConfig.terminal _ (symLang scfg) _ e)) := by
  intro Γo k
  induction k generalizing Γo with
  | terminal ρ => intro hc _; exact ⟨hc.1, he, hc.2.2⟩
  | block _ _ _ ih => intro hc hd; exact ih hc hd
  | seq inner rest ih =>
    intro hc hd
    obtain ⟨Γ, D, Dx, h1, h2, h3, hi, hp⟩ := hc
    refine ⟨Γ, D, Dx, h1, h2, h3, ih hi hd, ?_⟩
    obtain ⟨e0, hd⟩ := hd
    cases inner with
    | terminal => exact hp
    | block => exact hp
    | seq => exact hp
    | seqs => exact hp
    | _ => simp [deepest] at hd
  | seqs _ _ ih => intro hc hd; exact ih hc hd
  | _ => intro _ hd; obtain ⟨_, hd⟩ := hd; simp [deepest] at hd

/-- **A merge keeps a path typed**, for every body shape: the merge of two `PathT` paths whose
    environments at the join, as each brings them to the merge (`JoinShape.dropAtJoin`), are
    typed by their declared types is `PathT`, keeps the then-branch's declared types, and
    continues at the then-branch's configuration with a store typed by them. -/
private theorem mergeBranches_typed {C σ : Type} {sh : ProcBodyShape scfg C} {j : Join}
    {n : Nat} {a b m : Entry C σ} {d u n' : Nat}
    (h : mergeBranches sh j n a b = some (m, d, u, n'))
    (hsa' : ∀ e, sh.merging.joinEnv a.cfg = some e →
      StoreT a.st.types (@IStore.get _ (symLang scfg) _
        (@IEnv.store _ (symLang scfg) (sh.merging.dropAtJoin j.site e))))
    (hsb' : ∀ e, sh.merging.joinEnv b.cfg = some e →
      StoreT b.st.types (@IStore.get _ (symLang scfg) _
        (@IEnv.store _ (symLang scfg) (sh.merging.dropAtJoin j.site e))))
    (hpa : PathT a.st) (hpb : PathT b.st) :
    PathT m.st ∧ m.st.types = a.st.types ∧ ∃ e, m.cfg = sh.merging.setJoinEnv a.cfg e ∧
      StoreT a.st.types (@IStore.get _ (symLang scfg) _ (@IEnv.store _ (symLang scfg) e)) := by
  letI := symLang scfg
  obtain ⟨ea0, eb0, em, st, ds, hea, heb, hm, -, hcfg, hst, -, -⟩ := mergeBranches_eq h
  have hty : ∀ p ∈ ds, a.st.types[p.1]? = b.st.types[p.1]? := by
    obtain ⟨ea2, eb2, em2, st2, ds2, hea2, heb2, hm2, hty2⟩ := mergeBranches_types h
    rw [hea] at hea2
    rw [heb] at heb2
    cases hea2
    cases heb2
    rw [hm] at hm2
    cases hm2
    exact hty2
  have hsa := hsa' ea0 hea
  have hsb := hsb' eb0 heb
  generalize sh.merging.dropAtJoin j.site ea0 = ea at hm hsa
  generalize sh.merging.dropAtJoin j.site eb0 = eb at hm hsb
  obtain ⟨ownA, ownB, base, la, lb, ma, mb, hpa', -, -⟩ := mergeEnvs_shape hm
  have hg : LExpr.HasTypeA [] j.guard .bool := hpa.pc (la, j.guard, ma) (by rw [hpa']; simp)
  have hem : StoreT a.st.types em.store.get := mergeEnvs_storeT hm hg hsa hsb hty
  have hpst : PathT st := mergeEnvs_pathT hm hpa hpb
  have hds : ∀ p ∈ ds, ∀ ty, a.st.types[p.1]? = some ty → b.st.types[p.1]? = some ty →
      LExpr.HasTypeA [] p.2 ty := by
    intro p hp ty h1 h2
    obtain ⟨va, vb, hva, hvb, he⟩ := mergeEnvs_diffs hm p hp
    rw [he]
    obtain ⟨τ, hτ, hta⟩ := hsa _ _ hva
    obtain ⟨τ', hτ', htb⟩ := hsb _ _ hvb
    rw [h1] at hτ
    rw [h2] at hτ'
    cases hτ
    cases hτ'
    exact .ite hg hta htb
  obtain ⟨hP, hS⟩ := nameJoinValues_typed n a.st.types b.st.types ds em st hpst hds hem
  have htypes : m.st.types = a.st.types := by
    rw [hst]
    obtain ⟨_, _, _, rfl, -⟩ := mergeEnvs_some hm
    rfl
  exact ⟨hst ▸ hP, htypes, _, hcfg, hS⟩

/-- **A structured merge keeps `LiveT`.** The merge of the two branches of a structured `if`,
    each `LiveT` for the typing `CfgTyped` at a typing `Γ0` of the procedure's entry, is
    `LiveT`. -/
private theorem structured_mergeBranches_liveT {σ : Type} {Γ0 : VarTyping Expression} {j : Join}
    {n : Nat} {a b m : Entry (StmtConfig scfg) σ} {d u n' : Nat}
    (h : mergeBranches (structuredShape scfg) j n a b = some (m, d, u, n'))
    (ha : LiveT scfg.pre (fun T k => CfgTyped scfg T Γ0 k) (a.cfg, a.st))
    (hb : LiveT scfg.pre (fun T k => CfgTyped scfg T Γ0 k) (b.cfg, b.st)) :
    LiveT scfg.pre (fun T k => CfgTyped scfg T Γ0 k) (m.cfg, m.st) := by
  letI := symLang scfg
  have hdeep : ∀ (c : StmtConfig scfg) (e : @IEnv Expression (symLang scfg)),
      (structuredShape scfg).merging.joinEnv c = some e →
      deepest c = @IConfig.terminal _ (symLang scfg) _ e := by
    intro c e hc
    simp only [structuredShape] at hc
    split at hc
    · next e' he => cases hc; exact he
    · cases hc
  obtain ⟨hca, hpa, hka⟩ := ha
  obtain ⟨hcb, hpb, -⟩ := hb
  obtain ⟨hP, htypes, e, hcfg, hS⟩ := mergeBranches_typed h
    (fun e he => cfgTyped_storeT_deepest hca (hdeep _ e he))
    (fun e he => cfgTyped_storeT_deepest hcb (hdeep _ e he)) hpa hpb
  obtain ⟨ea, -, -, -, -, hea, -⟩ := mergeBranches_eq h
  refine ⟨?_, hP, ?_⟩
  · show CfgTyped scfg m.st.types Γ0 m.cfg
    rw [htypes, hcfg]
    exact cfgTyped_replaceDeepest hS hca ⟨_, hdeep _ _ hea⟩
  · show TKeys scfg.pre m.st.types
    rw [htypes]
    exact hka

end Merge

end Core.SymExec
