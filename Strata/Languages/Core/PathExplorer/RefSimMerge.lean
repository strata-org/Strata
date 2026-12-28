/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.RefSimStructured
public import Strata.Languages.Core.PathExplorer.TreeRun.OblKnown
public import Strata.Languages.Core.PathExplorer.Typing.Merge
public import Strata.Languages.Core.PathExplorerSymTable
import all Strata.Languages.Core.PathExplorer.RefSimCmd
import all Strata.Languages.Core.PathExplorer.RefSimStructured
import all Strata.Languages.Core.PathExplorer.TreeRun.Names
import all Strata.Languages.Core.PathExplorer.TreeRun.Structured
import all Strata.Languages.Core.PathExplorer.TreeRun.MergeNames
import all Strata.Languages.Core.PathExplorer.TreeRun.OblKnown
import all Strata.Languages.Core.PathExplorer.Typing.Core
import all Strata.Languages.Core.PathExplorer.Typing.Structured
import all Strata.Languages.Core.PathExplorer.Typing.Loop
import all Strata.Languages.Core.PathExplorer.Typing.Merge
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerProps
import all Strata.Languages.Core.PathExplorerMerging
import all Strata.Languages.Core.PathExplorerTable
import all Strata.Languages.Core.PathExplorerSymTable
import all Strata.Languages.Core.SymExec
import all Strata.DL.Imperative.InterpreterConfig
import Strata.DL.Lambda.LExprWFProps
import Strata.DL.Imperative.InterpreterConfigProps

/-! # A structured merge keeps the tracking of either branch

The path explorer (`--vcgen symexec`) merges the two branches of a structured `if` at their join
(`mergeBranches`). For branches that agree outside the merged environment (`JoinAgree`) and
read one base store (`StmtBase`), when either branch has the tracking property (`RefSim.Tracks`
of `structuredRefSim`) under a valuation `V`, so has the merged path
(`structured_merge_tracks`). The followed branch's valuation `V` gives the merged path a
valuation `V'` (`merge_valuation`) that:

* agrees with `V` on every name the followed branch knows and `V` binds at its annotated sort
  (`SortedNames`): so on every name the followed branch's data and obligations mention;
* gives every other name the merged path's data needs a value of its annotated sort
  (`mergeBase`, a default of the sort);
* gives every definition's symbol its value's denotation, index by index, by the run's table of
  symbols extended by the merge's new definitions (`tableVal`).

Under `V'` every name the merged path knows that `V'` binds has its annotated sort
(`tableVal_sorted`), the merged path's definitions are true, its path condition is true (the guard
holds on the followed side, and the other branch's entries denote Booleans), and each merged
value denotes the followed branch's value, so the merged configuration stands for the followed
branch's reference configuration. `V'` binds finitely many symbols, so the merged store has a
type map (`sortsMap`, `StoreTypedV`).

`merge_valuation` and the merged store under it (`merge_store`, for either branch: it stands for the
store the followed branch brings to the merge) hold for every body shape whose merges give the
merged store (`JoinStore`), from facts about the environments the branches bring to the merge
(`dropAtJoin`) and the merged one; the structured theorems derive those facts for `structuredShape`.

The merge theorems are private, like their helpers: their statements mention `LiveT`, which is
private to `Typing/Loop`. -/

namespace Core.SymExec

open Imperative Lambda

section MergeTracks

/-! ## Valuations that give names values of their annotated sorts -/

/-- The annotated name `p` is annotated with the sort of the value `V` binds its name to, a value
    of `M`. -/
private def SortedAt (M : ModeledFactory CoreLParams) (V : ValStore CoreLParams)
    (p : CoreIdent × Option LMonoTy) : Prop :=
  ∃ t w, p.2 = some t ∧ V p.1 = some w ∧ w.tc = M.model.tcInterp ∧ w.sort.toMonoTy = t

/-- A term of a ground type whose free variables are all `SortedAt` a valuation denotes there, to
    a value of `M` of that type. -/
private theorem denote_total {M : ModeledFactory CoreLParams} {W : ValStore CoreLParams}
    {e : Expression.Expr} {τ : LMonoTy} (hs : ∀ p ∈ e.freeVars, SortedAt M W p)
    (h : LExpr.HasTypeA [] e τ) (hg : τ.IsGround) :
    ∃ w, e.denoteEval M W = some w ∧ w.tc = M.model.tcInterp ∧ w.sort.toMonoTy = τ := by
  have hd : W.Defines M.model.tcInterp e := by
    intro x hx
    rw [getVars_eq_freeVars_idents, List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨t, w, -, hw, htc, -⟩ := hs p hp
    exact ⟨w, hw, htc⟩
  have hann : ∀ x ty, (x, ty) ∈ e.freeVars → ∃ t, ty = some t ∧ W.ann x = some t := by
    intro x ty hx
    obtain ⟨t, w, h1, hw, -, h2⟩ := hs _ hx
    exact ⟨t, h1, by simp [ValStore.ann, hw, h2]⟩
  obtain ⟨w, hw⟩ : ∃ w, e.denoteEval M W = some w := ⟨_, denoteEval_eq_denote hd hann h hg⟩
  exact ⟨w, hw, LExpr.denoteEval_tc hw, sort_of_denoteEval hd hann h hg hw⟩

/-- A Boolean term whose free variables are all `SortedAt` a valuation denotes a Boolean there. -/
private theorem denBool_of_sorted {M : ModeledFactory CoreLParams} {W : ValStore CoreLParams}
    {e : Expression.Expr} (hs : ∀ p ∈ e.freeVars, SortedAt M W p)
    (h : LExpr.HasTypeA [] e .bool) : DenBool M W e := by
  obtain ⟨⟨wtc, ws, wv⟩, hw, htc, hsort⟩ := denote_total hs h rfl
  simp only at htc hsort
  subst htc
  obtain rfl : ws = .bool := LSort.toMonoTy_injective (t := .bool) hsort
  exact ⟨wv, hw⟩

/-- The free variables of a term that denotes under `W` are `SortedAt` `W`, when they are all
    in `K` and every name of `K` that `W` binds is `SortedAt` `W`. -/
private theorem sortedAt_of_denote {M : ModeledFactory CoreLParams} {W : ValStore CoreLParams}
    {K : NameSet} (hK : ∀ p, K p → ∀ w, W p.1 = some w → SortedAt M W p) {e : Expression.Expr}
    (he : ∀ p ∈ e.freeVars, K p) {w : SemValue} (hw : e.denoteEval M W = some w) :
    ∀ p ∈ e.freeVars, SortedAt M W p := by
  intro p hp
  obtain ⟨v, hv, -⟩ := LExpr.denoteEval_defines hw p.1 (LExpr.mem_getVars_of_mem_freeVars hp)
  exact hK p (he p hp) v hv

/-- A free variable that denotes under a valuation is bound there to its denotation. -/
private theorem read_denote {M : ModeledFactory CoreLParams} {W : ValStore CoreLParams}
    {m : ExpressionMetadata} {x : CoreIdent} {ty : Option LMonoTy} {w : SemValue}
    (h : (LExpr.read m x ty : Expression.Expr).denoteEval M W = some w) : W x = some w := by
  obtain ⟨v, hv, htc⟩ := LExpr.denoteEval_defines h x (by simp [LocShape.vars])
  rw [LExpr.denoteEval_fvar hv htc] at h
  rw [hv, h]

/-! ## The valuation a table gives -/

/-- Every definition of the table `T` whose symbol is a name of `K` (under some annotation) is
    `DefTy`, its symbol's annotated name is in `K`, and its value mentions only names of `K`. -/
private def TabIn (T : DefTable) (K : NameSet) : Prop :=
  ∀ k e, T k = some e → ∀ m x ty, e.sym = .read m x ty → (∃ t, K (x, t)) →
    K (x, ty) ∧ DefTy e ∧ ∀ p ∈ e.value.freeVars, K p

variable {M : ModeledFactory CoreLParams} {ρ : ValStore CoreLParams}

/-- One more index of a table's valuation: a definition at that index whose value denotes binds
    its symbol to the denotation; nothing else changes. -/
private theorem tableVal_succ_cases (T : DefTable) (k : Nat) (y : CoreIdent) :
    tableVal M ρ T (k + 1) y = tableVal M ρ T k y ∨
      ∃ e m ty w, T k = some e ∧ e.sym = .read m y ty ∧
        e.value.denoteEval M (tableVal M ρ T k) = some w ∧ tableVal M ρ T (k + 1) y = some w := by
  rw [tableVal.eq_2]
  cases hd : T k with
  | none => exact .inl rfl
  | some e =>
    simp only
    cases hs : e.sym with
    | read m x ty =>
      cases hw : e.value.denoteEval M (tableVal M ρ T k) with
      | none => exact .inl rfl
      | some w =>
        simp only
        by_cases hyx : y = x
        · subst hyx
          exact .inr ⟨e, m, ty, w, rfl, hs, hw, by simp⟩
        · exact .inl (by simp [hyx])
    | _ => exact .inl rfl

/-- **Under a table's valuation every bound name of `K` is `SortedAt` it**, when `K` gives each
    name one ground annotation, the table's definitions named in `K` are typed and mention only
    `K` (`TabIn`), and every bound name of `K` is `SortedAt` the base valuation `ρ`. -/
private theorem tableVal_sorted {T : DefTable} {K : NameSet} (hK : KnownFunctional K)
    (hT : TabIn T K) (h0 : ∀ p, K p → ∀ w, ρ p.1 = some w → SortedAt M ρ p) :
    ∀ k p, K p → ∀ w, tableVal M ρ T k p.1 = some w → SortedAt M (tableVal M ρ T k) p := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    intro p hp w hw
    rcases tableVal_succ_cases (M := M) (ρ := ρ) T k p.1 with he | ⟨e, m, ty, w', hk, hs, hden, hv⟩
    · rw [he] at hw
      obtain ⟨t, w0, h1, h2, h3, h4⟩ := ih p hp w hw
      exact ⟨t, w0, h1, he.trans h2, h3, h4⟩
    · have hww : w' = w := Option.some.inj (hv.symm.trans hw)
      subst hww
      obtain ⟨hKx, ⟨m', x', τ, hs', hty⟩, hvars⟩ := hT k e hk m p.1 ty hs ⟨p.2, hp⟩
      rw [hs] at hs'
      simp only [LExpr.read.injEq] at hs'
      obtain ⟨-, -, rfl⟩ := hs'
      have hpt : p.2 = some τ := hK.1 _ _ _ hp hKx
      obtain ⟨τ', hτ', hg⟩ := hK.2 _ hKx
      cases hτ'
      have hsv := sortedAt_of_denote (fun q hq w hw => ih q hq w hw) hvars hden
      obtain ⟨w'', hw'', htc, hsort⟩ := denote_total hsv hty hg
      have hw2 : w'' = w' := Option.some.inj (hw''.symm.trans hden)
      subst hw2
      exact ⟨τ, w'', hpt, hv, htc, hsort⟩

/-- A name the base valuation `ρ` binds stays bound under a table's valuation. -/
private theorem tableVal_isSome {T : DefTable} {y : CoreIdent} (h : (ρ y).isSome) :
    ∀ k, (tableVal M ρ T k y).isSome := by
  intro k
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases tableVal_succ_cases (M := M) (ρ := ρ) T k y with he | ⟨-, -, -, w, -, -, -, hv⟩
    · rw [he]; exact ih
    · rw [hv]; rfl

/-- A name bound under a table's valuation below `k` is bound by `ρ` to the same value, or is the
    symbol of a definition of the table below `k`, bound to a value of `M`. -/
private theorem tableVal_bound {T : DefTable} {y : CoreIdent} :
    ∀ k w, tableVal M ρ T k y = some w → ρ y = some w ∨
      (∃ i < k, ∃ e m ty, T i = some e ∧ e.sym = .read m y ty) ∧ w.tc = M.model.tcInterp := by
  intro k
  induction k with
  | zero => exact fun w h => .inl h
  | succ k ih =>
    intro w hw
    rcases tableVal_succ_cases (M := M) (ρ := ρ) T k y with he | ⟨e, m, ty, w', hk, hs, hden, hv⟩
    · rw [he] at hw
      rcases ih w hw with h | ⟨⟨i, hi, rest⟩, htc⟩
      · exact .inl h
      · exact .inr ⟨⟨i, by omega, rest⟩, htc⟩
    · rw [hv] at hw
      cases hw
      exact .inr ⟨⟨k, by omega, e, m, ty, hk, hs⟩, LExpr.denoteEval_tc hden⟩

/-- **A table's valuation agrees with `V` on the names of `A`**, when `ρ` does, and every
    definition of the table whose symbol is a name of `A` is true under `V` and mentions only
    names of `A`. -/
private theorem tableVal_agree {T : DefTable} {A : CoreIdent → Prop} {V : ValStore CoreLParams}
    (h0 : ∀ y, A y → ρ y = V y)
    (hT : ∀ k e, T k = some e → ∀ m x ty, e.sym = .read m x ty → A x →
      DefsTrue M V [e] ∧ ∀ p ∈ e.value.freeVars, A p.1) :
    ∀ k y, A y → tableVal M ρ T k y = V y := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    intro y hy
    rcases tableVal_succ_cases (M := M) (ρ := ρ) T k y with he | ⟨e, m, ty, w, hk, hs, hden, hv⟩
    · rw [he]; exact ih y hy
    · obtain ⟨hdt, hvars⟩ := hT k e hk m y ty hs hy
      obtain ⟨w', h1, h2⟩ := hdt e List.mem_cons_self
      have hc : e.value.denoteEval M (tableVal M ρ T k) = e.value.denoteEval M V :=
        LExpr.denoteEval_congr e.value fun x ty hx => ih x (hvars (x, ty) hx)
      rw [hc, h1] at hden
      cases hden
      rw [hs] at h2
      rw [hv, read_denote h2]

/-! ## Replacing the innermost terminal configuration -/

variable {scfg : ExploreCfg}

/-- The environment of the innermost terminal configuration of a configuration `CfgOK` under a
    model is tracked with `M`'s factory. -/
private theorem cfgOK_deepest {V : ValStore CoreLParams} {n : Nat} :
    ∀ {c : StmtConfig scfg} {e : @IEnv Expression (symLang scfg)}, CfgOK M V n c →
      deepest c = @IConfig.terminal _ (symLang scfg) _ e →
      StoreOK M scfg.pre n V (@IStore.get _ (symLang scfg) _ (@IEnv.store _ (symLang scfg) e)) ∧
        @IEnv.factory _ (symLang scfg) e = M.factory := by
  intro c
  induction c with
  | terminal ρ => intro e hc hd; cases hd; exact hc
  | block _ _ _ ih => intro e hc hd; exact ih hc.2.2 hd
  | seq _ _ ih => intro e hc hd; exact ih hc hd
  | seqs _ _ ih => intro e hc hd; exact ih hc hd
  | _ => intro e _ hd; simp [deepest] at hd

/-- The annotated names of `K` that `V` binds at their annotated sort. -/
private def SortedNames (K : NameSet) (V : ValStore CoreLParams) : NameSet :=
  fun p => K p ∧ ∃ s w, p.2 = some s ∧ V p.1 = some w ∧ w.sort.toMonoTy = s

/-- A term whose names are in `K` and `SortedIn` `V` mentions only names of `SortedNames K V`. -/
private theorem sortedNames_of {K : NameSet} {V : ValStore CoreLParams} {pre : String}
    {u : Expression.Expr} (hk : VarsIn pre K u) (hs : SortedIn V u) :
    ∀ p ∈ u.freeVars, SortedNames K V p := fun p hp =>
  ⟨(hk p hp).1, by obtain ⟨s, w, h1, h2, h3⟩ := hs p.1 p.2 hp; exact ⟨s, w, h1, h2, h3⟩⟩

/-- Two models that agree on the names a term mentions give it one value and keep it
    `SortedIn`. -/
private theorem agree_term {V V' : ValStore CoreLParams} {P : NameSet}
    (hag : ∀ p, P p → V' p.1 = V p.1) {u : Expression.Expr} (hu : ∀ p ∈ u.freeVars, P p) :
    u.denoteEval M V' = u.denoteEval M V ∧ (SortedIn V u → SortedIn V' u) :=
  ⟨LExpr.denoteEval_congr u fun x ty hx => hag _ (hu (x, ty) hx), fun hs x ty hx => by
    obtain ⟨s, w, h1, h2, h3⟩ := hs x ty hx
    exact ⟨s, w, h1, (hag _ (hu (x, ty) hx)).trans h2, h3⟩⟩

/-- Replacing the innermost terminal configuration of a `CfgIn`, `CfgOK` configuration by one
    whose environment stands under `V'` for what the replaced one's stands for under `V` gives a
    configuration that stands under `V'` for what the original configuration stands for under
    `V`, when `V'` agrees with `V` on the names `V` binds at their sorts. -/
private theorem absV_replaceDeepest {V V' : ValStore CoreLParams} {F : Lambda.Factory CoreLParams}
    {K : NameSet} {n : Nat} (hag : ∀ p, SortedNames K V p → V' p.1 = V p.1)
    {e e' : @IEnv Expression (symLang scfg)}
    (hleaf : IEnv.absV M V' e' = IEnv.absV M V e) :
    ∀ {c : StmtConfig scfg}, CfgIn scfg F K c → CfgOK M V n c →
      deepest c = @IConfig.terminal _ (symLang scfg) _ e →
      IConfig.absV M V' (replaceDeepest c (@IConfig.terminal _ (symLang scfg) _ e')) =
        IConfig.absV M V c := by
  letI := symLang scfg
  intro c
  induction c with
  | terminal ρ => intro _ _ hd; cases hd; exact congrArg _ hleaf
  | block l fr inner ih =>
    intro hc hok hd
    simp only [replaceDeepest, IConfig.absV]
    rw [ih hc.2 hok.2.2 hd]
    congr 1
    funext x
    unfold absStoreV
    cases hx : fr.parent.get x with
    | none => rfl
    | some u =>
      exact (agree_term hag (sortedNames_of (hc.1 x u hx).2 (hok.2.1 x u hx))).1
  | seq inner rest ih =>
    intro hc hok hd
    simp only [replaceDeepest, IConfig.absV]
    rw [ih hc.1 hok hd]
  | seqs inner k ih =>
    intro hc hok hd
    simp only [replaceDeepest, IConfig.absV]
    rw [ih hc hok hd]
  | _ => intro _ _ hd; simp [deepest] at hd

/-- Replacing the innermost terminal configuration of a `CfgIn`, `CfgOK` configuration by one
    whose environment is tracked under `V'` at `n'` with `M`'s factory gives a configuration
    `CfgOK` under `V'` at `n'`, when `V'` agrees with `V` on the names `V` binds at their
    sorts. -/
private theorem cfgOK_replaceDeepest {V V' : ValStore CoreLParams} {F : Lambda.Factory CoreLParams}
    {K : NameSet} {n n' : Nat} (hag : ∀ p, SortedNames K V p → V' p.1 = V p.1)
    {e e' : @IEnv Expression (symLang scfg)}
    (hleaf : StoreOK M scfg.pre n' V'
        (@IStore.get _ (symLang scfg) _ (@IEnv.store _ (symLang scfg) e')) ∧
      @IEnv.factory _ (symLang scfg) e' = M.factory) :
    ∀ {c : StmtConfig scfg}, CfgIn scfg F K c → CfgOK M V n c →
      deepest c = @IConfig.terminal _ (symLang scfg) _ e →
      CfgOK M V' n' (replaceDeepest c (@IConfig.terminal _ (symLang scfg) _ e')) := by
  letI := symLang scfg
  intro c
  induction c with
  | terminal ρ => intro _ _ hd; exact hleaf
  | block l fr inner ih =>
    intro hc hok hd
    refine ⟨fun x u hx => ?_, fun x u hx => ?_, ih hc.2 hok.2.2 hd⟩
    · rw [(agree_term hag (sortedNames_of (hc.1 x u hx).2 (hok.2.1 x u hx))).1]
      exact hok.1 x u hx
    · exact (agree_term (M := M) hag (sortedNames_of (hc.1 x u hx).2 (hok.2.1 x u hx))).2
        (hok.2.1 x u hx)
  | seq inner rest ih => intro hc hok hd; exact ih hc.1 hok hd
  | seqs inner k ih => intro hc hok hd; exact ih hc hok hd
  | _ => intro _ _ hd; simp [deepest] at hd

/-- Replacing the innermost terminal configuration by one whose store binds the same names keeps
    the level store binding the same names. -/
private theorem lvl_replaceDeepest {e e' : @IEnv Expression (symLang scfg)}
    (hdom : ∀ x, ((@IStore.get _ (symLang scfg) _ (@IEnv.store _ (symLang scfg) e')) x).isSome =
      ((@IStore.get _ (symLang scfg) _ (@IEnv.store _ (symLang scfg) e)) x).isSome) :
    ∀ {c : StmtConfig scfg}, deepest c = @IConfig.terminal _ (symLang scfg) _ e →
      ∀ x, (@IConfig.lvl Expression Command (symLang scfg) _
          (replaceDeepest c (@IConfig.terminal _ (symLang scfg) _ e')) x).isSome =
        (@IConfig.lvl Expression Command (symLang scfg) _ c x).isSome := by
  letI := symLang scfg
  intro c
  induction c with
  | terminal ρ => intro hd; cases hd; exact hdom
  | block l fr inner _ => intro _ x; rfl
  | seq inner rest ih => intro hd; exact ih hd
  | seqs inner k ih => intro hd; exact ih hd
  | _ => intro hd; simp [deepest] at hd

/-- Replacing the innermost terminal configuration by one whose store binds the same names keeps
    the configuration `Tracked`. -/
private theorem tracked_replaceDeepest {e e' : @IEnv Expression (symLang scfg)}
    (hdom : ∀ x, ((@IStore.get _ (symLang scfg) _ (@IEnv.store _ (symLang scfg) e')) x).isSome =
      ((@IStore.get _ (symLang scfg) _ (@IEnv.store _ (symLang scfg) e)) x).isSome) :
    ∀ {c : StmtConfig scfg}, @IConfig.Tracked Expression Command (symLang scfg) _ c →
      deepest c = @IConfig.terminal _ (symLang scfg) _ e →
      @IConfig.Tracked Expression Command (symLang scfg) _
        (replaceDeepest c (@IConfig.terminal _ (symLang scfg) _ e')) := by
  letI := symLang scfg
  intro c
  induction c with
  | terminal ρ => intro _ _; trivial
  | block l fr inner ih =>
    intro ht hd
    refine ⟨fun D hD x => ?_, ih ht.2 hd⟩
    obtain ⟨h1, h2⟩ := ht.1 D hD x
    refine ⟨h1, fun hp hs => h2 hp ?_⟩
    rwa [← lvl_replaceDeepest hdom (c := inner) hd x]
  | seq inner rest ih => intro ht hd; exact ih ht hd
  | seqs inner k ih => intro ht hd; exact ih ht hd
  | _ => intro _ hd; simp [deepest] at hd

/-! ## The run's table of symbols -/

/-- A definition of the table at an index below the counter whose symbol a path in the table
    knows is one of the path's definitions: names the path starts with are below the start's
    counter, below the table's indices, and the table holds no definition at the index of a
    symbol the path drew unless it is the path's. -/
private theorem table_known_def {pre : String} {n0 n : Nat} {S : SymTable} {B : NameSet}
    {st : PathState} (hT : TableAt pre n0 n S st) (hWF : S.WF pre)
    (hf : ChoicesFrom pre n0 st.choices)
    (hBb : ∀ p, B p → ∃ k < n0, ∃ nm, p.1 = symIdent pre k nm)
    {k : Nat} (hk : k < n) {e : Def} (he : S.defs k = some e) {nm : String}
    {t : Option LMonoTy} (hkn : PathKnown B st (symIdent pre k nm, t)) : e ∈ st.defs := by
  have hinv := hT.2.1.2.2.2 k hk e he
  rcases known_source hT hWF hf hkn with hB | ⟨k1, ty, nm1, -, hx1, -, hch⟩ |
      ⟨dd, hdd, ty, nm1, hS, -, hx1, -⟩
  · obtain ⟨k', hk', nm', hx'⟩ := hBb _ hB
    have := symIdent_index_inj pre k k' nm nm' hx'
    omega
  · have := symIdent_index_inj pre k k1 nm nm1 hx1
    subst this
    rcases hinv.2 with h | h
    · exact h
    · exact absurd hch.at h
  · have := symIdent_index_inj pre k dd.idx nm nm1 hx1
    rw [← this, he] at hS
    cases hS
    exact hdd

/-! ## Type maps from lists -/

/-- The type map of the names of `l` that `V` binds, each at the sort of its value. -/
private def sortsMap (V : ValStore CoreLParams) (l : List CoreIdent) : List (CoreIdent × LMonoTy) :=
  l.filterMap fun y => (V y).map fun w => (y, w.sort.toMonoTy)

/-- `sortsMap` gives a name it has the sort of its value. -/
private theorem sortsMap_find_some {V : ValStore CoreLParams} :
    ∀ {l : List CoreIdent} {y : CoreIdent} {s : LMonoTy}, Map.find? (sortsMap V l) y = some s →
      ∃ w, V y = some w ∧ s = w.sort.toMonoTy := by
  intro l
  induction l with
  | nil => intro y s h; simp [sortsMap, Map.find?] at h
  | cons z l ih =>
    intro y s h
    cases hz : V z with
    | none =>
      simp only [sortsMap, List.filterMap_cons, hz, Option.map_none] at h
      exact ih h
    | some w =>
      simp only [sortsMap, List.filterMap_cons, hz, Option.map_some, Map.find?] at h
      split at h
      · rename_i hzy
        subst hzy
        cases h
        exact ⟨w, hz, rfl⟩
      · exact ih h

/-- `sortsMap` gives every name of its list that `V` binds the sort of its value. -/
private theorem sortsMap_find_mem {V : ValStore CoreLParams} :
    ∀ {l : List CoreIdent} {y : CoreIdent} {w : SemValue}, y ∈ l → V y = some w →
      Map.find? (sortsMap V l) y = some w.sort.toMonoTy := by
  intro l
  induction l with
  | nil => intro y w h; cases h
  | cons z l ih =>
    intro y w hy hw
    cases hz : V z with
    | none =>
      simp only [sortsMap, List.filterMap_cons, hz, Option.map_none]
      rcases List.mem_cons.1 hy with rfl | hy
      · rw [hw] at hz; cases hz
      · exact ih hy hw
    | some w' =>
      simp only [sortsMap, List.filterMap_cons, hz, Option.map_some, Map.find?]
      split
      · rename_i hzy
        subst hzy
        rw [hw] at hz
        cases hz
        rfl
      · rcases List.mem_cons.1 hy with rfl | hy
        · contradiction
        · exact ih hy hw

/-- The names of the symbols of a table's definitions below `n`. -/
private def tableSyms (T : DefTable) (n : Nat) : List CoreIdent :=
  (List.range n).filterMap fun i => (T i).bind fun e => match e.sym with
    | .read _ y _ => some y
    | _ => none

/-- The symbol of a table's definition below `n` is in `tableSyms`. -/
private theorem mem_tableSyms {T : DefTable} {n i : Nat} (hi : i < n) {e : Def}
    (he : T i = some e) {m : ExpressionMetadata} {y : CoreIdent} {ty : Option LMonoTy}
    (hs : e.sym = .read m y ty) : y ∈ tableSyms T n :=
  List.mem_filterMap.2 ⟨i, List.mem_range.2 hi, by simp [he, hs]⟩

/-! ## The valuation of a merge -/

/-- A value of `M` of the sort the ground type `t` denotes. -/
private noncomputable def dfltVal (M : ModeledFactory CoreLParams) (t : LMonoTy) : SemValue :=
  ⟨M.model.tcInterp, t.substTyVars refTyVarVal,
    (SortDenote.inhabited M.model.tcInterp M.model.allInhabited.inhabited _).default⟩

/-- `V` on each name `A` holds under some annotation; elsewhere, on each name of `L` that `K`
    annotates with a type, a value of that type (`dfltVal`); unbound otherwise. -/
private noncomputable def mergeBase (M : ModeledFactory CoreLParams) (V : ValStore CoreLParams)
    (A K : NameSet) (L : List CoreIdent) : ValStore CoreLParams :=
  open Classical in fun y =>
    if ∃ t, A (y, t) then V y
    else if h : y ∈ L ∧ ∃ t, K (y, some t) then some (dfltVal M (Classical.choose h.2)) else none

/-- What `mergeBase` binds a name to. -/
private theorem mergeBase_cases {V : ValStore CoreLParams} {A K : NameSet} {L : List CoreIdent}
    {y : CoreIdent} {w : SemValue} (h : mergeBase M V A K L y = some w) :
    ((∃ t, A (y, t)) ∧ V y = some w) ∨
      (y ∈ L ∧ ∃ t, K (y, some t) ∧ w = dfltVal M t) := by
  unfold mergeBase at h
  split at h
  · exact .inl ⟨‹_›, h⟩
  · split at h
    · rename_i hy
      cases h
      exact .inr ⟨hy.1, _, Classical.choose_spec hy.2, rfl⟩
    · cases h

/-! ## Obligations -/

/-- Obligations that match events under `V` have their data sorted under it (`OblSorted`). -/
private theorem EvsMatch.sorted {V : ValStore CoreLParams} :
    ∀ {os : List Obl} {evs : Trace Expression}, EvsMatch M V os evs → ∀ o ∈ os, OblSorted M V o
  | [], [], _ => fun _ ho => by cases ho
  | os, .assume a :: evs, hm => by
    simp only [EvsMatch] at hm
    exact EvsMatch.sorted hm.2
  | o :: os, .assert a :: evs, hm => by
    simp only [EvsMatch] at hm
    intro o' ho'
    rcases List.mem_cons.1 ho' with rfl | ho'
    · exact hm.1.2.2.2.2.2.2.1
    · exact EvsMatch.sorted hm.2 o' ho'
  | o :: os, .check a :: evs, hm => by
    simp only [EvsMatch] at hm
    intro o' ho'
    rcases List.mem_cons.1 ho' with rfl | ho'
    · exact hm.1.2.2.2.2.2.2.1
    · exact EvsMatch.sorted hm.2 o' ho'
  | o :: os, .cover a :: evs, hm => by
    simp only [EvsMatch] at hm
    intro o' ho'
    rcases List.mem_cons.1 ho' with rfl | ho'
    · exact hm.1.2.2.2.2.2.2.1
    · exact EvsMatch.sorted hm.2 o' ho'
  | [], .assert _ :: _, hm => by simp [EvsMatch] at hm
  | [], .check _ :: _, hm => by simp [EvsMatch] at hm
  | [], .cover _ :: _, hm => by simp [EvsMatch] at hm
  | _ :: _, [], hm => by simp [EvsMatch] at hm

/-- A name the data of an obligation sorted under `V` mentions is bound by `V` at the sort it
    is annotated with. -/
private theorem oblVars_sorted {V : ValStore CoreLParams} {o : Obl} (h : OblSorted M V o)
    {p : CoreIdent × Option LMonoTy} (hp : OblVars o p) :
    ∃ s w, p.2 = some s ∧ V p.1 = some w ∧ w.sort.toMonoTy = s := by
  have hst : ∀ e, SortedTerm M V e → p ∈ e.freeVars →
      ∃ s w, p.2 = some s ∧ V p.1 = some w ∧ w.sort.toMonoTy = s := fun e he hpe => by
    obtain ⟨s, w, h1, h2, -, h3⟩ := he p.1 p.2 hpe
    exact ⟨s, w, h1, h2, h3⟩
  rcases hp with hp | ⟨q, hq, hp⟩ | ⟨d, hd, hp | hp⟩
  · exact hst _ h.1 hp
  · exact hst _ (h.2.1 q hq) hp
  · exact hst _ (h.2.2 d hd).1 hp
  · exact hst _ (h.2.2 d hd).2 hp


/-- An `if` term is never its own then-branch. -/
private theorem ite_ne_self {mm : ExpressionMetadata} {g e f : Expression.Expr} :
    LExpr.ite mm g e f ≠ e := by
  intro h
  have := congrArg sizeOf h
  simp only [LExpr.ite.sizeOf_spec] at this
  omega

/-- Two stores a merge merges, of one base, bind the same names. -/
private theorem mergeEnvs_dom {scfg : ExploreCfg} {j : Join}
    {ea eb em : @IEnv Expression (symLang scfg)} {sa sb st : PathState}
    {ds : List (CoreIdent × Expression.Expr)} (h : mergeEnvs j ea eb sa sb = some (em, st, ds))
    (hbase : (letI := symLang scfg; ea.store.base = eb.store.base)) (x : CoreIdent) :
    (letI := symLang scfg; (ea.store.get x).isSome = (eb.store.get x).isSome) := by
  letI := symLang scfg
  obtain ⟨diffs, hd, -, -, -⟩ := mergeEnvs_some h
  by_cases hx :
      x ∈ ea.store.writes.keys ++ eb.store.writes.keys.filter (!ea.store.writes.contains ·)
  · exact foldlM_diffs_dom j.guard ea.store eb.store _ [] diffs hd x hx
  · rw [List.mem_append, List.mem_filter] at hx
    have hwa : x ∉ ea.store.writes.keys := fun h => hx (Or.inl h)
    have hna : InterpLang.writesFind? ea.store.writes x = none := by
      show StoreWrites.find? _ _ = none
      unfold StoreWrites.find?
      exact Std.TreeMap.getElem?_eq_none (fun h => hwa (Std.TreeMap.mem_keys.2 h))
    have hnb : InterpLang.writesFind? eb.store.writes x = none := by
      show StoreWrites.find? _ _ = none
      unfold StoreWrites.find?
      refine Std.TreeMap.getElem?_eq_none (fun h => hx (Or.inr ⟨Std.TreeMap.mem_keys.2 h, ?_⟩))
      rw [Bool.not_eq_true', Bool.eq_false_iff]
      exact fun hc => hwa (Std.TreeMap.mem_keys.2 (Std.TreeMap.contains_iff_mem.1 hc))
    simp only [IStore.get, hna, hnb]
    rw [hbase]

/-! ## The merge -/

/-- **The valuation of a merged path.** For a merge of the branches `a` and `b` in a body shape
    whose merges give the merged store (`JoinStore`), where what each branch brings to the merge
    (`dropAtJoin`) is `EnvIn` the names it knows and the merged environment `EnvIn` the names
    the merged path knows, typed by its declared types (`StoreT`), with the merged path `PathIn`
    and its path state `PathT`; and for the followed branch's path state `stF` (one of the two)
    with a valuation `VF` that binds finitely many names, only below `stF`'s counter, under which
    its definitions are true and its data sorted (`PathWF`), and for a list `L` of names holding
    those the merged path condition and definitions mention: some valuation `V'` agrees with `VF`
    on the names `stF` knows that `VF` binds at their sorts, binds only symbols below the merged
    counter, makes the merged definitions true and the merged data sorted, binds every name the
    merged path knows that is in `L` or agreed on at its sort, binds the names the merged path
    knows only at their sorts, and types the merged store (`StoreTypedV`). -/
private theorem merge_valuation {C σ : Type} {sh : ProcBodyShape scfg C} (hJS : JoinStore sh)
    {F : Lambda.Factory CoreLParams} {B : NameSet} {S : SymTable}
    {n0 : Nat} {j : Join} {n : Nat} {a b m : Entry C σ} {d u n' : Nat}
    (h : mergeBranches sh j n a b = some (m, d, u, n'))
    (hS : SymTableAt scfg.pre n0 n [a.st, b.st] S)
    (hBb : ∀ p, B p → ∃ k < n0, ∃ nm, p.1 = symIdent scfg.pre k nm)
    (hpa : PathIn scfg.pre B a.st) (hpb : PathIn scfg.pre B b.st) (hpm : PathIn scfg.pre B m.st)
    (hEa : EnvIn scfg F (PathKnown B a.st) (sh.merging.dropAtJoin j.site (sh.env a.cfg)))
    (hEb : EnvIn scfg F (PathKnown B b.st) (sh.merging.dropAtJoin j.site (sh.env b.cfg)))
    (hEm : EnvIn scfg F (PathKnown B m.st) (sh.env m.cfg))
    (hsm : StoreT m.st.types (letI := symLang scfg; (sh.env m.cfg).store.get))
    (hna : a.st.next ≤ n) (hnb : b.st.next ≤ n)
    (hfa : ChoicesFrom scfg.pre n0 a.st.choices) (hfb : ChoicesFrom scfg.pre n0 b.st.choices)
    (hka : TKeys scfg.pre a.st.types) (hPm : PathT m.st)
    {stF : PathState} (hF : stF = a.st ∨ stF = b.st) {VF : ValStore CoreLParams}
    (hVBF : VBelow M scfg.pre stF.next VF) (hDTF : DefsTrue M VF stF.defs) (hWFF : PathWF VF stF)
    (hfin : ∃ l : List CoreIdent, ∀ y w, VF y = some w → y ∈ l) (hFM : F = M.factory)
    (L : List CoreIdent) (hLpc : ∀ q ∈ m.st.pc, ∀ p ∈ q.2.1.freeVars, p.1 ∈ L)
    (hLdef : ∀ dd ∈ m.st.defs,
      (∀ p ∈ dd.sym.freeVars, p.1 ∈ L) ∧ ∀ p ∈ dd.value.freeVars, p.1 ∈ L) :
    ∃ V' : ValStore CoreLParams,
      (∀ p, SortedNames (PathKnown B stF) VF p → V' p.1 = VF p.1) ∧
      VBelow M scfg.pre m.st.next V' ∧ DefsTrue M V' m.st.defs ∧ PathWF V' m.st ∧
      (∀ p, PathKnown B m.st p → (p.1 ∈ L ∨ SortedNames (PathKnown B stF) VF p) →
        SortedAt M V' p) ∧
      (∀ p, PathKnown B m.st p → ∀ w, V' p.1 = some w → SortedAt M V' p) ∧
      StoreTypedV M scfg.pre V' (letI := symLang scfg; (sh.env m.cfg).store.get) := by
  letI := symLang scfg
  obtain ⟨hKA, hKB⟩ := mergeBranches_known (B := B) h
  obtain ⟨ea0, eb0, em, st, ds, hea, heb, hm, -, hcfg, hst, -, hn'⟩ := mergeBranches_eq h
  rw [hJS.1 _ _ hea] at hEa
  rw [hJS.1 _ _ heb] at hEb
  generalize sh.merging.dropAtJoin j.site ea0 = ea at hm hEa
  generalize sh.merging.dropAtJoin j.site eb0 = eb at hm hEb
  have hfk := mergeBranches_forkBase h
  obtain ⟨hpF, hfF, hnF, hTF, hKF⟩ : PathIn scfg.pre B stF ∧ ChoicesFrom scfg.pre n0 stF.choices ∧
      stF.next ≤ n ∧ TableAt scfg.pre n0 n S stF ∧
      NameSubset (PathKnown B stF) (PathKnown B m.st) := by
    rcases hF with rfl | rfl
    · exact ⟨hpa, hfa, hna, hS.2 _ (by simp), hKA⟩
    · exact ⟨hpb, hfb, hnb, hS.2 _ (by simp), hKB⟩
  -- The merge's parts.
  obtain ⟨ownA, ownB, base, la, lb, ma, mb, hpa', -, -⟩ := mergeEnvs_shape hm
  have hgin : (la, j.guard, ma) ∈ a.st.pc := by rw [hpa']; simp
  have hgv : VarsIn scfg.pre (PathKnown B a.st) j.guard := hpa.pc _ hgin
  obtain ⟨diffs, -, -, hstd, -⟩ := mergeEnvs_some hm
  have hdsb : ∀ p ∈ ds, SymsBelow scfg.pre n p.2 := by
    intro p hp q hq
    obtain ⟨va, vb, hva, hvb, he⟩ := mergeEnvs_diffs hm p hp
    rw [he] at hq
    simp only [LExpr.freeVars, List.mem_append] at hq
    have hA : ∀ q, PathKnown B a.st q → SymBelow scfg.pre n q.1 := fun q hq => by
      obtain ⟨k, hk, nm, hx⟩ := hpa.below _ hq; exact ⟨k, by omega, nm, hx⟩
    rcases hq with (hq | hq) | hq
    · exact hA _ (hgv q hq).1
    · exact hA _ ((hEa.1 _ _ hva).2 q hq).1
    · obtain ⟨k, hk, nm, hx⟩ := hpb.below _ ((hEb.1 _ _ hvb).2 q hq).1; exact ⟨k, by omega, nm, hx⟩
  obtain ⟨new, hr, hle, -, -, -⟩ := nameJoinValues_spec n a.st.types b.st.types ds em st
  obtain ⟨-, nd, hnd, hcr⟩ := nameJoinValues_defs n a.st.types b.st.types ds em st hdsb
  generalize nameJoinValues n a.st.types b.st.types ds em st = R at *
  have hnn : new = nd := by
    have h1 : R.2.1.defs = new ++ st.defs := by rw [hr]
    exact List.append_cancel_right (h1.symm.trans hnd)
  subst hnn
  rw [← hn'] at hle hcr
  have hmch : m.st.choices = mergeChoices j a.st.choices b.st.choices := by rw [hst, hr, hstd]
  have hmdefs : m.st.defs = new ++ mergeDefs j a.st.defs b.st.defs := by rw [hst, hr, hstd]
  have hmtypes : m.st.types = a.st.types := by rw [hst, hr, hstd]
  have hmnext : m.st.next = n' := by rw [hst, hr, hn']
  have hmenv : sh.env m.cfg = R.1 := by rw [hcfg]; exact hJS.2.1 _ _ _ hea
  rw [hmenv] at hEm hsm
  -- The merged path's names: the branches', and the symbols of the merge's new definitions.
  have hkm : ∀ p, PathKnown B m.st p →
      PathKnown B a.st p ∨ PathKnown B b.st p ∨ ∃ dd ∈ new, p ∈ dd.sym.freeVars := by
    intro p hp
    rcases hp with hp | ⟨e, ⟨c, hc, hce⟩, hv⟩ | ⟨dd, hdd, hv⟩
    · exact .inl (.inl hp)
    · rw [hmch] at hc
      rcases choiceHas_mergeChoices ⟨c, hc, hce⟩ with he | he
      · exact .inl (.inr (.inl ⟨e, he, hv⟩))
      · exact .inr (.inl (.inr (.inl ⟨e, he, hv⟩)))
    · rw [hmdefs, List.mem_append] at hdd
      rcases hdd with hdd | hdd
      · exact .inr (.inr ⟨dd, hdd, hv⟩)
      · rcases mem_mergeDefs hdd with hdd | hdd
        · exact .inl (.inr (.inr ⟨dd, hdd, hv⟩))
        · exact .inr (.inl (.inr (.inr ⟨dd, hdd, hv⟩)))
  -- The table of the run's symbols, with the merge's new definitions.
  have hT'wf : TableWF scfg.pre (extendTable S.defs n new) := extendTable_wf hS.1.1 hcr
  have hTS : ∀ k e, extendTable S.defs n new k = some e → ∀ mm x ty, e.sym = .read mm x ty →
      (∃ t, PathKnown B m.st (x, t)) → e ∈ m.st.defs := by
    intro k e hk mm x ty hs ⟨t, hx⟩
    obtain ⟨-, ⟨ty', nm, hsym⟩, -⟩ := hT'wf k e hk
    rw [hs, mkSym_eq] at hsym
    simp only [LExpr.read.injEq] at hsym
    obtain ⟨-, rfl, -⟩ := hsym
    rcases extendTable_some hk with ⟨hkn, hk'⟩ | ⟨-, hd, -⟩
    · rcases hkm _ hx with hA | hB' | ⟨dd, hdd, hv⟩
      · rw [hmdefs]
        exact List.mem_append_right _ (mem_mergeDefs_left
          (table_known_def (hS.2 a.st (by simp)) hS.1 hfa hBb hkn hk' hA))
      · rw [hmdefs]
        exact List.mem_append_right _ (hfk.mem_mergeDefs_right
          (table_known_def (hS.2 b.st (by simp)) hS.1 hfb hBb hkn hk' hB'))
      · obtain ⟨hn1, -, ⟨ty2, nm2, hs2⟩, -⟩ := DefsCreated.mem hcr hdd
        rw [hs2, mkSym_eq] at hv
        simp only [LExpr.freeVars_read_identifier, List.mem_singleton, Prod.mk.injEq] at hv
        have := symIdent_index_inj _ _ _ _ _ hv.1
        omega
    · rw [hmdefs]; exact List.mem_append_left _ hd
  -- The names the followed branch's data mentions: those it knows that `VF` binds at their sorts.
  have hMAof : ∀ u, VarsIn scfg.pre (PathKnown B stF) u → SortedIn VF u →
      ∀ p ∈ u.freeVars, SortedNames (PathKnown B stF) VF p := fun u h1 h2 => sortedNames_of h1 h2
  -- The merged path's valuation.
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = mergeBase M VF (SortedNames (PathKnown B stF) VF)
      (PathKnown B m.st) L := ⟨_, rfl⟩
  have hρcases : ∀ y w, ρ y = some w →
      ((∃ t, SortedNames (PathKnown B stF) VF (y, t)) ∧ VF y = some w) ∨
        (y ∈ L ∧ ∃ t, PathKnown B m.st (y, some t) ∧ w = dfltVal M t) :=
    fun y w hw => mergeBase_cases (hρ ▸ hw)
  have hρA : ∀ y, (∃ t, SortedNames (PathKnown B stF) VF (y, t)) → ρ y = VF y := by
    intro y hy
    rw [hρ]
    unfold mergeBase
    split
    · rfl
    · exact absurd hy ‹_›
  have hρL : ∀ y, y ∈ L → (∃ t, PathKnown B m.st (y, some t)) → (ρ y).isSome := by
    intro y hy hk
    rw [hρ]
    unfold mergeBase
    split
    · rename_i hA
      obtain ⟨t, -, s, w, -, hV, -⟩ := hA
      rw [hV]; rfl
    · split
      · rfl
      · rename_i hn
        exact absurd (And.intro hy hk) hn
  have h0 : ∀ p, PathKnown B m.st p → ∀ w, ρ p.1 = some w → SortedAt M ρ p := by
    intro p hp w hw
    rcases hρcases p.1 w hw with ⟨⟨t, hA⟩, hV⟩ | ⟨-, t, hK, rfl⟩
    · obtain ⟨hKFx, s, w', hts, hV', hs⟩ := hA
      rw [hV] at hV'
      cases hV'
      have hpt : p.2 = t := hpm.kfun.1 _ _ _ hp (hKF _ hKFx)
      exact ⟨s, w, hpt.trans hts, hw, (hVBF _ _ hV).2, hs⟩
    · have hpt : p.2 = some t := hpm.kfun.1 _ _ _ hp hK
      obtain ⟨τ, hτ, hg⟩ := hpm.kfun.2 _ hK
      have htτ : t = τ := Option.some.inj hτ
      subst htτ
      exact ⟨t, _, hpt, hw, rfl, hg⟩
  have hTab : TabIn (extendTable S.defs n new) (PathKnown B m.st) := by
    intro k e hk mm x ty hs hx
    have he := hTS k e hk mm x ty hs hx
    refine ⟨Or.inr (Or.inr ⟨e, he, by rw [hs]; simp⟩), hPm.defs e he, fun p hp => ?_⟩
    obtain ⟨newer, older, heq⟩ := List.append_of_mem he
    exact kn_deep (fun _ h => h) (fun dd hdd => by
        rw [heq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hdd)) p
      ((hpm.defs newer e older heq).1 p hp).1
  have hQ := tableVal_sorted (M := M) hpm.kfun hTab h0
  have hbound : ∀ k p, PathKnown B m.st p →
      (p.1 ∈ L ∨ ∃ t, SortedNames (PathKnown B stF) VF (p.1, t)) →
      SortedAt M (tableVal M ρ (extendTable S.defs n new) k) p := by
    intro k p hp hL
    have hs : (ρ p.1).isSome := by
      rcases hL with hL | hA
      · obtain ⟨τ, hτ, -⟩ := hpm.kfun.2 _ hp
        exact hρL _ hL ⟨τ, by rw [← hτ]; exact hp⟩
      · rw [hρA _ hA]
        obtain ⟨t, -, s, w, -, hV, -⟩ := hA
        rw [hV]; rfl
    obtain ⟨w, hw⟩ :=
      Option.isSome_iff_exists.1 (tableVal_isSome (T := extendTable S.defs n new) hs k)
    exact hQ k p hp w hw
  -- The merged valuation agrees with `VF` on the names the followed branch's data mentions.
  have hagree : ∀ k y, (∃ t, SortedNames (PathKnown B stF) VF (y, t)) →
      tableVal M ρ (extendTable S.defs n new) k y = VF y := by
    refine tableVal_agree hρA fun k e hk mm x ty hs ⟨t, hA⟩ => ?_
    obtain ⟨k', hk', nm', hx'⟩ := hpF.below _ hA.1
    obtain ⟨-, ⟨ty2, nm, hsym⟩, -⟩ := hT'wf k e hk
    rw [hs, mkSym_eq] at hsym
    simp only [LExpr.read.injEq] at hsym
    obtain ⟨-, rfl, -⟩ := hsym
    have hkk := symIdent_index_inj _ _ _ _ _ hx'
    have hkn : k < n := by omega
    rw [extendTable_below hkn] at hk
    have he := table_known_def hTF hS.1 hfF hBb hkn hk hA.1
    refine ⟨fun dd hdd => by rw [List.mem_singleton.1 hdd]; exact hDTF e he, fun p hp => ⟨p.2, ?_⟩⟩
    obtain ⟨newer, older, heq⟩ := List.append_of_mem he
    exact hMAof _ (((hpF.defs newer e older heq).1).mono (kn_deep (fun _ h => h) fun dd hdd => by
      rw [heq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hdd))) (hWFF.2.1 e he) p hp
  -- The merged path's definitions are true.
  have hDTm : DefsTrue M (tableVal M ρ (extendTable S.defs n new) n') m.st.defs := by
    obtain ⟨hent, -⟩ := tableInv_merge hS.1.1 (hS.2 a.st (by simp)).1 (hS.2 a.st (by simp)).2.1
      (hS.2 b.st (by simp)).1 (hS.2 b.st (by simp)).2.1 hmdefs hcr hmch
    intro dd hdd
    obtain ⟨hlt, hT⟩ := hent dd hdd
    obtain ⟨mm, x, τ, hsym, hty⟩ := hPm.defs dd hdd
    have hkx : PathKnown B m.st (x, some τ) := Or.inr (Or.inr ⟨dd, hdd, by rw [hsym]; simp⟩)
    obtain ⟨τ', hτ', hg⟩ := hpm.kfun.2 _ hkx
    have hττ : τ = τ' := Option.some.inj hτ'
    subst hττ
    obtain ⟨newer, older, heq⟩ := List.append_of_mem hdd
    have hvars : ∀ p ∈ dd.value.freeVars,
        SortedAt M (tableVal M ρ (extendTable S.defs n new) dd.idx) p := fun p hp =>
      hbound dd.idx p (kn_deep (fun _ h => h) (fun d' hd' => by
          rw [heq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hd')) p
        ((hpm.defs newer dd older heq).1 p hp).1) (.inl ((hLdef dd hdd).2 p hp))
    obtain ⟨w, hw, -, -⟩ := denote_total hvars hty hg
    exact tableVal_defsTrue hT'wf hT hlt hw dd List.mem_cons_self
  -- What the merged valuation binds.
  have hVbound : ∀ y w, tableVal M ρ (extendTable S.defs n new) n' y = some w →
      (((∃ t, SortedNames (PathKnown B stF) VF (y, t)) ∧ VF y = some w) ∨
        (y ∈ L ∧ ∃ t, PathKnown B m.st (y, some t) ∧ w = dfltVal M t)) ∨
      ∃ i < n', SymBelow scfg.pre n' y ∧ y ∈ tableSyms (extendTable S.defs n new) n' ∧
        w.tc = M.model.tcInterp := by
    intro y w hw
    rcases tableVal_bound n' w hw with hρ' | ⟨⟨i, hi, e, mm, ty, he, hs⟩, htc⟩
    · exact .inl (hρcases y w hρ')
    · obtain ⟨-, ⟨ty2, nm, hsym⟩, -⟩ := hT'wf i e he
      have hsy := hs
      rw [hsym, mkSym_eq] at hsy
      simp only [LExpr.read.injEq] at hsy
      exact .inr ⟨i, hi, ⟨i, hi, nm, hsy.2.1.symm⟩, mem_tableSyms hi he hs, htc⟩
  have hVBm : VBelow M scfg.pre n' (tableVal M ρ (extendTable S.defs n new) n') := by
    intro y w hw
    rcases hVbound y w hw with (⟨-, hV⟩ | ⟨-, t, hK, rfl⟩) | ⟨-, -, hb, -, htc⟩
    · obtain ⟨h1, h2⟩ := hVBF y w hV
      exact ⟨h1.mono (by omega), h2⟩
    · obtain ⟨k, hk, nm, hx⟩ := hpm.below _ hK
      exact ⟨⟨k, by omega, nm, hx⟩, rfl⟩
    · exact ⟨hb, htc⟩
  -- From here on only the merged valuation below `n'` matters.
  have hagV' : ∀ p, SortedNames (PathKnown B stF) VF p →
      tableVal M ρ (extendTable S.defs n new) n' p.1 = VF p.1 := fun p hp => hagree n' p.1 ⟨p.2, hp⟩
  have hbV' := hbound n'
  have hQ' := hQ n'
  generalize tableVal M ρ (extendTable S.defs n new) n' = V' at hagV' hbV' hQ' hDTm hVbound hVBm
  -- The merged store is typed, with the merged valuation's sorts for its symbols.
  have hsymV' : ∀ y w, V' y = some w → isSymName scfg.pre y = true :=
    fun y w hw => (hVBm y w hw).1.isSymName
  obtain ⟨lF, hlF⟩ := hfin
  obtain ⟨Lsup, hsupp⟩ : ∃ Lsup : List CoreIdent, ∀ y w, V' y = some w → y ∈ Lsup := by
    refine ⟨lF ++ L ++ tableSyms (extendTable S.defs n new) n', fun y w hw => ?_⟩
    rcases hVbound y w hw with (⟨-, hV⟩ | ⟨hyL, -⟩) | ⟨-, -, -, hyT, -⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (hlF y w hV))
    · exact List.mem_append_left _ (List.mem_append_right _ hyL)
    · exact List.mem_append_right _ hyT
  have hfindNS : ∀ x, isSymName scfg.pre x = false →
      Map.find? (sortsMap V' Lsup ++ a.st.types.toList) x = a.st.types[x]? := by
    intro x hx
    rw [Map.find?_append]
    cases h : Map.find? (sortsMap V' Lsup) x with
    | none => simp only [find?_toList]
    | some s' =>
      obtain ⟨w, hw, -⟩ := sortsMap_find_some h
      rw [hsymV' x w hw] at hx
      cases hx
  obtain ⟨hWFm, hWFeq⟩ : ∃ hw : Lambda.Env.StepWF M.factory R.1.store.get,
      hw.typed.tyMap = sortsMap V' Lsup ++ a.st.types.toList := ⟨
    { typed :=
        { tyMap := sortsMap V' Lsup ++ a.st.types.toList
          wt := fun x e ty hx hty => by
            rw [hfindNS x (hEm.1 x e hx).1] at hty
            obtain ⟨τ, hτ, ht⟩ := hsm x e hx
            rw [hmtypes, hty] at hτ
            rw [Option.some.inj hτ]
            exact ht
          cover := fun x e hx => by
            obtain ⟨τ, hτ, -⟩ := hsm x e hx
            exact ⟨τ, by rw [hfindNS x (hEm.1 x e hx).1, ← hmtypes]; exact hτ⟩ }
      lc := fun x e hx => HasTypeA_nil_lcAt (hsm x e hx).choose_spec.2
      ops := fun x e hx => hFM ▸ (hEm.2.2.2.2 x e hx).2
      annot := fun x e hx => annotated_of_freeVars fun y τ? hy => by
        obtain ⟨hk, hsy⟩ := (hEm.1 x e hx).2 (y, τ?) hy
        obtain ⟨τ, hτ, -⟩ := hpm.kfun.2 _ hk
        refine ⟨τ, hτ, fun s hs => ?_⟩
        rw [Map.find?_append] at hs
        cases h : Map.find? (sortsMap V' Lsup) y with
        | some s' =>
          rw [h] at hs
          simp only [Option.some.injEq] at hs
          subst hs
          obtain ⟨w, hw, rfl⟩ := sortsMap_find_some h
          obtain ⟨t, w', h1, h2, -, h3⟩ := hQ' (y, τ?) hk w hw
          have e1 : τ = t := Option.some.inj (hτ.symm.trans h1)
          have e2 : w' = w := Option.some.inj (h2.symm.trans hw)
          rw [e1, ← h3, e2]
        | none =>
          rw [h] at hs
          simp only [find?_toList] at hs
          have := hka y s hs
          rw [hsy] at this
          cases this }, rfl⟩
  have hΓm : ∀ x w, mixStore scfg.pre V' (absStoreV M V' R.1.store.get) x = some w →
      Map.find? hWFm.typed.tyMap x = some w.sort.toMonoTy := by
    intro x w hx
    rw [hWFeq]
    unfold mixStore at hx
    split at hx
    · rw [Map.find?_append, sortsMap_find_mem (hsupp x w hx) hx]
    · rename_i hns
      rw [hfindNS x (by simpa using hns)]
      unfold absStoreV at hx
      cases hu : R.1.store.get x with
      | none => simp [hu] at hx
      | some u =>
        simp only [hu, Option.bind_some] at hx
        obtain ⟨τ, hτ, ht⟩ := hsm x u hu
        rw [hmtypes] at hτ
        rw [hτ]
        obtain ⟨w', hw', -, hs'⟩ :=
          denote_total (sortedAt_of_denote (fun q hq w hw => hQ' q hq w hw)
            (fun p hp => ((hEm.1 x u hu).2 p hp).1) hx) ht (hpa.types x τ hτ)
        have e : w = w' := Option.some.inj (hx.symm.trans hw')
        rw [e, hs']
  -- The merged path state's data is sorted under the merged valuation.
  have hWFm' : PathWF V' m.st := by
    refine ⟨fun dd hdd => ?_, fun dd hdd => ?_, fun q hq => ?_⟩
    · obtain ⟨mm, x, τ, hsym, -⟩ := hPm.defs dd hdd
      have hxv : (x, some τ) ∈ dd.sym.freeVars := by rw [hsym]; simp
      have hkx : PathKnown B m.st (x, some τ) := Or.inr (Or.inr ⟨dd, hdd, hxv⟩)
      obtain ⟨t, w, h1, h2, -, h3⟩ := hbV' _ hkx (.inl ((hLdef dd hdd).1 _ hxv))
      have e1 : τ = t := Option.some.inj h1
      exact ⟨mm, x, τ, hsym, w, h2, e1 ▸ h3⟩
    · intro x ty hx
      obtain ⟨newer, older, heq⟩ := List.append_of_mem hdd
      obtain ⟨t, w, h1, h2, -, h3⟩ := hbV' (x, ty) (kn_deep (fun _ h => h) (fun d' hd' => by
          rw [heq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hd')) _
        ((hpm.defs newer dd older heq).1 _ hx).1) (.inl ((hLdef dd hdd).2 _ hx))
      exact ⟨t, w, h1, h2, h3⟩
    · intro x ty hx
      obtain ⟨t, w, h1, h2, -, h3⟩ := hbV' (x, ty) (hpm.pc q hq _ hx).1 (.inl (hLpc q hq _ hx))
      exact ⟨t, w, h1, h2, h3⟩
  refine ⟨V', hagV', by rw [hmnext]; exact hVBm, hDTm, hWFm',
    fun p hp hL => hbV' p hp (hL.imp_right fun h => ⟨p.2, h⟩), hQ', ?_⟩
  rw [hmenv]
  exact ⟨hWFm, hΓm⟩

/-- Some list holds every name the given terms mention. -/
private theorem exists_names (es : List Expression.Expr) :
    ∃ L : List CoreIdent, ∀ e ∈ es, ∀ p ∈ e.freeVars, p.1 ∈ L :=
  ⟨(es.flatMap fun e => e.freeVars).map Prod.fst, fun e he p hp =>
    List.mem_map.2 ⟨p, List.mem_flatMap.2 ⟨e, he, hp⟩, rfl⟩⟩

/-- A store typed by the declared types of `st` (`StoreT`), ground ones, whose terms mention only
    names of `K`, each of which `V'` binds only at its sort, stands under `V'` for a store whose
    values have those types (`TypesOK`). -/
private theorem typesOK_absStoreV {K : NameSet} {st : PathState} {V' : ValStore CoreLParams}
    {σ : RStore Expression} (hsm : StoreT st.types σ)
    (hK : ∀ x u, σ x = some u → ∀ p ∈ u.freeVars, K p)
    (hQ : ∀ p, K p → ∀ w, V' p.1 = some w → SortedAt M V' p)
    (hg : ∀ (x : CoreIdent) (τ : LMonoTy), st.types[x]? = some τ → τ.IsGround) :
    TypesOK st (absStoreV M V' σ) := by
  intro y ty w hy hw
  simp only [absStoreV] at hw
  cases hu : σ y with
  | none => simp [hu] at hw
  | some u =>
    simp only [hu, Option.bind_some] at hw
    obtain ⟨τ, hτ, ht⟩ := hsm y u hu
    obtain ⟨w', hw', -, hs'⟩ := denote_total (sortedAt_of_denote hQ (hK y u hu) hw) ht
      (hg y τ hτ)
    have e1 : ty = τ := Option.some.inj (hy.symm.trans hτ)
    have e2 : w = w' := Option.some.inj (hw.symm.trans hw')
    rw [e1, e2]
    exact hs'

/-- The tail of the merged store's facts. Let every value the merged store `σm` binds denote
    under `V'` what the followed branch's store `σx` binds there denotes under `V`, and let `σm`
    bind every variable `σx` binds. For `σx` denoting under `V` (`StoreDenotesV`), `σm` `StoreIn`
    the names the merged path `stm` knows with ground values, of `stm`'s declared types and
    typed under `V'` (`StoreTypedV`), and a `V'` that binds names `stm` knows only at their
    sorts and agrees with `V` on the names the followed path `stx` knows at their sorts: the
    obligations, which know only names `stx` knows, match the run's events under `V'` as under
    `V`; `σm` is kept (`StoreOK`) at `stm`'s counter, stands under `V'` for `σx` under `V`,
    binds the same variables, and its values have `stm`'s declared types. -/
private theorem merge_store_tail {F : Lambda.Factory CoreLParams} {B : NameSet}
    {stx stm : PathState} {V V' : ValStore CoreLParams} {σx σm : RStore Expression}
    {os : List Obl} {evsDone : Trace Expression}
    (hst1 : ∀ x w, σm x = some w → ∃ v, σx x = some v ∧ w.denoteEval M V' = v.denoteEval M V)
    (hst2 : ∀ x v, σx x = some v → (σm x).isSome) (hden : StoreDenotesV M V σx)
    (hin : StoreIn scfg.pre (PathKnown B stm) σm) (hgr : StoreValsGround F σm)
    (hpm : PathIn scfg.pre B stm) (hsm : StoreT stm.types σm)
    (hTyM : StoreTypedV M scfg.pre V' σm)
    (hQ' : ∀ p, PathKnown B stm p → ∀ w, V' p.1 = some w → SortedAt M V' p)
    (hagV' : ∀ p, SortedNames (PathKnown B stx) V p → V' p.1 = V p.1)
    (hEM : EvsMatch M V os evsDone) (hok : OblKnown scfg.pre B stx os) :
    EvsMatch M V' os evsDone ∧ StoreOK M scfg.pre stm.next V' σm ∧
      absStoreV M V' σm = absStoreV M V σx ∧ (∀ x, (σm x).isSome = (σx x).isSome) ∧
      TypesOK stm (absStoreV M V' σm) := by
  have habsS : absStoreV M V' σm = absStoreV M V σx := by
    funext x
    unfold absStoreV
    cases hw : σm x with
    | some w =>
      obtain ⟨v, hxv, hd⟩ := hst1 x w hw
      rw [hxv]
      exact hd
    | none =>
      cases hxv : σx x with
      | none => rfl
      | some v =>
        have := hst2 x v hxv
        rw [hw] at this
        cases this
  have hdom : ∀ x, (σm x).isSome = (σx x).isSome := by
    intro x
    cases hw : σm x with
    | some w =>
      obtain ⟨v, hxv, -⟩ := hst1 x w hw
      rw [hxv]; rfl
    | none =>
      cases hxv : σx x with
      | none => rfl
      | some v =>
        have := hst2 x v hxv
        rw [hw] at this
        cases this
  refine ⟨EvsMatch.congr (fun o ho p hp =>
      hagV' p ⟨hok.vars o ho p hp, oblVars_sorted (EvsMatch.sorted hEM o ho) hp⟩) hEM,
    ⟨fun x v hv => ⟨(hin x v hv).1, fun p hp => by
        obtain ⟨k, hk, nm, hx⟩ := hpm.below p ((hin x v hv).2 p hp).1
        exact ⟨k, hk, nm, hx⟩⟩,
      fun x w hw => by
        obtain ⟨v, hxv, hd⟩ := hst1 x w hw
        rw [hd]
        exact hden x v hxv,
      hTyM, fun x v hv => (hgr x v hv).1⟩,
    habsS, hdom,
    typesOK_absStoreV hsm (fun x u hu p hp => ((hin x u hu).2 p hp).1) hQ' hpm.types⟩

/-- **The merged store, following either branch.** For a merge of the then-branch `a` and the
    else-branch `b`, whose stores have one base, in a body shape whose merges give the merged
    store (`JoinStore`), under the premises of `merge_valuation` and with what each branch brings
    to the merge typed by its declared types: if a valuation `V` keeps the followed branch `x`,
    `a` or `b` (its counter, path condition, definitions, data and store, `StoreOK`), and its
    obligations' events, some valuation `V'` agrees with `V` on the names `x` knows that `V`
    binds at their sorts and keeps the merged path likewise; the merged store stands under `V'`
    for the store `x` brings to the merge under `V`, binds the same variables, and its values
    have the merged path's declared types. -/
private theorem merge_store {C σ : Type} {sh : ProcBodyShape scfg C} (hJS : JoinStore sh)
    {F : Lambda.Factory CoreLParams} {B : NameSet} {S : SymTable}
    {n0 : Nat} {j : Join} {n : Nat} {a b m x : Entry C σ} {d u n' : Nat} (hx : x = a ∨ x = b)
    (h : mergeBranches sh j n a b = some (m, d, u, n'))
    (hS : SymTableAt scfg.pre n0 n [a.st, b.st] S)
    (hBb : ∀ p, B p → ∃ k < n0, ∃ nm, p.1 = symIdent scfg.pre k nm)
    (hpa : PathIn scfg.pre B a.st) (hpb : PathIn scfg.pre B b.st) (hpm : PathIn scfg.pre B m.st)
    (hEa : EnvIn scfg F (PathKnown B a.st) (sh.merging.dropAtJoin j.site (sh.env a.cfg)))
    (hEb : EnvIn scfg F (PathKnown B b.st) (sh.merging.dropAtJoin j.site (sh.env b.cfg)))
    (hEm : EnvIn scfg F (PathKnown B m.st) (sh.env m.cfg))
    (hsa : StoreT a.st.types
      (letI := symLang scfg; (sh.merging.dropAtJoin j.site (sh.env a.cfg)).store.get))
    (hsb : StoreT b.st.types
      (letI := symLang scfg; (sh.merging.dropAtJoin j.site (sh.env b.cfg)).store.get))
    (hsm : StoreT m.st.types (letI := symLang scfg; (sh.env m.cfg).store.get))
    (hna : a.st.next ≤ n) (hnb : b.st.next ≤ n)
    (hfa : ChoicesFrom scfg.pre n0 a.st.choices) (hfb : ChoicesFrom scfg.pre n0 b.st.choices)
    (hka : TKeys scfg.pre a.st.types) (hPa : PathT a.st) (hPb : PathT b.st) (hPm : PathT m.st)
    (hbase : (letI := symLang scfg; (sh.env a.cfg).store.base = (sh.env b.cfg).store.base))
    {V : ValStore CoreLParams} (hVB : VBelow M scfg.pre x.st.next V) (hPC : PCTrue M V x.st.pc)
    (hDT : DefsTrue M V x.st.defs) (hWF : PathWF V x.st)
    (hσX : StoreOK M scfg.pre x.st.next V (letI := symLang scfg; (sh.env x.cfg).store.get))
    (hFM : F = M.factory) {os : List Obl} {evsDone : Trace Expression}
    (hEM : EvsMatch M V os evsDone) (hok : OblKnown scfg.pre B x.st os) :
    ∃ V' : ValStore CoreLParams,
      (∀ p, SortedNames (PathKnown B x.st) V p → V' p.1 = V p.1) ∧
      VBelow M scfg.pre m.st.next V' ∧ PCTrue M V' m.st.pc ∧ DefsTrue M V' m.st.defs ∧
      PathWF V' m.st ∧ EvsMatch M V' os evsDone ∧
      (letI := symLang scfg
       StoreOK M scfg.pre m.st.next V' (sh.env m.cfg).store.get ∧
       absStoreV M V' (sh.env m.cfg).store.get =
         absStoreV M V (sh.merging.dropAtJoin j.site (sh.env x.cfg)).store.get ∧
       (∀ y, ((sh.env m.cfg).store.get y).isSome =
         ((sh.merging.dropAtJoin j.site (sh.env x.cfg)).store.get y).isSome) ∧
       TypesOK m.st (absStoreV M V' (sh.env m.cfg).store.get)) := by
  letI := symLang scfg
  have hsubX : ∀ y v, (sh.merging.dropAtJoin j.site (sh.env x.cfg)).store.get y = some v →
      (sh.env x.cfg).store.get y = some v := (hJS.2.2 j.site (sh.env x.cfg)).2
  have hfin : ∃ l : List CoreIdent, ∀ y w, V y = some w → y ∈ l := by
    obtain ⟨hWF0, hΓ0⟩ := hσX.2.2.1
    refine ⟨Map.keys hWF0.typed.tyMap, fun y w hV => ?_⟩
    have hys : isSymName scfg.pre y = true := (hVB y w hV).1.isSymName
    exact Map.find?_mem_keys _ (hΓ0 y w (by simp [mixStore, hys, hV]))
  obtain ⟨ea0, eb0, em, st, ds, hea, heb, hm, -, hcfg, hst, -, -⟩ := mergeBranches_eq h
  -- The names the merged path's data, the branches' path conditions and the merged values
  -- mention.
  obtain ⟨L, hL⟩ := exists_names (m.st.pc.map (·.2.1) ++
    (m.st.defs.flatMap fun dd => [dd.sym, dd.value]) ++ (a.st.pc ++ b.st.pc).map (·.2.1) ++
    ds.map (·.2))
  have hLpc : ∀ q ∈ m.st.pc, ∀ p ∈ q.2.1.freeVars, p.1 ∈ L := fun q hq => hL _
    (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map_of_mem (f := fun q : PCEntry => q.2.1) hq))))
  have hLdef : ∀ dd ∈ m.st.defs,
      (∀ p ∈ dd.sym.freeVars, p.1 ∈ L) ∧ ∀ p ∈ dd.value.freeVars, p.1 ∈ L := fun dd hdd =>
    ⟨hL _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_flatMap.2 ⟨dd, hdd, by simp⟩)))),
      hL _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_flatMap.2 ⟨dd, hdd, by simp⟩))))⟩
  have hLa : ∀ q ∈ a.st.pc, ∀ p ∈ q.2.1.freeVars, p.1 ∈ L := fun q hq => hL _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem
      (f := fun q : PCEntry => q.2.1) (List.mem_append_left _ hq))))
  have hLb : ∀ q ∈ b.st.pc, ∀ p ∈ q.2.1.freeVars, p.1 ∈ L := fun q hq => hL _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem
      (f := fun q : PCEntry => q.2.1) (List.mem_append_right _ hq))))
  have hLds : ∀ q ∈ ds, ∀ p ∈ q.2.freeVars, p.1 ∈ L := fun q hq => hL _
    (List.mem_append_right _
      (List.mem_map_of_mem (f := fun q : CoreIdent × Expression.Expr => q.2) hq))
  obtain ⟨V', hagV', hVBm, hDTm, hWFm', hbV', hQ', hTyM⟩ := merge_valuation hJS h hS hBb hpa hpb
    hpm hEa hEb hEm hsm hna hnb hfa hfb hka hPm
    (hx.imp (congrArg fun e : Entry C σ => e.st) (congrArg fun e : Entry C σ => e.st)) hVB hDT hWF
    hfin hFM L hLpc hLdef
  have hty : ∀ p ∈ ds, a.st.types[p.1]? = b.st.types[p.1]? := by
    obtain ⟨ea2, eb2, em2, st2, ds2, hea2, heb2, hm2, hty2⟩ := mergeBranches_types h
    rw [hea] at hea2
    rw [heb] at heb2
    cases hea2
    cases heb2
    rw [hm] at hm2
    cases hm2
    exact hty2
  have hmenv : sh.env m.cfg = (nameJoinValues n a.st.types b.st.types ds em st).1 := by
    rw [hcfg]; exact hJS.2.1 _ _ _ hea
  rw [hmenv] at hEm hsm hTyM ⊢
  rcases hx with hx | hx
  · subst x
    rw [hJS.1 _ _ hea] at hEa hsa hσX hsubX ⊢
    rw [hJS.1 _ _ heb] at hEb hsb
    generalize sh.merging.dropAtJoin j.site ea0 = ea at hm hEa hsa hsubX ⊢
    generalize sh.merging.dropAtJoin j.site eb0 = eb at hm hEb hsb
    obtain ⟨hKA, hKB⟩ := mergeBranches_known (B := B) h
    -- The merge's parts.
    obtain ⟨ownA, ownB, base, la, lb, ma, mb, hpa', -, -⟩ := mergeEnvs_shape hm
    have hgin : (la, j.guard, ma) ∈ a.st.pc := by rw [hpa']; simp
    have hgv : VarsIn scfg.pre (PathKnown B a.st) j.guard := hpa.pc _ hgin
    obtain ⟨diffs, -, hem, hstd, hds⟩ := mergeEnvs_some hm
    rw [← hds] at hem
    obtain ⟨new, hr, -, hr1, -, hget⟩ := nameJoinValues_spec n a.st.types b.st.types ds em st
    generalize nameJoinValues n a.st.types b.st.types ds em st = R at *
    have hmpc : m.st.pc = st.pc := by rw [hst, hr]
    have hMAof : ∀ u, VarsIn scfg.pre (PathKnown B a.st) u → SortedIn V u →
        ∀ p ∈ u.freeVars, SortedNames (PathKnown B a.st) V p := fun u h1 h2 => sortedNames_of h1 h2
    -- The merged path condition is true.
    have hPCm : PCTrue M V' m.st.pc := by
      rw [hmpc]
      refine mergeEnvs_pcTrue_then hm (fun p hp => ?_) (fun q hq => ?_)
      · rw [(agree_term hagV' (hMAof _ (hpa.pc p hp) (hWF.2.2 p hp))).1]
        exact hPC p hp
      · exact denBool_of_sorted (fun p hp' =>
          hbV' p (hKB _ (hpb.pc q hq p hp').1) (.inl (hLb q hq p hp'))) (hPb.pc q hq)
    -- The guard holds, and the then-branch's values keep their denotations.
    have hgV' : j.guard.denoteEval M V' = some (SemValue.ofBool M.model.tcInterp true) := by
      rw [(agree_term hagV' (hMAof _ hgv (hWF.2.2 _ hgin))).1]
      exact hPC _ hgin
    have hvaV' : ∀ x va, ea.store.get x = some va → va.denoteEval M V' = va.denoteEval M V :=
      fun x va hxa => (agree_term hagV' (hMAof _ (hEa.1 x va hxa).2
        (storeOK_sortedIn hσX (hsubX x va hxa)))).1
    -- A merged `if` denotes the then-branch's value.
    have hite : ∀ x va vb, ea.store.get x = some va → eb.store.get x = some vb →
        (x, LExpr.ite symExecLoc j.guard va vb) ∈ ds →
        (LExpr.ite symExecLoc j.guard va vb).denoteEval M V' = va.denoteEval M V := by
      intro x va vb hxa hxb hxd
      obtain ⟨wa, hwa⟩ := hσX.2.1 x va (hsubX x va hxa)
      have hva' : va.denoteEval M V' = some wa := (hvaV' x va hxa).trans hwa
      obtain ⟨τa, hτa, hta⟩ := hsa x va hxa
      obtain ⟨τb, hτb, htb⟩ := hsb x vb hxb
      have hτ : τa = τb := by
        have := hty _ hxd
        simp only at this
        rw [hτa, hτb] at this
        exact Option.some.inj this
      have hvb : ∀ p ∈ vb.freeVars, SortedAt M V' p := fun p hp =>
        hbV' p (hKB _ ((hEb.1 x vb hxb).2 p hp).1)
          (.inl (hLds _ hxd p (by simp [hp])))
      obtain ⟨wb, hwb, -, hsb'⟩ := denote_total hvb htb (hpb.types x τb hτb)
      have hvaS : ∀ p ∈ va.freeVars, SortedAt M V p := fun p hp => by
        obtain ⟨-, s, w, h1, h2, h3⟩ :=
          hMAof _ (hEa.1 x va hxa).2 (storeOK_sortedIn hσX (hsubX x va hxa)) p hp
        exact ⟨s, w, h1, h2, (hVB _ _ h2).2, h3⟩
      obtain ⟨wa', hwa', -, hsa'⟩ := denote_total hvaS hta (hpa.types x τa hτa)
      rw [hwa] at hwa'
      have hwaa : wa = wa' := Option.some.inj hwa'
      subst hwaa
      have hsort : wa.sort = wb.sort := LSort.toMonoTy_injective (hsa'.trans (hτ.trans hsb'.symm))
      rw [hwa]
      exact (LExpr.denoteEval_ite_iff (T := CoreLParams)).2
        ⟨true, wa, wb, hgV', hva', hwb, hsort, by simp⟩
    -- Each merged value denotes the then-branch's value, and the merged store binds the same names.
    have hst1 : ∀ x w, R.1.store.get x = some w →
        ∃ va, ea.store.get x = some va ∧ w.denoteEval M V' = va.denoteEval M V := by
      intro x w hw
      rcases hget x with h1 | ⟨s, v, v', i, hs, hxv, hbeq, hdef⟩
      · rw [h1, hem] at hw
        rcases IStore.get_foldl_update hw with hwa | hxw
        · exact ⟨w, hwa, hvaV' x w hwa⟩
        · obtain ⟨va, vb, hxa, hxb, hv⟩ := mergeEnvs_diffs hm _ hxw
          simp only at hv
          subst hv
          exact ⟨va, hxa, hite x va vb hxa hxb hxw⟩
      · rw [hs] at hw
        cases hw
        obtain ⟨va, vb, hxa, hxb, hv⟩ := mergeEnvs_diffs hm _ hxv
        simp only at hv
        subst hv
        obtain ⟨w0, h1, h2⟩ := hDTm _ (by rw [hst]; exact hdef)
        refine ⟨va, hxa, ?_⟩
        simp only at h1 h2
        rw [h2, ← h1, denoteEval_of_beqIgnoringMetadata hbeq]
        exact hite x va vb hxa hxb hxv
    have hst2 : ∀ x va, ea.store.get x = some va → (R.1.store.get x).isSome := by
      intro x va hxa
      rcases hget x with h1 | ⟨s, -, -, -, hs, -⟩
      · rw [h1, hem]
        exact IStore.isSome_get_foldl_update (by rw [hxa]; rfl)
      · rw [hs]; rfl
    exact ⟨V', hagV', hVBm, hPCm, hDTm, hWFm', merge_store_tail hst1 hst2
      (fun x v hxv => hσX.2.1 x v (hsubX x v hxv)) hEm.1 hEm.2.2.2.2 hpm hsm hTyM hQ' hagV' hEM
      hok⟩
  · subst x
    have hbase' : (sh.merging.dropAtJoin j.site (sh.env a.cfg)).store.base =
        (sh.merging.dropAtJoin j.site (sh.env b.cfg)).store.base := by
      rw [(hJS.2.2 _ _).1, (hJS.2.2 _ _).1]; exact hbase
    rw [hJS.1 _ _ hea] at hEa hsa hbase'
    rw [hJS.1 _ _ heb] at hEb hsb hσX hsubX hbase' ⊢
    generalize sh.merging.dropAtJoin j.site ea0 = ea at hm hEa hsa hbase'
    generalize sh.merging.dropAtJoin j.site eb0 = eb at hm hEb hsb hsubX hbase' ⊢
    obtain ⟨hKA, hKB⟩ := mergeBranches_known (B := B) h
    -- The merge's parts.
    obtain ⟨ownA, ownB, base, la, lb, ma, mb, -, hpb', -⟩ := mergeEnvs_shape hm
    have hgin : (lb, negate j.guard, mb) ∈ b.st.pc := by rw [hpb']; simp
    obtain ⟨diffs, -, hem, hstd, hds⟩ := mergeEnvs_some hm
    rw [← hds] at hem
    obtain ⟨new, hr, -, hr1, -, hget⟩ := nameJoinValues_spec n a.st.types b.st.types ds em st
    generalize nameJoinValues n a.st.types b.st.types ds em st = R at *
    have hmpc : m.st.pc = st.pc := by rw [hst, hr]
    have hMBof : ∀ u, VarsIn scfg.pre (PathKnown B b.st) u → SortedIn V u →
        ∀ p ∈ u.freeVars, SortedNames (PathKnown B b.st) V p := fun u h1 h2 => sortedNames_of h1 h2
    -- The merged path condition is true.
    have hPCm : PCTrue M V' m.st.pc := by
      rw [hmpc]
      refine mergeEnvs_pcTrue_else hm (fun p hp => ?_) (fun q hq => ?_)
      · rw [(agree_term hagV' (hMBof _ (hpb.pc p hp) (hWF.2.2 p hp))).1]
        exact hPC p hp
      · exact denBool_of_sorted (fun p hp' =>
          hbV' p (hKA _ (hpa.pc q hq p hp').1) (.inl (hLa q hq p hp'))) (hPa.pc q hq)
    -- The guard is false, and the else-branch's values keep their denotations.
    have hgV' : j.guard.denoteEval M V' = some (SemValue.ofBool M.model.tcInterp false) := by
      refine denTrue_negate_iff.1 ?_
      unfold DenTrue
      rw [(agree_term hagV' (hMBof _ (hpb.pc _ hgin) (hWF.2.2 _ hgin))).1]
      exact hPC _ hgin
    have hvbV' : ∀ x vb, eb.store.get x = some vb → vb.denoteEval M V' = vb.denoteEval M V :=
      fun x vb hxb => (agree_term hagV' (hMBof _ (hEb.1 x vb hxb).2
        (storeOK_sortedIn hσX (hsubX x vb hxb)))).1
    -- A merged `if` denotes the else-branch's value.
    have hite : ∀ x va vb, ea.store.get x = some va → eb.store.get x = some vb →
        (x, LExpr.ite symExecLoc j.guard va vb) ∈ ds →
        (LExpr.ite symExecLoc j.guard va vb).denoteEval M V' = vb.denoteEval M V := by
      intro x va vb hxa hxb hxd
      obtain ⟨wb, hwb⟩ := hσX.2.1 x vb (hsubX x vb hxb)
      have hvb' : vb.denoteEval M V' = some wb := (hvbV' x vb hxb).trans hwb
      obtain ⟨τa, hτa, hta⟩ := hsa x va hxa
      obtain ⟨τb, hτb, htb⟩ := hsb x vb hxb
      have hτ : τa = τb := by
        have := hty _ hxd
        simp only at this
        rw [hτa, hτb] at this
        exact Option.some.inj this
      have hva : ∀ p ∈ va.freeVars, SortedAt M V' p := fun p hp =>
        hbV' p (hKA _ ((hEa.1 x va hxa).2 p hp).1) (.inl (hLds _ hxd p (by simp [hp])))
      obtain ⟨wa, hwa, -, hsa'⟩ := denote_total hva hta (hpa.types x τa hτa)
      have hvbS : ∀ p ∈ vb.freeVars, SortedAt M V p := fun p hp => by
        obtain ⟨-, s, w, h1, h2, h3⟩ :=
          hMBof _ (hEb.1 x vb hxb).2 (storeOK_sortedIn hσX (hsubX x vb hxb)) p hp
        exact ⟨s, w, h1, h2, (hVB _ _ h2).2, h3⟩
      obtain ⟨wb', hwb', -, hsb'⟩ := denote_total hvbS htb (hpb.types x τb hτb)
      rw [hwb] at hwb'
      have hwbb : wb = wb' := Option.some.inj hwb'
      subst hwbb
      have hsort : wa.sort = wb.sort := LSort.toMonoTy_injective (hsa'.trans (hτ.trans hsb'.symm))
      rw [hwb]
      exact (LExpr.denoteEval_ite_iff (T := CoreLParams)).2
        ⟨false, wa, wb, hgV', hwa, hvb', hsort, by simp⟩
    -- Each merged value denotes the else-branch's value, and the merged store binds the same names.
    have hst1 : ∀ x w, R.1.store.get x = some w →
        ∃ vb, eb.store.get x = some vb ∧ w.denoteEval M V' = vb.denoteEval M V := by
      intro x w hw
      rcases hget x with h1 | ⟨s, v, v', i, hs, hxv, hbeq, hdef⟩
      · rw [h1] at hw
        obtain ⟨va, vb, hxa, hxb, hwv⟩ := mergeEnvs_get hm hbase' hw
        rw [hem] at hw
        rcases IStore.get_foldl_update hw with hwa | hxw
        · have hva : va = w := Option.some.inj (hxa.symm.trans hwa)
          subst hva
          refine ⟨vb, hxb, ?_⟩
          by_cases hb : va.beqIgnoringMetadata vb = true
          · rw [denoteEval_of_beqIgnoringMetadata hb]
            exact hvbV' x vb hxb
          · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hwv
            exact absurd hwv.symm ite_ne_self
        · obtain ⟨va', vb', hxa', hxb', hv⟩ := mergeEnvs_diffs hm _ hxw
          simp only at hv
          subst hv
          exact ⟨vb', hxb', hite x va' vb' hxa' hxb' hxw⟩
      · rw [hs] at hw
        cases hw
        obtain ⟨va, vb, hxa, hxb, hv⟩ := mergeEnvs_diffs hm _ hxv
        simp only at hv
        subst hv
        obtain ⟨w0, h1, h2⟩ := hDTm _ (by rw [hst]; exact hdef)
        refine ⟨vb, hxb, ?_⟩
        simp only at h1 h2
        rw [h2, ← h1, denoteEval_of_beqIgnoringMetadata hbeq]
        exact hite x va vb hxa hxb hxv
    have hst2 : ∀ x vb, eb.store.get x = some vb → (R.1.store.get x).isSome := by
      intro x vb hxb
      have hxa : (ea.store.get x).isSome := by rw [mergeEnvs_dom hm hbase' x, hxb]; rfl
      rcases hget x with h1 | ⟨s, -, -, -, hs, -⟩
      · rw [h1, hem]
        exact IStore.isSome_get_foldl_update hxa
      · rw [hs]; rfl
    exact ⟨V', hagV', hVBm, hPCm, hDTm, hWFm', merge_store_tail hst1 hst2
      (fun x v hxv => hσX.2.1 x v (hsubX x v hxv)) hEm.1 hEm.2.2.2.2 hpm hsm hTyM hQ' hagV' hEM
      hok⟩

/-- A structured merge's configuration is the then-branch's with the merged environment innermost,
    and that environment is `EnvIn` the names the merged path knows and typed by its declared
    types, for branches as in `structured_merge_tracks`. -/
private theorem structured_merged_cfg {σ : Type} {F : Lambda.Factory CoreLParams} {B : NameSet}
    {Γ0 : VarTyping Expression} {S : SymTable} {n0 : Nat} {j : Join} {n : Nat}
    {a b m : Entry (StmtConfig scfg) σ} {d u n' : Nat}
    (h : mergeBranches (structuredShape scfg) j n a b = some (m, d, u, n'))
    (hS : SymTableAt scfg.pre n0 n [a.st, b.st] S)
    (hpa : PathIn scfg.pre B a.st) (hpb : PathIn scfg.pre B b.st)
    (hca : CfgIn scfg F (PathKnown B a.st) a.cfg) (hcb : CfgIn scfg F (PathKnown B b.st) b.cfg)
    (hna : a.st.next ≤ n) (hnb : b.st.next ≤ n)
    (hfa : ChoicesFrom scfg.pre n0 a.st.choices) (hfb : ChoicesFrom scfg.pre n0 b.st.choices)
    (hga : PcGround F a.st.pc) (hgb : PcGround F b.st.pc)
    (hla : LiveT scfg.pre (fun T k => CfgTyped scfg T Γ0 k) (a.cfg, a.st))
    (hlb : LiveT scfg.pre (fun T k => CfgTyped scfg T Γ0 k) (b.cfg, b.st)) :
    PathIn scfg.pre B m.st ∧ PathT m.st ∧
      m.cfg = replaceDeepest a.cfg
        (@IConfig.terminal _ (symLang scfg) _ ((structuredShape scfg).env m.cfg)) ∧
      deepest m.cfg =
        @IConfig.terminal _ (symLang scfg) _ ((structuredShape scfg).env m.cfg) ∧
      EnvIn scfg F (PathKnown B m.st) ((structuredShape scfg).env m.cfg) ∧
      StoreT m.st.types
        (letI := symLang scfg; ((structuredShape scfg).env m.cfg).store.get) := by
  letI := symLang scfg
  obtain ⟨hpm, hcm, -, -⟩ :=
    structured_mergeBranches_pathIn h hS hpa hpb hca hcb hna hnb hfa hfb hga hgb
  have hlm := structured_mergeBranches_liveT h hla hlb
  obtain ⟨_, _, _, _, _, -, -, -, -, hcfg, -⟩ := mergeBranches_eq h
  have hmcfg : m.cfg = replaceDeepest a.cfg
      (@IConfig.terminal _ (symLang scfg) _ ((structuredShape scfg).env m.cfg)) := by
    rw [hcfg, structuredShape_env_setJoinEnv]; rfl
  generalize (structuredShape scfg).env m.cfg = Em at hmcfg ⊢
  have hdm : deepest m.cfg = @IConfig.terminal _ (symLang scfg) _ Em := by
    rw [hmcfg]; exact deepest_replaceDeepest_terminal _ _
  exact ⟨hpm, hlm.2.1, hmcfg, hdm, cfgIn_envIn_deepest hcm hdm,
    cfgTyped_storeT_deepest hlm.1 hdm⟩

/-- A structured configuration waiting at a join has the join's environment innermost; it is
    `EnvIn` the names a `CfgIn` path knows and typed by a `LiveT` path's declared types. -/
private theorem structured_joinEnv {σ : Type} {F : Lambda.Factory CoreLParams} {B : NameSet}
    {Γ0 : VarTyping Expression} {a : Entry (StmtConfig scfg) σ}
    {e : @IEnv Expression (symLang scfg)}
    (hea : (structuredShape scfg).merging.joinEnv a.cfg = some e)
    (hca : CfgIn scfg F (PathKnown B a.st) a.cfg)
    (hla : LiveT scfg.pre (fun T k => CfgTyped scfg T Γ0 k) (a.cfg, a.st)) :
    deepest a.cfg = @IConfig.terminal _ (symLang scfg) _ e ∧ (structuredShape scfg).env a.cfg = e ∧
      EnvIn scfg F (PathKnown B a.st) e ∧
      StoreT a.st.types (letI := symLang scfg; e.store.get) := by
  letI := symLang scfg
  have hd : deepest a.cfg = @IConfig.terminal _ (symLang scfg) _ e := by
    simp only [structuredShape] at hea
    split at hea
    · next e' he => cases hea; exact he
    · cases hea
  exact ⟨hd, structuredShape_env_joinEnv hea, cfgIn_envIn_deepest hca hd,
    cfgTyped_storeT_deepest hla.1 hd⟩

/-- **A structured merge keeps the tracking of either branch.** Let the merge of the
    then-branch `a` and the else-branch `b` of a structured `if`, at the explorer's counter `n`,
    give `m`, for two paths in one table of symbols (`SymTableAt`, from the start's counter
    `n0`), each `PathIn` from the start names `B` (all below `n0`), with its configuration
    `CfgIn` the names it knows, its counter at most `n`, its drawn symbols from `n0` on
    (`ChoicesFrom`), its path condition `PcGround` and the path `LiveT` for the typing
    `CfgTyped` at `Γ0`, that agree outside the environment the merge replaces (`JoinAgree`) and
    whose configurations read one base store (`StmtBase`). If the followed branch `x`, `a` or
    `b`, has the tracking property (`RefSim.Tracks` of `structuredRefSim`) for obligations that
    know only names `x` knows (`OblKnown`), so has `m`. -/
private theorem structured_merge_tracks {σ : Type} {π : String → Option Procedure}
    {F : Lambda.Factory CoreLParams} {B : NameSet} {Γ0 : VarTyping Expression} {S : SymTable}
    {n0 : Nat} {j : Join} {n : Nat} {a b m x : Entry (StmtConfig scfg) σ} {d u n' : Nat}
    {r₀ rEnd : Config Expression Command} {evsT : Trace Expression} {os : List Obl}
    {b0 : RStore Expression} (hx : x = a ∨ x = b)
    (h : mergeBranches (structuredShape scfg) j n a b = some (m, d, u, n'))
    (hS : SymTableAt scfg.pre n0 n [a.st, b.st] S)
    (hBb : ∀ p, B p → ∃ k < n0, ∃ nm, p.1 = symIdent scfg.pre k nm)
    (hpa : PathIn scfg.pre B a.st) (hpb : PathIn scfg.pre B b.st)
    (hca : CfgIn scfg F (PathKnown B a.st) a.cfg) (hcb : CfgIn scfg F (PathKnown B b.st) b.cfg)
    (hna : a.st.next ≤ n) (hnb : b.st.next ≤ n)
    (hfa : ChoicesFrom scfg.pre n0 a.st.choices) (hfb : ChoicesFrom scfg.pre n0 b.st.choices)
    (hga : PcGround F a.st.pc) (hgb : PcGround F b.st.pc)
    (hla : LiveT scfg.pre (fun T k => CfgTyped scfg T Γ0 k) (a.cfg, a.st))
    (hlb : LiveT scfg.pre (fun T k => CfgTyped scfg T Γ0 k) (b.cfg, b.st))
    (hag : JoinAgree (structuredShape scfg) a b)
    (hba : StmtBase b0 a.cfg) (hbb : StmtBase b0 b.cfg)
    (htr : (structuredRefSim scfg M π).Tracks r₀ rEnd evsT x.cfg x.st os)
    (hok : OblKnown scfg.pre B x.st os) :
    (structuredRefSim scfg M π).Tracks r₀ rEnd evsT m.cfg m.st os := by
  letI := symLang scfg
  obtain ⟨hpm, hPm, hmcfg, hdm, hEm, hsm⟩ :=
    structured_merged_cfg h hS hpa hpb hca hcb hna hnb hfa hfb hga hgb hla hlb
  obtain ⟨ea, eb, -, -, -, hea, heb, -⟩ := mergeBranches_eq h
  obtain ⟨hda, henva, hEa, hsa⟩ := structured_joinEnv hea hca hla
  obtain ⟨hdb, henvb, hEb, hsb⟩ := structured_joinEnv heb hcb hlb
  have hbase : ((structuredShape scfg).env a.cfg).store.base =
      ((structuredShape scfg).env b.cfg).store.base := hba.2.trans hbb.2.symm
  -- The followed branch has its join environment `ex` innermost, and the merged configuration
  -- is the followed branch's with the merged environment innermost.
  obtain ⟨ex, hdx, henvx, hEx, hcx, hmx⟩ : ∃ ex : @IEnv Expression (symLang scfg),
      deepest x.cfg = @IConfig.terminal _ (symLang scfg) _ ex ∧
      (structuredShape scfg).env x.cfg = ex ∧ EnvIn scfg F (PathKnown B x.st) ex ∧
      CfgIn scfg F (PathKnown B x.st) x.cfg ∧
      m.cfg = replaceDeepest x.cfg
        (@IConfig.terminal _ (symLang scfg) _ ((structuredShape scfg).env m.cfg)) := by
    rcases hx with rfl | rfl
    · exact ⟨ea, hda, henva, hEa, hca, hmcfg⟩
    · exact ⟨eb, hdb, henvb, hEb, hcb, hmcfg.trans (hag ((structuredShape scfg).env m.cfg))⟩
  -- The followed branch's tracking.
  obtain ⟨V, evsDone, evsRest, _, ⟨hokX, htkX⟩, hVB, hPC, hDT, hWF, -, rfl, hreach, hrest, happ,
    hEM, hOB⟩ := htr
  obtain ⟨hσX, hfacX⟩ := cfgOK_deepest hokX hdx
  have hFM : F = M.factory := hEx.2.2.2.1.symm.trans hfacX
  obtain ⟨V', hagV', hVBm, hPCm, hDTm, hWFm', hEMm, hσm, habsS, hdom, hTOm⟩ :=
    merge_store (structuredShape_joinStore scfg) hx h hS hBb hpa hpb hpm
      (by rw [henva]; exact hEa) (by rw [henvb]; exact hEb) hEm (by rw [henva]; exact hsa)
      (by rw [henvb]; exact hsb) hsm hna hnb hfa hfb hla.2.2 hla.2.1 hlb.2.1 hPm hbase hVB hPC
      hDT hWF (by rw [henvx]; exact hσX) hFM hEM hok
  rw [henvx] at habsS hdom
  generalize (structuredShape scfg).env m.cfg = Em at hmx hdm hEm hσm habsS hdom hTOm
  have hfacR : Em.factory = M.factory := hEm.2.2.2.1.trans hFM
  -- The merged configuration: the followed branch's, with the merged environment.
  have hokM : CfgOK M V' m.st.next m.cfg := by
    rw [hmx]
    exact cfgOK_replaceDeepest hagV' ⟨hσm, hfacR⟩ hcx hokX hdx
  have htkM : @IConfig.Tracked Expression Command (symLang scfg) _ m.cfg := by
    rw [hmx]
    exact tracked_replaceDeepest hdom htkX hdx
  have habs : IConfig.absV M V' m.cfg = IConfig.absV M V x.cfg := by
    rw [hmx]
    refine absV_replaceDeepest hagV' ?_ hcx hokX hdx
    unfold IEnv.absV
    rw [habsS]
    rfl
  refine ⟨V', evsDone, evsRest, _, ⟨hokM, htkM⟩, hVBm, hPCm, hDTm, hWFm', ?_, rfl, ?_, ?_, happ,
    hEMm,
    fun o ho => (hOB o ho).mono
      (by have := mergeBranches_next h; rcases hx with rfl | rfl <;> omega)⟩
  · show TypesOK m.st (IConfig.absV M V' m.cfg).getEnv.store
    rw [getEnv_absV, hdm]
    exact hTOm
  · show ReflTransTrace _ r₀ evsDone (IConfig.absV M V' m.cfg)
    rw [habs]
    exact hreach
  · show ReflTransTrace _ (IConfig.absV M V' m.cfg) evsRest rEnd
    rw [habs]
    exact hrest

end MergeTracks

end Core.SymExec
