/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.RefSimMerge
public import Strata.Languages.Core.PathExplorer.RefSimCFG
public import Strata.Languages.Core.PathExplorer.RefSimDeclCFG
public import Strata.Languages.Core.PathExplorer.TreeRun.MergeNamesCFG
public import Strata.Languages.Core.PathExplorer.Typing.MergeCFG
import all Strata.Languages.Core.PathExplorer.RefSimMerge
import all Strata.Languages.Core.PathExplorer.RefSimCFG
import all Strata.Languages.Core.PathExplorer.RefSimCmd
import all Strata.Languages.Core.PathExplorer.RefSimDropCFG
import all Strata.Languages.Core.PathExplorer.TreeRun.MergeNames
import all Strata.Languages.Core.PathExplorer.TreeRun.MergeNamesCFG
import all Strata.Languages.Core.PathExplorer.TreeRun.CFG
import all Strata.Languages.Core.PathExplorer.Typing.Core
import all Strata.Languages.Core.PathExplorer.Typing.Loop
import all Strata.Languages.Core.PathExplorer.Typing.CFG
import all Strata.Languages.Core.PathExplorer.Typing.MergeCFG
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerProps
import all Strata.Languages.Core.PathExplorerMerging

/-! # A CFG merge keeps the tracking of either branch, up to the dropped locals

The path explorer (`--vcgen symexec`) merges the two branches of a fork of a CFG body
(`cfgShape`) at the join block `J`, each branch leaving out the locals out of scope at `J`
(`cfgOutOfScope`, `JoinShape.dropAtJoin`). The reference run binds those locals, so the
merged path tracks the run only up to them: for branches that agree outside the merged
environment (`JoinAgree`) and read one base store, if either branch has the tracking property up
to `CFGDropExt` (`RefSim.TracksUpTo` of `cfgRefSim`), so has the merged path
(`cfg_merge_tracks`).

The merged store stands, under the merged path's valuation, for the store the followed branch
brings to the merge (`merge_store`, which holds for every body shape), which is the branch's
reference store without the dropped locals (`cfgShape_dropAtJoin_block`). So the merged path's
reference configuration is extended (`CFGDropExt`) by the branch's, which `CFGDropExt` relates
to the run's point: each dropped local the branch binds is declared by a block of `R` that
reaches `J` (`CFGDeclsAt`), so it is dead from `J` on (`cfg_outOfScope_deadFrom`).

The merge theorems are private, like their helpers: their statements mention `LiveT`, which is
private to `Typing/Loop`. -/

namespace Core.SymExec

open Imperative Lambda TypeSpec

section MergeCFG

variable {scfg : ExploreCfg} {M : ModeledFactory CoreLParams}

/-- The reference store of a store without the variables `out` is the reference store without
    them. -/
private theorem absStoreV_dropVars (V : ValStore CoreLParams) (out : List CoreIdent)
    (σ : RStore Expression) :
    absStoreV M V (RStore.dropVars out σ) = dropVars out (absStoreV M V σ) := by
  funext x
  by_cases hx : x ∈ out <;> simp [absStoreV, RStore.dropVars, dropVars, hx]

/-- The locals a merge at block `J` of `g` leaves out (`cfgOutOfScope`). -/
private abbrev cfgOut (g : Core.DetCFG) (J : String) : List CoreIdent :=
  cfgOutOfScope g.computeDominators (g.blocks.map fun (d, b) => (d, WF.blockInitVars b)) J

/-- A branch waiting at a join of the CFG body `g`, typed as a configuration of `g`, waits at
    the join's block, with its environment at the join. -/
private theorem cfg_atJoin_block {C : LContext CoreLParams} {P : Program} {g : Core.DetCFG}
    {Ok : String → Prop} {Sc : String → TypeScopes} {T : Std.TreeMap CoreIdent LMonoTy identCmp}
    {s : JoinSite} {k : BlockConfig scfg} {e : @IEnv Expression (symLang scfg)}
    (hat : (cfgShape scfg g).merging.atJoin s k = true)
    (he : (cfgShape scfg g).merging.joinEnv k = some e)
    (hk : BlockCfgTyped scfg C P g Ok Sc T k) :
    ∃ J, s = .block J ∧ k = @ICFGConfig.atBlock _ _ _ (symLang scfg) g J e := by
  cases k with
  | atBlock g' l e' =>
    cases he
    obtain rfl := hk.1
    cases s with
    | block J =>
      simp only [cfgShape, beq_iff_eq] at hat
      exact ⟨J, rfl, by rw [hat]⟩
    | depth => simp [cfgShape] at hat
  | inBlock => cases he
  | terminal => simp [cfgShape] at hat

/-- **A dropped local's extension.** In a CFG `g` typed by `CFGWellTypedWith`, at a block `J` of
    `R`, for an environment `e` whose store is `CFGDeclsReach` at `J`: the reference configuration
    at `J` with `e`'s reference store less the locals out of scope at `J` is extended
    (`CFGDropExt`) by the one with `e`'s reference store. -/
private theorem cfg_dropExt_join {P : Program} {C : LContext CoreLParams} {ts : TypeScopes}
    {g : Core.DetCFG} {R : String → Prop} {Γ : String → TypeScopes}
    (hwt : CFGWellTypedWith P C ts g R Γ) {J : String} {V : ValStore CoreLParams}
    {e : @IEnv Expression (symLang scfg)} (hJ : R J)
    (hD : CFGDeclsReach g R ts J
      (@IStore.get _ (symLang scfg) _ (@IEnv.store _ (symLang scfg) e))) :
    CFGDropExt
      (.atBlock g J
        { store := dropVars (cfgOut g J)
            (absStoreV M V (@IStore.get _ (symLang scfg) _ (@IEnv.store _ (symLang scfg) e)))
          factory := M })
      (ICFGConfig.absV M V (@ICFGConfig.atBlock _ _ _ (symLang scfg) g J e)) := by
  refine cfgDropExt_dropVars fun x hout hx => ?_
  obtain ⟨v, hv⟩ : ∃ v, @IStore.get _ (symLang scfg) _ (@IEnv.store _ (symLang scfg) e) x =
      some v := by
    simp only [absStoreV] at hx
    cases h : @IStore.get _ (symLang scfg) _ (@IEnv.store _ (symLang scfg) e) x with
    | none => rw [h] at hx; cases hx
    | some v => exact ⟨v, rfl⟩
  obtain ⟨d0, bd0, hd0, hbd0, hx0, hd0J⟩ := hD x v hv (cfg_outOfScope_not_body hwt hout)
  exact cfg_outOfScope_deadFrom hwt hout hJ hd0 hbd0 hx0 hd0J

end MergeCFG

variable {scfg : ExploreCfg} {M : ModeledFactory CoreLParams}

/-- **A CFG merge keeps the tracking of either branch, up to the dropped locals.** Let the
    merge of the then-branch `a` and the else-branch `b` of a fork of the CFG body `g`, at the
    explorer's counter `n`, give `m`, with the followed branch `x`, `a` or `b`, waiting at the
    join, for a graph `g` the CFG type checker accepts (`CFGWellTypedWith`, from the body scopes
    `ts`, with reachable blocks `R`): two paths in one table of symbols (`SymTableAt`, from the
    start's counter `n0`), each `PathIn` from the start names `B` (all below `n0`), with its
    configuration `BlockCfgIn` the names it knows, its counter at most `n`, its drawn symbols
    from `n0` on (`ChoicesFrom`), its path condition `PcGround` and the path `LiveT` for the
    typing `BlockCfgTyped` of `g`, that agree outside the environment the merge replaces
    (`JoinAgree`) and whose stores have one base, and `x` `CFGDeclsAt`. If `x` has the tracking
    property up to `CFGDropExt` (`RefSim.TracksUpTo` of `cfgRefSim`) for obligations that know
    only names `x` knows (`OblKnown`), so has `m`. -/
private theorem cfg_merge_tracks {σ : Type} {π : String → Option Procedure}
    {Pw : Program} {Cw : LContext CoreLParams} {ts : TypeScopes} {R : String → Prop}
    {Γ : String → TypeScopes} {C : LContext CoreLParams} {P : Program} {Ok : String → Prop}
    {Sc : String → TypeScopes} {F : Lambda.Factory CoreLParams} {B : NameSet} {S : SymTable}
    {n0 : Nat} {g : Core.DetCFG} {j : Join} {n : Nat} {a b m x : Entry (BlockConfig scfg) σ}
    {d u n' : Nat} {r₀ rEnd : CFGConfig String Command Expression} {evsT : Trace Expression}
    {os : List Obl} (hx : x = a ∨ x = b)
    (hwt : CFGWellTypedWith Pw Cw ts g R Γ)
    (h : mergeBranches (cfgShape scfg g) j n a b = some (m, d, u, n'))
    (hat : (cfgShape scfg g).merging.atJoin j.site x.cfg = true)
    (hS : SymTableAt scfg.pre n0 n [a.st, b.st] S)
    (hBb : ∀ p, B p → ∃ k < n0, ∃ nm, p.1 = symIdent scfg.pre k nm)
    (hpa : PathIn scfg.pre B a.st) (hpb : PathIn scfg.pre B b.st)
    (hca : BlockCfgIn scfg F (PathKnown B a.st) a.cfg)
    (hcb : BlockCfgIn scfg F (PathKnown B b.st) b.cfg)
    (hna : a.st.next ≤ n) (hnb : b.st.next ≤ n)
    (hfa : ChoicesFrom scfg.pre n0 a.st.choices) (hfb : ChoicesFrom scfg.pre n0 b.st.choices)
    (hga : PcGround F a.st.pc) (hgb : PcGround F b.st.pc)
    (hla : LiveT scfg.pre (fun T k => BlockCfgTyped scfg C P g Ok Sc T k) (a.cfg, a.st))
    (hlb : LiveT scfg.pre (fun T k => BlockCfgTyped scfg C P g Ok Sc T k) (b.cfg, b.st))
    (hag : JoinAgree (cfgShape scfg g) a b)
    (hbase : (letI := symLang scfg;
      ((cfgShape scfg g).env a.cfg).store.base = ((cfgShape scfg g).env b.cfg).store.base))
    (hdx : CFGDeclsAt g R ts x.cfg x.st)
    (htr : (cfgRefSim scfg M π g).TracksUpTo CFGDropExt r₀ rEnd evsT x.cfg x.st os)
    (hok : OblKnown scfg.pre B x.st os) :
    (cfgRefSim scfg M π g).TracksUpTo CFGDropExt r₀ rEnd evsT m.cfg m.st os := by
  letI := symLang scfg
  obtain ⟨hpm, hcm, -, -⟩ :=
    cfg_mergeBranches_pathIn h hS hpa hpb hca hcb hna hnb hfa hfb hga hgb
  have hlm := cfg_mergeBranches_liveT h hla hlb
  obtain ⟨ea, eb, _, _, _, hea, heb, -, -, hcfg, -⟩ := mergeBranches_eq h
  have hEa := cfg_joinEnv_envIn hca hea
  have hEb := cfg_joinEnv_envIn hcb heb
  have henva : (cfgShape scfg g).env a.cfg = ea := cfgShape_env_joinEnv g hea
  have henvb : (cfgShape scfg g).env b.cfg = eb := cfgShape_env_joinEnv g heb
  -- The followed branch waits at the join at a block `J` with its environment `ex`, and the
  -- merged configuration is at `J` with the merged environment.
  obtain ⟨ex, J, hJ, hxc, henvx, hEx, hmcfg⟩ : ∃ (ex : @IEnv Expression (symLang scfg))
      (J : String), j.site = .block J ∧
      x.cfg = @ICFGConfig.atBlock _ _ _ (symLang scfg) g J ex ∧
      (cfgShape scfg g).env x.cfg = ex ∧ EnvIn scfg F (PathKnown B x.st) ex ∧
      m.cfg = @ICFGConfig.atBlock _ _ _ (symLang scfg) g J ((cfgShape scfg g).env m.cfg) := by
    rcases hx with rfl | rfl
    · obtain ⟨J, hJ, ha⟩ := cfg_atJoin_block hat hea hla.1
      exact ⟨ea, J, hJ, ha, henva, hEa, by rw [hcfg, ha]; rfl⟩
    · obtain ⟨J, hJ, hb⟩ := cfg_atJoin_block hat heb hlb.1
      exact ⟨eb, J, hJ, hb, henvb, hEb, by rw [hcfg, hag, hb]; rfl⟩
  have hjm : (cfgShape scfg g).merging.joinEnv m.cfg = some ((cfgShape scfg g).env m.cfg) := by
    rw [hmcfg]; rfl
  -- The followed branch's tracking.
  obtain ⟨V, evsDone, evsRest, r, ⟨hσX, hfacX⟩, hVB, hPC, hDT, hWF, -, hext, hreach, hrest,
    happ, hEM, hOB⟩ := htr
  have hFM : F = M.factory := by
    refine hEx.2.2.2.1.symm.trans ?_
    rw [← henvx]; exact hfacX
  obtain ⟨V', -, hVBm, hPCm, hDTm, hWFm', hEMm, hσm, habsS, -, hTOm⟩ :=
    merge_store (cfgShape_joinStore scfg g) hx h hS hBb hpa hpb hpm
      (by rw [henva]; exact cfg_dropAtJoin_envIn g j.site hEa)
      (by rw [henvb]; exact cfg_dropAtJoin_envIn g j.site hEb) (cfg_joinEnv_envIn hcm hjm)
      (by rw [henva]; exact cfg_dropAtJoin_storeT j.site (cfg_joinEnv_storeT hla.1 hea))
      (by rw [henvb]; exact cfg_dropAtJoin_storeT j.site (cfg_joinEnv_storeT hlb.1 heb))
      (cfg_joinEnv_storeT hlm.1 hjm) hna hnb hfa hfb hla.2.2 hla.2.1 hlb.2.1 hlm.2.1 hbase hVB
      hPC hDT hWF hσX hFM hEM hok
  have hEm := cfg_joinEnv_envIn hcm hjm
  rw [henvx, hJ, (cfgShape_dropAtJoin_block g J ex).2, absStoreV_dropVars] at habsS
  generalize (cfgShape scfg g).env m.cfg = Em at hmcfg hσm habsS hTOm hEm
  rw [hmcfg]
  rw [hxc] at hext hdx
  -- The merged configuration stands for the followed branch's without the dropped locals.
  have hext' : CFGDropExt (ICFGConfig.absV M V' (@ICFGConfig.atBlock _ _ _ (symLang scfg) g J Em))
      (ICFGConfig.absV M V (@ICFGConfig.atBlock _ _ _ (symLang scfg) g J ex)) := by
    have hd := cfg_dropExt_join (M := M) (V := V) hwt hdx.2.1 hdx.2.2
    simp only [ICFGConfig.absV, IEnv.absV] at hd ⊢
    rw [habsS]
    exact hd
  refine ⟨V', evsDone, evsRest, r, ⟨hσm, hEm.2.2.2.1.trans hFM⟩, hVBm, hPCm, hDTm, hWFm',
    hTOm, hext'.trans hext, hreach, hrest, happ, hEMm,
    fun o ho => (hOB o ho).mono
      (by have := mergeBranches_next h; rcases hx with rfl | rfl <;> omega)⟩

end Core.SymExec
