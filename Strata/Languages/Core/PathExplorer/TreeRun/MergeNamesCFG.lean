/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.TreeRun.MergeNames
public import Strata.Languages.Core.PathExplorer.TreeRun.CFG
import all Strata.Languages.Core.PathExplorer.TreeRun.MergeNames
import all Strata.Languages.Core.PathExplorer.TreeRun.CFG
import all Strata.Languages.Core.PathExplorer.TreeRun.Names
import all Strata.Languages.Core.PathExplorer
import all Strata.DL.Imperative.InterpreterCFG
import Strata.Languages.Core.PathExplorerProps

/-! # CFG merges keep a path's scoping

A merge of the two branches of a fork of a CFG body (`cfgShape`) keeps what the scoping asks of
a path: the merged path state is `PathIn`, its configuration is `BlockCfgIn` the names it knows,
and it keeps `ChoicesFrom` and `PcGround` (`cfg_mergeBranches_pathIn`). A branch waits at the
join at a block or finished, with an environment `EnvIn` the names it knows; what it brings to
the merge is that environment without the locals out of scope at the join
(`JoinShape.dropAtJoin`), with the same factory and a store that binds only variables the
path's binds, to the same values (`cfgShape_dropAtJoin_sub`), so it is `EnvIn` those names too.
The merged path continues at the then-branch's block, in the same CFG, with the merged
environment.
-/

namespace Core.SymExec

open Imperative Lambda

section MergeNamesCFG

variable {scfg : ExploreCfg} {F : Lambda.Factory CoreLParams}

/-- What a CFG path brings to a merge keeps its environment's factory. -/
private theorem cfg_dropAtJoin_factory (g : Core.DetCFG) (s : JoinSite)
    (e : @IEnv Expression (symLang scfg)) :
    @IEnv.factory _ (symLang scfg) ((cfgShape scfg g).merging.dropAtJoin s e) =
      @IEnv.factory _ (symLang scfg) e := by
  cases s <;> rfl

/-- What a CFG path brings to a merge is `EnvIn` every set of names its environment is `EnvIn`. -/
private theorem cfg_dropAtJoin_envIn {n : NameSet} (g : Core.DetCFG) (s : JoinSite)
    {e : @IEnv Expression (symLang scfg)} (h : EnvIn scfg F n e) :
    EnvIn scfg F n ((cfgShape scfg g).merging.dropAtJoin s e) := by
  have hsub := (cfgShape_dropAtJoin_sub g s e).2
  refine ⟨fun x v hv => h.1 x v (hsub x v hv), h.2.1, h.2.2.1, ?_,
    fun x v hv => h.2.2.2.2 x v (hsub x v hv)⟩
  rw [cfg_dropAtJoin_factory]
  exact h.2.2.2.1

/-- The environment a `BlockCfgIn` configuration waits at a join with is `EnvIn`. -/
private theorem cfg_joinEnv_envIn {n : NameSet} {g : Core.DetCFG} {k : BlockConfig scfg}
    {e : @IEnv Expression (symLang scfg)} (hk : BlockCfgIn scfg F n k)
    (he : (cfgShape scfg g).merging.joinEnv k = some e) : EnvIn scfg F n e := by
  cases k with
  | atBlock => cases he; exact hk.2
  | inBlock => cases he
  | terminal => cases he; exact hk

/-- Giving a `BlockCfgIn` configuration waiting at a join an environment `EnvIn` the names `m`
    makes it `BlockCfgIn` them. -/
private theorem cfg_setJoinEnv_blockCfgIn {n m : NameSet} {g : Core.DetCFG}
    {k : BlockConfig scfg} {e0 e : @IEnv Expression (symLang scfg)} (hk : BlockCfgIn scfg F n k)
    (h0 : (cfgShape scfg g).merging.joinEnv k = some e0) (he : EnvIn scfg F m e) :
    BlockCfgIn scfg F m ((cfgShape scfg g).merging.setJoinEnv k e) := by
  cases k with
  | atBlock => exact ⟨hk.1, he⟩
  | inBlock => cases h0
  | terminal => exact he

end MergeNamesCFG

/-- **A CFG merge keeps a path's scoping.** The merge of the two branches of a fork of a CFG
    body, at the explorer's counter `n`, of two paths that are `PathIn`, whose configurations
    are `BlockCfgIn` the names they know, whose counters are at most `n`, whose drawn symbols
    are of indices from the start's counter `n0` on (`ChoicesFrom`), whose path conditions are
    `PcGround`, and which are in one table of symbols (`SymTableAt`), is `PathIn`, its
    configuration is `BlockCfgIn` the names it knows, and it keeps `ChoicesFrom` and
    `PcGround`. -/
public theorem cfg_mergeBranches_pathIn {scfg : ExploreCfg} {σ : Type}
    {F : Lambda.Factory CoreLParams} {B : NameSet} {S : SymTable} {n0 : Nat} {g : Core.DetCFG}
    {j : Join} {n : Nat} {a b m : Entry (BlockConfig scfg) σ} {dn u n' : Nat}
    (h : mergeBranches (cfgShape scfg g) j n a b = some (m, dn, u, n'))
    (hS : SymTableAt scfg.pre n0 n [a.st, b.st] S)
    (ha : PathIn scfg.pre B a.st) (hb : PathIn scfg.pre B b.st)
    (hca : BlockCfgIn scfg F (PathKnown B a.st) a.cfg)
    (hcb : BlockCfgIn scfg F (PathKnown B b.st) b.cfg)
    (hna : a.st.next ≤ n) (hnb : b.st.next ≤ n)
    (hfa : ChoicesFrom scfg.pre n0 a.st.choices) (hfb : ChoicesFrom scfg.pre n0 b.st.choices)
    (hga : PcGround F a.st.pc) (hgb : PcGround F b.st.pc) :
    PathIn scfg.pre B m.st ∧ BlockCfgIn scfg F (PathKnown B m.st) m.cfg ∧
      ChoicesFrom scfg.pre n0 m.st.choices ∧ PcGround F m.st.pc := by
  obtain ⟨hPm, ⟨e, hcfg, hEm⟩, hFm, hGm⟩ := mergeBranches_pathIn (F := F) h hS ha hb
    (fun e he => cfg_dropAtJoin_envIn g j.site (cfg_joinEnv_envIn hca he))
    (fun e he => cfg_dropAtJoin_envIn g j.site (cfg_joinEnv_envIn hcb he)) hna hnb hfa hfb hga
    hgb
  obtain ⟨ea, -, -, -, -, hea, -⟩ := mergeBranches_eq h
  refine ⟨hPm, ?_, hFm, hGm⟩
  rw [hcfg]
  exact cfg_setJoinEnv_blockCfgIn hca hea hEm

end Core.SymExec
