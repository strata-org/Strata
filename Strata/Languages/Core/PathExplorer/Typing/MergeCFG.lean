/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.Typing.Merge
public import Strata.Languages.Core.PathExplorer.Typing.CFG
import all Strata.Languages.Core.PathExplorer.Typing.Core
import all Strata.Languages.Core.PathExplorer.Typing.Loop
import all Strata.Languages.Core.PathExplorer.Typing.Merge
import all Strata.Languages.Core.PathExplorer.Typing.CFG
import all Strata.Languages.Core.PathExplorer
import all Strata.DL.Imperative.InterpreterCFG
import Strata.Languages.Core.PathExplorerProps

/-! # CFG merges keep a path typed

A merge of the two branches of a fork of a CFG body `W` (`cfgShape`) keeps what a path still to
run keeps (`LiveT`, for the typing `BlockCfgTyped`): the merged configuration is typed by the
merged path's declared types, which are the then-branch's, its path state is `PathT`, and no
declared type is a symbol's (`cfg_mergeBranches_liveT`). A branch waits at the join at a block
or finished, with a store typed by its declared types; what it brings to the merge is that store
without the locals out of scope at the join (`JoinShape.dropAtJoin`), which binds only
variables the store binds, to the same values (`cfgShape_dropAtJoin_sub`), so it is typed too:
a typed store (`StoreT`) constrains only the variables it binds. The merged path continues at
the then-branch's block, whose scopes the then-branch's declared types meet.
-/

namespace Core.SymExec

open Imperative Lambda

section MergeCFG

variable {scfg : ExploreCfg} {C : LContext CoreLParams} {P : Program} {W : Core.DetCFG}
  {Ok : String → Prop} {Sc : String → TypeSpec.TypeScopes}

/-- The store a `BlockCfgTyped` configuration waits at a join with is typed. -/
private theorem cfg_joinEnv_storeT {T : Std.TreeMap CoreIdent LMonoTy identCmp}
    {k : BlockConfig scfg} {e : @IEnv Expression (symLang scfg)}
    (hk : BlockCfgTyped scfg C P W Ok Sc T k) (he : (cfgShape scfg W).merging.joinEnv k = some e) :
    StoreT T (@IStore.get _ (symLang scfg) _ (@IEnv.store _ (symLang scfg) e)) := by
  cases k with
  | atBlock => cases he; exact hk.2.2.2
  | inBlock => cases he
  | terminal => cases he; exact hk

/-- What a CFG path brings to a merge has a typed store when its environment does. -/
private theorem cfg_dropAtJoin_storeT {T : Std.TreeMap CoreIdent LMonoTy identCmp} (s : JoinSite)
    {e : @IEnv Expression (symLang scfg)}
    (h : StoreT T (@IStore.get _ (symLang scfg) _ (@IEnv.store _ (symLang scfg) e))) :
    StoreT T (@IStore.get _ (symLang scfg) _
      (@IEnv.store _ (symLang scfg) ((cfgShape scfg W).merging.dropAtJoin s e))) :=
  fun x v hv => h x v ((cfgShape_dropAtJoin_sub W s e).2 x v hv)

/-- Giving a `BlockCfgTyped` configuration waiting at a join an environment with a typed store
    keeps it typed. -/
private theorem cfg_setJoinEnv_typed {T : Std.TreeMap CoreIdent LMonoTy identCmp}
    {k : BlockConfig scfg} {e0 e : @IEnv Expression (symLang scfg)}
    (hk : BlockCfgTyped scfg C P W Ok Sc T k) (h0 : (cfgShape scfg W).merging.joinEnv k = some e0)
    (he : StoreT T (@IStore.get _ (symLang scfg) _ (@IEnv.store _ (symLang scfg) e))) :
    BlockCfgTyped scfg C P W Ok Sc T ((cfgShape scfg W).merging.setJoinEnv k e) := by
  cases k with
  | atBlock => exact ⟨hk.1, hk.2.1, hk.2.2.1, he⟩
  | inBlock => cases h0
  | terminal => exact he

/-- **A CFG merge keeps `LiveT`.** The merge of the two branches of a fork of a CFG body `W`,
    each `LiveT` for the typing `BlockCfgTyped`, is `LiveT`. -/
private theorem cfg_mergeBranches_liveT {σ : Type} {j : Join} {n : Nat}
    {a b m : Entry (BlockConfig scfg) σ} {d u n' : Nat}
    (h : mergeBranches (cfgShape scfg W) j n a b = some (m, d, u, n'))
    (ha : LiveT scfg.pre (fun T k => BlockCfgTyped scfg C P W Ok Sc T k) (a.cfg, a.st))
    (hb : LiveT scfg.pre (fun T k => BlockCfgTyped scfg C P W Ok Sc T k) (b.cfg, b.st)) :
    LiveT scfg.pre (fun T k => BlockCfgTyped scfg C P W Ok Sc T k) (m.cfg, m.st) := by
  obtain ⟨hca, hpa, hka⟩ := ha
  obtain ⟨hcb, hpb, -⟩ := hb
  obtain ⟨hP, htypes, e, hcfg, hS⟩ := mergeBranches_typed h
    (fun e he => cfg_dropAtJoin_storeT j.site (cfg_joinEnv_storeT hca he))
    (fun e he => cfg_dropAtJoin_storeT j.site (cfg_joinEnv_storeT hcb he)) hpa hpb
  obtain ⟨ea, -, -, -, -, hea, -⟩ := mergeBranches_eq h
  refine ⟨?_, hP, ?_⟩
  · show BlockCfgTyped scfg C P W Ok Sc m.st.types m.cfg
    rw [htypes, hcfg]
    exact cfg_setJoinEnv_typed hca hea hS
  · show TKeys scfg.pre m.st.types
    rw [htypes]
    exact hka

end MergeCFG

end Core.SymExec
