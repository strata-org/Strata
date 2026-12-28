/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.TreeRun.Structured
public import Strata.Languages.Core.PathExplorerSymTable
public import Strata.Languages.Core.PathExplorerFresh
import all Strata.Languages.Core.PathExplorer.TreeRun.Names
import all Strata.Languages.Core.PathExplorer.TreeRun.Structured
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerProps
import all Strata.Languages.Core.PathExplorerMerging
import all Strata.Languages.Core.SymExec
import all Strata.DL.Imperative.InterpreterConfig
import all Strata.DL.Lambda.Denote.Assumptions
import Strata.DL.Imperative.InterpreterConfigProps
import Strata.Util.ListUtilsProps

/-! # Merges keep a path's scoping

A merge (`mergeBranches`) keeps what the scoping asks of a path: for every body shape, when the
environments the branches bring to the merge are `EnvIn` the names they know, the merged path
state is `PathIn` and its environment `EnvIn` the names it knows (`mergeBranches_pathIn`); for a
structured `if`, the merged configuration is `CfgIn` them (`structured_mergeBranches_pathIn`).
The merged path knows what either branch knows and the symbols naming the join's merged values;
these are numbered from the explorer's counter on, above everything the branches know. Two branches
that drew symbols, or named definitions, at one index from the start's counter on drew or named the
same one, by the run's one table of symbols (`SymTableAt`), so the branches together give each name
one annotation. This needs two per-path facts beyond `PathIn`, which merges keep too: every symbol a
path drew is one of an index from the start's counter on (`ChoicesFrom`), and every condition of its
path condition has ground annotations and consistent operators (`PcGround`), as the merged store may
hold the fork's guard.
-/

namespace Core.SymExec

open Imperative Lambda

/-! ## Per-path facts a merge needs -/

/-- Every symbol the choices `chs` record, those inside merges of choices included, is a symbol
    `mkSym pre k ty nm` of an index `k` from `n0` on. -/
@[expose] public def ChoicesFrom (pre : String) (n0 : Nat) (chs : List Choice) : Prop :=
  ∀ e c, c ∈ chs → ChoiceHas e c → ∃ k ty nm, e = mkSym pre k ty nm ∧ n0 ≤ k

/-- Every condition of the path condition `pc` has ground annotations and operators annotated
    consistently with `F` (`OpsConsistent`). -/
@[expose] public def PcGround (F : Lambda.Factory CoreLParams) (pc : List PCEntry) : Prop :=
  ∀ p ∈ pc, p.2.1.AnnGround ∧ OpsConsistent F p.2.1

section MergeNames

variable {scfg : ExploreCfg}

/-! ## Records of choices -/

/-- A symbol the merged record of choices records is one the then-branch's or the else-branch's
    records. -/
private theorem choiceHas_mergeChoices {j : Join} {ma mb : List Choice} {e : Expression.Expr}
    (h : ∃ c ∈ mergeChoices j ma mb, ChoiceHas e c) :
    (∃ c ∈ ma, ChoiceHas e c) ∨ ∃ c ∈ mb, ChoiceHas e c := by
  have hta : ∀ c ∈ (ma.take (ma.length - j.baseChoices)).reverse, c ∈ ma :=
    fun c hc => List.mem_of_mem_take (List.mem_reverse.1 hc)
  have htb : ∀ c ∈ (mb.take (mb.length - j.baseChoices)).reverse, c ∈ mb :=
    fun c hc => List.mem_of_mem_take (List.mem_reverse.1 hc)
  have hbase : ∀ c ∈ ma.drop (ma.length - j.baseChoices), c ∈ ma :=
    fun c hc => List.mem_of_mem_drop hc
  obtain ⟨c, hc, hn⟩ := h
  unfold mergeChoices at hc
  dsimp only at hc
  split at hc
  · exact .inl ⟨c, hbase c hc, hn⟩
  · rcases List.mem_cons.1 hc with rfl | hc
    · cases hn with
      | thenC hc' hn' => exact .inl ⟨_, hta _ hc', hn'⟩
      | elseC hc' hn' => exact .inr ⟨_, htb _ hc', hn'⟩
    · exact .inl ⟨c, hbase c hc, hn⟩

/-- Every symbol the then-branch's record of choices records is one the merged record records. -/
private theorem choiceHas_mergeChoices_left {j : Join} {ma mb : List Choice} {e : Expression.Expr}
    (h : ∃ c ∈ ma, ChoiceHas e c) : ∃ c ∈ mergeChoices j ma mb, ChoiceHas e c := by
  obtain ⟨c, hc, hn⟩ := h
  rw [← List.take_append_drop (ma.length - j.baseChoices) ma, List.mem_append] at hc
  unfold mergeChoices
  dsimp only
  split
  · rename_i hta _
    rcases hc with hc | hc
    · rw [List.reverse_eq_nil_iff] at hta
      rw [hta] at hc; cases hc
    · exact ⟨c, hc, hn⟩
  · rcases hc with hc | hc
    · exact ⟨_, List.mem_cons_self, .thenC (List.mem_reverse.2 hc) hn⟩
    · exact ⟨c, List.mem_cons_of_mem _ hc, hn⟩

/-- Under `ForkBase`, every symbol the else-branch's record of choices records is one the merged
    record records. -/
private theorem ForkBase.choiceHas_mergeChoices_right {j : Join} {sa sb : PathState}
    (hfb : ForkBase j sa sb) {e : Expression.Expr} (h : ∃ c ∈ sb.choices, ChoiceHas e c) :
    ∃ c ∈ mergeChoices j sa.choices sb.choices, ChoiceHas e c := by
  obtain ⟨c, hc, hn⟩ := h
  rw [← List.take_append_drop (sb.choices.length - j.baseChoices) sb.choices, ← hfb.2,
    List.mem_append] at hc
  unfold mergeChoices
  dsimp only
  split
  · rename_i _ htb
    rcases hc with hc | hc
    · rw [List.reverse_eq_nil_iff] at htb
      rw [htb] at hc; cases hc
    · exact ⟨c, hc, hn⟩
  · rcases hc with hc | hc
    · exact ⟨_, List.mem_cons_self, .elseC (List.mem_reverse.2 hc) hn⟩
    · exact ⟨c, List.mem_cons_of_mem _ hc, hn⟩

/-- A choice that records the symbol `mkSym pre k ty nm` records it at index `k`
    (`ChoiceSyms`). -/
private theorem ChoiceHas.syms {pre : String} {k : Nat} {ty : LMonoTy} {nm : String}
    {e : Expression.Expr} {c : Choice} (h : ChoiceHas e c) (he : e = mkSym pre k ty nm) :
    ChoiceSyms pre k e c := by
  revert he
  induction h with
  | sym => intro he; subst he; exact .sym
  | thenC hc _ ih => intro he; exact .thenC hc (ih he)
  | elseC hc _ ih => intro he; exact .elseC hc (ih he)

/-! ## Definitions and known names -/

/-- The names a path knows grow with the symbols its choices record and with its
    definitions. -/
private theorem kn_deep {B : NameSet} {chs chs' : List Choice} {defs defs' : List Def}
    (hc : ∀ e, (∃ c ∈ chs, ChoiceHas e c) → ∃ c ∈ chs', ChoiceHas e c)
    (hd : ∀ d ∈ defs, d ∈ defs') :
    NameSubset (KnownNames B chs defs) (KnownNames B chs' defs') := fun x hx => by
  rcases hx with hx | ⟨e, he, hv⟩ | ⟨d, hdm, hv⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl ⟨e, hc e he, hv⟩)
  · exact Or.inr (Or.inr ⟨d, hd _ hdm, hv⟩)

/-- `DefsIn` holds for records of choices that record more symbols. -/
private theorem DefsIn.deep {pre : String} {B : NameSet} {chs chs' : List Choice}
    {defs : List Def} (h : DefsIn pre B chs defs)
    (hc : ∀ e, (∃ c ∈ chs, ChoiceHas e c) → ∃ c ∈ chs', ChoiceHas e c) :
    DefsIn pre B chs' defs := fun newer d older he =>
  ⟨(h newer d older he).1.mono (kn_deep hc fun _ h => h), (h newer d older he).2⟩

/-- Definitions in front of `DefsIn` ones are `DefsIn` when each one's value mentions only names
    known before it and its symbol has the form of a symbol name. -/
private theorem DefsIn.append {pre : String} {B : NameSet} {chs : List Choice}
    {l₁ l₂ : List Def} (h₂ : DefsIn pre B chs l₂)
    (h₁ : ∀ newer d older, l₁ = newer ++ d :: older →
      VarsIn pre (KnownNames B chs (older ++ l₂)) d.value ∧
        ∀ p ∈ LExpr.freeVars d.sym, isSymName pre p.1 = true) :
    DefsIn pre B chs (l₁ ++ l₂) := by
  intro newer d older he
  rcases List.append_eq_append_iff.1 he with ⟨a', -, h2⟩ | ⟨c', hl, h2⟩
  · exact h₂ a' d older h2
  · cases c' with
    | nil => exact h₂ [] d older h2.symm
    | cons c c'' =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact h₁ newer _ c'' hl

/-- A name a path in a table knows, whose drawn symbols are of indices from `n0` on, is in `B`,
    the name of a symbol of an index from `n0` on that the path drew, or the name of the symbol of
    one of its definitions, which the table holds at the definition's index. -/
private theorem known_source {pre : String} {n0 n : Nat} {S : SymTable} {B : NameSet}
    {st : PathState} (hT : TableAt pre n0 n S st) (hWF : S.WF pre)
    (hf : ChoicesFrom pre n0 st.choices) {x : CoreIdent} {t : Option LMonoTy}
    (h : PathKnown B st (x, t)) :
    B (x, t) ∨ (∃ k ty nm, n0 ≤ k ∧ x = symIdent pre k nm ∧ t = some ty ∧
        ChoiceSymAt pre k (mkSym pre k ty nm) st.choices) ∨
      ∃ dd ∈ st.defs, ∃ ty nm, S.defs dd.idx = some dd ∧ dd.sym = mkSym pre dd.idx ty nm ∧
        x = symIdent pre dd.idx nm ∧ t = some ty := by
  rcases h with h | ⟨e, ⟨c, hc, hce⟩, hv⟩ | ⟨dd, hdd, hv⟩
  · exact .inl h
  · obtain ⟨k, ty, nm, rfl, hk⟩ := hf e c hc hce
    simp only [mkSym_eq, LExpr.freeVars_read_identifier, List.mem_singleton,
      Prod.mk.injEq] at hv
    exact .inr (.inl ⟨k, ty, nm, hk, hv.1, hv.2, c, hc, hce.syms rfl⟩)
  · have hS := (hT.1 dd hdd).2
    obtain ⟨-, ⟨ty, nm, hsym⟩, -⟩ := hWF.1 _ _ hS
    rw [hsym] at hv
    simp only [mkSym_eq, LExpr.freeVars_read_identifier, List.mem_singleton,
      Prod.mk.injEq] at hv
    exact .inr (.inr ⟨dd, hdd, ty, nm, hS, hsym, hv.1, hv.2⟩)

/-! ## Terms -/

/-- An `if` of terms `VarsIn` a set of names is `VarsIn` it. -/
private theorem varsIn_ite {pre : String} {n : NameSet} {c t e : Expression.Expr}
    (hc : VarsIn pre n c) (ht : VarsIn pre n t) (he : VarsIn pre n e) :
    VarsIn pre n (LExpr.ite symExecLoc c t e) := by
  intro p hp
  simp only [LExpr.freeVars, List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · exact hc p hp
  · exact ht p hp
  · exact he p hp

/-- `true` is `VarsIn` every set of names. -/
private theorem varsIn_true {pre : String} {n : NameSet} : VarsIn pre n Core.true := by
  intro p hp
  rw [freeVars_core_true] at hp
  cases hp

/-- `true` has ground annotations and is consistent with every factory. -/
private theorem true_ground (F : Lambda.Factory CoreLParams) :
    (Core.true : Expression.Expr).AnnGround ∧ OpsConsistent F Core.true :=
  ⟨trivial, OpsConsistent.const (by simp [LConst.ctorsIn])⟩

/-- An `if` of terms with ground annotations and consistent operators has them. -/
private theorem ite_ground {F : Lambda.Factory CoreLParams} {c t e : Expression.Expr}
    (hc : c.AnnGround ∧ OpsConsistent F c) (ht : t.AnnGround ∧ OpsConsistent F t)
    (he : e.AnnGround ∧ OpsConsistent F e) :
    (LExpr.ite symExecLoc c t e : Expression.Expr).AnnGround ∧
      OpsConsistent F (LExpr.ite symExecLoc c t e : Expression.Expr) :=
  ⟨⟨hc.1, ht.1, he.1⟩, by unfold OpsConsistent; exact ⟨hc.2, ht.2, he.2⟩⟩

/-- A free variable has ground annotations and is consistent with every factory. -/
private theorem read_ground {F : Lambda.Factory CoreLParams} {e : Expression.Expr}
    (h : ∃ m x ty, e = .read m x (some ty)) : e.AnnGround ∧ OpsConsistent F e := by
  obtain ⟨m, x, ty, rfl⟩ := h
  exact ⟨trivial, by unfold OpsConsistent; trivial⟩

/-! ## Stores and configurations -/

/-- The environment of the innermost terminal configuration of a `CfgIn` configuration is
    `EnvIn`. -/
private theorem cfgIn_envIn_deepest {F : Lambda.Factory CoreLParams} {n : NameSet} :
    ∀ {k : StmtConfig scfg} {e : @IEnv Expression (symLang scfg)}, CfgIn scfg F n k →
      deepest k = @IConfig.terminal _ (symLang scfg) _ e → EnvIn scfg F n e := by
  intro k
  induction k with
  | terminal ρ => intro e hc hd; cases hd; exact hc
  | block _ _ _ ih => intro e hc hd; exact ih hc.2 hd
  | seq _ _ ih => intro e hc hd; exact ih hc.1 hd
  | seqs _ _ ih => intro e hc hd; exact ih hc hd
  | _ => intro e _ hd; simp [deepest] at hd

/-- Replacing the innermost terminal configuration of a `CfgIn` configuration by one with an
    `EnvIn` environment keeps it `CfgIn`. -/
private theorem cfgIn_replaceDeepest {F : Lambda.Factory CoreLParams} {n : NameSet}
    {e : @IEnv Expression (symLang scfg)} (he : EnvIn scfg F n e) :
    ∀ {k : StmtConfig scfg}, CfgIn scfg F n k →
      (∃ e0, deepest k = @IConfig.terminal _ (symLang scfg) _ e0) →
      CfgIn scfg F n (replaceDeepest k (@IConfig.terminal _ (symLang scfg) _ e)) := by
  intro k
  induction k with
  | terminal ρ => intro _ _; exact he
  | block _ _ _ ih => intro hc hd; exact ⟨hc.1, ih hc.2 hd⟩
  | seq _ _ ih => intro hc hd; exact ⟨ih hc.1 hd, hc.2⟩
  | seqs _ _ ih => intro hc hd; exact ih hc hd
  | _ => intro _ hd; obtain ⟨_, hd⟩ := hd; simp [deepest] at hd

/-! ## The merge -/

/-- Every entry of a merged path condition is an else-branch entry `e` as `if g then true
    else e`, a then-branch entry `e` as `if g then e else true`, or a then-branch entry. -/
private theorem mergeEnvs_pc_mem {j : Join} {ea eb em : @IEnv Expression (symLang scfg)}
    {sa sb st : PathState} {ds : List (CoreIdent × Expression.Expr)}
    (h : mergeEnvs j ea eb sa sb = some (em, st, ds)) :
    ∀ p ∈ st.pc, (∃ q ∈ sb.pc, p.2.1 = LExpr.ite symExecLoc j.guard Core.true q.2.1) ∨
      (∃ q ∈ sa.pc, p.2.1 = LExpr.ite symExecLoc j.guard q.2.1 Core.true) ∨ p ∈ sa.pc := by
  obtain ⟨_, _, _, rfl, -⟩ := mergeEnvs_some h
  intro p hp
  simp only [List.mem_append, guardEntries, List.mem_map] at hp
  rcases hp with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | hp
  · exact .inl ⟨q, List.mem_of_mem_take ((List.dropLast_prefix _).subset hq), rfl⟩
  · exact .inr (.inl ⟨q, List.mem_of_mem_take ((List.dropLast_prefix _).subset hq), rfl⟩)
  · exact .inr (.inr (List.mem_of_mem_drop hp))

/-- One naming step adds only definitions whose symbol is of its index and of a type the
    then-branch declares (`ta`). -/
private theorem nameJoinStep_defTypes (ta tb : Std.TreeMap CoreIdent LMonoTy identCmp)
    (d0 : List Def) (acc : NameAcc scfg) (x : CoreIdent) (v : Expression.Expr)
    (h : ∀ d ∈ acc.2.1, d ∈ d0 ∨ ∃ (y : CoreIdent) (ty : LMonoTy), ta[y]? = some ty ∧
      d.sym = mkSym scfg.pre d.idx ty y.name) :
    ∀ d ∈ (nameJoinStep ta tb acc (x, v)).2.1, d ∈ d0 ∨ ∃ (y : CoreIdent) (ty : LMonoTy),
      ta[y]? = some ty ∧ d.sym = mkSym scfg.pre d.idx ty y.name := by
  letI := symLang scfg
  obtain ⟨σ, defs, k, un, named⟩ := acc
  simp only [nameJoinStep]
  split
  · exact h
  · split
    · next ty ty' hta htb =>
      split
      · split
        · exact h
        · intro d hd
          rcases List.mem_cons.1 hd with rfl | hd
          · exact .inr ⟨x, ty, hta, rfl⟩
          · exact h d hd
      · exact h
    · exact h

/-- Naming a join's merged values adds only definitions whose symbol is of its index and of a
    type the then-branch declares (`ta`). -/
private theorem nameJoinValues_defTypes (next : Nat)
    (ta tb : Std.TreeMap CoreIdent LMonoTy identCmp) (ds : List (CoreIdent × Expression.Expr))
    (env : @IEnv Expression (symLang scfg)) (st : PathState) :
    ∀ d ∈ (nameJoinValues next ta tb ds env st).2.1.defs, d ∈ st.defs ∨
      ∃ (y : CoreIdent) (ty : LMonoTy), ta[y]? = some ty ∧
        d.sym = mkSym scfg.pre d.idx ty y.name := by
  letI := symLang scfg
  have hfold : ∀ (l : List (CoreIdent × Expression.Expr)) (acc : NameAcc scfg),
      (∀ d ∈ acc.2.1, d ∈ st.defs ∨ ∃ (y : CoreIdent) (ty : LMonoTy), ta[y]? = some ty ∧
        d.sym = mkSym scfg.pre d.idx ty y.name) →
      ∀ d ∈ (l.foldl (nameJoinStep (scfg := scfg) ta tb) acc).2.1, d ∈ st.defs ∨
        ∃ (y : CoreIdent) (ty : LMonoTy), ta[y]? = some ty ∧
          d.sym = mkSym scfg.pre d.idx ty y.name := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons p l ih =>
      intro acc h
      exact ih _ (nameJoinStep_defTypes ta tb st.defs acc p.1 p.2 h)
  exact hfold ds (env.store, st.defs, next, 0, []) (fun d hd => .inl hd)

/-- The path a merge gives knows every name either branch knows. -/
private theorem mergeBranches_known {C σ : Type} {sh : ProcBodyShape scfg C} {B : NameSet}
    {j : Join} {n : Nat} {a b m : Entry C σ} {dn u n' : Nat}
    (h : mergeBranches sh j n a b = some (m, dn, u, n')) :
    NameSubset (PathKnown B a.st) (PathKnown B m.st) ∧
      NameSubset (PathKnown B b.st) (PathKnown B m.st) := by
  have hfk := mergeBranches_forkBase h
  obtain ⟨ea, eb, em, st, ds, -, -, hm, -, -, hst, -⟩ := mergeBranches_eq h
  obtain ⟨-, -, -, hstd, -⟩ := mergeEnvs_some hm
  obtain ⟨new, hr, -⟩ := nameJoinValues_spec n a.st.types b.st.types ds em st
  generalize nameJoinValues n a.st.types b.st.types ds em st = R at *
  have hmch : m.st.choices = mergeChoices j a.st.choices b.st.choices := by rw [hst, hr, hstd]
  have hmdefs : m.st.defs = new ++ mergeDefs j a.st.defs b.st.defs := by rw [hst, hr, hstd]
  refine ⟨?_, ?_⟩
  · change NameSubset (KnownNames B a.st.choices a.st.defs)
      (KnownNames B m.st.choices m.st.defs)
    rw [hmch, hmdefs]
    exact kn_deep (fun _ he => choiceHas_mergeChoices_left he)
      (fun _ hd => List.mem_append_right _ (mem_mergeDefs_left hd))
  · change NameSubset (KnownNames B b.st.choices b.st.defs)
      (KnownNames B m.st.choices m.st.defs)
    rw [hmch, hmdefs]
    exact kn_deep (fun _ he => hfk.choiceHas_mergeChoices_right he)
      (fun _ hd => List.mem_append_right _ (hfk.mem_mergeDefs_right hd))

/-- **A merge keeps a path's scoping**, for every body shape. The merge, at the explorer's
    counter `n`, of two paths that are `PathIn`, whose environments at the join, as each brings
    them to the merge (`JoinShape.dropAtJoin`), are `EnvIn` the names they know, whose counters
    are at most `n`, whose drawn symbols are of indices from the start's counter `n0` on
    (`ChoicesFrom`), whose path conditions are `PcGround`, and which are in one table of symbols
    (`SymTableAt`), is `PathIn`, continues at the then-branch's configuration with an environment
    `EnvIn` the names it knows, and keeps `ChoicesFrom` and `PcGround`. -/
public theorem mergeBranches_pathIn {C σ : Type} {sh : ProcBodyShape scfg C}
    {F : Lambda.Factory CoreLParams} {B : NameSet} {S : SymTable} {n0 : Nat} {j : Join} {n : Nat}
    {a b m : Entry C σ} {dn u n' : Nat}
    (h : mergeBranches sh j n a b = some (m, dn, u, n'))
    (hS : SymTableAt scfg.pre n0 n [a.st, b.st] S)
    (ha : PathIn scfg.pre B a.st) (hb : PathIn scfg.pre B b.st)
    (hEa' : ∀ e, sh.merging.joinEnv a.cfg = some e →
      EnvIn scfg F (PathKnown B a.st) (sh.merging.dropAtJoin j.site e))
    (hEb' : ∀ e, sh.merging.joinEnv b.cfg = some e →
      EnvIn scfg F (PathKnown B b.st) (sh.merging.dropAtJoin j.site e))
    (hna : a.st.next ≤ n) (hnb : b.st.next ≤ n)
    (hfa : ChoicesFrom scfg.pre n0 a.st.choices) (hfb : ChoicesFrom scfg.pre n0 b.st.choices)
    (hga : PcGround F a.st.pc) (hgb : PcGround F b.st.pc) :
    PathIn scfg.pre B m.st ∧
      (∃ e, m.cfg = sh.merging.setJoinEnv a.cfg e ∧ EnvIn scfg F (PathKnown B m.st) e) ∧
      ChoicesFrom scfg.pre n0 m.st.choices ∧ PcGround F m.st.pc := by
  letI := symLang scfg
  have hfk := mergeBranches_forkBase h
  obtain ⟨ea0, eb0, em, st, ds, hea, heb, hm, -, hcfg, hst, -, hn'⟩ := mergeBranches_eq h
  have hEa := hEa' ea0 hea
  have hEb := hEb' eb0 heb
  generalize sh.merging.dropAtJoin j.site ea0 = ea at hm hEa
  generalize sh.merging.dropAtJoin j.site eb0 = eb at hm hEb
  -- The merge's parts.
  obtain ⟨ownA, ownB, base, la, lb, ma, mb, hpa, -, -⟩ := mergeEnvs_shape hm
  have hgin : (la, j.guard, ma) ∈ a.st.pc := by rw [hpa]; simp
  have hgv : VarsIn scfg.pre (PathKnown B a.st) j.guard := ha.pc _ hgin
  have hdiffs := mergeEnvs_diffs hm
  have hmemo := mergeEnvs_memoSound hm ha.memo
  have hpcmem := mergeEnvs_pc_mem hm
  obtain ⟨diffs, -, hem, hstd, hds⟩ := mergeEnvs_some hm
  rw [← hds] at hem
  have hdsv : ∀ N : NameSet, NameSubset (PathKnown B a.st) N →
      NameSubset (PathKnown B b.st) N → ∀ p ∈ ds, VarsIn scfg.pre N p.2 := by
    intro N h1 h2 p hp
    obtain ⟨va, vb, hva, hvb, he⟩ := hdiffs p hp
    rw [he]
    exact varsIn_ite (hgv.mono h1) ((hEa.1 _ _ hva).2.mono h1) ((hEb.1 _ _ hvb).2.mono h2)
  have hdsb : ∀ p ∈ ds, SymsBelow scfg.pre n p.2 := by
    intro p hp q hq
    rcases (hdsv (fun x => PathKnown B a.st x ∨ PathKnown B b.st x) (fun _ h => .inl h)
      (fun _ h => .inr h) p hp q hq).1 with hq | hq
    · obtain ⟨k, hk, nm, hx⟩ := ha.below _ hq; exact ⟨k, by omega, nm, hx⟩
    · obtain ⟨k, hk, nm, hx⟩ := hb.below _ hq; exact ⟨k, by omega, nm, hx⟩
  -- Naming the merged values.
  obtain ⟨new, hr, hle, hr1, hnew, hget⟩ := nameJoinValues_spec n a.st.types b.st.types ds em st
  obtain ⟨-, nd, hnd, hcr⟩ := nameJoinValues_defs n a.st.types b.st.types ds em st hdsb
  have hdefTy := nameJoinValues_defTypes n a.st.types b.st.types ds em st
  have hmemoN := nameJoinValues_memoSound n a.st.types b.st.types ds em st hmemo
  generalize nameJoinValues n a.st.types b.st.types ds em st = R at *
  have hnn : new = nd := by
    have h1 : R.2.1.defs = new ++ st.defs := by rw [hr]
    exact List.append_cancel_right (h1.symm.trans hnd)
  rw [hnn] at hnew
  rw [← hn'] at hle hcr
  have hmch : m.st.choices = mergeChoices j a.st.choices b.st.choices := by rw [hst, hr, hstd]
  have hmpc : m.st.pc = st.pc := by rw [hst, hr]
  have hmseg : m.st.segment = [] := by rw [hst, hr, hstd]
  have hmtypes : m.st.types = a.st.types := by rw [hst, hr, hstd]
  have hmnext : m.st.next = n' := by rw [hst, hr, hn']
  have hstdefs : st.defs = mergeDefs j a.st.defs b.st.defs := by rw [hstd]
  have hmdefs : m.st.defs = nd ++ mergeDefs j a.st.defs b.st.defs := by
    rw [hst, hnd, hstdefs]
  -- What the merged path knows.
  obtain ⟨hKAm, hKBm⟩ := mergeBranches_known (B := B) h
  have hsplit : ∀ p, PathKnown B m.st p →
      PathKnown B a.st p ∨ PathKnown B b.st p ∨ ∃ dd ∈ nd, p ∈ LExpr.freeVars dd.sym := by
    intro p hp
    change KnownNames B m.st.choices m.st.defs p at hp
    rw [hmch, hmdefs] at hp
    rcases hp with hp | ⟨e, he, hv⟩ | ⟨dd, hdd, hv⟩
    · exact .inl (.inl hp)
    · rcases choiceHas_mergeChoices he with he | he
      · exact .inl (.inr (.inl ⟨e, he, hv⟩))
      · exact .inr (.inl (.inr (.inl ⟨e, he, hv⟩)))
    · rcases List.mem_append.1 hdd with hdd | hdd
      · exact .inr (.inr ⟨dd, hdd, hv⟩)
      · rcases mem_mergeDefs hdd with hdd | hdd
        · exact .inl (.inr (.inr ⟨dd, hdd, hv⟩))
        · exact .inr (.inl (.inr (.inr ⟨dd, hdd, hv⟩)))
  have hnewp : ∀ dd ∈ nd, ∀ p ∈ LExpr.freeVars dd.sym, n ≤ dd.idx ∧ dd.idx < n' ∧
      ∃ ty nm, dd.sym = mkSym scfg.pre dd.idx ty nm ∧
        p = (symIdent scfg.pre dd.idx nm, some ty) := by
    intro dd hdd p hp
    obtain ⟨h1, h2, ⟨ty, nm, hsym⟩, -⟩ := DefsCreated.mem hcr hdd
    rw [hsym] at hp
    simp only [mkSym_eq, LExpr.freeVars_read_identifier, List.mem_singleton] at hp
    exact ⟨h1, h2, ty, nm, hsym, hp⟩
  -- The two branches together give each name one annotation.
  have hTa := hS.2 a.st List.mem_cons_self
  have hTb := hS.2 b.st (List.mem_cons_of_mem _ List.mem_cons_self)
  have hcross : ∀ x t t', PathKnown B a.st (x, t) → PathKnown B b.st (x, t') → t = t' := by
    intro x t t' h1 h2
    rcases known_source hTa hS.1 hfa h1 with
      h1' | ⟨k, ty, nm, -, hx, ht, hc⟩ | ⟨da, hda, ty, nm, hSa, hsa, hx, ht⟩
    · exact hb.kfun.1 x t t' (.inl h1') h2
    · rcases known_source hTb hS.1 hfb h2 with
        h2' | ⟨k', ty', nm', hk', hx', ht', hc'⟩ | ⟨db, hdb, ty', nm', -, -, hx', -⟩
      · exact ha.kfun.1 x t t' h1 (.inl h2')
      · have hkk := symIdent_index_inj _ _ _ _ _ (hx.symm.trans hx')
        subst hkk
        have := hS.choice_fun List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
          hc hc' hk'
        rw [ht, ht', (mkSym_index_ty_inj this).2]
      · have hkk := symIdent_index_inj _ _ _ _ _ (hx.symm.trans hx')
        rw [hkk] at hc
        exact (hS.def_not_choice (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
          hdb hc).elim
    · rcases known_source hTb hS.1 hfb h2 with
        h2' | ⟨k', ty', nm', -, hx', -, hc'⟩ | ⟨db, -, ty', nm', hSb, hsb, hx', ht'⟩
      · exact ha.kfun.1 x t t' h1 (.inl h2')
      · have hkk := symIdent_index_inj _ _ _ _ _ (hx.symm.trans hx')
        rw [← hkk] at hc'
        exact (hS.def_not_choice List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
          hda hc').elim
      · have hkk := symIdent_index_inj _ _ _ _ _ (hx.symm.trans hx')
        rw [hkk, hSb] at hSa
        have e := Option.some.inj hSa
        rw [e] at hsb
        rw [ht, ht', (mkSym_index_ty_inj (hsa.symm.trans hsb)).2]
  have hkfun : KnownFunctional (PathKnown B m.st) := by
    have hold : ∀ x t, (PathKnown B a.st (x, t) ∨ PathKnown B b.st (x, t)) →
        ∃ k < n, ∃ nm, x = symIdent scfg.pre k nm := by
      rintro x t (h | h)
      · obtain ⟨k, hk, nm, hx⟩ := ha.below _ h; exact ⟨k, by omega, nm, hx⟩
      · obtain ⟨k, hk, nm, hx⟩ := hb.below _ h; exact ⟨k, by omega, nm, hx⟩
    have hnoclash : ∀ x t t', (PathKnown B a.st (x, t) ∨ PathKnown B b.st (x, t)) →
        ∀ dd ∈ nd, (x, t') ∈ LExpr.freeVars dd.sym → False := by
      intro x t t' h dd hdd hp
      obtain ⟨k, hk, nm, hx⟩ := hold x t h
      obtain ⟨hn2, -, ty, nm', -, hp⟩ := hnewp dd hdd _ hp
      have := symIdent_index_inj _ _ _ _ _ (hx.symm.trans (Prod.mk.inj hp).1)
      omega
    refine ⟨fun x t t' h1 h2 => ?_, fun p hp => ?_⟩
    · rcases hsplit _ h1 with h1 | h1 | ⟨d1, hd1, hp1⟩ <;>
        rcases hsplit _ h2 with h2 | h2 | ⟨d2, hd2, hp2⟩
      · exact ha.kfun.1 x t t' h1 h2
      · exact hcross x t t' h1 h2
      · exact (hnoclash x t t' (.inl h1) d2 hd2 hp2).elim
      · exact (hcross x t' t h2 h1).symm
      · exact hb.kfun.1 x t t' h1 h2
      · exact (hnoclash x t t' (.inr h1) d2 hd2 hp2).elim
      · exact (hnoclash x t' t (.inl h2) d1 hd1 hp1).elim
      · exact (hnoclash x t' t (.inr h2) d1 hd1 hp1).elim
      · obtain ⟨-, -, ty1, nm1, hs1, hq1⟩ := hnewp d1 hd1 _ hp1
        obtain ⟨-, -, ty2, nm2, hs2, hq2⟩ := hnewp d2 hd2 _ hp2
        have hi := symIdent_index_inj _ _ _ _ _
          ((Prod.mk.inj hq1).1.symm.trans (Prod.mk.inj hq2).1)
        have e := List.nodup_map_injOn (DefsCreated.idx_nodup hcr) hd1 hd2 hi
        subst e
        rw [(Prod.mk.inj hq1).2, (Prod.mk.inj hq2).2,
          (mkSym_index_ty_inj (hs1.symm.trans hs2)).2]
    · rcases hsplit p hp with h | h | ⟨dd, hdd, hq⟩
      · exact ha.kfun.2 p h
      · exact hb.kfun.2 p h
      · have hdm : dd ∈ R.2.1.defs := by rw [hnd]; exact List.mem_append_left _ hdd
        rcases hdefTy dd hdm with hst' | ⟨x, ty, hx, hsym⟩
        · rw [hstdefs] at hst'
          rcases mem_mergeDefs hst' with h' | h'
          · exact ha.kfun.2 p (.inr (.inr ⟨dd, h', hq⟩))
          · exact hb.kfun.2 p (.inr (.inr ⟨dd, h', hq⟩))
        · rw [hsym] at hq
          simp only [mkSym_eq, LExpr.freeVars_read_identifier, List.mem_singleton] at hq
          subst hq
          exact ⟨ty, rfl, ha.types x ty hx⟩
  -- The merged definitions.
  have hDm : DefsIn scfg.pre B m.st.choices m.st.defs := by
    rw [hmdefs, hmch]
    refine DefsIn.append ?_ ?_
    · have hsplitA := List.takeWhile_append_dropWhile (p := j.ownDef) (l := a.st.defs)
      have hsplitB := List.takeWhile_append_dropWhile (p := j.ownDef) (l := b.st.defs)
      have hDa : DefsIn scfg.pre B (mergeChoices j a.st.choices b.st.choices) a.st.defs :=
        ha.defs.deep fun _ he => choiceHas_mergeChoices_left he
      simp only [mergeDefs]
      rw [List.append_assoc, hsplitA]
      refine DefsIn.append hDa ?_
      intro newer dd older he
      have hb' : b.st.defs = newer ++ dd :: (older ++ a.st.defs.dropWhile j.ownDef) := by
        rw [← hsplitB, he, ← hfk.1]
        simp only [List.append_assoc, List.cons_append]
      obtain ⟨h1, h2⟩ := hb.defs newer dd _ hb'
      refine ⟨h1.mono (kn_deep (fun _ he => hfk.choiceHas_mergeChoices_right he) ?_), h2⟩
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ hx
      · exact List.mem_append_right _ ((List.dropWhile_sublist _).subset hx)
    · intro newer dd older he
      have hdd : dd ∈ nd := by rw [he]; simp
      obtain ⟨x, v, ty, k, hxv, -, -, rfl⟩ := hnew _ hdd
      refine ⟨hdsv _ ?_ ?_ (x, v) hxv, fun p hp => ?_⟩
      · exact kn_deep (fun _ he => choiceHas_mergeChoices_left he)
          (fun _ hd => List.mem_append_right _ (mem_mergeDefs_left hd))
      · exact kn_deep (fun _ he => hfk.choiceHas_mergeChoices_right he)
          (fun _ hd => List.mem_append_right _ (hfk.mem_mergeDefs_right hd))
      · simp only [mkSym_eq, LExpr.freeVars_read_identifier, List.mem_singleton] at hp
        subst hp
        exact isSymName_symIdent _ _ _
  -- The merged path condition.
  have hpcm : ∀ p ∈ m.st.pc, VarsIn scfg.pre (PathKnown B m.st) p.2.1 ∧
      (p.2.1.AnnGround ∧ OpsConsistent F p.2.1) := by
    intro p hp
    rw [hmpc] at hp
    have hgvm := hgv.mono hKAm
    rcases hpcmem p hp with ⟨q, hq, he⟩ | ⟨q, hq, he⟩ | hq
    · rw [he]
      exact ⟨varsIn_ite hgvm varsIn_true ((hb.pc q hq).mono hKBm),
        ite_ground (hga _ hgin) (true_ground F) (hgb q hq)⟩
    · rw [he]
      exact ⟨varsIn_ite hgvm ((ha.pc q hq).mono hKAm) varsIn_true,
        ite_ground (hga _ hgin) (hga q hq) (true_ground F)⟩
    · exact ⟨(ha.pc p hq).mono hKAm, hga p hq⟩
  have hle' : n ≤ n' := hle
  have hPm : PathIn scfg.pre B m.st := by
    refine ⟨fun p hp => (hpcm p hp).1, ?_, hDm, ?_, hkfun, ?_, ?_, ?_⟩
    · rw [hmseg]; intro o ho; cases ho
    · rw [hst]; exact hmemoN
    · intro p hp
      rw [hmnext]
      rcases hsplit p hp with h | h | ⟨dd, hdd, hq⟩
      · obtain ⟨k, hk, nm, hx⟩ := ha.below _ h; exact ⟨k, by omega, nm, hx⟩
      · obtain ⟨k, hk, nm, hx⟩ := hb.below _ h; exact ⟨k, by omega, nm, hx⟩
      · obtain ⟨-, hlt, ty, nm, -, hq⟩ := hnewp dd hdd _ hq
        exact ⟨dd.idx, hlt, nm, by rw [hq]⟩
    · rw [hmtypes]; exact ha.types
    · intro dd hdd
      rw [hmdefs] at hdd
      rcases List.mem_append.1 hdd with hdd | hdd
      · obtain ⟨-, -, ⟨ty, nm, hsym⟩, -⟩ := DefsCreated.mem hcr hdd
        exact ⟨_, _, _, hsym.trans (mkSym_eq _ _ _ _)⟩
      · rcases mem_mergeDefs hdd with hdd | hdd
        · exact ha.defFv dd hdd
        · exact hb.defFv dd hdd
  -- The merged environment.
  have hval : ∀ y v, R.1.store.get y = some v →
      ea.store.get y = some v ∨
      (∃ va vb, ea.store.get y = some va ∧ eb.store.get y = some vb ∧
        v = LExpr.ite symExecLoc j.guard va vb) ∨
      (∃ va, ea.store.get y = some va) ∧ ∃ dd ∈ m.st.defs, dd.sym = v := by
    intro y v hv
    rcases hget y with hg | ⟨s, w, w', i, hs, hyw, -, hdef⟩
    · rw [hg, hem] at hv
      rcases IStore.get_foldl_update hv with h | h
      · exact .inl h
      · obtain ⟨va, vb, hva, hvb, he⟩ := hdiffs _ h
        exact .inr (.inl ⟨va, vb, hva, hvb, he⟩)
    · obtain rfl : s = v := Option.some.inj (hs.symm.trans hv)
      obtain ⟨va, vb, hva, -, -⟩ := hdiffs _ hyw
      refine .inr (.inr ⟨⟨va, hva⟩, { sym := s, value := w', idx := i }, ?_, rfl⟩)
      rw [hst]
      exact hdef
  have hEm : EnvIn scfg F (PathKnown B m.st) R.1 := by
    refine ⟨fun y v hv => ?_, hEa.2.1, hkfun, ?_, fun y v hv => ?_⟩
    · rcases hval y v hv with h | ⟨va, vb, hva, hvb, rfl⟩ | ⟨⟨va, hva⟩, dd, hdd, rfl⟩
      · exact ⟨(hEa.1 y v h).1, (hEa.1 y v h).2.mono hKAm⟩
      · exact ⟨(hEa.1 y va hva).1, varsIn_ite (hgv.mono hKAm) ((hEa.1 y va hva).2.mono hKAm)
          ((hEb.1 y vb hvb).2.mono hKBm)⟩
      · exact ⟨(hEa.1 y va hva).1, hPm.defSyms dd hdd⟩
    · rw [hr1, hem]
      exact hEa.2.2.2.1
    · rcases hval y v hv with h | ⟨va, vb, hva, hvb, rfl⟩ | ⟨-, dd, hdd, rfl⟩
      · exact hEa.2.2.2.2 y v h
      · exact ite_ground (hga _ hgin) (hEa.2.2.2.2 y va hva) (hEb.2.2.2.2 y vb hvb)
      · exact read_ground (hPm.defFv dd hdd)
  have hFm : ChoicesFrom scfg.pre n0 m.st.choices := by
    intro e c hc hce
    rw [hmch] at hc
    rcases choiceHas_mergeChoices ⟨c, hc, hce⟩ with ⟨c', hc', hce'⟩ | ⟨c', hc', hce'⟩
    · exact hfa e c' hc' hce'
    · exact hfb e c' hc' hce'
  exact ⟨hPm, ⟨R.1, hcfg, hEm⟩, hFm, fun p hp => (hpcm p hp).2⟩

/-- **A structured merge keeps a path's scoping.** The merge of the two branches of a structured
    `if`, at the explorer's counter `n`, of two paths that are `PathIn`, whose configurations are
    `CfgIn` the names they know, whose counters are at most `n`, whose drawn symbols are of
    indices from the start's counter `n0` on (`ChoicesFrom`), whose path conditions are
    `PcGround`, and which are in one table of symbols (`SymTableAt`), is `PathIn`, its
    configuration is `CfgIn` the names it knows, and it keeps `ChoicesFrom` and `PcGround`. -/
public theorem structured_mergeBranches_pathIn {σ : Type} {F : Lambda.Factory CoreLParams}
    {B : NameSet} {S : SymTable} {n0 : Nat} {j : Join} {n : Nat}
    {a b m : Entry (StmtConfig scfg) σ} {dn u n' : Nat}
    (h : mergeBranches (structuredShape scfg) j n a b = some (m, dn, u, n'))
    (hS : SymTableAt scfg.pre n0 n [a.st, b.st] S)
    (ha : PathIn scfg.pre B a.st) (hb : PathIn scfg.pre B b.st)
    (hca : CfgIn scfg F (PathKnown B a.st) a.cfg) (hcb : CfgIn scfg F (PathKnown B b.st) b.cfg)
    (hna : a.st.next ≤ n) (hnb : b.st.next ≤ n)
    (hfa : ChoicesFrom scfg.pre n0 a.st.choices) (hfb : ChoicesFrom scfg.pre n0 b.st.choices)
    (hga : PcGround F a.st.pc) (hgb : PcGround F b.st.pc) :
    PathIn scfg.pre B m.st ∧ CfgIn scfg F (PathKnown B m.st) m.cfg ∧
      ChoicesFrom scfg.pre n0 m.st.choices ∧ PcGround F m.st.pc := by
  letI := symLang scfg
  -- The branches' environments at the join.
  have hdeep : ∀ (c : StmtConfig scfg) (e : @IEnv Expression (symLang scfg)),
      (structuredShape scfg).merging.joinEnv c = some e →
      deepest c = @IConfig.terminal _ (symLang scfg) _ e := by
    intro c e hc
    simp only [structuredShape] at hc
    split at hc
    · next e' he => cases hc; exact he
    · cases hc
  obtain ⟨hPm, ⟨e, hcfg, hEm⟩, hFm, hGm⟩ := mergeBranches_pathIn (F := F) h hS ha hb
    (fun e he => cfgIn_envIn_deepest hca (hdeep _ e he))
    (fun e he => cfgIn_envIn_deepest hcb (hdeep _ e he)) hna hnb hfa hfb hga hgb
  obtain ⟨ea, -, -, -, -, hea, -⟩ := mergeBranches_eq h
  refine ⟨hPm, ?_, hFm, hGm⟩
  rw [hcfg]
  exact cfgIn_replaceDeepest hEm (CfgIn.mono (mergeBranches_known h).1 hPm.kfun hca)
    ⟨_, hdeep _ _ hea⟩

end MergeNames

end Core.SymExec
