/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorerJoins
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerProps
import all Strata.Languages.Core.PathExplorerCoverage
import all Strata.Languages.Core.PathExplorerFresh
import all Strata.Languages.Core.PathExplorerJoins
import Strata.Languages.Core.PathExplorer.Triple
import all Strata.Languages.Core.SymExec
import all Strata.DL.Imperative.Interpreter
import all Strata.DL.Imperative.InterpreterConfig

/-! # What the two branches of a merge share outside the join

Two paths the path explorer (`--vcgen symexec`) merges are one configuration apart from the
environment the merge replaces (`JoinAgree`), when the run starts at a configuration with the
invariant of a sibling law (`SiblingKeeps`). This file proves it.

A *sibling law* (`SiblingLaw`) relates the configuration that forked into a join's branches to
each configuration of a path still inside them. The forking step sets up the relation, steps
inside the branches and merges at inner joins keep it, every step and merge keeps an invariant of
configurations (`Inv`), and two related configurations at the join agree outside it
(`SiblingLaw.joinAgree`). This file gives one law for each body shape:

* `cfgShape_siblingLaw`: a CFG path inside a fork's branches runs the fork's CFG; every
  configuration has its invariant (`cfgShape_siblingKeeps`). Every CFG step keeps the CFG it runs
  (`cfgShape_step_graph`).
* `structuredShape_siblingLaw`: a structured path inside the branches of a join at depth `h` has
  the fork's top `h` contexts, and under them a block context or what a block context steps to
  (a finished or exiting configuration). Its invariant says that no stack of sequence contexts
  lies directly inside another, since a step would flatten the two and shift the depths above.
  It holds at a body's start (`structuredShape_siblingKeeps_stmts`).

While paths may merge, the explorer's loop keeps a sibling law for every path it holds, relative
to the configuration that forked into each of the path's open joins (`SibAt`, kept by placing
and merging paths, `loopKeeps_sib`, and by a step, `stepPath_sib`). So the two paths it merges
agree outside the join (`SibAt.joinAgree`), which is what a merge's premise `JoinAgree` asks.
-/

namespace Core.SymExec
open Imperative Lambda

public section

variable {scfg : ExploreCfg} {σ : Type}

/-! ## The law -/

/-- What every path of a run in the body shape `sh` keeps about its configuration outside the
    joins it is inside, so that two paths that reach one join agree outside it (`agree`).
    `Inv` is an invariant that steps and merges keep; `Out s c₀ c` relates the configuration `c₀`
    that forked into the branches of a join at site `s` to a configuration `c` of a path inside
    them; `Within s c` says a path at `c` is still inside them. -/
structure SiblingLaw {C : Type} (sh : ProcBodyShape scfg C) where
  /-- An invariant of configurations, kept by steps and merges. -/
  Inv : C → Prop
  /-- What a configuration inside the branches of a join at the site keeps of the configuration
      that forked. -/
  Out : JoinSite → C → C → Prop
  /-- A path at the configuration is still inside the branches of a join at the site. -/
  Within : JoinSite → C → Prop
  /-- Every step keeps `Inv`. -/
  inv_step : ∀ fuel c st, Inv c → ∀ x ∈ sh.step fuel c scfg st, ∀ c', x.1 = .ok c' → Inv c'
  /-- Putting an environment at the join keeps `Inv`. -/
  inv_set : ∀ c e, Inv c → Inv (sh.merging.setJoinEnv c e)
  /-- A path that has neither reached nor passed the join at a site is inside its branches. -/
  within : ∀ s c, Inv c → sh.merging.atJoin s c = false → sh.merging.passedJoin s c = false →
    Within s c
  /-- A step from inside the branches of a join keeps what the path keeps of the fork. -/
  step : ∀ s c₀ fuel c st, Inv c → Out s c₀ c → Within s c →
    ∀ x ∈ sh.step fuel c scfg st, ∀ c', x.1 = .ok c' → Out s c₀ c'
  /-- The step that forks into the branches of a join relates each outcome to the fork. -/
  fork : ∀ head s fuel c st, Inv c → sh.merging.joinSite head c = some s →
    ∀ x ∈ sh.step fuel c scfg st, ∀ c', x.1 = .ok c' → Out s c c'
  /-- A join opened inside the branches of the innermost open join lies inside them: a path
      inside the new join's branches is inside the enclosing join's. -/
  nest : ∀ s s' c, Inv c → Within s c → sh.merging.joinSite (some s) c = some s' →
    ∀ c', Within s' c' → Within s c'
  /-- Putting an environment at an inner join keeps what the path keeps of the fork. -/
  set : ∀ s c₀ c e, Out s c₀ c → Out s c₀ (sh.merging.setJoinEnv c e)
  /-- Two paths that reached a join and keep the same fork agree outside the join. -/
  agree : ∀ s c₀ a b, Out s c₀ a → Out s c₀ b → sh.merging.atJoin s a = true →
    sh.merging.atJoin s b = true → ∀ e, sh.merging.setJoinEnv a e = sh.merging.setJoinEnv b e

/-- The body shape `sh` has a sibling law (`SiblingLaw`) whose invariant holds at `c0`. -/
@[expose] def SiblingKeeps {C : Type} (sh : ProcBodyShape scfg C) (c0 : C) : Prop :=
  ∃ L : SiblingLaw sh, L.Inv c0

/-- Two paths at a join whose configurations keep the same fork under a sibling law agree
    outside the join (`JoinAgree`). -/
theorem SiblingLaw.joinAgree {C : Type} {sh : ProcBodyShape scfg C} (L : SiblingLaw sh)
    {s : JoinSite} {c₀ : C} {a b : Entry C σ} (ha : L.Out s c₀ a.cfg) (hb : L.Out s c₀ b.cfg)
    (hja : sh.merging.atJoin s a.cfg = true) (hjb : sh.merging.atJoin s b.cfg = true) :
    JoinAgree sh a b :=
  L.agree s c₀ a.cfg b.cfg ha hb hja hjb

/-! ## CFG bodies -/

/-- A CFG step's outcome runs the CFG of the configuration it steps from, if it runs one. -/
private def GraphIn (c₀ c : BlockConfig scfg) : Prop :=
  ∀ g', BlockConfig.graph? c = some g' → BlockConfig.graph? c₀ = some g'

/-- Putting an environment at a join keeps the CFG a configuration runs. -/
private theorem graph_cfgSetJoinEnv (g : Core.DetCFG) (c : BlockConfig scfg)
    (e : @IEnv Expression (symLang scfg)) :
    BlockConfig.graph? ((cfgShape scfg g).merging.setJoinEnv c e) = BlockConfig.graph? c := by
  cases c <;> rfl

/-- **The sibling law of a CFG body**: a path inside a fork's branches runs the fork's CFG. -/
def cfgShape_siblingLaw (g : Core.DetCFG) : SiblingLaw (cfgShape scfg g) where
  Inv := fun _ => True
  Out := fun _ c₀ c => GraphIn c₀ c
  Within := fun _ _ => True
  inv_step := fun _ _ _ _ _ _ _ _ => trivial
  inv_set := fun _ _ _ => trivial
  within := fun _ _ _ _ _ => trivial
  step := fun _ _ fuel c st _ hc _ x hx c' hc' g' hg' =>
    hc g' (cfgShape_step_graph g fuel c st x hx c' hc' g' hg')
  fork := fun _ _ fuel c st _ _ x hx c' hc' g' hg' =>
    cfgShape_step_graph g fuel c st x hx c' hc' g' hg'
  nest := fun _ _ _ _ _ _ _ _ => trivial
  set := fun _ _ c e hc g' hg' => hc g' (by rw [graph_cfgSetJoinEnv] at hg'; exact hg')
  agree := by
    intro s c₀ a b ha hb hja hjb e
    cases s with
    | depth => simp [cfgShape] at hja
    | block j =>
      cases a with
      | atBlock ga la ea =>
        cases b with
        | atBlock gb lb eb =>
          simp only [cfgShape, beq_iff_eq] at hja hjb
          subst hja hjb
          have h1 := ha ga rfl
          have h2 := hb gb rfl
          rw [h1, Option.some.injEq] at h2
          subst h2
          rfl
        | inBlock => simp [cfgShape] at hjb
        | terminal => simp [cfgShape] at hjb
      | inBlock => simp [cfgShape] at hja
      | terminal => simp [cfgShape] at hja

/-- Every CFG configuration has the invariant of the CFG sibling law. -/
theorem cfgShape_siblingKeeps (g : Core.DetCFG) (c : BlockConfig scfg) :
    SiblingKeeps (cfgShape scfg g) c :=
  ⟨cfgShape_siblingLaw g, trivial⟩

/-! ## Structured bodies -/

/-- Whether a configuration is a stack of sequence contexts with no statements left. -/
private def isSeqs (c : StmtConfig scfg) : Bool :=
  letI := symLang scfg
  match c with
  | .seqs .. => true
  | _ => false

/-- No stack of sequence contexts lies directly inside another: a step inside such a stack that
    yields one flattens the two, which would shift the contexts above. -/
private def NoNestedSeqs (c : StmtConfig scfg) : Prop :=
  letI := symLang scfg
  match c with
  | .seq i _ | .block _ _ i => NoNestedSeqs i
  | .seqs i _ => isSeqs i = false ∧ NoNestedSeqs i
  | _ => True

/-- `c` with the configuration under its top `h` contexts replaced by `x`; `c` itself if it has
    fewer than `h` contexts. -/
private def cutAt : Nat → StmtConfig scfg → StmtConfig scfg → StmtConfig scfg
  | 0, _, x => x
  | h + 1, c, x =>
    letI := symLang scfg
    match c with
    | .seq i r => .seq (cutAt h i x) r
    | .seqs i k => .seqs (cutAt h i x) k
    | .block l f i => .block l f (cutAt h i x)
    | c => c

/-- `a` and `b` have the same top `h` contexts: the same kinds, statements left, labels and
    frames. -/
private def SameAbove (h : Nat) (a b : StmtConfig scfg) : Prop :=
  ∀ x, cutAt h a x = cutAt h b x

/-- The configuration under the top `h` contexts of `c` is a block context, finished or exiting
    (what a block context steps to); `False` if `c` has fewer than `h` contexts. -/
private def BlockishAt : Nat → StmtConfig scfg → Prop
  | 0, c =>
    letI := symLang scfg
    match c with
    | .block .. | .terminal _ | .exiting .. => True
    | _ => False
  | h + 1, c =>
    letI := symLang scfg
    match c with
    | .seq i _ | .seqs i _ | .block _ _ i => BlockishAt h i
    | _ => False

/-- Replacing the innermost configuration is replacing the one under all contexts. -/
private theorem replaceDeepest_eq_cutAt (c x : StmtConfig scfg) :
    replaceDeepest c x = cutAt (wrapperDepth c) c x := by
  letI := symLang scfg
  induction c with
  | seq i r ih => simp only [replaceDeepest, wrapperDepth, cutAt, ih]
  | seqs i k ih => simp only [replaceDeepest, wrapperDepth, cutAt, ih]
  | block l f i ih => simp only [replaceDeepest, wrapperDepth, cutAt, ih]
  | _ => rfl

/-- Replacing the innermost configuration keeps the top `n` contexts, if there are `n`. -/
private theorem sameAbove_replaceDeepest {n : Nat} {c : StmtConfig scfg} (y : StmtConfig scfg)
    (hn : n ≤ wrapperDepth c) : SameAbove n c (replaceDeepest c y) := by
  letI := symLang scfg
  induction n generalizing c with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    cases c with
    | seq i r => exact congrArg (IConfig.seq · r) (ih (by simp [wrapperDepth] at hn; omega) x)
    | seqs i k => exact congrArg (IConfig.seqs · k) (ih (by simp [wrapperDepth] at hn; omega) x)
    | block l f i =>
      exact congrArg (IConfig.block l f ·) (ih (by simp [wrapperDepth] at hn; omega) x)
    | _ => simp [wrapperDepth] at hn

/-- A configuration that is block-like under `n` contexts has at least `n` of them. -/
private theorem le_wrapperDepth_of_blockishAt {n : Nat} {c : StmtConfig scfg}
    (h : BlockishAt n c) : n ≤ wrapperDepth c := by
  letI := symLang scfg
  induction n generalizing c with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases c with
    | seq i r => simp only [wrapperDepth]; exact Nat.succ_le_succ (ih h)
    | seqs i k => simp only [wrapperDepth]; exact Nat.succ_le_succ (ih h)
    | block l f i => simp only [wrapperDepth]; exact Nat.succ_le_succ (ih h)
    | _ => exact h.elim

/-- Replacing the innermost configuration by a block-like one keeps a block-like configuration
    under `n` contexts block-like. -/
private theorem blockishAt_replaceDeepest {n : Nat} {c y : StmtConfig scfg}
    (h : BlockishAt n c) (hy : BlockishAt 0 y) : BlockishAt n (replaceDeepest c y) := by
  letI := symLang scfg
  induction n generalizing c with
  | zero =>
    cases c with
    | block l f i => trivial
    | terminal => exact hy
    | exiting => exact hy
    | _ => exact h.elim
  | succ n ih =>
    cases c with
    | seq i r => exact ih h
    | seqs i k => exact ih h
    | block l f i => exact ih h
    | _ => exact h.elim

/-- Replacing the innermost configuration by a block-like one makes the configuration under all
    contexts block-like. -/
private theorem blockishAt_wrapperDepth_replaceDeepest (c : StmtConfig scfg) {y : StmtConfig scfg}
    (hy : BlockishAt 0 y) : BlockishAt (wrapperDepth c) (replaceDeepest c y) := by
  letI := symLang scfg
  induction c with
  | seq i r ih => exact ih
  | seqs i k ih => exact ih
  | block l f i ih => exact ih
  | _ => exact hy

/-- Replacing the innermost configuration by a finished one keeps no nested `seqs` stacks. -/
private theorem noNestedSeqs_replaceDeepest (c : StmtConfig scfg)
    (e : @IEnv Expression (symLang scfg)) (h : NoNestedSeqs c) :
    NoNestedSeqs (replaceDeepest c (@IConfig.terminal _ (symLang scfg) _ e)) := by
  letI := symLang scfg
  induction c with
  | seq i r ih => exact ih h
  | seqs i k ih =>
    refine ⟨?_, ih h.2⟩
    have h1 := h.1
    cases i <;> first | exact h1 | rfl
  | block l f i ih => exact ih h
  | _ => trivial

/-- A frame recorded with no level command is unchanged. -/
private theorem record_none (fr : @ScopeFrame Expression (symLang scfg)) :
    (letI := symLang scfg; fr.record (CmdT := Command) none = fr) := by
  letI := symLang scfg
  cases h : fr.defined <;> simp [ScopeFrame.record, h]

/-- The labelled blocks `enclosingBlocks` lists lie under that many contexts of `c`, plus the
    count it starts from, and are blocks there. -/
private theorem mem_enclosingBlocks (c : StmtConfig scfg) (n0 : Nat) (acc : List (String × Nat))
    (p : String × Nat) (hp : p ∈ enclosingBlocks c n0 acc) :
    p ∈ acc ∨ ∃ m, p.2 = n0 + m ∧ BlockishAt m c ∧ m < wrapperDepth c := by
  letI := symLang scfg
  induction c generalizing n0 acc with
  | seq i r ih =>
    rcases ih (n0 + 1) acc hp with h | ⟨m, h1, h2, h3⟩
    · exact .inl h
    · exact .inr ⟨m + 1, by omega, h2, by simp [wrapperDepth]; omega⟩
  | seqs i k ih =>
    rcases ih (n0 + 1) acc hp with h | ⟨m, h1, h2, h3⟩
    · exact .inl h
    · exact .inr ⟨m + 1, by omega, h2, by simp [wrapperDepth]; omega⟩
  | block l f i ih =>
    cases l with
    | none =>
      rcases ih (n0 + 1) acc hp with h | ⟨m, h1, h2, h3⟩
      · exact .inl h
      · exact .inr ⟨m + 1, by omega, h2, by simp [wrapperDepth]; omega⟩
    | some l =>
      rcases ih (n0 + 1) _ hp with h | ⟨m, h1, h2, h3⟩
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inr ⟨0, rfl, trivial, by simp [wrapperDepth]⟩
        · exact .inl h
      · exact .inr ⟨m + 1, by omega, h2, by simp [wrapperDepth]; omega⟩
  | _ => exact .inl hp

/-- A structured step at step budget `fuel`. -/
private abbrev stepS (fuel : Nat) (c : StmtConfig scfg) : ForkM (StmtConfig scfg) :=
  @stepInterp Expression Command ForkM _ _ _ (symLang scfg) _ _ (forkEffects scfg) _ _
    (symStepCmd scfg) fuel c

/-- Every computation keeps the trivial properties. -/
private theorem triv_triple {α : Type} (x : ForkM α) :
    ForkM.Triple scfg (fun _ => True) (fun _ _ => True) (fun _ => True) x (fun _ _ => True) :=
  fun _ _ _ _ _ => ⟨trivial, trivial, fun _ _ => trivial⟩

/-- A configuration block-like under `n` of its contexts, with more than `n`, runs no command at
    its own level. -/
private theorem levelCmd_none_of_blockishAt {n : Nat} {c : StmtConfig scfg}
    (h : BlockishAt n c) (hw : n < wrapperDepth c) :
    (letI := symLang scfg; c.levelCmd?) = none := by
  letI := symLang scfg
  induction n generalizing c with
  | zero =>
    cases c with
    | block => rfl
    | _ => first | exact h.elim | simp [wrapperDepth] at hw
  | succ n ih =>
    cases c with
    | seq i r => exact ih (c := i) h (by simp [wrapperDepth] at hw; omega)
    | seqs i k => exact ih (c := i) h (by simp [wrapperDepth] at hw; omega)
    | block => rfl
    | _ => exact h.elim

/-- A configuration whose innermost configuration is an `if` runs no command at its own level. -/
private theorem levelCmd_none_of_deepest_ite {c : StmtConfig scfg} {g : ExprOrNondet Expression}
    {t e : List Statement} {md : MetaData Expression} {env : @IEnv Expression (symLang scfg)}
    (hd : deepest c = (letI := symLang scfg; .stmt (.ite g t e md) env)) :
    (letI := symLang scfg; c.levelCmd?) = none := by
  letI := symLang scfg
  induction c with
  | stmt s env' =>
    cases s with
    | cmd => simp [deepest] at hd
    | _ => rfl
  | seq i r ih => exact ih hd
  | seqs i k ih => exact ih hd
  | _ => rfl

/-- A structured step keeps no nested `seqs` stacks. -/
private theorem noNestedSeqs_stepS (fuel : Nat) (k : StmtConfig scfg) (hk : NoNestedSeqs k) :
    ForkM.Triple scfg (fun _ => True) (fun _ _ => True) (fun _ => True) (stepS fuel k)
      (fun k' _ => NoNestedSeqs k') := by
  letI := symLang scfg
  induction k with
  | stmt stmt env =>
    cases stmt with
    | cmd cmd =>
      cases cmd with
      | call => exact ForkM.Triple.throw _
      | cmd base =>
        show ForkM.Triple scfg _ _ _ (stepBase scfg fuel env base >>= fun store => pure _) _
        exact (triv_triple _).bind fun _ => ForkM.Triple.pure _ fun _ _ => trivial
    | block l body md => exact ForkM.Triple.pure _ fun _ _ => trivial
    | ite g t e md => exact (triv_triple _).bind fun _ => ForkM.Triple.pure _ fun _ _ => trivial
    | loop g m i body md =>
      refine (triv_triple _).bind fun _ => ForkM.Triple.pure _ fun _ _ => ?_
      split <;> trivial
    | exit l md => exact ForkM.Triple.pure _ fun _ _ => trivial
  | stmts ss env =>
    match ss with
    | [] => exact ForkM.Triple.pure _ fun _ _ => trivial
    | [s] => exact ForkM.Triple.pure _ fun _ _ => ⟨rfl, trivial⟩
    | s :: s' :: rest => exact ForkM.Triple.pure _ fun _ _ => trivial
  | terminal => exact ForkM.Triple.pure _ fun _ _ => trivial
  | exiting => exact ForkM.Triple.pure _ fun _ _ => trivial
  | seq inner rest ih =>
    cases inner with
    | terminal env => exact ForkM.Triple.pure _ fun _ _ => trivial
    | exiting l env => exact ForkM.Triple.pure _ fun _ _ => trivial
    | _ => exact (ih hk).bind fun _ => ForkM.Triple.pure _ fun _ h => h
  | seqs inner k ih =>
    cases inner with
    | terminal env =>
      cases k <;> exact ForkM.Triple.pure _ fun _ _ => by first | trivial | exact ⟨rfl, trivial⟩
    | exiting l env =>
      cases k <;> exact ForkM.Triple.pure _ fun _ _ => by first | trivial | exact ⟨rfl, trivial⟩
    | _ =>
      refine (ih hk.2).bind fun i => ?_
      cases i <;> exact ForkM.Triple.pure _ fun _ h => by first | exact h | exact ⟨rfl, h⟩
  | block label frame inner ih =>
    cases inner with
    | terminal env => exact ForkM.Triple.pure _ fun _ _ => trivial
    | exiting l env =>
      show ForkM.Triple scfg _ _ _ (if label = some l then pure _ else pure _) _
      split <;> exact ForkM.Triple.pure _ fun _ _ => trivial
    | _ => exact (ih hk).bind fun _ => ForkM.Triple.pure _ fun _ h => h

/-- **A step under contexts**: a step from a configuration with more than `h` contexts and a
    block context under the top `h` keeps those contexts, and leaves a block-like configuration
    under them. -/
private theorem ctx_stepS (fuel : Nat) (h : Nat) (c : StmtConfig scfg) (hn : NoNestedSeqs c)
    (hb : BlockishAt h c) (hw : h < wrapperDepth c) :
    ForkM.Triple scfg (fun _ => True) (fun _ _ => True) (fun _ => True) (stepS fuel c)
      (fun c' _ => SameAbove h c c' ∧ BlockishAt h c' ∧ isSeqs c' = isSeqs c) := by
  letI := symLang scfg
  induction h generalizing c with
  | zero =>
    cases c with
    | block l f inner =>
      cases inner with
      | terminal env => exact ForkM.Triple.pure _ fun _ _ => ⟨fun _ => rfl, trivial, rfl⟩
      | exiting x env =>
        show ForkM.Triple scfg _ _ _ (if l = some x then pure _ else pure _) _
        split <;> exact ForkM.Triple.pure _ fun _ _ => ⟨fun _ => rfl, trivial, rfl⟩
      | _ =>
        exact (triv_triple _).bind fun _ =>
          ForkM.Triple.pure _ fun _ _ => ⟨fun _ => rfl, trivial, rfl⟩
    | _ => first | exact hb.elim | simp [wrapperDepth] at hw
  | succ h ih =>
    cases c with
    | seq i r =>
      have ih' := ih i hn hb (by simp [wrapperDepth] at hw; omega)
      cases i <;> first
        | (simp [wrapperDepth] at hw; done)
        | exact ih'.bind fun _ =>
            ForkM.Triple.pure _ fun _ hq => ⟨fun x => congrArg (IConfig.seq · r) (hq.1 x),
              hq.2.1, rfl⟩
    | seqs i k =>
      have ih' := ih i hn.2 hb (by simp [wrapperDepth] at hw; omega)
      cases i <;> first
        | (simp [wrapperDepth] at hw; done)
        | (simp [NoNestedSeqs, isSeqs] at hn; done)
        | refine ih'.bind fun i' => ?_
          refine ForkM.Triple.of_pre (fun _ hq => hq) fun hq => ?_
          cases i' <;> first
            | exact ForkM.Triple.pure _ fun _ _ =>
                ⟨fun x => congrArg (IConfig.seqs · k) (hq.1 x), hq.2.1, rfl⟩
            | (simp [isSeqs] at hq; done)
    | block l f i =>
      have hi : h < wrapperDepth i := by simp [wrapperDepth] at hw; omega
      have ih' := ih i hn hb hi
      have hlc := levelCmd_none_of_blockishAt (c := i) hb hi
      cases i <;> first
        | (simp [wrapperDepth] at hw; done)
        | exact ih'.bind fun _ =>
            ForkM.Triple.pure _ fun _ hq => ⟨fun x => by
              simp only [cutAt, hlc, record_none, hq.1 x], hq.2.1, rfl⟩
    | _ => exact hb.elim

/-- **A step at an `if`**: a step from a configuration whose innermost configuration is an `if`
    replaces it by a block context running one of its branches, keeping all contexts. -/
private theorem ite_stepS (fuel : Nat) (c : StmtConfig scfg) {g : ExprOrNondet Expression}
    {t e : List Statement} {md : MetaData Expression} {env : @IEnv Expression (symLang scfg)}
    (hd : deepest c = (letI := symLang scfg; .stmt (.ite g t e md) env)) (hn : NoNestedSeqs c) :
    ForkM.Triple scfg (fun _ => True) (fun _ _ => True) (fun _ => True) (stepS fuel c)
      (fun c' _ => ∃ b, c' = replaceDeepest c
        (letI := symLang scfg; .block none (.opened env.store) (.stmts b env))) := by
  letI := symLang scfg
  induction c with
  | stmt s env' =>
    cases s with
    | ite g' t' e' md' =>
      have hd' : (IConfig.stmt (.ite g' t' e' md') env' : StmtConfig scfg) =
          .stmt (.ite g t e md) env := hd
      cases hd'
      exact (triv_triple _).bind fun _ => ForkM.Triple.pure _ fun _ _ => ⟨_, rfl⟩
    | _ => simp [deepest] at hd
  | seq i r ih =>
    cases i <;> first
      | (simp [deepest] at hd; done)
      | exact (ih hd hn).bind fun _ => ForkM.Triple.pure _ fun _ hq => by
          obtain ⟨b, rfl⟩ := hq; exact ⟨b, rfl⟩
  | seqs i k ih =>
    cases i <;> first
      | (simp [deepest] at hd; done)
      | (simp [NoNestedSeqs, isSeqs] at hn; done)
      | refine (ih hd hn.2).bind fun i' => ?_
        refine ForkM.Triple.of_pre (fun _ hq => hq) fun hq => ?_
        obtain ⟨b, rfl⟩ := hq
        exact ForkM.Triple.pure _ fun _ _ => ⟨b, rfl⟩
  | block l f i ih =>
    have hlc := levelCmd_none_of_deepest_ite (c := i) hd
    cases i <;> first
      | (simp [deepest] at hd; done)
      | exact (ih hd hn).bind fun _ => ForkM.Triple.pure _ fun _ hq => by
          obtain ⟨b, rfl⟩ := hq
          exact ⟨b, by simp only [hlc, record_none]; rfl⟩
  | _ => simp [deepest] at hd

/-- The join depth of a fork at an `if` is the depth of the `if` or that of a labelled block
    around it. -/
private theorem ifJoinDepth_cases (head : Option JoinSite) (c : StmtConfig scfg) (d : Nat)
    (t e : List Statement) :
    ifJoinDepth head c d t e = d ∨ ∃ p ∈ enclosingBlocks c, p.2 = ifJoinDepth head c d t e := by
  have hget : ∀ i : Nat, ((enclosingBlocks c)[i]?.map (·.2)).getD d = d ∨
      ∃ p ∈ enclosingBlocks c, p.2 = ((enclosingBlocks c)[i]?.map (·.2)).getD d := by
    intro i
    cases hp : (enclosingBlocks c)[i]? with
    | none => exact .inl rfl
    | some p => exact .inr ⟨p, List.mem_of_getElem? hp, rfl⟩
  unfold ifJoinDepth
  dsimp only
  repeat' split
  all_goals first | exact .inl rfl | exact hget _

/-- Under an innermost open join at depth `h`, the join depth of a fork at an `if` at depth
    `d ≥ h` is at least `h`: joins nest. -/
private theorem le_ifJoinDepth {h d : Nat} (hd : h ≤ d) (c : StmtConfig scfg)
    (t e : List Statement) : h ≤ ifJoinDepth (some (.depth h)) c d t e := by
  unfold ifJoinDepth
  dsimp only
  split
  · exact hd
  · split <;> omega

/-- **The sibling law of a structured body**: no stack of sequence contexts lies directly inside
    another; a path inside the branches of a join at depth `h` has the fork's top `h` contexts
    with a block-like configuration under them, and more than `h` contexts while inside. -/
def structuredShape_siblingLaw : SiblingLaw (structuredShape scfg) where
  Inv := NoNestedSeqs
  Out := fun
    | .depth h, c₀, c => SameAbove h c₀ c ∧ BlockishAt h c
    | .block _, _, _ => True
  Within := fun
    | .depth h, c => h < wrapperDepth c
    | .block _, _ => True
  inv_step := fun fuel c st hc x hx c' hc' =>
    (noNestedSeqs_stepS fuel c hc st trivial trivial x hx).2.2 c' hc'
  inv_set := fun c e hc => noNestedSeqs_replaceDeepest c e hc
  within := by
    intro s c _ ha hp
    cases s with
    | depth h =>
      simp only [structuredShape] at ha hp
      rw [ha] at hp
      simp only [Bool.not_false, Bool.and_true, decide_eq_false_iff_not, Nat.not_le] at hp
      exact hp
    | block => trivial
  step := by
    intro s c₀ fuel c st hi ho hw x hx c' hc'
    cases s with
    | depth h =>
      obtain ⟨hs, hb⟩ := ho
      have hq := (ctx_stepS fuel h c hi hb hw st trivial trivial x hx).2.2 c' hc'
      exact ⟨fun y => (hs y).trans (hq.1 y), hq.2.1⟩
    | block => trivial
  fork := by
    intro head s fuel c st hi hj x hx c' hc'
    simp only [structuredShape] at hj
    split at hj
    · rename_i g t e md env hd
      cases hj
      obtain ⟨b, rfl⟩ := (ite_stepS fuel c hd hi st trivial trivial x hx).2.2 c' hc'
      rcases ifJoinDepth_cases head c (wrapperDepth c) t e with hn | ⟨p, hp, hpn⟩
      · show SameAbove _ _ _ ∧ BlockishAt _ _
        rw [hn]
        exact ⟨sameAbove_replaceDeepest _ (Nat.le_refl _),
          blockishAt_wrapperDepth_replaceDeepest c trivial⟩
      · rcases mem_enclosingBlocks c 0 [] p hp with h | ⟨m, h1, h2, h3⟩
        · cases h
        · show SameAbove _ _ _ ∧ BlockishAt _ _
          rw [← hpn, h1, Nat.zero_add]
          exact ⟨sameAbove_replaceDeepest _ (Nat.le_of_lt h3), blockishAt_replaceDeepest h2 trivial⟩
    · cases hj
  nest := by
    intro s s' c _ hw hj c' hw'
    cases s with
    | depth h =>
      simp only [structuredShape] at hj
      split at hj
      · rename_i g t e md env hd
        cases hj
        exact Nat.lt_of_le_of_lt (le_ifJoinDepth (Nat.le_of_lt hw) c t e) hw'
      · cases hj
    | block => trivial
  set := by
    intro s c₀ c e ho
    cases s with
    | depth h =>
      exact ⟨fun x => (ho.1 x).trans (sameAbove_replaceDeepest _
        (le_wrapperDepth_of_blockishAt ho.2) x), blockishAt_replaceDeepest ho.2 trivial⟩
    | block => trivial
  agree := by
    intro s c₀ a b ha hb hja hjb e
    cases s with
    | depth h =>
      simp only [structuredShape, stmtAtJoin, Bool.and_eq_true, beq_iff_eq] at hja hjb
      show replaceDeepest a _ = replaceDeepest b _
      rw [replaceDeepest_eq_cutAt a, replaceDeepest_eq_cutAt b, hja.1, hjb.1]
      exact (ha.1 _).symm.trans (hb.1 _)
    | block => simp [structuredShape] at hja

/-- A structured body's start, a list of statements, has the invariant of the structured sibling
    law. -/
theorem structuredShape_siblingKeeps_stmts (ss : List Statement)
    (env : @IEnv Expression (symLang scfg)) :
    SiblingKeeps (structuredShape scfg) (letI := symLang scfg; .stmts ss env) :=
  ⟨structuredShape_siblingLaw, trivial⟩


/-! ## The run invariant

While paths may merge, every path of the explorer's state keeps a sibling law for the
configurations that forked into the branches of its open joins (`SibAt`), and the explorer's loop
keeps that, choosing the forking configuration of a new fork at the step that opens its join
(`openJoin_sib`, `stepPath_sib`). Two paths waiting at one fork then agree outside the join
(`SibAt.joinAgree`). `SibW` is the form the explorer's proofs under any merge policy carry: the
facts hold for some law and forking configurations if a condition holds, such as that the policy
ever merges. -/

section Run

variable {C : Type} {sh : ProcBodyShape scfg C}

/-- A path with the open joins `js` at the configuration `c` keeps the law `L` for the forks
    whose forking configurations `O` gives: `c` has `L`'s invariant and keeps each join's fork
    (`Out`), and a configuration inside the branches of a join of `js` is inside those of every
    join after it in `js`. -/
private def SibEntry (L : SiblingLaw sh) (O : Nat → C) (js : List Join) (c : C) : Prop :=
  L.Inv c ∧ (∀ j ∈ js, L.Out j.site (O j.fork) c) ∧
    js.Pairwise fun j j' => ∀ c', L.Within j.site c' → L.Within j'.site c'

/-- The paths of the explorer state `s` keep the law `L` for the forking configurations `O`:
    every path still to run keeps it (`SibEntry`), a path on the worklist is inside the branches
    of its innermost join, and a waiting path is at its innermost join. -/
private structure SibAt (L : SiblingLaw sh) (O : Nat → C) (s : DState C σ) : Prop where
  live : ∀ x ∈ s.live, SibEntry L O x.joins x.cfg
  work : ∀ x ∈ s.work, ∀ j ∈ x.joins.head?, L.Within j.site x.cfg
  wait : ∀ x ∈ s.waiting.toList.flatten, ∀ j ∈ x.joins.head?,
    sh.merging.atJoin j.site x.cfg = true

/-- If `H` holds, the state `s` keeps some sibling law of `sh` for some forking configurations
    (`SibAt`) for which `P` holds. -/
private def SibW (sh : ProcBodyShape scfg C) (H : Prop) (s : DState C σ)
    (P : SiblingLaw sh → (Nat → C) → Prop) : Prop :=
  H → ∃ (L : SiblingLaw sh) (O : Nat → C), SibAt L O s ∧ P L O

/-- `SibW` carries over to a state that keeps the law at the same forking configurations. -/
private theorem SibW.imp {H : Prop} {s t : DState C σ}
    {P P' : SiblingLaw sh → (Nat → C) → Prop} (h : SibW sh H s P)
    (hi : ∀ L O, SibAt L O s → P L O → SibAt L O t ∧ P' L O) : SibW sh H t P' :=
  fun hp => let ⟨L, O, h1, h2⟩ := h hp; ⟨L, O, hi L O h1 h2⟩

/-- `SibW` holds when its condition fails. -/
private theorem SibW.of_not {H : Prop} {s : DState C σ} {P : SiblingLaw sh → (Nat → C) → Prop}
    (h : ¬H) : SibW sh H s P :=
  fun hp => absurd hp h

/-- `SibEntry` holds of fewer joins. -/
private theorem SibEntry.sublist {L : SiblingLaw sh} {O : Nat → C} {js js' : List Join} {c : C}
    (h : SibEntry L O js c) (hs : js'.Sublist js) : SibEntry L O js' c :=
  ⟨h.1, fun j hj => h.2.1 j (hs.subset hj), List.Pairwise.sublist hs h.2.2⟩

/-- `SibEntry` holds at forking configurations that agree on the joins' forks. -/
private theorem SibEntry.congr {L : SiblingLaw sh} {O O' : Nat → C} {js : List Join} {c : C}
    (h : SibEntry L O js c) (hO : ∀ j ∈ js, O' j.fork = O j.fork) : SibEntry L O' js c :=
  ⟨h.1, fun j hj => hO j hj ▸ h.2.1 j hj, h.2.2⟩

/-- A path that keeps the law and is inside the branches of its innermost join is inside those
    of every join it is inside. -/
private theorem SibEntry.within {L : SiblingLaw sh} {O : Nat → C} {js : List Join} {c : C}
    (h : SibEntry L O js c) (hw : ∀ j ∈ js.head?, L.Within j.site c) :
    ∀ j ∈ js, L.Within j.site c := by
  intro j hj
  cases js with
  | nil => cases hj
  | cons j0 r =>
    have h0 : L.Within j0.site c := hw j0 (by simp)
    rcases List.mem_cons.1 hj with rfl | hj
    · exact h0
    · exact (List.pairwise_cons.1 h.2.2).1 j hj c h0

/-- A path with no open joins keeps the law if its configuration has the invariant. -/
private theorem sibEntry_nil {L : SiblingLaw sh} {O : Nat → C} {c : C} (h : L.Inv c) :
    SibEntry L O [] c :=
  ⟨h, fun _ h => (List.not_mem_nil h).elim, .nil⟩

/-- `SibAt` holds of a state with fewer paths on the worklist and waiting. -/
private theorem SibAt.mono {L : SiblingLaw sh} {O : Nat → C} {s t : DState C σ}
    (h : SibAt L O s) (hw : ∀ x ∈ t.work, x ∈ s.work)
    (hq : ∀ x ∈ t.waiting.toList.flatten, x ∈ s.waiting.toList.flatten) : SibAt L O t := by
  refine ⟨fun x hx => h.live x ?_, fun x hx => h.work x (hw x hx), fun x hx => h.wait x (hq x hx)⟩
  simp only [DState.live, List.mem_append] at hx ⊢
  exact hx.imp (hw x) (hq x)

/-- Adding a path that keeps the law and is inside the branches of its innermost join to the
    worklist keeps `SibAt`. -/
private theorem SibAt.push {L : SiblingLaw sh} {O : Nat → C} {s : DState C σ} {e : Entry C σ}
    (h : SibAt L O s) (he : SibEntry L O e.joins e.cfg)
    (hw : ∀ j ∈ e.joins.head?, L.Within j.site e.cfg) :
    SibAt L O { s with work := e :: s.work } := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, h.wait⟩
  · simp only [DState.live, List.mem_append, List.mem_cons] at hx
    rcases hx with (rfl | hx) | hx
    · exact he
    · exact h.live x (by simp [DState.live, hx])
    · exact h.live x (by simp [DState.live, hx])
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact hw
    · exact h.work x hx

/-- A path in the waiting table after adding `e` to one fork's paths was waiting, or is `e`. -/
private theorem mem_flatten_modify {s : DState C σ} {f : Nat} {e x : Entry C σ}
    (h : x ∈ (s.waiting.modify f (· ++ [e])).toList.flatten) :
    x ∈ s.waiting.toList.flatten ∨ x = e := by
  rw [Array.toList_modify] at h
  by_cases hi : f < s.waiting.toList.length
  · exact (mem_flatten_modify_append hi).1 h
  · rw [List.modify_eq_self (by omega)] at h
    exact .inl h

/-- A path in the waiting table after taking one fork's paths out was waiting. -/
private theorem mem_flatten_set {s : DState C σ} {f : Nat} {x : Entry C σ}
    (h : x ∈ (s.waiting.set! f []).toList.flatten) : x ∈ s.waiting.toList.flatten := by
  simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds] at h
  exact mem_flatten_of_mem_set_nil h

/-- A path that keeps the law, arriving at its innermost join `j`, waiting at a fork keeps
    `SibAt`. -/
private theorem SibAt.wait_add {L : SiblingLaw sh} {O : Nat → C} {s : DState C σ}
    {e : Entry C σ} {j : Join} (f k : Nat) (h : SibAt L O s) (he : SibEntry L O e.joins e.cfg)
    (hj : e.joins.head? = some j) (hat : sh.merging.atJoin j.site e.cfg = true) :
    SibAt L O { s with waiting := s.waiting.modify f (· ++ [e]), waitingCount := k } := by
  refine ⟨fun x hx => ?_, h.work, fun x hx => ?_⟩
  · simp only [DState.live, List.mem_append] at hx
    rcases hx with hx | hx
    · exact h.live x (by simp [DState.live, hx])
    · rcases mem_flatten_modify hx with hx | rfl
      · exact h.live x (by simp [DState.live, hx])
      · exact he
  · rcases mem_flatten_modify hx with hx | rfl
    · exact h.wait x hx
    · intro j' hj'
      rw [Option.mem_def, hj] at hj'
      cases hj'
      exact hat

/-- **Two paths waiting at one fork whose joins merge agree outside the join**, in a state that
    keeps a sibling law (`SibAt`). -/
private theorem SibAt.joinAgree {L : SiblingLaw sh} {O : Nat → C} {s : DState C σ} {f : Nat}
    {j : Join} {a b : Entry C σ} (h : SibAt L O s) (ha : a ∈ s.waiting[f]?.getD [])
    (hb : b ∈ s.waiting[f]?.getD []) (hm : MergeJoins j a b) : JoinAgree sh a b := by
  obtain ⟨ja, jb, r, hja, hjb, hjj, -⟩ := hm
  have hsite : ja.site = jb.site := by rw [hjj]
  have hfork : ja.fork = jb.fork := by rw [hjj]
  have hoa := (h.live a (mem_live_of_waiting ha)).2.1 ja (by simp [hja])
  have hob := (h.live b (mem_live_of_waiting hb)).2.1 jb (by simp [hjb])
  have hwa := h.wait a (mem_flatten_of_waiting ha) ja (by simp [hja])
  have hwb := h.wait b (mem_flatten_of_waiting hb) jb (by simp [hjb])
  rw [← hsite, ← hfork] at hob
  rw [← hsite] at hwb
  exact L.joinAgree hoa hob hwa hwb

/-- **Two paths waiting at one fork whose joins merge at `j` are both at `j`'s site**, in a state
    that keeps a sibling law (`SibAt`). -/
private theorem SibAt.atJoinBoth {L : SiblingLaw sh} {O : Nat → C} {s : DState C σ} {f : Nat}
    {j : Join} {a b : Entry C σ} (h : SibAt L O s) (ha : a ∈ s.waiting[f]?.getD [])
    (hb : b ∈ s.waiting[f]?.getD []) (hm : MergeJoins j a b) : AtJoinBoth sh j a b := by
  obtain ⟨ja, jb, r, hja, hjb, hjj, -, -, hj⟩ := hm
  have hsite : ja.site = jb.site := by rw [hjj]
  have hwa := h.wait a (mem_flatten_of_waiting ha) ja (by simp [hja])
  have hwb := h.wait b (mem_flatten_of_waiting hb) jb (by simp [hjb])
  rcases hj with rfl | rfl
  · exact ⟨hwa, by rw [hsite]; exact hwb⟩
  · exact ⟨by rw [← hsite]; exact hwa, hwb⟩

/-- Folding a placement that keeps `SibAt` over paths that keep the law keeps `SibAt`. -/
private theorem foldl_sib {L : SiblingLaw sh} {O : Nat → C}
    {gf : DState C σ → Entry C σ → DState C σ}
    (hg : ∀ t e, SibAt L O t → SibEntry L O e.joins e.cfg → SibAt L O (gf t e)) :
    ∀ (ps : List (Entry C σ)) (s : DState C σ), SibAt L O s →
      (∀ p ∈ ps, SibEntry L O p.joins p.cfg) → SibAt L O (ps.foldl gf s)
  | [], _, h, _ => h
  | p :: ps, s, h, hp =>
    foldl_sib hg ps _ (hg s p h (hp p (by simp))) (fun q hq => hp q (by simp [hq]))

/-- The merged path continues at the then-branch's configuration with an environment put at the
    join. -/
private theorem mergeBranches_cfg {sh : ProcBodyShape scfg C} {j : Join} {n : Nat}
    {a b m : Entry C σ} {d u n' : Nat} (h : mergeBranches sh j n a b = some (m, d, u, n')) :
    ∃ env, m.cfg = sh.merging.setJoinEnv a.cfg env := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hc, -⟩ := mergeBranches_eq h
  exact ⟨_, hc⟩

/-- Merging the paths `a` and `b` waiting at fork `f` keeps `SibAt` for the state the merge
    reaches, and the merged path keeps the law. -/
private theorem SibAt.merge {R : Run scfg C σ} {L : SiblingLaw R.sh} {O : Nat → C}
    {s : DState C σ} {f : Nat} {jp : Join} {a b m : Entry C σ} {d u n' : Nat}
    (h : SibAt L O s) (ha : a ∈ s.waiting[f]?.getD [])
    (hmb : mergeBranches R.sh jp s.next a b = some (m, d, u, n')) :
    SibAt L O (joinedState s f jp a b m u n') ∧
      SibEntry L O (joinedEntry R s jp a b m).joins (joinedEntry R s jp a b m).cfg := by
  obtain ⟨env, hc⟩ := mergeBranches_cfg hmb
  have hE := h.live a (mem_live_of_waiting ha)
  refine ⟨h.mono (fun _ hx => hx) (fun _ hx => mem_flatten_set hx), ?_⟩
  show SibEntry L O m.joins m.cfg
  rw [mergeBranches_joins hmb, hc]
  exact ⟨L.inv_set _ _ hE.1, fun j hj => L.set _ _ _ _ (hE.2.1 j (List.mem_of_mem_drop hj)),
    List.Pairwise.sublist (List.drop_sublist _ _) hE.2.2⟩

/-- Placing a path that keeps the law keeps `SibAt`, and so does letting a fork's paths
    continue, merged or not. -/
private theorem loopKeeps_sib (R : Run scfg C σ) (L : SiblingLaw R.sh) (O : Nat → C) :
    LoopKeeps R (fun s e t => SibAt L O s → SibEntry L O e.joins e.cfg → SibAt L O t)
      (fun s t => SibAt L O s → SibAt L O t) where
  push _ e hn h he :=
    h.push he fun j hj => L.within j.site e.cfg he.1 (hn j hj).1 (hn j hj).2
  pushNoJoins _ _ h he := h.push (sibEntry_nil he.1) fun _ h => by simp at h
  wait s _ j _ _ hj hat hJn h he :=
    hJn (h.wait_add j.fork (s.waitingCount + 1) he (by simp [hj]) hat)
  pass _ e _ js _ _ hj _ _ hJn hP h he :=
    hP (hJn (h.mono (fun _ hx => hx) (fun _ hx => hx)))
      (he.sublist (by rw [hj]; exact List.sublist_cons_self _ _))
  stay _ h := h
  release s _ _ _ _ hP h :=
    foldl_sib (fun t e ht he => hP t { e with joins := e.joins.drop 1 } ht
        (he.sublist (List.drop_sublist _ _))) _ _
      (h.mono (fun _ hx => hx) (fun _ hx => mem_flatten_set hx))
      (fun p hp => h.live p (mem_live_of_waiting hp))
  merge s f _ _ a _ _ _ _ _ _ hab _ _ _ hmb hP h :=
    let hm := h.merge (f := f) (by rcases hab with h' | h' <;> simp [h']) hmb
    hP _ _ hm.1 hm.2

/-- Letting the paths waiting at a fork continue, merged or not, keeps `SibAt`. -/
private theorem joinBranchesF_sib {R : Run scfg C σ} {L : SiblingLaw R.sh} {O : Nat → C}
    (n : Nat) (s : DState C σ) (f : Nat) (h : SibAt L O s) :
    SibAt L O (joinBranchesF R n s f) :=
  joinBranchesF_keeps (loopKeeps_sib R L O) n s f h

/-- Placing a path that keeps the law keeps `SibAt`. -/
private theorem placeF_sib {R : Run scfg C σ} {L : SiblingLaw R.sh} {O : Nat → C}
    (n : Nat) (s : DState C σ) (e : Entry C σ) (h : SibAt L O s)
    (he : SibEntry L O e.joins e.cfg) : SibAt L O (placeF R n s e) :=
  placeF_keeps (loopKeeps_sib R L O) n s e h he

/-- Counting down the forks of a list of joins, one by one, letting their waiting paths
    continue, keeps `SibAt`. -/
private theorem foldl_join_sib {R : Run scfg C σ} {L : SiblingLaw R.sh} {O : Nat → C}
    (m : Nat) : ∀ (js : List Join) (s : DState C σ), SibAt L O s →
      SibAt L O (js.foldl (fun s j => joinBranchesF R m
        { s with inBranches := s.inBranches.modify j.fork (· - 1) } j.fork) s)
  | [], _, h => h
  | j :: js, s, h => by
    rw [List.foldl_cons]
    exact foldl_join_sib m js _
      (joinBranchesF_sib m _ j.fork (h.mono (fun _ hx => hx) (fun _ hx => hx)))

/-- Ending a path keeps `SibAt`. -/
private theorem endPath_sib {R : Run scfg C σ} {L : SiblingLaw R.sh} {O : Nat → C}
    (s : DState C σ) (e : Entry C σ) (status : NodeStatus) (h : SibAt L O s) :
    SibAt L O (endPath R s e status) := by
  unfold endPath
  exact foldl_join_sib _ _ _ (h.mono (fun _ hx => hx) (fun _ hx => hx))

/-- Placing an outcome of a step, which keeps the law with the joins `joins` if it continues,
    keeps `SibAt`. -/
private theorem placeOutcome_sib {R : Run scfg C σ} {L : SiblingLaw R.sh} {O : Nat → C}
    (s : DState C σ) (e : Entry C σ) (b : Nat) (joins : List Join) (o : Out C)
    (st : PathState) (i : Nat) (client : σ) (regions : List OpenRegion) (h : SibAt L O s)
    (ho : ∀ c', o = .ok c' → SibEntry L O joins c') :
    SibAt L O (placeOutcome R s e b joins o st i client regions) := by
  unfold placeOutcome
  cases o with
  | ok c' =>
    dsimp only
    split
    · exact endPath_sib _ _ _ h
    · exact placeF_sib _ _ _ h (ho c' rfl)
  | stop r => exact endPath_sib _ _ _ h

/-- Placing a target of a step, which keeps the law with its joins if it continues, keeps
    `SibAt`. -/
private theorem placeTarget_sib {R : Run scfg C σ} {L : SiblingLaw R.sh} {O : Nat → C}
    (e : Entry C σ) (b : Nat) (outs : Outcomes C) (mkJoin : Bool → List Join) (rid : Nat)
    (t : Out C × PathState × Nat × Bool) (u : DState C σ) (h : SibAt L O u)
    (ht : ∀ c', t.1 = .ok c' → SibEntry L O (mkJoin t.2.2.2) c') :
    SibAt L O (placeTarget R e b outs mkJoin rid t u) := by
  obtain ⟨o, st, i, side⟩ := t
  have key : ∀ X' client regions,
      SibAt L O (placeOutcome R { u with obls := X' } e b (mkJoin side) o st i client regions) :=
    fun _ _ _ => placeOutcome_sib _ _ _ _ _ _ _ _ _
      (h.mono (fun _ hx => hx) (fun _ hx => hx)) ht
  unfold placeTarget
  dsimp only
  split
  · split
    · exact key _ _ _
    · exact key _ _ _
  · split
    · exact key _ _ _
    · exact key _ _ _

/-- Placing a step's targets, each of which keeps the law with its joins if it continues, keeps
    `SibAt`. -/
private theorem foldr_sib {R : Run scfg C σ} {L : SiblingLaw R.sh} {O : Nat → C}
    (e : Entry C σ) (b : Nat) (outs : Outcomes C) (mkJoin : Bool → List Join) (rid : Nat) :
    ∀ (T : List (Out C × PathState × Nat × Bool)) (u : DState C σ), SibAt L O u →
      (∀ t ∈ T, ∀ c', t.1 = .ok c' → SibEntry L O (mkJoin t.2.2.2) c') →
      SibAt L O (T.foldr (placeTarget R e b outs mkJoin rid) u)
  | [], _, h, _ => h
  | t :: T, u, h, ht => by
    rw [List.foldr_cons]
    exact placeTarget_sib e b outs mkJoin rid t _
      (foldr_sib e b outs mkJoin rid T u h fun t' h' => ht t' (List.mem_cons_of_mem _ h'))
      (ht t List.mem_cons_self)

/-- A continuing outcome of a step from a path that keeps the law, inside the branches of its
    innermost join, keeps the law with the path's joins. -/
private theorem step_sibEntry {L : SiblingLaw sh} {O : Nat → C} {e : Entry C σ} {fuel : Nat}
    {st : PathState} (hE : SibEntry L O e.joins e.cfg)
    (hW : ∀ j ∈ e.joins.head?, L.Within j.site e.cfg) :
    ∀ x ∈ sh.step fuel e.cfg scfg st, ∀ c', x.1 = .ok c' → SibEntry L O e.joins c' :=
  fun x hx c' hc => ⟨L.inv_step fuel e.cfg st hE.1 x hx c' hc,
    fun j hj => L.step j.site _ fuel e.cfg st hE.1 (hE.2.1 j hj) (hE.within hW j hj) x hx c' hc,
    hE.2.2⟩

/-- **Opening a join keeps the law**: from a state that keeps it at `O`, for a path that keeps it
    and is inside the branches of its innermost join, whose joins name forks in the tables, the
    state after `openJoin` keeps it at forking configurations `O'` that agree with `O` on those
    forks and give the path's configuration at a new fork, and every continuing outcome of the
    step keeps it with the joins `openJoin` gives its side. -/
private theorem openJoin_sib {L : SiblingLaw sh} {O : Nat → C} (s : DState C σ) (e : Entry C σ)
    (fuel : Nat) (st : PathState) (hs : s.WF) (he : ∀ j ∈ e.joins, j.fork < s.waiting.size)
    (h : SibAt L O s) (hE : SibEntry L O e.joins e.cfg)
    (hW : ∀ j ∈ e.joins.head?, L.Within j.site e.cfg) :
    ∃ O' : Nat → C, SibAt L O' (openJoin sh s e (sh.step fuel e.cfg scfg st)).1 ∧
      ∀ x ∈ sh.step fuel e.cfg scfg st, ∀ c', x.1 = .ok c' → ∀ side,
        SibEntry L O' ((openJoin sh s e (sh.step fuel e.cfg scfg st)).2 side) c' := by
  have hsame := step_sibEntry (fuel := fuel) (st := st) hE hW
  unfold openJoin
  dsimp only
  split
  · exact ⟨O, h.mono (fun _ hx => hx) (fun _ hx => hx), fun x hx c' hc _ => hsame x hx c' hc⟩
  · split
    · rename_i site _ hsite
      let f := (e.joins.foldl
        (fun l j => l.modify j.fork (· + ((sh.step fuel e.cfg scfg st).length - 1)))
        s.inBranches).size
      have hf : f = s.waiting.size := by
        simp only [f, size_foldl_modify]; exact hs.1.symm
      let O' : Nat → C := fun k => if k = f then e.cfg else O k
      have hO : ∀ x ∈ s.live, ∀ j ∈ x.joins, O' j.fork = O j.fork := by
        intro x hx j hj
        have := hs.2 x hx j hj
        have hne : j.fork ≠ f := by omega
        simp [O', hne]
      have hOe : ∀ j ∈ e.joins, O' j.fork = O j.fork := by
        intro j hj
        have := he j hj
        have hne : j.fork ≠ f := by omega
        simp [O', hne]
      refine ⟨O', ⟨fun x hx => ?_, fun x hx => h.work x hx, fun x hx => h.wait x ?_⟩,
        fun x hx c' hc side => ?_⟩
      · have hx' : x ∈ s.live := by simpa [DState.live] using hx
        exact (h.live x hx').congr (hO x hx')
      · simpa using hx
      · have h0 := (hsame x hx c' hc).congr (O' := O') hOe
        refine ⟨h0.1, fun j hj => ?_, List.pairwise_cons.2 ⟨fun j' hj' c'' hw => ?_, h0.2.2⟩⟩
        · rcases List.mem_cons.1 hj with rfl | hj
          · have hf' : O' f = e.cfg := by simp [O']
            show L.Out site (O' f) c'
            rw [hf']
            exact L.fork _ site fuel e.cfg st hE.1 hsite x hx c' hc
          · exact h0.2.1 j hj
        · cases hjs : e.joins with
          | nil => rw [hjs] at hj'; cases hj'
          | cons j0 r =>
            rw [hjs] at hj' hsite
            have hn := L.nest j0.site site e.cfg hE.1 (hW j0 (by simp [hjs])) hsite c'' hw
            rcases List.mem_cons.1 hj' with rfl | hj'
            · exact hn
            · have hp := hE.2.2
              rw [hjs] at hp
              exact (List.pairwise_cons.1 hp).1 j' hj' c'' hn
    · exact ⟨O, h.mono (fun _ hx => hx) (fun _ hx => hx), fun x hx c' hc _ => hsame x hx c' hc⟩
    · exact ⟨O, h.mono (fun _ hx => hx) (fun _ hx => hx), fun x hx c' hc _ => hsame x hx c' hc⟩

/-- Opening a join for a path that keeps the law and is inside the branches of its innermost
    join, whose joins name forks in the tables, keeps `SibW`, and every continuing outcome of the
    step keeps the law with the joins `openJoin` gives its side (`openJoin_sib`). -/
private theorem sibW_openJoin {H : Prop} (s : DState C σ) (e : Entry C σ) (fuel : Nat)
    (st : PathState) (hs : s.WF) (he : ∀ j ∈ e.joins, j.fork < s.waiting.size)
    (h : SibW sh H s fun L O =>
      SibEntry L O e.joins e.cfg ∧ ∀ j ∈ e.joins.head?, L.Within j.site e.cfg) :
    SibW sh H (openJoin sh s e (sh.step fuel e.cfg scfg st)).1 fun L O =>
      ∀ x ∈ sh.step fuel e.cfg scfg st, ∀ c', x.1 = .ok c' → ∀ side,
        SibEntry L O ((openJoin sh s e (sh.step fuel e.cfg scfg st)).2 side) c' :=
  fun hp =>
    let ⟨L, _, h1, h2, h3⟩ := h hp
    let ⟨O', h'⟩ := openJoin_sib s e fuel st hs he h1 h2 h3
    ⟨L, O', h'⟩

/-- Advancing a path that keeps the law and is inside the branches of its innermost join, whose
    joins name forks in the tables, keeps `SibAt` at some forking configurations. -/
private theorem stepPath_sib {R : Run scfg C σ} {L : SiblingLaw R.sh} {O : Nat → C}
    (s : DState C σ) (e : Entry C σ) (hs : s.WF) (he : ∀ j ∈ e.joins, j.fork < s.waiting.size)
    (h : SibAt L O s) (hE : SibEntry L O e.joins e.cfg)
    (hW : ∀ j ∈ e.joins.head?, L.Within j.site e.cfg) :
    ∃ O' : Nat → C, SibAt L O' (stepPath R s e) := by
  unfold stepPath
  split
  · exact ⟨O, endPath_sib _ _ _ h⟩
  · split
    · exact ⟨O, endPath_sib _ _ _ h⟩
    · rename_i b _
      dsimp only
      split
      · exact ⟨O, endPath_sib _ _ _ h⟩
      · obtain ⟨O', h1, h2⟩ := openJoin_sib (sh := R.sh) (recordStep R s e
          (R.sh.step (b + 1) e.cfg scfg (stepInput R.sh e.cfg e.st s.next))) e (b + 1)
          (stepInput R.sh e.cfg e.st s.next) hs he
          (h.mono (fun _ hx => hx) (fun _ hx => hx)) hE hW
        refine ⟨O', foldr_sib _ _ _ _ _ _ _ (h1.mono (fun _ hx => hx) (fun _ hx => hx))
          fun t ht c' hc => h2 _ (placeInTree_outs _ e _ t ht) c' hc _⟩

/-- Putting every waiting path back on the worklist with no open joins keeps `SibAt`. -/
private theorem releaseWaiting_sib {L : SiblingLaw sh} {O : Nat → C} (s : DState C σ)
    (h : SibAt L O s) : SibAt L O (releaseWaiting s) := by
  have hnil : ∀ l : List (List (Entry C σ)),
      (l.map fun _ => ([] : List (Entry C σ))).flatten = [] := by
    intro l; induction l <;> simp_all
  have hfold : ∀ (ps : List (Entry C σ)) (t : DState C σ), SibAt L O t →
      (∀ p ∈ ps, L.Inv p.cfg) →
      SibAt L O (ps.foldl (fun s p => { s with work := { p with joins := [] } :: s.work }) t) := by
    intro ps
    induction ps with
    | nil => intro t ht _; exact ht
    | cons p ps ih =>
      intro t ht hp
      exact ih _ (ht.push (sibEntry_nil (hp p (by simp))) fun _ h => by simp at h)
        (fun q hq => hp q (by simp [hq]))
  unfold releaseWaiting
  refine hfold _ _ (h.mono (fun _ hx => hx) (fun x hx => ?_)) (fun p hp => (h.live p ?_).1)
  · simp [hnil] at hx
  · simp [DState.live, hp]

/-- The start of a run with no open joins keeps the law if its configuration has the
    invariant. -/
private theorem sibAt_start {L : SiblingLaw sh} {O : Nat → C} (start : Entry C σ)
    (hj : start.joins = []) (h : L.Inv start.cfg) :
    SibAt L O ({ work := [{ start with node := 0 }],
                 nodes := #[{ parent := none, cond := none }],
                 next := start.st.next } : DState C σ) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => by simp at hx⟩
  · simp only [DState.live, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx
    · rw [show ({ start with node := 0 } : Entry C σ).joins = [] from hj]; exact sibEntry_nil h
    · simp at hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    intro j hj'
    simp [hj] at hj'

/-- Taking the first path `e` off the worklist of a state with `SibW`: the rest keeps the law,
    and `e` keeps it and is inside the branches of its innermost join. -/
private theorem SibW.pop {H : Prop} {s : DState C σ} {e : Entry C σ}
    {rest : List (Entry C σ)} (hwork : s.work = e :: rest) (h : SibW sh H s fun _ _ => True) :
    SibW sh H { s with work := rest } fun L O =>
      SibEntry L O e.joins e.cfg ∧ ∀ j ∈ e.joins.head?, L.Within j.site e.cfg :=
  h.imp fun _ _ h1 _ => ⟨h1.mono (fun x hx => by rw [hwork]; exact List.mem_cons_of_mem _ hx)
    (fun _ hx => hx), h1.live e (by simp [DState.live, hwork]), h1.work e (by simp [hwork])⟩

/-- Advancing a path `e` that keeps the law and is inside the branches of its innermost join,
    whose joins name forks in the tables, keeps `SibW`. -/
private theorem SibW.stepPath {H : Prop} {R : Run scfg C σ} {s : DState C σ} {e : Entry C σ}
    (hs : s.WF) (he : ∀ j ∈ e.joins, j.fork < s.waiting.size)
    (h : SibW R.sh H s fun L O =>
      SibEntry L O e.joins e.cfg ∧ ∀ j ∈ e.joins.head?, L.Within j.site e.cfg) :
    SibW R.sh H (stepPath R s e) fun _ _ => True :=
  fun hp =>
    let ⟨L, _, h1, h2, h3⟩ := h hp
    let ⟨O', h'⟩ := stepPath_sib s e hs he h1 h2 h3
    ⟨L, O', h', trivial⟩

/-- Putting every waiting path back on the worklist keeps `SibW`. -/
private theorem SibW.releaseWaiting {H : Prop} {s : DState C σ}
    (h : SibW sh H s fun _ _ => True) : SibW sh H (releaseWaiting s) fun _ _ => True :=
  h.imp fun _ _ h1 _ => ⟨releaseWaiting_sib s h1, trivial⟩

/-- The start of a run with no open joins has `SibW` if, when `H` holds, its
    configuration has the invariant of a sibling law (`SiblingKeeps`). -/
private theorem SibW.start {H : Prop} (start : Entry C σ) (hj : start.joins = [])
    (hsib : H → SiblingKeeps sh start.cfg) :
    SibW sh H ({ work := [{ start with node := 0 }],
                 nodes := #[{ parent := none, cond := none }],
                 next := start.st.next } : DState C σ) fun _ _ => True :=
  fun hp => let ⟨L, hL⟩ := hsib hp; ⟨L, fun _ => start.cfg, sibAt_start start hj hL, trivial⟩

end Run

end

end Core.SymExec
