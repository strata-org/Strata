/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.RefSim
public import Strata.Languages.Core.PathExplorer.RefSimStart
public import Strata.DL.Imperative.CFGSemantics
import all Strata.DL.Imperative.Interpreter
import all Strata.DL.Imperative.InterpreterCFG
import all Strata.Languages.Core.SymExec
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.SymExecProps
import all Strata.Languages.Core.PathExplorerFresh
import all Strata.Languages.Core.PathExplorerProps
import all Strata.Languages.Core.PathExplorerComplete
import all Strata.Languages.Core.PathExplorer.RefSimCmd
import all Strata.Languages.Core.PathExplorer.RefSimStart
import all Strata.Languages.Core.PathExplorer.RefSimStructured
import Strata.DL.Imperative.CmdSemanticsProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps

/-! # The path explorer's step simulation for CFG bodies

The generic theorem `RefSim.failure_matched` (`PathExplorer/RefSim`) makes every failing check
of a tracked reference run match an obligation of a complete run of the path explorer
(`--vcgen symexec`) that never merges, given a sound step simulation (`RefSim.Sound`).

This file gives its instance for CFG bodies: `cfgRefSim` simulates Core's reference semantics
for CFGs (`StepCFGE` with `EvalCommandE`) by the explorer's CFG steps (`cfgShape`), and
`cfgRefSim_sound` proves it sound under a factory meeting `ExplorerFactoryOK`. A call stops the
explorer's path, so a complete run reaches none. Public: the instance and its soundness, with the
definitions they mention (`ICFGConfig.absV`, `BlockCfgOK`, `CFGNextOK`, `CFGAssumeFails`); the
other lemmas are private (`import all` reaches them).

* `ICFGConfig.absV`: the reference configuration an explorer CFG configuration stands for.
* `cfg_step_tracks_input`: one reference step is matched by an outcome of the explorer's step
  from its step input, or the path stops, or the next command is an `assume` or an `assert`
  whose condition is not true. A command goes through `cmd_tracks`; a conditional jump resolves its
  guard as
  `resolveGuard` does (`condGoto_mem`), through `resolveGuard_tracks`; a nondeterministic jump
  branches on a fresh Boolean symbol, which the model sets to the reference's choice
  (`nondet_tracks`, through `forkBranch_tracks`).
* `cfgRefSim`, `cfgRefSim_sound`: the instance and its soundness.
* `cfg_start_tracks`, `cfg_proc_linkW`: the tracking property of the explorer's start of a CFG
  procedure, and a failing check of a reference run from the wrapped CFG's entry configuration
  has a matching obligation, by `RefSim.failure_matched`. `PathExplorer/RefSemWellTypedCFG`
  states the link publicly for the merge policy `never` (`cfg_proc_failure_matched`), and
  `PathExplorer/RefSimMergeCoverCFG` under any merge policy
  (`cfg_proc_failure_matched_anyPolicy`).

The proofs reuse private lemmas of the structured instance through `import all` of
`RefSimStructured` and `RefSimStart` (`procStartState_below`, `procStart_typesOK`):
statements about steps of those proofs, kept private there.
-/

namespace Core.SymExec

open Imperative Lambda

public section

/-- The configuration of the reference CFG semantics an explorer CFG configuration stands for
    under `M` and `V`: the same CFG, label, commands and transfer, with the environment under
    `IEnv.absV`. -/
@[expose] def ICFGConfig.absV {c : ExploreCfg} (M : ModeledFactory CoreLParams)
    (V : ValStore CoreLParams) : BlockConfig c → CFGConfig String Command Expression :=
  letI := symLang c
  fun
  | .atBlock g l e => .atBlock g l (IEnv.absV M V e)
  | .inBlock g l cs tr e => .inBlock g l cs tr (IEnv.absV M V e)
  | .terminal e => .terminal (IEnv.absV M V e)

/-- What the model `V` keeps along a CFG configuration, at the counter `n`: its environment's
    store is tracked (`StoreOK`), with `M`'s factory. -/
@[expose] def BlockCfgOK {c : ExploreCfg} (M : ModeledFactory CoreLParams)
    (V : ValStore CoreLParams) (n : Nat) (k : BlockConfig c) : Prop :=
  letI := symLang c
  StoreOK M c.pre n V k.env.store.get ∧ k.env.factory = M.factory

/-- What the explorer needs of the next step of a reference CFG configuration: the next
    command's text (`CommandOK`), or, at the end of a block, a conditional jump's guard without
    symbols, typed and annotated at the store's values (`ExprOK`). -/
@[expose] def CFGNextOK (pre : String) (M : ModeledFactory CoreLParams) :
    CFGConfig String Command Expression → Prop
  | .inBlock _ _ (cmd :: _) _ ρ => CommandOK pre M ρ.store cmd
  | .inBlock _ _ [] (.condGoto p _ _ _) ρ => exprNoSym pre p = true ∧ ExprOK M ρ.store p
  | _ => True

/-- The next command of a reference CFG configuration is an `assume` or an `assert` whose
    condition does not evaluate to `true` under `M` in its store: the escape case of the
    simulation. -/
@[expose] def CFGAssumeFails (M : ModeledFactory CoreLParams) :
    CFGConfig String Command Expression → Prop
  | .inBlock _ _ (.cmd (.assume _ e _) :: _) _ ρ
  | .inBlock _ _ (.cmd (.assert _ e _) :: _) _ ρ =>
    e.denoteEval M ρ.store ≠ some (SemValue.ofBool M.model.tcInterp true)
  | _ => False

/-- The step simulation of Core's reference semantics for CFGs (`StepCFGE` with
    `EvalCommandE π`) by the path explorer on the CFG body `G` (`cfgShape`). -/
@[expose] def cfgRefSim (c : ExploreCfg) (M : ModeledFactory CoreLParams)
    (π : String → Option Procedure) (G : Core.DetCFG) :
    RefSim c (cfgShape c G) M (CFGConfig String Command Expression)
      (StepCFGE Expression (EvalCommandE π)) where
  absV := ICFGConfig.absV M
  refStore r := r.getEnv.store
  Inv := BlockCfgOK M
  Below := BlockCfgBelow c
  NextOK := CFGNextOK c.pre M
  AssumeFails := CFGAssumeFails M

/-- The CFG instance's reference configuration is `ICFGConfig.absV`. -/
private theorem cfgRefSim_absV (c : ExploreCfg) (M : ModeledFactory CoreLParams)
    (π : String → Option Procedure) (G : Core.DetCFG) :
    (cfgRefSim c M π G).absV = ICFGConfig.absV M := rfl

/-! ## Outcomes of a CFG step -/

/-- The explorer's step of a CFG body is `stepInterpCFG` with the explorer's command stepper. -/
private theorem cfgShape_step (c : ExploreCfg) (G : Core.DetCFG) (fuel : Nat) (k : BlockConfig c) :
    (cfgShape c G).step fuel k =
      @stepInterpCFG Expression String Command ForkM _ _ (symLang c) _ (forkEffects c) _ _ _
        (@StepCmdM.toStore Expression (symLang c) Command ForkM _ (symStepCmd c)) fuel k := rfl

/-- The CFG step of a conditional jump resolves its guard as `resolveGuard` resolves a
    deterministic guard: an outcome of `resolveGuard` taking `b` is one of the step going to the
    label for `b`, and a stop of `resolveGuard` is one of the step. -/
private theorem condGoto_mem {c : ExploreCfg} (G : Core.DetCFG) (fuel : Nat) (g : Core.DetCFG)
    (l : String) (p : Expression.Expr) (lt lf : String) (md : MetaData Expression)
    (ρ : @IEnv Expression (symLang c)) (st : PathState) {o : Out Bool × PathState}
    (ho : o ∈ @resolveGuard Expression ForkM _ _ (symLang c) _ (forkEffects c) _ _ fuel ρ (.det p)
      c st) :
    (∀ b, o.1 = .ok b →
      (.ok (@ICFGConfig.atBlock _ _ _ (symLang c) g (if b then lt else lf) ρ), o.2) ∈
        (cfgShape c G).step fuel
          (@ICFGConfig.inBlock _ _ _ (symLang c) g l [] (.condGoto p lt lf md) ρ) c st) ∧
    (∀ r, o.1 = .stop r →
      (.stop r, o.2) ∈ (cfgShape c G).step fuel
        (@ICFGConfig.inBlock _ _ _ (symLang c) g l [] (.condGoto p lt lf md) ρ) c st) := by
  letI := symLang c
  letI := forkEffects c
  simp only [resolveGuard, InterpMeter.evalE_unmetered] at ho
  rw [cfgShape_step]
  simp only [stepInterpCFG, InterpMeter.evalE_unmetered]
  generalize InterpLang.boundedEval (P := Expression) fuel ρ.factory ρ.store.get p = r at ho ⊢
  cases r with
  | none =>
    obtain rfl := List.mem_singleton.1 ho
    exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; exact List.mem_singleton_self _)⟩
  | some v =>
    dsimp only at ho ⊢
    cases hl : InterpLang.boolLit? (P := Expression) v with
    | some bb =>
      cases bb <;> simp only [hl] at ho ⊢ <;> obtain rfl := List.mem_singleton.1 ho <;>
        exact ⟨fun b h => (by cases h; exact List.mem_singleton_self _), fun _ h => (by cases h)⟩
    | none =>
      simp only [hl] at ho ⊢
      obtain ⟨o1, o2⟩ := o
      refine ⟨fun b h => ?_, fun r h => ?_⟩
      · simp only at h
        subst h
        exact mem_bind_ok ho (List.mem_singleton_self _)
      · simp only at h
        subst h
        exact mem_bind_stop ho

/-- A tracked store (`StoreOK`) at a counter `n ≤ k` stays tracked at `k + 1` under the model
    extended at the `k`-th symbol by a value of `M`: no stored term mentions the symbol, and the
    type map gains the symbol at its value's sort. -/
private theorem storeOK_extendV {M : ModeledFactory CoreLParams} {pre : String} {n k : Nat}
    {name : String} {σ : RStore Expression} {V : ValStore CoreLParams} {v : SemValue}
    (hσ : StoreOK M pre n V σ) (hk : n ≤ k) :
    StoreOK M pre (k + 1) (extendV V (symIdent pre k name) v) σ := by
  have hagree := extendV_agree (V := V) (v := v) (name := name) (pre := pre) hk
  obtain ⟨hb, hd, ⟨hEnvWF, hΓ⟩, hag⟩ := hσ
  have hs_sym : isSymName pre (symIdent pre k name) = true := isSymName_symIdent pre k name
  have hσs : σ (symIdent pre k name) = none := by
    cases h : σ (symIdent pre k name) with
    | none => rfl
    | some u => have := (hb (symIdent pre k name) u h).1; rw [hs_sym] at this; cases this
  have hfresh : ∀ y u, σ y = some u → symIdent pre k name ∉ LExpr.LExpr.getVars u :=
    fun y u hy hsu => not_symBelow_symIdent hk (symBelow_of_getVars (hb y u hy).2 hsu)
  refine ⟨hb.mono (by omega), (storeDenotesV_agree hb hagree).2 hd,
    ⟨stepWF_insertTy hEnvWF (symIdent pre k name) v.sort.toMonoTy hσs hfresh, fun y w hy => ?_⟩,
    hag⟩
  show Map.find? (hEnvWF.typed.tyMap.insert (symIdent pre k name) v.sort.toMonoTy) y = _
  by_cases hys : y = symIdent pre k name
  · subst hys
    simp only [mixStore, hs_sym, ↓reduceIte, extendV, Option.some.injEq] at hy
    subst hy
    exact Map.find?_insert_self ..
  · rw [Map.find?_insert_ne _ _ _ _ hys]
    apply hΓ y w
    unfold mixStore at hy ⊢
    split
    · rename_i hyp
      simpa [extendV, hys, hyp] using hy
    · rename_i hyp
      simp only [hyp, Bool.false_eq_true, ↓reduceIte] at hy
      rw [← absStoreV_agree (M := M) hb hagree]
      exact hy

/-- **A nondeterministic jump.** From a CFG configuration at the end of a block that jumps
    nondeterministically, tracked under `V` at the path's counter, with the path condition,
    definitions and recorded types true under `V`: for each Boolean `b`, some outcome of the
    explorer's step continues at the jump's label for `b` with the environment unchanged, under
    `V` extended at the fresh Boolean symbol the jump draws by `b`, with no new obligation. -/
private theorem nondet_tracks {c : ExploreCfg} {M : ModeledFactory CoreLParams}
    {π : String → Option Procedure} (G : Core.DetCFG) (fuel : Nat) (g : Core.DetCFG)
    (l lt lf : String) (md : MetaData Expression) (ρ : @IEnv Expression (symLang c))
    (st : PathState) (V : ValStore CoreLParams) (b : Bool)
    (hok : BlockCfgOK M V st.next
      (@ICFGConfig.inBlock _ _ _ (symLang c) g l [] (.nondetGoto lt lf md) ρ))
    (hV : VBelow M c.pre st.next V) (hpc : PCTrue M V st.pc) (hdefs : DefsTrue M V st.defs)
    (hwf : PathWF V st) (hb : PathBelow c.pre st.next st)
    (htok : TypesOK st (absStoreV M V
      (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) ρ)))) :
    (cfgRefSim c M π G).StepConcl fuel
      (@ICFGConfig.inBlock _ _ _ (symLang c) g l [] (.nondetGoto lt lf md) ρ) st V []
      (.atBlock g (if b then lt else lf) (IEnv.absV M V ρ)) := by
  letI := symLang c
  letI := forkEffects c
  let s := symIdent c.pre st.next ""
  let v := SemValue.ofBool M.model.tcInterp b
  let V' := extendV V s v
  let st1 : PathState :=
    { st with next := st.next + 1, choices := .sym (mkSym c.pre st.next .bool "") :: st.choices }
  have hagree : ∀ y, SymBelow c.pre st.next y → V' y = V y :=
    extendV_agree (V := V) (v := v) (name := "") (pre := c.pre) (Nat.le_refl st.next)
  obtain ⟨hpc', hdefs', hwf'⟩ := path_agree hb hV hagree hpc hdefs hwf
  have hx : (mkSym c.pre st.next .bool "").denoteEval M V' = some v := by
    rw [mkSym_eq]
    exact LExpr.denoteEval_fvar (T := CoreLParams) (by simp [V', extendV, s]) rfl
  have hxs : SortedIn V' (mkSym c.pre st.next .bool "") := by
    rw [mkSym_eq]
    intro y ty hy
    simp only [LExpr.freeVars_read_identifier, List.mem_singleton, Prod.mk.injEq] at hy
    obtain ⟨rfl, rfl⟩ := hy
    exact ⟨.bool, v, rfl, by simp [V', extendV, s], rfl⟩
  have hrw : (st1.memo.rewrite (mkSym c.pre st.next .bool "")).denoteEval M V' = some v :=
    (denoteEval_rewrite (st := st) hb.memo hdefs' hwf' (by rw [mkSym_eq]; trivial)).trans hx
  obtain ⟨o, ho, ho1, hpco, hsh⟩ := forkBranch_tracks c ρ.factory ρ.store.get
    (mkSym c.pre st.next .bool "") c st1 b hpc' hrw
  have hrs : SortedIn V' (st1.memo.rewrite (mkSym c.pre st.next .bool "")) :=
    Replaced.sortedIn hwf'.1 (Memo.rewrite_replaced hb.memo _) hxs
  have hmem : (.ok (.atBlock g (if b then lt else lf) ρ), o.2) ∈
      (cfgShape c G).step fuel (.inBlock g l [] (.nondetGoto lt lf md) ρ) c st := by
    rw [cfgShape_step]
    simp only [stepInterpCFG]
    have hch : ((.ok (mkSym c.pre st.next .bool ""), st1) : Out Expression.Expr × PathState) ∈
        InterpEffects.choose (P := Expression) (m := ForkM) ρ.factory ρ.store.get
          (HasBool.boolTy (P := Expression)) c st := by
      exact List.mem_singleton_self _
    refine mem_bind_ok hch ?_
    show _ ∈ (match InterpLang.boolLit? (P := Expression) (mkSym c.pre st.next .bool "") with
      | some true => pure (ICFGConfig.atBlock g lt ρ)
      | some false => pure (ICFGConfig.atBlock g lf ρ)
      | none => do
        let b ← InterpEffects.branch (P := Expression) ρ.factory ρ.store.get
          (mkSym c.pre st.next .bool "")
        pure (ICFGConfig.atBlock g (if b then lt else lf) ρ) : ForkM _) c st1
    rw [boolLit_mkSym]
    obtain ⟨o1, o2⟩ := o
    simp only at ho1
    subst ho1
    exact mem_bind_ok ho (List.mem_singleton_self _)
  have hnext : o.2.next = st.next + 1 := by
    rcases hsh with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have hshape : o.2 = { st1 with pc := o.2.pc } := by
    rcases hsh with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have hpcs : ∀ p ∈ o.2.pc, SortedIn V' p.2.1 := by
    rcases hsh with ⟨l, rfl⟩ | ⟨_, rfl⟩ | ⟨l, rfl⟩ | ⟨_, rfl⟩
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hrs
      · exact hwf'.2.2 p hp
    · exact hwf'.2.2
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hrs.negate
      · exact hwf'.2.2 p hp
    · exact hwf'.2.2
  have hsame : absStoreV M V' ρ.store.get = absStoreV M V ρ.store.get :=
    absStoreV_agree hok.1.1 hagree
  have habs : IEnv.absV M V' ρ = IEnv.absV M V ρ := by
    simp only [IEnv.absV, hsame]
  refine ⟨_, hmem, Or.inl ⟨.atBlock g (if b then lt else lf) ρ, V', [], rfl,
    ⟨by rw [hnext]; exact storeOK_extendV hok.1 (Nat.le_refl _), hok.2⟩,
    by simp only [cfgRefSim, ICFGConfig.absV, habs], hagree, ?_, hpco, ?_, ?_, ?_, ?_, ?_,
    by simp only [List.nil_append]; rw [hshape], by simp [EvsMatch], by simp⟩⟩
  · rw [hnext]
    intro y w hy
    by_cases hys : y = s
    · subst hys
      simp only [V', extendV, ↓reduceIte, Option.some.injEq] at hy
      subst hy
      exact ⟨⟨st.next, Nat.lt_succ_self _, "", rfl⟩, rfl⟩
    · simp only [V', extendV, hys, ↓reduceIte] at hy
      exact ⟨(hV y w hy).1.mono (Nat.le_succ _), (hV y w hy).2⟩
  · rw [hshape]; exact hdefs'
  · rw [hshape]; exact ⟨hwf'.1, hwf'.2.1, by rw [← hshape]; exact hpcs⟩
  · rw [hnext]; exact Nat.le_succ _
  · rw [hshape]
  · intro y ty w hy hw
    rw [hshape] at hy
    have hw' : absStoreV M V ρ.store.get y = some w := hw
    exact htok y ty w hy hw'

/-! ## One step of a CFG body -/

/-- A reference step from the configuration an explorer configuration stands for, whose next
    command declares `x` (the explorer's `declares`), needs `x` unbound in the store. -/
private theorem cfg_init_unbound {c : ExploreCfg} {M : ModeledFactory CoreLParams}
    {V : ValStore CoreLParams} {π : String → Option Procedure} {G : Core.DetCFG} {x : CoreIdent}
    {mty : LMonoTy} :
    ∀ (k : BlockConfig c) {evs : Trace Expression} {r' : CFGConfig String Command Expression},
      (cfgShape c G).declares k = some (x, mty) →
      StepCFGE Expression (EvalCommandE π) (ICFGConfig.absV M V k) evs r' →
      (ICFGConfig.absV M V k).getEnv.store x = none := by
  letI := symLang c
  intro k evs r' hd h
  cases k with
  | inBlock g l cs tr ρ =>
    cases cs with
    | nil => cases hd
    | cons cmd cs =>
      change initDecl? cmd = some (x, mty) at hd
      cases cmd with
      | cmd b =>
        cases b with
        | init y ty e md =>
          simp only [initDecl?, Option.map_eq_some_iff, Prod.mk.injEq] at hd
          obtain ⟨_, _, rfl, rfl⟩ := hd
          cases h with
          | step_cmd hc =>
            have hb := evalCommandE_cmd_inv hc
            cases e with
            | det e => exact (EvalCmdE.init_det_inv hb).choose_spec.2.1
            | nondet => exact (EvalCmdE.init_nondet_inv hb).choose_spec.2.1
        | _ => simp [initDecl?] at hd
      | call => simp [initDecl?] at hd
  | atBlock => cases hd
  | terminal => cases hd

/-- **One step of a CFG body.** Let an explorer CFG configuration be tracked under the model `V`
    at the path's counter (`BlockCfgOK`, data below the counter), with the path condition,
    definitions and recorded types true under `V`, the declared type of the `init` it runs next
    recorded, and the next step as the explorer needs it (`CFGNextOK`). Then for each reference
    step from the configuration it stands for, either the next command is an `assume` whose
    condition is not true, or some outcome of the explorer's step stops, or it continues at a
    configuration tracked under a model `V'` that agrees with `V` below the counter and stands
    for the reference's next configuration, with the path condition and definitions true, the
    types kept, and new obligations that match the step's events. -/
private theorem cfg_step_tracks {c : ExploreCfg} {M : ModeledFactory CoreLParams}
    {π : String → Option Procedure} (G : Core.DetCFG) (fuel : Nat)
    (hF : ExplorerFactoryOK M.factory) (k : BlockConfig c) (st : PathState)
    (V : ValStore CoreLParams) (evs : Trace Expression) (r' : CFGConfig String Command Expression)
    (hok : BlockCfgOK M V st.next k) (hV : VBelow M c.pre st.next V) (hpc : PCTrue M V st.pc)
    (hdefs : DefsTrue M V st.defs) (hwf : PathWF V st) (hb : PathBelow c.pre st.next st)
    (htok : TypesOK st (ICFGConfig.absV M V k).getEnv.store)
    (hdecl : ∀ x mty, (cfgShape c G).declares k = some (x, mty) → st.types[x]? = some mty)
    (hnext : CFGNextOK c.pre M (ICFGConfig.absV M V k))
    (h : StepCFGE Expression (EvalCommandE π) (ICFGConfig.absV M V k) evs r') :
    CFGAssumeFails M (ICFGConfig.absV M V k) ∨
      (cfgRefSim c M π G).StepConcl fuel k st V evs r' := by
  letI := symLang c
  letI := forkEffects c
  cases k with
  | atBlock g l ρ =>
    cases h with
    | fetch hlk =>
      refine Or.inr ((cfgRefSim c M π G).out_tracks (c' := .inBlock g l _ _ ρ) (st' := st) ?_ rfl
        hpc hok rfl rfl htok hV hdefs hwf hwf.2.2)
      rw [cfgShape_step]
      simp only [stepInterpCFG, hlk]
      exact List.mem_singleton_self _
  | inBlock g l cs tr ρ =>
    cases cs with
    | cons cmd cs =>
      cases h with
      | step_cmd hc =>
        rcases cmd_tracks fuel ρ cmd st hF hok.1 hok.2 hnext
            (fun x ty e md hx mty hm => hdecl x mty (by
              subst hx; show initDecl? (CmdExt.cmd (Cmd.init x ty e md)) = _
              simp [initDecl?, hm]))
            htok hV hpc hdefs hwf hb hc with ⟨l', ex, md, rfl | rfl, hne⟩ | ⟨o, ho, h⟩
        · exact Or.inl hne
        · exact Or.inl hne
        · obtain ⟨o1, o2⟩ := o
          rcases h with ⟨env', V', os, hos, -, hσ', habs, hrest⟩ | ⟨r, hr⟩
          · simp only at hos
            subst hos
            refine Or.inr ⟨(.ok (.inBlock g l cs tr { ρ with store := env'.store }), o2), ?_,
              Or.inl ⟨_, V', os, rfl, ⟨hσ', hok.2⟩, ?_, hrest⟩⟩
            · rw [cfgShape_step]
              exact mem_bind_ok (mem_bind_ok ho (List.mem_singleton_self _))
                (List.mem_singleton_self _)
            · simp only [cfgRefSim, ICFGConfig.absV, IEnv.absV, habs]
          · simp only at hr
            subst hr
            refine Or.inr ⟨(.stop r, o2), ?_, Or.inr ⟨r, rfl⟩⟩
            rw [cfgShape_step]
            exact mem_bind_stop (mem_bind_stop ho)
    | nil =>
      cases tr with
      | condGoto p lt lf md =>
        obtain ⟨hns, he⟩ := hnext
        have go : ∀ b : Bool, p.denoteEval M (absStoreV M V ρ.store.get) =
              some (SemValue.ofBool M.model.tcInterp b) →
            r' = .atBlock g (if b then lt else lf) (IEnv.absV M V ρ) → evs = [] →
            (cfgRefSim c M π G).StepConcl fuel (.inBlock g l [] (.condGoto p lt lf md) ρ) st V
              evs r' := by
          intro b hev hr' hevs
          obtain ⟨o, ho, ⟨hob, hpco, hsh, hpcs⟩ | ⟨r, hr⟩⟩ :=
            resolveGuard_tracks fuel ρ p c st b hF hok.1 hok.2 hns he hev hpc hb.memo hdefs hwf
          · exact (cfgRefSim c M π G).out_tracks
              ((condGoto_mem G fuel g l p lt lf md ρ st ho).1 b hob) hsh hpco hok (by rw [hr']; rfl)
              hevs (by rw [hr']; exact htok) hV hdefs hwf hpcs
          · exact ⟨_, (condGoto_mem G fuel g l p lt lf md ρ st ho).2 r hr, Or.inr ⟨r, rfl⟩⟩
        cases h with
        | goto_true hg => exact Or.inr (go true hg rfl rfl)
        | goto_false hg => exact Or.inr (go false hg rfl rfl)
      | nondetGoto lt lf md =>
        cases h with
        | nondet_true =>
          exact Or.inr (nondet_tracks G fuel g l lt lf md ρ st V true hok hV hpc hdefs hwf hb htok)
        | nondet_false =>
          exact Or.inr (nondet_tracks G fuel g l lt lf md ρ st V false hok hV hpc hdefs hwf hb
            htok)
      | finish md =>
        cases h with
        | finish =>
          exact Or.inr ((cfgRefSim c M π G).out_tracks (c' := .terminal ρ) (st' := st)
            (List.mem_singleton_self _) rfl hpc hok rfl rfl htok hV hdefs hwf hwf.2.2)
  | terminal ρ => cases h

/-- **One step of a CFG body, from the explorer's step input.** `cfg_step_tracks` for the step
    the explorer takes: from `stepInput` at a seed at least the path's counter, which records the
    declared type of the `init` the configuration runs next. -/
private theorem cfg_step_tracks_input {c : ExploreCfg} {M : ModeledFactory CoreLParams}
    {π : String → Option Procedure} (G : Core.DetCFG) (fuel : Nat)
    (hF : ExplorerFactoryOK M.factory) (k : BlockConfig c) (st : PathState)
    (V : ValStore CoreLParams) (evs : Trace Expression) (r' : CFGConfig String Command Expression)
    (seed : Nat) (hseed : st.next ≤ seed) (hok : BlockCfgOK M V st.next k)
    (hV : VBelow M c.pre st.next V) (hpc : PCTrue M V st.pc) (hdefs : DefsTrue M V st.defs)
    (hwf : PathWF V st) (hb : PathBelow c.pre st.next st)
    (htok : TypesOK st (ICFGConfig.absV M V k).getEnv.store)
    (hnext : CFGNextOK c.pre M (ICFGConfig.absV M V k))
    (hstep : StepCFGE Expression (EvalCommandE π) (ICFGConfig.absV M V k) evs r') :
    CFGAssumeFails M (ICFGConfig.absV M V k) ∨
      (cfgRefSim c M π G).StepConcl fuel k (stepInput (cfgShape c G) k st seed) V evs r' := by
  have hb' : PathBelow c.pre (stepInput (cfgShape c G) k st seed).next
      (stepInput (cfgShape c G) k st seed) :=
    ⟨fun p hp => (hb.pc p hp).mono hseed, fun o ho => by simp [stepInput] at ho,
      hb.defs.mono hseed, hb.memo⟩
  have htypes : ∀ y ty, (stepInput (cfgShape c G) k st seed).types[y]? = some ty →
      st.types[y]? = some ty ∨ (cfgShape c G).declares k = some (y, ty) := by
    intro y ty hy
    simp only [stepInput] at hy
    split at hy
    · rename_i x mty hdec
      by_cases hyx : x = y
      · subst hyx
        rw [Std.TreeMap.getElem?_insert_self] at hy
        exact .inr (by rw [hdec, Option.some.inj hy])
      · rw [Std.TreeMap.getElem?_insert, ite_eq_right (mt Std.LawfulEqCmp.eq_of_compare hyx)] at hy
        exact .inl hy
    · exact .inl hy
  have htok' : TypesOK (stepInput (cfgShape c G) k st seed)
      (ICFGConfig.absV M V k).getEnv.store := by
    intro y ty w hy hw
    rcases htypes y ty hy with h | hd
    · exact htok y ty w h hw
    · rw [cfg_init_unbound k hd hstep] at hw; cases hw
  exact cfg_step_tracks G fuel hF k _ V evs r' ⟨⟨hok.1.1.mono hseed, hok.1.2⟩, hok.2⟩
    (hV.mono hseed) hpc hdefs hwf hb' htok'
    (fun x mty hdec => by simp only [stepInput, hdec, Std.TreeMap.getElem?_insert_self])
    hnext hstep

/-! ## Valid obligations, no failing assertion -/

/-- A reference step from the configuration an explorer configuration stands for, whose next
    command is an `assume` or an `assert` whose condition is not true, emits events ending with
    the assumption of that condition, which does not hold under `evalInterp`. -/
private theorem cfg_assumeFails_step {c : ExploreCfg} {M : ModeledFactory CoreLParams}
    {V : ValStore CoreLParams} {π : String → Option Procedure} :
    ∀ (k : BlockConfig c) {evs : Trace Expression} {r' : CFGConfig String Command Expression},
      CFGAssumeFails M (ICFGConfig.absV M V k) →
      StepCFGE Expression (EvalCommandE π) (ICFGConfig.absV M V k) evs r' →
      ∃ pre a, evs = pre ++ [.assume a] ∧
        ¬ (BigStep.evalInterp (P := Expression)).holds () a := by
  letI := symLang c
  intro k evs r' hf h
  cases k with
  | inBlock g l cs tr ρ =>
    cases cs with
    | nil => exact hf.elim
    | cons cmd cs =>
      cases cmd with
      | cmd b =>
        cases b with
        | assume l' e md =>
          cases h with
          | step_cmd hc =>
            obtain ⟨-, rfl⟩ := EvalCmdE.assume_inv (evalCommandE_cmd_inv hc)
            exact ⟨[], _, rfl, hf⟩
        | assert l' e md =>
          cases h with
          | step_cmd hc =>
            obtain ⟨-, rfl⟩ := EvalCmdE.assert_inv (evalCommandE_cmd_inv hc)
            exact ⟨[_], _, rfl, hf⟩
        | _ => exact hf.elim
      | call => exact hf.elim
  | atBlock => exact hf.elim
  | terminal => exact hf.elim

/-! ## The CFG instance of the step simulation -/

/-- **The CFG instance is sound**, under a factory meeting `ExplorerFactoryOK`. -/
theorem cfgRefSim_sound {c : ExploreCfg} {M : ModeledFactory CoreLParams}
    {π : String → Option Procedure} (G : Core.DetCFG) (hF : ExplorerFactoryOK M.factory) :
    (cfgRefSim c M π G).Sound where
  endsAllowed := cfgShape_endsAllowed c G
  keepsBelow := cfg_stepKeeps_below G
  below_mono := fun hnm h => BlockCfgBelow.mono hnm h
  seedFresh := fun fuel seed k st hk hpc hdefs hmemo o ho =>
    (cfg_step_seed_fresh G fuel seed k st hk hpc hdefs hmemo o ho).2.1
  finished_final := fun V k hf evs r h => by
    cases k with
    | terminal e => cases h
    | atBlock => cases hf
    | inBlock => cases hf
  assumeFails_step := fun _ k _ _ hf h => cfg_assumeFails_step k hf h
  step := fun fuel k st V evs r' seed hseed _ hinv _ hV hpc hdefs hwf hb htok hnext hs =>
    cfg_step_tracks_input G fuel hF k st V evs r' seed hseed hinv hV hpc hdefs hwf hb htok hnext hs

/-! ## The start of a CFG procedure -/

/-- The start of a run of a CFG procedure is tracked: for a procedure `p` with the CFG body `g`
    and entry values `ent` of `M` of the formals' types, the explorer's start (`cfgProcStart`
    with `M`'s factory, `procStartState`) has the tracking property of the CFG instance on the
    wrapped CFG (`RefSim.Tracks`, with no obligations) against any reference run of the wrapped
    CFG from its entry in the entry store (`procEntryStore`), under the start model
    (`procStartV`), for formals meeting `ProcFormalsOK`. -/
private theorem cfg_start_tracks {cfg : ExploreCfg} {M : ModeledFactory CoreLParams}
    {π : String → Option Procedure} {p : Procedure} {extraNames : List String} {tag : String}
    {free : Bool} (hfree : ProcNamesFree free p) {g : Core.DetCFG}
    {ent : CoreIdent → SemValue} {evsT : Trace Expression}
    {cEnd : CFGConfig String Command Expression}
    (hwf : ProcFormalsOK p) (hent : EntryValuesOK M p ent)
    (hrun : StepCFGStarE Expression (EvalCommandE π)
      (.atBlock (wrapCFG g ((procPres p).map CmdExt.cmd) ((procPosts p).map CmdExt.cmd))
        (wrapCFG g ((procPres p).map CmdExt.cmd) ((procPosts p).map CmdExt.cmd)).entry
        { store := procEntryStore p ent, factory := M }) evsT cEnd) :
    (cfgRefSim (procCfg cfg p extraNames tag free) M π
        (wrapCFG g ((procPres p).map CmdExt.cmd) ((procPosts p).map CmdExt.cmd))).Tracks
      (.atBlock (wrapCFG g ((procPres p).map CmdExt.cmd) ((procPosts p).map CmdExt.cmd))
        (wrapCFG g ((procPres p).map CmdExt.cmd) ((procPosts p).map CmdExt.cmd)).entry
        { store := procEntryStore p ent, factory := M }) cEnd evsT
      (cfgProcStart cfg M.factory p extraNames tag g free)
      (procStartState cfg p extraNames tag free) [] := by
  obtain ⟨hσ, hV, habs⟩ := procStart_storeOK (cfg := cfg) (extraNames := extraNames) (tag := tag)
    hfree hent
  have hc : ICFGConfig.absV M (procStartV (procCfg cfg p extraNames tag free).pre p ent)
      (cfgProcStart cfg M.factory p extraNames tag g free) =
      .atBlock (wrapCFG g ((procPres p).map CmdExt.cmd) ((procPosts p).map CmdExt.cmd))
        (wrapCFG g ((procPres p).map CmdExt.cmd) ((procPosts p).map CmdExt.cmd)).entry
        { store := procEntryStore p ent, factory := M } := by
    simp only [cfgProcStart, ICFGConfig.absV, IEnv.absV, habs]
  refine ⟨procStartV (procCfg cfg p extraNames tag free).pre p ent, [], evsT, _,
    ⟨hσ, rfl⟩, hV,
    by simp [PCTrue, procStartState], by simp [DefsTrue, procStartState],
    ⟨by simp [DefsWF, procStartState], by simp [procStartState], by simp [procStartState]⟩,
    ?_, rfl, ?_, ?_, rfl, by simp [EvsMatch],
    fun _ h => by simp at h⟩
  · rw [cfgRefSim_absV, hc]; exact procStart_typesOK hwf hent
  · rw [cfgRefSim_absV, hc]; exact .refl _
  · rw [cfgRefSim_absV, hc]; exact hrun

/-- **A failing check of a run of a CFG procedure has a matching obligation.** For a procedure
    `p` with the CFG body `g` and a reference run of the wrapped CFG from its entry in the entry
    store emitting `evs0 ++ [ev]`, where `ev` is a check and the assumptions of `evs0` hold,
    whose reached configurations meet `CFGNextOK`: some
    obligation on the way to some node of the explorer's tree matches `ev` under some valuation
    (`ObMatches`). -/
private theorem cfg_proc_linkW {σ : Type} (cfg : ExploreCfg) (maxSteps runFuel : Nat)
    (M : ModeledFactory CoreLParams) (p : Procedure) (cl : ExplorerClient σ)
    (start? : Option σ) (extraNames : List String) (tag : String) {g : Core.DetCFG}
    {isOpaque : Bool} (hb : p.body = .cfg g isOpaque) {π : String → Option Procedure}
    (hF : ExplorerFactoryOK M.factory) {free : Bool} (hfree : ProcNamesFree free p)
    (hwf : ProcFormalsOK p) {ent : CoreIdent → SemValue} (hent : EntryValuesOK M p ent)
    {evsT : Trace Expression} {cEnd : CFGConfig String Command Expression}
    (hrun : StepCFGStarE Expression (EvalCommandE π)
      (.atBlock (wrapCFG g ((procPres p).map CmdExt.cmd) ((procPosts p).map CmdExt.cmd))
        (wrapCFG g ((procPres p).map CmdExt.cmd) ((procPosts p).map CmdExt.cmd)).entry
        { store := procEntryStore p ent, factory := M }) evsT cEnd)
    (hok : ∀ evs x, StepCFGStarE Expression (EvalCommandE π)
      (.atBlock (wrapCFG g ((procPres p).map CmdExt.cmd) ((procPosts p).map CmdExt.cmd))
        (wrapCFG g ((procPres p).map CmdExt.cmd) ((procPosts p).map CmdExt.cmd)).entry
        { store := procEntryStore p ent, factory := M }) evs x →
        CFGNextOK (procCfg cfg p extraNames tag free).pre M x)
    (hc : (exploreProcWith cfg maxSteps runFuel M.factory p cl start? extraNames tag
      (pol := .never) (procNamesFree := free)).result.completeness = .complete)
    {evs0 : Trace Expression} {ev : Event Expression} (htr : evsT = evs0 ++ [ev])
    (hA : Trace.AssumptionsHold Expression (BigStep.evalInterp (P := Expression)) () evs0)
    (hev : ∀ a, ev ≠ .assume a) :
    ∃ i, ∃ o ∈ chainObls (exploreProcWith cfg maxSteps runFuel M.factory p cl start?
      extraNames tag (pol := .never) (procNamesFree := free)).result.nodes i,
      ∃ V, ObMatches M V o ev := by
  obtain ⟨start, hj, hcfg, hst, -, hnodes⟩ :=
    exploreProcWith_cfg cfg maxSteps runFuel M.factory p cl start? extraNames tag hb free
  rw [completeness_of_nodes hnodes] at hc
  rw [hnodes]
  have hstart := cfg_start_tracks (cfg := cfg) (extraNames := extraNames) (tag := tag) (g := g)
    hfree hwf hent hrun
  rw [← hcfg, ← hst] at hstart
  have hq := procStart_cfg_below cfg M.factory p extraNames tag hb hF.wf free hfree
  refine RefSim.failure_matched (cfgRefSim_sound _ hF) _ _ evsT hok hj hstart ⟨?_, ?_⟩ hc
    htr hA hev
  · rw [hcfg, hst]; exact hq
  · rw [hst]; exact procStartState_below ..

end -- public section

end Core.SymExec
