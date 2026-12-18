/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorerFresh
public import Strata.Languages.Core.SymExecTreeProps
public import Strata.Languages.Core.PathExplorer.OblRun
public import Strata.Languages.Core.PathExplorer.Triple
public import Strata.Languages.Core.Interpreter
public import Strata.Transform.DefInlineRewriteCorrect
import all Strata.DL.Imperative.InterpreterConfig
import all Strata.DL.Imperative.Interpreter
import all Strata.Languages.Core.SymExec
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerCoverage
import all Strata.Languages.Core.PathExplorerComplete
import all Strata.Languages.Core.PathExplorerObligations
import all Strata.Languages.Core.PathExplorerFresh
import all Strata.Languages.Core.SymExecProps
import all Strata.Languages.Core.PathExplorer.RefSimCmd
import all Strata.Languages.Core.PathExplorer.RefSimStructured
import all Strata.DL.Imperative.Stmt
import all Strata.Languages.Core.InterpreterEvalSound
import Strata.Languages.Core.PathExplorerProps
import Strata.DL.Imperative.StmtProps
import Strata.Util.StateMProps
import Strata.DL.Lambda.LExprWFProps
import Strata.Util.ListUtilsProps

/-! # One step of the path explorer, seen from its path state

The relations on path states that every effect of a step keeps (`StepRel`): the growth of the
point and the obligations recorded between (`Grows`), and of the counter, the choices and the
definitions (`CounterGrows`). What the tree needs of a body's steps is `StepGrows`; what the
scoping needs is `StepRels`. The triple over `ForkM` (`ForkM.Triple`) that proves them for the
effects, the commands and the guards, and a count of outcomes, are private.
-/

namespace Core.SymExec

open Imperative Lambda

/-! ## Points of a step -/

/-- The point of a path state: its path condition and definitions. -/
@[expose] public def PathState.snap (st : PathState) : Snap := (st.pc, st.defs)

/-- The obligations `os` (newest first) lie, in the order recorded, at points between `a` and
    `b`: the oldest extends `a`, each extends the one before, and `b` extends the newest. -/
@[expose] public def SegChain : Snap → List Obl → Snap → Prop
  | a, [], b => SnapExt a b
  | a, o :: os, b => SegChain a os o.snap ∧ SnapExt o.snap b

/-- The end of a chain extends its start. -/
private theorem SegChain.ext : ∀ {a b : Snap} {os : List Obl}, SegChain a os b → SnapExt a b
  | _, _, [], h => h
  | _, _, _ :: _, h => h.1.ext.trans h.2

/-- A chain stays one when its end moves to a point extending it. -/
private theorem SegChain.right : ∀ {a b c : Snap} {os : List Obl}, SegChain a os b →
    SnapExt b c → SegChain a os c
  | _, _, _, [], h, hc => SnapExt.trans h hc
  | _, _, _, _ :: _, h, hc => ⟨h.1, h.2.trans hc⟩

/-- Chains compose: a chain from `a` to `m` followed by one from `m` to `b`. -/
private theorem SegChain.append {a m b : Snap} {os₁ : List Obl} (h₁ : SegChain a os₁ m) :
    ∀ {os₂ : List Obl}, SegChain m os₂ b → SegChain a (os₂ ++ os₁) b
  | [], h₂ => h₁.right h₂
  | _ :: _, h₂ => ⟨SegChain.append h₁ h₂.1, h₂.2⟩

/-- From path state `st` to `st'`, the obligations recorded in between (in front of `st`'s)
    lie at points between `st`'s and `st'`'s (`SegChain`). -/
@[expose] public def Grows (st st' : PathState) : Prop :=
  ∃ new, st'.segment = new ++ st.segment ∧ SegChain st.snap new st'.snap

/-- A path state grows to itself. -/
private theorem Grows.refl (st : PathState) : Grows st st := ⟨[], rfl, SnapExt.refl _⟩

/-- `Grows` is transitive. -/
private theorem Grows.trans {a b c : PathState} (h₁ : Grows a b) (h₂ : Grows b c) :
    Grows a c := by
  obtain ⟨n₁, e₁, c₁⟩ := h₁
  obtain ⟨n₂, e₂, c₂⟩ := h₂
  exact ⟨n₂ ++ n₁, by rw [e₂, e₁, List.append_assoc], c₁.append c₂⟩

/-- A path state with the same point and obligations as `st` and more entries in front
    of its path condition or definitions grows from it. -/
private theorem Grows.of_ext {st st' : PathState} (hs : st'.segment = st.segment)
    (h : SnapExt st.snap st'.snap) : Grows st st' := ⟨[], by rw [hs]; rfl, h⟩

/-! ## A logic for `ForkM` -/

/-- A relation `R` on path states that holds of every effect a step can have on the path state:
    `R` is reflexive and transitive, and relates a state to the state after drawing the symbol
    at the counter (`choose`), adding a path-condition entry in front, recording an obligation
    at the current point, or naming a value by the symbol at the counter (`nameValue`). -/
public class StepRel (c : ExploreCfg) (R : PathState → PathState → Prop) : Prop
    extends ForkM.PathPreorder R where
  choose : ∀ (st : PathState) (mty : LMonoTy) (name : String),
    R st ({ st with next := st.next + 1,
                    choices := .sym (mkSym c.pre st.next mty name) :: st.choices } : PathState)
  pc : ∀ (st : PathState) (p : PCEntry),
    R st ({ st with pc := p :: st.pc } : PathState)
  record : ∀ (st : PathState) (o : Obl), o.pc = st.pc → o.defs = st.defs →
    o.choices = st.choices → R st ({ st with segment := o :: st.segment } : PathState)
  name : ∀ (st : PathState) (ty : LMonoTy) (x : CoreIdent) (v : Expression.Expr),
    R st ({ st with
            next := st.next + 1,
            defs := { sym := mkSym c.pre st.next ty x.name, value := v, idx := st.next } :: st.defs,
            memo := st.memo.insert ty v (mkSym c.pre st.next ty x.name) } : PathState)

section Logic

/-- The outcome keeps the counter, the obligations, the choices and the definitions of the
    start. -/
private def Keeps (st st' : PathState) : Prop :=
  st'.next = st.next ∧ st'.segment = st.segment ∧ st'.choices = st.choices ∧ st'.defs = st.defs

/-- `Keeps` is a preorder. -/
private instance : ForkM.PathPreorder Keeps :=
  ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ =>
    ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4⟩⟩

variable {c : ExploreCfg} {R : PathState → PathState → Prop} [StepRel c R]

/-- Every outcome of `x` is related by `R` to its start: the triple `ForkM.Triple` with `R` as
    the relation. -/
private abbrev Gr {α : Type} (R : PathState → PathState → Prop) (c : ExploreCfg) (x : ForkM α) :
    Prop :=
  ForkM.Triple c (fun _ => True) R (fun _ => True) x (fun _ _ => True)

/-- `x` has at most one outcome. -/
private def Det {α : Type} (c : ExploreCfg) (x : ForkM α) : Prop :=
  ∀ st, (x c st).length ≤ 1

/-- `x` keeps the counter, the obligations, the choices and the definitions of the path
    state: the triple `ForkM.Triple` with `Keeps` as the relation. -/
private abbrev NoRec {α : Type} (c : ExploreCfg) (x : ForkM α) : Prop :=
  ForkM.Triple c (fun _ => True) Keeps (fun _ => True) x (fun _ _ => True)

/-- `x` keeps the path state as it is in every outcome, and has at most one. -/
private def Inert {α : Type} (c : ExploreCfg) (x : ForkM α) : Prop :=
  ∀ st, ∃ o, x c st = [(o, st)]

/-- An inert computation satisfies every triple whose relation is reflexive and whose
    postcondition holds everywhere. -/
private theorem Inert.triple {α : Type} {x : ForkM α} {Rl : PathState → PathState → Prop}
    [ForkM.PathPreorder Rl] (h : Inert c x) :
    ForkM.Triple c (fun _ => True) Rl (fun _ => True) x (fun _ _ => True) :=
  ForkM.Triple.of_single fun st _ _ =>
    have ⟨_, he⟩ := h st
    ⟨_, he, trivial, ForkM.PathPreorder.refl _, fun _ _ => trivial⟩

/-- An inert computation is `Gr`. -/
private theorem Inert.gr {α : Type} {x : ForkM α} (h : Inert c x) : Gr R c x := h.triple

/-- An inert computation is `Det`. -/
private theorem Inert.det {α : Type} {x : ForkM α} (h : Inert c x) : Det c x := by
  intro st
  obtain ⟨o', h'⟩ := h st
  rw [h']; simp

/-- An inert computation is `NoRec`. -/
private theorem Inert.noRec {α : Type} {x : ForkM α} (h : Inert c x) : NoRec c x := h.triple

/-- `pure a` is inert. -/
private theorem inert_pure {α : Type} (a : α) : Inert c (pure a : ForkM α) :=
  fun _ => ⟨_, rfl⟩

/-- `throw r` is inert. -/
private theorem inert_throw {α : Type} (r : StopReason) : Inert c (throw r : ForkM α) :=
  fun _ => ⟨_, rfl⟩

/-- `Det` is closed under bind. -/
private theorem det_bind {α β : Type} {x : ForkM α} {f : α → ForkM β} (hx : Det c x)
    (hf : ∀ a, Det c (f a)) : Det c (x >>= f) := by
  intro st
  show ((x c st).flatMap fun (o, st') => match o with
      | .ok a => f a c st'
      | .stop r => [(.stop r, st')]).length ≤ 1
  have h := hx st
  generalize x c st = l at h
  match l, h with
  | [], _ => simp
  | [(o, st')], _ =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    cases o with
    | ok a => exact hf a st'
    | stop r => simp

/-- A computation that is `Gr` and either `Det` or `NoRec`. -/
private def Sh {α : Type} (R : PathState → PathState → Prop) (c : ExploreCfg) (x : ForkM α) :
    Prop :=
  Gr R c x ∧ (Det c x ∨ NoRec c x)

/-- An inert computation is `Sh`. -/
private theorem Inert.sh {α : Type} {x : ForkM α} (h : Inert c x) : Sh R c x :=
  ⟨h.gr, Or.inl h.det⟩

/-- `Sh` is kept by binding inert continuations. -/
private theorem sh_bind_inert {α β : Type} {x : ForkM α} {f : α → ForkM β} (hx : Sh R c x)
    (hf : ∀ a, Inert c (f a)) : Sh R c (x >>= f) := by
  refine ⟨hx.1.bind fun a => (hf a).gr, ?_⟩
  rcases hx.2 with h | h
  · exact Or.inl (det_bind h fun a => (hf a).det)
  · exact Or.inr (h.bind fun a => (hf a).noRec)

/-! ### The effects -/

/-- `choose` keeps the point and the obligations, with one outcome. -/
private theorem choose_ok (name : String) (F : Lambda.Factory CoreLParams)
    (σ : RStore Expression) (ty : Expression.Ty) :
    let x := @InterpEffects.choose Expression (symLang c) ForkM (forkEffects c name) F σ ty
    Gr R c x ∧ Det c x := by
  intro x
  refine ⟨ForkM.Triple.choose _ _ _ _ fun st _ _ _ _ =>
    ⟨trivial, StepRel.choose (c := c) (R := R) _ _ _, trivial⟩, fun st => ?_⟩
  show (@InterpEffects.choose Expression (symLang c) ForkM (forkEffects c name) F σ ty c
    st).length ≤ 1
  rw [choose_eq]
  split <;> simp

/-- `evalCond` is inert. -/
private theorem inert_evalCond (arg : REventArg Expression (Lambda.Factory CoreLParams)) :
    Inert c (evalCond arg) := by
  intro st
  unfold evalCond
  split <;> exact ⟨_, rfl⟩

/-- `assumeCond` adds at most an entry in front of the path condition, with one outcome. -/
private theorem assumeCond_ok (l : String) (v : Expression.Expr) (md : MetaData Expression) :
    Gr R c (assumeCond l v md) ∧ Det c (assumeCond l v md) := by
  refine ⟨ForkM.Triple.assumeCond _ _ _ (fun _ _ _ => trivial) fun st _ _ =>
    ⟨trivial, StepRel.pc (c := c) (R := R) _ _, trivial⟩, fun st => ?_⟩
  unfold assumeCond
  dsimp only
  split <;> simp

/-- `record` records one obligation at the current point, with one outcome. -/
private theorem record_ok (k : OblKind) (arg : REventArg Expression (Lambda.Factory CoreLParams))
    (v : Expression.Expr) : Gr R c (record k arg v) ∧ Det c (record k arg v) :=
  ⟨ForkM.Triple.record _ _ _ fun st _ _ _ hpc _ hch hd =>
    ⟨trivial, StepRel.record (c := c) (R := R) _ _ hpc hd hch, trivial⟩,
    fun st => by simp [record]⟩

/-- `emit` is `Gr` and `Det`. -/
private theorem emit_ok (name : String) (ev : @IEvent Expression (symLang c)) :
    Gr R c (@InterpEffects.emit Expression (symLang c) ForkM (forkEffects c name) ev) ∧
      Det c (@InterpEffects.emit Expression (symLang c) ForkM (forkEffects c name) ev) := by
  cases ev with
  | assume arg =>
    exact ⟨(inert_evalCond arg).gr.bind fun v => (assumeCond_ok (R := R) _ v _).1,
      det_bind (inert_evalCond arg).det fun v => (assumeCond_ok (R := R) _ v _).2⟩
  | assert arg | check arg =>
    exact ⟨(inert_evalCond arg).gr.bind fun v => (record_ok (R := R) _ arg v).1,
      det_bind (inert_evalCond arg).det fun v => (record_ok (R := R) _ arg v).2⟩
  | cover arg =>
    exact ⟨(inert_evalCond arg).gr.bind fun v => (record_ok (R := R) _ arg v).1,
      det_bind (inert_evalCond arg).det fun v => (record_ok (R := R) _ arg v).2⟩

/-- `branch` adds at most an entry in front of the path condition and records nothing. -/
private theorem branch_ok (F : Lambda.Factory CoreLParams) (σ : RStore Expression)
    (g : Expression.Expr) :
    let x := @InterpEffects.branch Expression (symLang c) ForkM (forkEffects c) _ F σ g
    Gr R c x ∧ NoRec c x :=
  ⟨ForkM.Triple.branch _ _ _ (fun _ _ _ _ => trivial) fun _ _ _ _ _ _ _ =>
      ⟨trivial, StepRel.pc (c := c) (R := R) _ _, trivial⟩,
    ForkM.Triple.branch _ _ _ (fun _ _ _ _ => trivial) fun _ _ _ _ _ _ _ =>
      ⟨trivial, ⟨rfl, rfl, rfl, rfl⟩, trivial⟩⟩

/-- `nameValue` adds at most a definition in front, with one outcome. -/
private theorem nameValue_ok (x : CoreIdent) (v : Expression.Expr) :
    Gr R c (nameValue x v) ∧ Det c (nameValue x v) := by
  refine ⟨ForkM.Triple.nameValue x v (fun _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
    fun _ _ _ _ _ _ => ⟨trivial, StepRel.name (c := c) (R := R) _ _ _ _, trivial⟩,
    fun st => ?_⟩
  rcases nameValue_spec x v c st with hn | ⟨_, _, -, -, hn⟩ | ⟨ty, -, -, hn⟩ <;> rw [hn] <;> simp

/-! ### Commands and statements -/

/-- `forM` of computations that are each `Gr` and `Det` is too. -/
private theorem forM_ok {α : Type} (f : α → ForkM PUnit) :
    ∀ l : List α, (∀ a ∈ l, Gr R c (f a) ∧ Det c (f a)) →
      Gr R c (l.forM f) ∧ Det c (l.forM f)
  | [], _ => ⟨(inert_pure _).gr, (inert_pure _).det⟩
  | a :: as, h =>
    have ih := forM_ok f as fun b hb => h b (List.mem_cons_of_mem _ hb)
    ⟨ForkM.Triple.bind (h a (by simp)).1 fun _ => ih.1, det_bind (h a (by simp)).2 fun _ => ih.2⟩

/-- One base command is `Gr` and `Det`. -/
private theorem stepBase_ok (fuel : Nat) (env : @IEnv Expression (symLang c))
    (base : Imperative.Cmd Expression) :
    Gr R c (stepBase c fuel env base) ∧ Det c (stepBase c fuel env base) := by
  letI := symLang c
  letI := forkEffects c (havocName base)
  have hch := fun F σ ty => choose_ok (c := c) (R := R) (havocName base) F σ ty
  have hstore : Gr R c (stepBaseCmdStore (m := ForkM) fuel env.factory env.store base) ∧
      Det c (stepBaseCmdStore (m := ForkM) fuel env.factory env.store base) := by
    unfold stepBaseCmdStore
    cases base with
    | init name ty e md =>
      cases e with
      | det e =>
        dsimp only [InterpMeter.evalE_unmetered]
        split
        · exact ⟨(inert_throw _).gr, (inert_throw _).det⟩
        · split
          · exact ⟨(inert_throw _).gr, (inert_throw _).det⟩
          · split
            · exact ⟨(inert_pure _).gr, (inert_pure _).det⟩
            · exact ⟨(inert_throw _).gr, (inert_throw _).det⟩
      | nondet =>
        dsimp only
        split
        · exact ⟨(inert_throw _).gr, (inert_throw _).det⟩
        · exact ⟨ForkM.Triple.bind (hch _ _ _).1 fun _ => (inert_pure _).gr,
            det_bind (hch _ _ _).2 fun _ => (inert_pure _).det⟩
    | set name e md =>
      cases e with
      | det e =>
        dsimp only [InterpMeter.evalE_unmetered]
        split
        · exact ⟨(inert_throw _).gr, (inert_throw _).det⟩
        · split
          · exact ⟨(inert_throw _).gr, (inert_throw _).det⟩
          · split
            · exact ⟨(inert_pure _).gr, (inert_pure _).det⟩
            · exact ⟨(inert_throw _).gr, (inert_throw _).det⟩
      | nondet =>
        dsimp only
        split
        · exact ⟨(inert_throw _).gr, (inert_throw _).det⟩
        · split
          · exact ⟨(inert_throw _).gr, (inert_throw _).det⟩
          · refine ⟨ForkM.Triple.bind (hch _ _ _).1 fun _ => ?_, det_bind
              (hch _ _ _).2 fun _ => ?_⟩ <;>
              split <;> first
                | exact (inert_pure _).gr | exact (inert_pure _).det
                | exact (inert_throw _).gr | exact (inert_throw _).det
    | assert l e md | check l e md | assume l e md | cover l e md =>
      dsimp only
      refine ⟨ForkM.Triple.bind (forM_ok _ _ fun ev _ => emit_ok _ ev).1 fun _ => (inert_pure _).gr,
        det_bind (forM_ok (R := R) _ _ fun ev _ => emit_ok (R := R) _ ev).2
          fun _ => (inert_pure _).det⟩
  unfold stepBase
  refine ⟨ForkM.Triple.bind hstore.1 fun σ' => ?_,
      det_bind hstore.2 fun σ' => ?_⟩ <;> dsimp only <;>
    split <;> (try split) <;>
    first
    | exact (inert_pure _).gr
    | exact (inert_pure _).det
    | exact ForkM.Triple.bind (nameValue_ok (R := R) _ _).1 fun _ => (inert_pure _).gr
    | exact det_bind (nameValue_ok (R := R) _ _).2 fun _ => (inert_pure _).det

/-- A command step is `Gr` and `Det`. -/
private theorem symStepCmd_ok (fuel : Nat) (env : @IEnv Expression (symLang c)) (cmd : Command) :
    Sh R c (symStepCmd c fuel env cmd) := by
  letI := symLang c
  cases cmd with
  | call _ _ _ => exact (inert_throw _).sh
  | cmd base =>
    show Sh R c (stepBase c fuel env base >>= fun store => pure _)
    exact sh_bind_inert ⟨(stepBase_ok (R := R) fuel env base).1,
      Or.inl (stepBase_ok (R := R) fuel env base).2⟩
      fun _ => inert_pure _

/-- Resolving a guard is `Gr` and records nothing. -/
private theorem resolveGuard_ok (fuel : Nat) (env : @IEnv Expression (symLang c))
    (g : ExprOrNondet Expression) :
    Sh R c (@resolveGuard Expression ForkM _ _ (symLang c) _ (forkEffects c) _ _ fuel env g) := by
  cases g with
  | det e =>
    unfold resolveGuard
    dsimp only [InterpMeter.evalE_unmetered]
    split
    · split
      · exact (inert_pure _).sh
      · exact (inert_pure _).sh
      · exact ⟨(branch_ok (R := R) _ _ _).1, Or.inr (branch_ok (R := R) _ _ _).2⟩
    · exact (inert_throw _).sh
  | nondet =>
    unfold resolveGuard
    dsimp only
    have hch := choose_ok (c := c) (R := R) "" (@IEnv.factory _ (symLang c) env)
      (@IStore.get _ (symLang c) _ (@IEnv.store _ (symLang c) env))
      (HasBool.boolTy (P := Expression))
    have hk : ∀ v : Expression.Expr, Inert c (match InterpLang.boolLit? (P := Expression) v with
        | some true => pure true | some false => pure false
        | none => throw .expectedBooleanChoice : ForkM Bool) := fun v => by
      split
      · exact inert_pure _
      · exact inert_pure _
      · exact inert_throw _
    exact sh_bind_inert ⟨hch.1, Or.inl hch.2⟩ hk

end Logic

/-! ## One step -/

/-- `Grows` is a `StepRel`. -/
public instance (c : ExploreCfg) : StepRel c Grows where
  refl := Grows.refl
  trans := Grows.trans
  choose _ _ _ := Grows.of_ext rfl (SnapExt.refl _)
  pc _ _ := Grows.of_ext rfl ⟨List.suffix_cons _ _, List.suffix_refl _⟩
  record st o hpc hdefs _ := ⟨[o], rfl, by
    have h : SnapExt st.snap o.snap := by
      simp only [PathState.snap, Obl.snap, hpc, hdefs]
      exact ⟨List.suffix_refl _, List.suffix_refl _⟩
    have h' : SnapExt o.snap (({ st with segment := o :: st.segment } : PathState)).snap := by
      simp only [PathState.snap, Obl.snap, hpc, hdefs]
      exact ⟨List.suffix_refl _, List.suffix_refl _⟩
    exact ⟨h, h'⟩⟩
  name _ _ _ _ := Grows.of_ext rfl ⟨List.suffix_refl _, List.suffix_cons _ _⟩

/-- What the tree needs of a body's steps, as the explorer runs them (`stepInput`): every
    outcome grows from the path's state (`Grows`), and a step with several outcomes records no
    obligation. -/
@[expose] public def StepGrows {scfg : ExploreCfg} {C : Type} (sh : ProcBodyShape scfg C) :
    Prop :=
  ∀ fuel (k : C) (st : PathState) seed,
    (∀ o ∈ sh.step fuel k scfg (stepInput sh k st seed), Grows (stepInput sh k st seed) o.2) ∧
    ((sh.step fuel k scfg (stepInput sh k st seed)).length ≤ 1 ∨
      ∀ o ∈ sh.step fuel k scfg (stepInput sh k st seed), o.2.segment = [])

/-- What the scoping needs of a body's steps: every outcome is related to the step's start by
    every `StepRel`, and the outcomes of one step agree on their choices and definitions. -/
@[expose] public def StepRels {scfg : ExploreCfg} {C : Type} (sh : ProcBodyShape scfg C) :
    Prop :=
  ∀ fuel (k : C) (st : PathState),
    (∀ (R : PathState → PathState → Prop) [StepRel scfg R],
      ∀ o ∈ sh.step fuel k scfg st, R st o.2) ∧
    ∀ o ∈ sh.step fuel k scfg st, ∀ o' ∈ sh.step fuel k scfg st,
      o.2.choices = o'.2.choices ∧ o.2.defs = o'.2.defs

/-! ## What a step creates -/

/-- From path state `st` to `st'`, the counter only grows, and the choices and definitions gain
    in front only symbols with distinct indices from `st`'s counter up to below `st'`'s: drawn
    symbols `nc` (index, type, name) and definitions `nd` of symbols at their own index. -/
@[expose] public def CounterGrows (pre : String) (st st' : PathState) : Prop :=
  st.next ≤ st'.next ∧ ∃ (nc : List (Nat × LMonoTy × String)) (nd : List Def),
    st'.choices = nc.map (fun t => Choice.sym (mkSym pre t.1 t.2.1 t.2.2)) ++ st.choices ∧
    st'.defs = nd ++ st.defs ∧
    (nc.map (·.1) ++ nd.map (·.idx)).Nodup ∧
    (∀ t ∈ nc, st.next ≤ t.1 ∧ t.1 < st'.next) ∧
    (∀ d ∈ nd, st.next ≤ d.idx ∧ d.idx < st'.next ∧ ∃ ty name, d.sym = mkSym pre d.idx ty name)

/-- Indices created in two consecutive ranges, each without repeats, have none. -/
private theorem nodup_ranges {a1 d1 a2 d2 : List Nat} {m : Nat} (h1 : (a1 ++ d1).Nodup)
    (h2 : (a2 ++ d2).Nodup) (hl : ∀ k ∈ a1 ++ d1, k < m) (hr : ∀ k ∈ a2 ++ d2, m ≤ k) :
    ((a2 ++ a1) ++ (d2 ++ d1)).Nodup := by
  have hp : ((a2 ++ a1) ++ (d2 ++ d1)).Perm ((a2 ++ d2) ++ (a1 ++ d1)) := by
    rw [List.perm_iff_count]
    intro x
    simp only [List.count_append]
    omega
  refine hp.nodup_iff.2 (List.nodup_append.2 ⟨h2, h1, fun x hx y hy hxy => ?_⟩)
  subst hxy
  have := hl x hy
  have := hr x hx
  omega

/-- `CounterGrows` is a `StepRel`. -/
public instance (c : ExploreCfg) : StepRel c (CounterGrows c.pre) where
  refl st := ⟨Nat.le_refl _, [], [], by simp, by simp, by simp, by simp, by simp⟩
  trans := by
    intro a b d ⟨h1, nc1, nd1, c1, e1, n1, r1, s1⟩ ⟨h2, nc2, nd2, c2, e2, n2, r2, s2⟩
    refine ⟨Nat.le_trans h1 h2, nc2 ++ nc1, nd2 ++ nd1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [c2, c1]; simp
    · rw [e2, e1, List.append_assoc]
    · simp only [List.map_append]
      refine nodup_ranges n1 n2 (m := b.next) (fun k hk => ?_) (fun k hk => ?_)
      · rcases List.mem_append.1 hk with hk | hk
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hk; exact (r1 t ht).2
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hk; exact (s1 t ht).2.1
      · rcases List.mem_append.1 hk with hk | hk
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hk; exact (r2 t ht).1
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hk; exact (s2 t ht).1
    · intro t ht
      rcases List.mem_append.1 ht with ht | ht
      · exact ⟨Nat.le_trans h1 (r2 t ht).1, (r2 t ht).2⟩
      · exact ⟨(r1 t ht).1, Nat.lt_of_lt_of_le (r1 t ht).2 h2⟩
    · intro t ht
      rcases List.mem_append.1 ht with ht | ht
      · exact ⟨Nat.le_trans h1 (s2 t ht).1, (s2 t ht).2⟩
      · exact ⟨(s1 t ht).1, Nat.lt_of_lt_of_le (s1 t ht).2.1 h2, (s1 t ht).2.2⟩
  choose st mty name := ⟨Nat.le_succ _, [(st.next, mty, name)], [], rfl, by simp, by simp,
    by simp, by simp⟩
  pc st _ := ⟨Nat.le_refl _, [], [], by simp, by simp, by simp, by simp, by simp⟩
  record st _ _ _ _ := ⟨Nat.le_refl _, [], [], by simp, by simp, by simp, by simp, by simp⟩
  name st ty x v := ⟨Nat.le_succ _, [],
    [{ sym := mkSym c.pre st.next ty x.name, value := v, idx := st.next }], by simp, rfl,
    by simp, by simp,
    by simp only [List.mem_singleton, forall_eq]; exact ⟨Nat.le_refl _, Nat.lt_succ_self _,
      ty, x.name, rfl⟩⟩

end Core.SymExec
