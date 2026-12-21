/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorerFresh
public import Strata.Languages.Core.SymExecTreeProps
public import Strata.Languages.Core.PathExplorer.OblRun
public import Strata.Languages.Core.PathExplorer.Triple
import all Strata.DL.Imperative.InterpreterConfig
import all Strata.DL.Imperative.Interpreter
import all Strata.Languages.Core.SymExec
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerCoverage
import all Strata.Languages.Core.PathExplorerComplete
import all Strata.Languages.Core.PathExplorerObligations
import all Strata.Languages.Core.PathExplorerFresh
import all Strata.Languages.Core.SymExecProps
import Strata.Languages.Core.PathExplorerProps
import all Strata.Languages.Core.PathExplorer.RefSimCmd
import all Strata.Languages.Core.PathExplorer.RefSimStructured
import all Strata.DL.Imperative.Stmt
public import Strata.Languages.Core.Interpreter
public import Strata.Transform.DefInlineRewriteCorrect
import all Strata.Languages.Core.InterpreterEvalSound
import Strata.DL.Imperative.StmtProps
import Strata.Util.StateMProps
import Strata.DL.Lambda.LExprWFProps
import Strata.Util.ListUtilsProps

/-! # The path explorer's runs have the tree shape the obligation program relies on

Under the policy that never merges, the tree of an `exploreWith` run of a body whose steps grow
the path is `TreeShaped` and has no merged continuations (`exploreWith_treeShaped`), and so is
the tree of an `exploreProcWith` run of a structured procedure
(`exploreProcWith_structured_treeShaped`).

The argument has two halves, both private.
* **One step**: within a step, the path condition and the definitions only gain entries in
  front, and every obligation the step records is at a point between the step's start and its
  outcome; a step that forks records none, since the only fork is `branch` when resolving a
  guard, after which the step returns. This is proved with the triple over `ForkM`
  (`ForkM.Triple`) and a count of outcomes.
* **The loop**: every path still to run is at a leaf of the tree, no two at the same node, and
  its point extends its node's last point. A step of one outcome adds the outcome's obligations
  to the path's node; a step of several adds one child per outcome, starting at the outcome's
  point, with no obligations. Merging never happens, so no node gets a merged continuation.

The module also proves the other facts about such runs that the obligation program relies on.
* **Scoping**: every point and obligation mentions only names of a set `G` of annotated names
  (the havocs' symbols) or of its definitions' symbols (`PointScoped`, `OblScoped`), and no
  definition has the index of a symbol in `G` (`SymIndexIn`); a tree with this for some `G` is
  `TreeScoped` (`exploreWith_structured_scoped`, `exploreProcWith_structured_scoped`), which gives
  the scoping of every point (`PtScoped`, `treeScoped_ptScoped`). A dead-branch obligation mentions
  only names of `G` or of the definitions' symbols and has no definitions (`DeadOblScoped`).
* **Typing**: the tree is scoped, `G` and the definitions' symbols give each name one
  annotation, and every check no path reached mentions no name and has no definitions
  (`ClosedObl`): the run is `RunTyped` (`exploreProcWith_structured_typed`,
  `RunTyped.unreached_closed`).
* **The root's start**: the root node starts at the empty point (`exploreWith_rootEmpty`,
  `exploreProcWith_structured_rootEmpty`).
* **The procedure's text**: the conditions on the statements these results take, that every free
  variable is annotated (`cmdAnn`, `stmtAnn`) and that annotations are ground and operators are
  at instances of the factory's functions (`exprGT`, `stmtGT`), give `BlockOKA` (`blockOKA_of`).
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
  | assert arg =>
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
    | assert l e md | assume l e md | cover l e md =>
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

/-- One `stepInterp` step is `Gr`, and either has at most one outcome or records nothing. -/
private theorem stepInterp_ok (fuel : Nat) (k : StmtConfig c) :
    Sh R c (@stepInterp Expression Command ForkM _ _ _ (symLang c) _ _ (forkEffects c) _ _
        (symStepCmd c) fuel k) := by
  induction k with
  | stmt stmt env =>
    cases stmt with
    | cmd cmd => exact symStepCmd_ok fuel env cmd
    | block l body md => exact (inert_pure _).sh
    | ite g t e md => exact sh_bind_inert (resolveGuard_ok fuel env g) fun _ => inert_pure _
    | loop g m i body md => exact sh_bind_inert (resolveGuard_ok fuel env g) fun _ => inert_pure _
    | exit l md => exact (inert_pure _).sh
  | stmts ss env =>
    match ss with
    | [] => exact (inert_pure _).sh
    | [s] => exact (inert_pure _).sh
    | s :: s' :: rest => exact (inert_pure _).sh
  | terminal => exact (inert_pure _).sh
  | exiting => exact (inert_pure _).sh
  | seq inner rest ih =>
    cases inner with
    | terminal env => exact (inert_pure _).sh
    | exiting l env => exact (inert_pure _).sh
    | _ => exact sh_bind_inert ih fun _ => inert_pure _
  | seqs inner k ih =>
    cases inner with
    | terminal env => cases k <;> exact (inert_pure _).sh
    | exiting l env => cases k <;> exact (inert_pure _).sh
    | _ => exact sh_bind_inert ih fun i => by cases i <;> exact inert_pure _
  | block label frame inner ih =>
    cases inner with
    | terminal env => exact (inert_pure _).sh
    | exiting l env =>
      show Sh R c (if label = some l then pure _ else pure _)
      split
      · exact (inert_pure _).sh
      · exact (inert_pure _).sh
    | _ => exact sh_bind_inert ih fun _ => inert_pure _

end Logic

/-! ## One step -/

/-- **A structured step, for every `StepRel`:** every outcome is related by `R` to the step's
    start, and a step with several outcomes keeps the counter, the obligations, the choices and
    the definitions. -/
private theorem structured_step_rel {scfg : ExploreCfg} {R : PathState → PathState → Prop}
    [StepRel scfg R] (fuel : Nat) (k : StmtConfig scfg) (st : PathState) :
    (∀ o ∈ (structuredShape scfg).step fuel k scfg st, R st o.2) ∧
    (((structuredShape scfg).step fuel k scfg st).length ≤ 1 ∨
      ∀ o ∈ (structuredShape scfg).step fuel k scfg st, o.2.next = st.next ∧
        o.2.segment = st.segment ∧ o.2.choices = st.choices ∧ o.2.defs = st.defs) := by
  obtain ⟨h1, h2⟩ := stepInterp_ok (c := scfg) (R := R) fuel k
  exact ⟨fun o ho => (h1 st trivial trivial o ho).2.1,
    h2.imp (fun h => h _) fun h o ho => (h st trivial trivial o ho).2.1⟩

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

/-- **A structured body's steps grow the path** (`StepGrows`). -/
private theorem structured_stepGrows {scfg : ExploreCfg} : StepGrows (structuredShape scfg) := by
  intro fuel k st seed
  obtain ⟨h1, h2⟩ := structured_step_rel (R := Grows) fuel k (stepInput _ k st seed)
  exact ⟨h1, h2.imp_right fun h o ho => (h o ho).2.1⟩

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

/-! ## What a path mentions

A path mentions only names it knows (`KnownNames`): a set `B` of names it starts with, the symbols
it drew (its choices) and the symbols of its definitions; each definition's value mentions only
those known before it. The logic below (`Fk`) is the triple over `ForkM` (`ForkM.Triple`) with
`PathIn` as the invariant and the growth of the known names as the relation. -/

/-- A set of names, each with the annotation of an occurrence. -/
public abbrev NameSet := CoreIdent × Option LMonoTy → Prop

/-- Every member of `n` is in `m`. -/
@[expose] public def NameSubset (n m : NameSet) : Prop := ∀ x, n x → m x

/-- The annotated names the symbols drawn in `chs` mention. -/
@[expose] public def ChVars (chs : List Choice) : NameSet :=
  fun x => ∃ e, Choice.sym e ∈ chs ∧ x ∈ LExpr.freeVars e

/-- The annotated names the symbols of `defs` mention. -/
@[expose] public def DefVars (defs : List Def) : NameSet :=
  fun x => ∃ d ∈ defs, x ∈ LExpr.freeVars d.sym

/-- The annotated names a path with choices `chs` and definitions `defs` knows, from `B` on. -/
@[expose] public def KnownNames (B : NameSet) (chs : List Choice) (defs : List Def) : NameSet :=
  fun x => B x ∨ ChVars chs x ∨ DefVars defs x

/-- Every free-variable occurrence of `e`, with its annotation, is in `n`, and its name has the
    form of a symbol name. -/
@[expose] public def VarsIn (pre : String) (n : NameSet) (e : Expression.Expr) : Prop :=
  ∀ p ∈ LExpr.freeVars e, n p ∧ isSymName pre p.1 = true

/-- `VarsIn` for a larger set. -/
private theorem VarsIn.mono {pre : String} {n m : NameSet} {e : Expression.Expr}
    (h : VarsIn pre n e)
    (hnm : NameSubset n m) : VarsIn pre m e := fun p hp => ⟨hnm _ (h p hp).1, (h p hp).2⟩

/-- Each known name has one annotation, and it is a type. -/
@[expose] public def KnownFunctional (n : NameSet) : Prop :=
  (∀ x t t', n (x, t) → n (x, t') → t = t') ∧ ∀ p, n p → ∃ τ, p.2 = some τ ∧ τ.IsGround

/-- A type scheme whose monotype, if it has one, is ground. -/
@[expose] public def tyGroundScheme (ty : Expression.Ty) : Bool :=
  match ty.toMonoType? with
  | some τ => decide τ.IsGround
  | none => true

/-- `e` mentions no name with the prefix `pre`, annotates every free variable, has ground
    annotations (`DefInline.annGround`), and annotates its operators at instances of `F`'s
    functions (`opsInstantiated`). -/
@[expose] public def exprOKA (pre : String) (F : Lambda.Factory CoreLParams)
    (e : Expression.Expr) : Bool :=
  exprNoSym pre e && exprAnn e && DefInline.annGround e && opsInstantiated F e

/-- A guard is `exprOKA`, or nondeterministic. -/
@[expose] public def guardOKA (pre : String) (F : Lambda.Factory CoreLParams) :
    ExprOrNondet Expression → Bool
  | .det e => exprOKA pre F e
  | .nondet => true

/-- A command's expressions are `exprOKA`, and an `init` declares no name with the prefix, at a
    ground type. -/
@[expose] public def cmdOKA (pre : String) (F : Lambda.Factory CoreLParams) : Command → Bool
  | .cmd (.init x ty e _) => !isSymName pre x && guardOKA pre F e && tyGroundScheme ty
  | .cmd (.set _ e _) => guardOKA pre F e
  | .cmd (.assert _ e _) | .cmd (.assume _ e _) | .cmd (.cover _ e _) => exprOKA pre F e
  | .call _ _ _ _ => true

/-- A statement's own form is `cmdOKA` or `guardOKA`. -/
@[expose] public def stmtOKA (pre : String) (F : Lambda.Factory CoreLParams) : Statement → Bool
  | .cmd cmd => cmdOKA pre F cmd
  | .ite g _ _ _ => guardOKA pre F g
  | .loop g _ _ _ _ => guardOKA pre F g
  | _ => true

/-- Every statement of `ss`, nested ones included, is `stmtOKA`. -/
public abbrev BlockOKA (pre : String) (F : Lambda.Factory CoreLParams) (ss : List Statement) :
    Prop :=
  Block.allSubstmts (stmtOKA pre F) ss = true

/-- Each definition's value mentions only names known before it, and its symbol has the form
    of a symbol name. -/
@[expose] public def DefsIn (pre : String) (B : NameSet) (chs : List Choice) (defs : List Def) :
    Prop :=
  ∀ newer d older, defs = newer ++ d :: older →
    VarsIn pre (KnownNames B chs older) d.value ∧ ∀ p ∈ LExpr.freeVars d.sym,
        isSymName pre p.1 = true

/-- An obligation's path condition and condition mention only names it knows, and its
    definitions are `DefsIn`. -/
@[expose] public def OblIn (pre : String) (B : NameSet) (o : Obl) : Prop :=
  (∀ p ∈ o.pc, VarsIn pre (KnownNames B o.choices o.defs) p.2.1) ∧
    VarsIn pre (KnownNames B o.choices o.defs) o.cond ∧ DefsIn pre B o.choices o.defs

/-- The path condition of `st` mentions only names it knows, its obligations are `OblIn`, its
    definitions are `DefsIn`, and its memo records only its definitions (`MemoSound`). -/
public structure PathIn (pre : String) (B : NameSet) (st : PathState) : Prop where
  pc : ∀ p ∈ st.pc, VarsIn pre (KnownNames B st.choices st.defs) p.2.1
  segment : ∀ o ∈ st.segment, OblIn pre B o
  defs : DefsIn pre B st.choices st.defs
  memo : MemoSound st.memo st.defs
  kfun : KnownFunctional (KnownNames B st.choices st.defs)
  below : ∀ p, KnownNames B st.choices st.defs p → ∃ k < st.next, ∃ nm, p.1 = symIdent pre k nm
  types : ∀ (x : CoreIdent) (τ : LMonoTy), st.types[x]? = some τ → τ.IsGround
  defFv : ∀ d ∈ st.defs, ∃ m x ty, d.sym = .read m x (some ty)

/-- The names `st` knows. -/
public abbrev PathKnown (B : NameSet) (st : PathState) : NameSet := KnownNames B st.choices st.defs

/-- More choices keep `DefsIn`. -/
private theorem DefsIn.choices {pre : String} {B : NameSet} {chs chs' : List Choice}
    {defs : List Def} (h : DefsIn pre B chs defs) (hc : ∀ x ∈ chs, x ∈ chs') :
    DefsIn pre B chs' defs := fun newer d older he =>
  ⟨(h newer d older he).1.mono fun x hx => by
    rcases hx with hx | ⟨e, he, hv⟩ | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl ⟨e, hc _ he, hv⟩)
    · exact Or.inr (Or.inr hx), (h newer d older he).2⟩

/-- Replacing subterms by symbols of definitions (`Replaced`) keeps `VarsIn` the known names
    when the definitions' symbols are known and have the form of symbol names. -/
private theorem Replaced.varsIn {pre : String} {n : NameSet} {defs : List Def}
    (hd : ∀ d ∈ defs, VarsIn pre n d.sym) {e e' : Expression.Expr} (h : Replaced defs e e') :
    VarsIn pre n e → VarsIn pre n e' := by
  induction h with
  | refl => exact id
  | sym _ hdef _ =>
    intro _
    obtain ⟨_, _, hi, -⟩ := hdef
    exact hd _ hi
  | app _ _ ihf iha =>
    intro he p hp
    simp only [LExpr.freeVars, List.mem_append] at hp
    rcases hp with hp | hp
    · exact ihf (fun q hq => he q (by simp [hq])) p hp
    · exact iha (fun q hq => he q (by simp [hq])) p hp
  | ite _ _ _ ihc iht ihf =>
    intro he p hp
    simp only [LExpr.freeVars, List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · exact ihc (fun q hq => he q (by simp [hq])) p hp
    · exact iht (fun q hq => he q (by simp [hq])) p hp
    · exact ihf (fun q hq => he q (by simp [hq])) p hp
  | eq _ _ ihx ihy =>
    intro he p hp
    simp only [LExpr.freeVars, List.mem_append] at hp
    rcases hp with hp | hp
    · exact ihx (fun q hq => he q (by simp [hq])) p hp
    · exact ihy (fun q hq => he q (by simp [hq])) p hp

/-- The symbols of a path's definitions are known and have the form of symbol names. -/
private theorem PathIn.defSyms {pre : String} {B : NameSet} {st : PathState}
    (hs : PathIn pre B st) :
    ∀ d ∈ st.defs, VarsIn pre (PathKnown B st) d.sym := by
  intro d hd p hp
  obtain ⟨newer, older, he⟩ := List.mem_iff_append.1 hd
  exact ⟨Or.inr (Or.inr ⟨d, hd, hp⟩), (hs.defs newer d older he).2 p hp⟩

/-- The rewrite over a path's named values (`Memo.rewrite`) keeps a term `VarsIn` the names the
    path knows. -/
private theorem PathIn.rewrite {pre : String} {B : NameSet} {st : PathState} (hs : PathIn pre B st)
    {e : Expression.Expr} (he : VarsIn pre (PathKnown B st) e) :
    VarsIn pre (PathKnown B st) (st.memo.rewrite e) :=
  (Memo.rewrite_replaced hs.memo e).varsIn hs.defSyms he

section Known

variable {c : ExploreCfg} {B : NameSet}

/-- `NameSubset` is reflexive. -/
private theorem nsub_refl (n : NameSet) : NameSubset n n := fun _ h => h

/-- The outcome knows every name the start knows. -/
private def KGrows (B : NameSet) (st st' : PathState) : Prop := NameSubset (PathKnown B st)
    (PathKnown B st')

/-- `KGrows` is a preorder. -/
private instance : ForkM.PathPreorder (KGrows B) :=
  ⟨fun _ => nsub_refl _, fun h₁ h₂ x h => h₂ x (h₁ x h)⟩

/-- From every path state with `Pre` of its known names that is `PathIn`, every outcome of `x`
    is `PathIn`, knows every name the start knows, and its value satisfies `Q` at the outcome's
    known names: the triple `ForkM.Triple` with these as the invariant and the relation. -/
private abbrev Fk {α : Type} (c : ExploreCfg) (B : NameSet) (Pre : NameSet → Prop) (x : ForkM α)
    (Q : α → NameSet → Prop) : Prop :=
  ForkM.Triple c (PathIn c.pre B) (KGrows B) (fun st => Pre (PathKnown B st)) x
    (fun a st => Q a (PathKnown B st))

/-- A property of the known names that holds for every larger set. -/
private def MonoK (R : NameSet → Prop) : Prop :=
  ∀ n m, NameSubset n m → KnownFunctional m → R n → R m

/-- A monotone property of the known names that holds before holds after. -/
private theorem fk_frame {α : Type} {Pre R : NameSet → Prop} {Q : α → NameSet → Prop} {x : ForkM α}
    (hx : Fk c B Pre x Q) (hR : MonoK R) :
    Fk c B (fun n => Pre n ∧ R n) x (fun a n => Q a n ∧ R n) :=
  hx.frame (R := fun st => R (PathKnown B st)) fun _ _ h hi hr => hR _ _ hr hi.kfun h

end Known

/-! ### Stores and effects -/

/-- The store binds no symbol, and every value it holds is `VarsIn` the names `n`. -/
@[expose] public def StoreIn (pre : String) (n : NameSet) (σ : RStore Expression) : Prop :=
  ∀ x v, σ x = some v → isSymName pre x = false ∧ VarsIn pre n v

/-- `StoreIn` for a larger set. -/
private theorem StoreIn.mono {pre : String} {n m : NameSet} {σ : RStore Expression}
    (h : StoreIn pre n σ) (hnm : NameSubset n m) : StoreIn pre m σ :=
  fun x v hv => ⟨(h x v hv).1, (h x v hv).2.mono hnm⟩

/-- A store that binds no symbol and holds values that mention only symbols is idempotent. -/
private theorem storeIn_idempotent {pre : String} {n : NameSet} {σ : RStore Expression}
    (h : StoreIn pre n σ) : Env.Idempotent (T := CoreLParams) σ := by
  intro x v hv y hy
  cases hσy : σ y with
  | none => rfl
  | some w =>
    have h1 := (h y w hσy).1
    obtain ⟨t, ht⟩ := mem_getVars_iff.1 hy
    have h2 := ((h x v hv).2 (y, t) ht).2
    rw [h1] at h2; cases h2

/-- The one-entry type map. -/
private theorem find?_single (x z : CoreIdent) (s : LMonoTy) :
    Map.find? ([(x, s)] : Map CoreIdent LMonoTy) z = if x = z then some s else none := by
  simp [Map.find?]

/-- Evaluation steps keep a term annotated by `tm` when the store's terms are, under a factory
    meeting the conditions of evaluator soundness. -/
private theorem stepStar_annotated {F : Lambda.Factory CoreLParams} {σ : RStore Expression}
    {tm : Map CoreIdent LMonoTy} (hFS : Lambda.FactoryG.EvalSoundWFS F)
    (hA_env : ∀ z u, σ z = some u → fvars_annotated_by tm u) {a b : Expression.Expr}
    (h : Lambda.StepStar F σ a b) : fvars_annotated_by tm a → fvars_annotated_by tm b := by
  induction h with
  | refl => exact id
  | step _ _ _ hs _ ih =>
    exact fun h => ih (Step.fvars_annotated_preservedOn hs h hA_env (hFS.step tm).bodyAnnot
      (hFS.step tm).evalAnnot)

/-- For a factory meeting the conditions of evaluator soundness, `symEval` on a store `StoreIn
    pre n`, where `n` gives each name it knows one annotation, of an expression that mentions no
    name with the prefix `pre` and annotates every free variable, gives a value `VarsIn pre n`:
    every name of the value comes from a stored term (`eval_getVars_origin`), with the
    annotation it has there (`Step.fvars_annotated_preservedOn`). -/
private theorem symEval_varsIn {cfg : ExploreCfg} {F : Lambda.Factory CoreLParams}
    (hF : Lambda.FactoryG.EvalSoundWF F) {n : NameSet} {σ : RStore Expression} {e v : Expression.Expr}
    (hσ : StoreIn cfg.pre n σ) (hk : KnownFunctional n) (heo : exprOKA cfg.pre F e = true)
    (h : symEval cfg F σ e = some v) : VarsIn cfg.pre n v := by
  obtain ⟨hfun, hann⟩ := hk
  simp only [exprOKA, Bool.and_eq_true] at heo
  obtain ⟨⟨⟨he, hea'⟩, -⟩, -⟩ := heo
  have hea : ∀ p ∈ LExpr.freeVars e, p.2.isSome = true := fun p hp =>
    List.all_eq_true.1 hea' p hp
  have hFS : Lambda.FactoryG.EvalSoundWFS F := hF
  have hWF : FactoryWF F := hFS.wf.choose_spec.factoryWF
  unfold symEval at h
  split at h
  · rename_i hall
    cases h
    intro ⟨x, ty⟩ hp
    have hx : x ∈ LExpr.LExpr.getVars (LExpr.eval cfg.simpFuel F σ e).fst :=
      mem_getVars_iff.2 ⟨ty, hp⟩
    rcases eval_getVars_origin (fun _ _ h => coreIdent_eq_of_name h) F σ cfg.simpFuel e hWF
        (storeIn_idempotent hσ) x hx with ⟨hye, hnone⟩ | ⟨y, w, _, hyw, hxw⟩
    · exfalso
      rw [getVars_eq_freeVars_idents] at hye
      obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hye
      have h1 := List.all_eq_true.1 hall p hp'
      have h2 := List.all_eq_true.1 he p hp'
      simp only [hnone, Option.isSome_none, Bool.or_false] at h1
      rw [h1] at h2; cases h2
    · obtain ⟨t', ht'⟩ := mem_getVars_iff.1 hxw
      obtain ⟨hn', hsym⟩ := (hσ y w hyw).2 (x, t') ht'
      obtain ⟨s', rfl, -⟩ := hann _ hn'
      let tm : Map CoreIdent LMonoTy := [(x, s')]
      have hA_env : ∀ z u, σ z = some u → fvars_annotated_by tm u := fun z u hu =>
        annotated_of_freeVars fun z' tz hz => by
          obtain ⟨hnz, -⟩ := (hσ z u hu).2 (z', tz) hz
          obtain ⟨s, rfl, -⟩ := hann _ hnz
          refine ⟨s, rfl, fun s'' hf => ?_⟩
          rw [find?_single] at hf
          split at hf
          · rename_i hxz
            subst hxz
            cases hf
            exact Option.some.inj (hfun _ _ _ hnz hn')
          · cases hf
      have hA_e : fvars_annotated_by tm e := annotated_of_freeVars fun z tz hz => by
        obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.1 (hea _ hz)
        refine ⟨s, rfl, fun s'' hf => ?_⟩
        rw [find?_single] at hf
        split at hf
        · rename_i hxz
          subst hxz
          have h2 := List.all_eq_true.1 he _ hz
          simp only [hsym, Bool.not_true, Bool.false_eq_true] at h2
        · cases hf
      obtain ⟨e', hsteps, herase⟩ := eval_StepStar F σ e _ cfg.simpFuel hWF rfl
      have hA' : fvars_annotated_by tm e' := stepStar_annotated hFS hA_env hsteps hA_e
      rw [← LExpr.freeVars_of_eraseMetadata_eq _ _ herase] at hp
      obtain ⟨s, rfl, hsx⟩ := freeVars_of_annotated hA' x ty hp
      have := hsx s' (by rw [find?_single]; simp)
      subst this
      exact ⟨hn', hsym⟩
  · cases h

/-- The names a path knows grow with its choices and definitions. -/
private theorem kn_mono {B : NameSet} {chs chs' : List Choice} {defs defs' : List Def}
    (hc : ∀ x ∈ chs, x ∈ chs') (hd : ∀ d ∈ defs, d ∈ defs') :
    NameSubset (KnownNames B chs defs) (KnownNames B chs' defs') := fun x hx => by
  rcases hx with hx | ⟨e, he, hv⟩ | ⟨d, hdm, hv⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl ⟨e, hc _ he, hv⟩)
  · exact Or.inr (Or.inr ⟨d, hd _ hdm, hv⟩)

section Known

variable {c : ExploreCfg} {B : NameSet}

/-- Adding the symbol at the counter to what a path knows keeps one annotation per name, with
    every name below the counter one past it. -/
private theorem kn_add {pre : String} {B : NameSet} {st : PathState} {n' : NameSet}
    (hs : PathIn pre B st)
    {name : String} {ty : LMonoTy} (hty : ty.IsGround)
    (hsub : ∀ p, n' p → KnownNames B st.choices st.defs p ∨ p = (symIdent pre st.next name,
        some ty)) :
    KnownFunctional n' ∧ ∀ p, n' p → ∃ k' < st.next + 1, ∃ nm, p.1 = symIdent pre k' nm := by
  have hold : ∀ x t, KnownNames B st.choices st.defs (x, t) → x ≠ symIdent pre st.next name := by
    intro x t h hx
    obtain ⟨k0, hk0, nm, he⟩ := hs.below _ h
    have := symIdent_index_inj _ _ _ _ _ (he.symm.trans hx)
    omega
  refine ⟨⟨fun x t t' h1 h2 => ?_, fun p hp => ?_⟩, fun p hp => ?_⟩
  · rcases hsub _ h1 with h1 | h1 <;> rcases hsub _ h2 with h2 | h2
    · exact hs.kfun.1 x t t' h1 h2
    · cases h2; exact absurd rfl (hold _ _ h1)
    · cases h1; exact absurd rfl (hold _ _ h2)
    · cases h1; cases h2; rfl
  · rcases hsub _ hp with h | rfl
    · exact hs.kfun.2 _ h
    · exact ⟨ty, rfl, hty⟩
  · rcases hsub _ hp with h | rfl
    · obtain ⟨k0, hk0, nm, he⟩ := hs.below _ h
      exact ⟨k0, by omega, nm, he⟩
    · exact ⟨st.next, Nat.lt_succ_self _, name, rfl⟩

/-- `choose` gives the symbol at the counter, which the path then knows. -/
private theorem fk_choose {Pre : NameSet → Prop} (hPre : MonoK Pre) (name : String)
    (F : Lambda.Factory CoreLParams) (σ : RStore Expression) (ty : Expression.Ty)
    (hty : ∀ n, Pre n → ∀ mty, ty.toMonoType? = some mty → mty.IsGround) :
    Fk c B Pre (@InterpEffects.choose Expression (symLang c) ForkM (forkEffects c name) F σ ty)
      (fun a n => (VarsIn c.pre n a ∧ ∃ k ty' nm, a = mkSym c.pre k ty' nm) ∧ Pre n) := by
  refine ForkM.Triple.choose _ _ _ _ fun st hp hs mty hmty => ?_
  have hsub : NameSubset (PathKnown B st) (KnownNames B (.sym
      (mkSym c.pre st.next mty name) :: st.choices)
      st.defs) := kn_mono (fun _ h => List.mem_cons_of_mem _ h) fun _ h => h
  obtain ⟨hkf, hbel⟩ := kn_add (n' := KnownNames B (.sym
      (mkSym c.pre st.next mty name) :: st.choices)
    st.defs) (name := name) (ty := mty) hs (hty _ hp mty hmty) fun p hp => by
      rcases hp with hp | ⟨e, he, hv⟩ | hp
      · exact Or.inl (Or.inl hp)
      · rcases List.mem_cons.1 he with he | he
        · cases he
          simp only [mkSym_eq, LExpr.freeVars_read_identifier, List.mem_singleton] at hv
          exact Or.inr hv
        · exact Or.inl (Or.inr (Or.inl ⟨e, he, hv⟩))
      · exact Or.inl (Or.inr (Or.inr hp))
  refine ⟨⟨fun p hp => (hs.pc p hp).mono hsub, hs.segment,
    hs.defs.choices fun _ h => List.mem_cons_of_mem _ h, hs.memo, hkf, hbel, hs.types,
    hs.defFv⟩, hsub, ⟨fun p hp' => ?_, st.next, mty, name, rfl⟩, hPre _ _ hsub hkf hp⟩
  simp only [mkSym_eq, LExpr.freeVars_read_identifier, List.mem_singleton] at hp'
  subst hp'
  exact ⟨Or.inr (Or.inl ⟨_, List.mem_cons_self .., by simp [mkSym_eq]⟩),
    isSymName_symIdent _ _ _⟩

/-- The condition of an event mentions no name with the symbol prefix, and is evaluated on a
    store `StoreIn` the names `n` under a well-formed factory. -/
private def ArgIn (c : ExploreCfg) (n : NameSet)
    (arg : REventArg Expression (Lambda.Factory CoreLParams)) : Prop :=
  StoreIn c.pre n arg.store ∧ exprOKA c.pre arg.factory arg.expr = true ∧
    Lambda.FactoryG.EvalSoundWF arg.factory ∧ KnownFunctional n

/-- `evalCond` gives a value the path knows. -/
private theorem fk_evalCond {Pre : NameSet → Prop}
    (arg : REventArg Expression (Lambda.Factory CoreLParams))
    (harg : ∀ n, Pre n → ArgIn c n arg) :
    Fk c B Pre (evalCond arg) (fun v n => VarsIn c.pre n v ∧ Pre n) :=
  ForkM.Triple.evalCond _ fun _ hp _ _ hv =>
    have ⟨h1, h2, h3, h4⟩ := harg _ hp
    ⟨symEval_varsIn h3 h1 h4 h2 hv, hp⟩

/-- `assumeCond` of a known condition keeps the path condition known. -/
private theorem fk_assumeCond {R : NameSet → Prop} (l : String) (v : Expression.Expr)
    (md : MetaData Expression) :
    Fk c B (fun n => VarsIn c.pre n v ∧ R n) (assumeCond l v md) (fun _ n => R n) :=
  ForkM.Triple.assumeCond _ _ _ (fun _ hp _ => hp.2) fun _ hp hs =>
    ⟨⟨fun p hp' => by
      rcases List.mem_cons.1 hp' with rfl | hp'
      · exact hs.rewrite hp.1
      · exact hs.pc p hp', hs.segment, hs.defs, hs.memo, hs.kfun, hs.below, hs.types,
      hs.defFv⟩, nsub_refl _, hp.2⟩

/-- `record` of a known condition records an obligation that is `OblIn`. -/
private theorem fk_record {R : NameSet → Prop} (k : OblKind)
    (arg : REventArg Expression (Lambda.Factory CoreLParams)) (v : Expression.Expr) :
    Fk c B (fun n => VarsIn c.pre n v ∧ R n) (record k arg v) (fun _ n => R n) :=
  ForkM.Triple.record _ _ _ fun _ hp hs o hpc hc hch hd =>
    ⟨⟨hs.pc, fun ob hob => by
      rcases List.mem_cons.1 hob with rfl | hob
      · rw [OblIn, hpc, hc, hch, hd]; exact ⟨hs.pc, hp.1, hs.defs⟩
      · exact hs.segment ob hob, hs.defs, hs.memo, hs.kfun, hs.below, hs.types, hs.defFv⟩,
      nsub_refl _, hp.2⟩

/-- `emit` keeps `Pre` when the event's argument is `ArgIn`. -/
private theorem fk_emit {Pre : NameSet → Prop} (name : String)
    (ev : @IEvent Expression (symLang c)) (harg : ∀ n, Pre n → ArgIn c n (evArg ev)) :
    Fk c B Pre (@InterpEffects.emit Expression (symLang c) ForkM (forkEffects c name) ev)
      (fun _ => Pre) := by
  cases ev with
  | assume arg => exact (fk_evalCond arg harg).bind fun v => fk_assumeCond _ v _
  | assert arg => exact (fk_evalCond arg harg).bind fun v => fk_record _ arg v
  | cover arg => exact (fk_evalCond arg harg).bind fun v => fk_record _ arg v

private theorem freeVars_core_false : LExpr.freeVars Core.false = [] := by
  simp [Core.false, LExpr.boolConst]

private theorem freeVars_core_true : LExpr.freeVars Core.true = [] := by
  simp [Core.true, LExpr.boolConst]

/-- `negate g` has the free variables of `g`. -/
private theorem varsIn_negate {pre : String} {n : NameSet} {g : Expression.Expr}
    (h : VarsIn pre n g) : VarsIn pre n (negate g) := by
  intro p hp
  simp only [negate, LExpr.freeVars, freeVars_core_false, freeVars_core_true, List.append_nil] at hp
  exact h p hp

/-- `branch` on a known guard keeps the path condition known. -/
private theorem fk_branch {Pre : NameSet → Prop} (F : Lambda.Factory CoreLParams)
    (σ : RStore Expression) (g : Expression.Expr) (hg : ∀ n, Pre n → VarsIn c.pre n g) :
    Fk c B Pre (@InterpEffects.branch Expression (symLang c) ForkM (forkEffects c) _ F σ g)
      (fun _ => Pre) :=
  ForkM.Triple.branch _ _ _ (fun _ hp _ _ => hp) fun st hp hs _ e _ he => by
    have hg' : VarsIn c.pre (PathKnown B st) e := by
      rcases he with rfl | rfl
      · exact hs.rewrite (hg _ hp)
      · exact varsIn_negate (hs.rewrite (hg _ hp))
    exact ⟨⟨fun p hp' => by
      rcases List.mem_cons.1 hp' with rfl | hp'
      · exact hg'
      · exact hs.pc p hp', hs.segment, hs.defs, hs.memo, hs.kfun, hs.below, hs.types,
      hs.defFv⟩, nsub_refl _, hp⟩

/-- Naming a known value `v` (`nameValue`) gives `v`, a symbol of a definition of the path, or
    the symbol at the counter, defined as `v`, which the path then knows. -/
private theorem fk_nameValue {Pre : NameSet → Prop} (hPre : MonoK Pre) (x : CoreIdent)
    (v : Expression.Expr) (F : Lambda.Factory CoreLParams) :
    Fk c B (fun n => Pre n ∧ VarsIn c.pre n v ∧ v.AnnGround ∧ OpsConsistent F v) (nameValue x v)
      (fun a n => (VarsIn c.pre n a ∧ a.AnnGround ∧ OpsConsistent F a) ∧ Pre n) := by
  refine ForkM.Triple.nameValue x v (fun _ hp _ => ⟨hp.2, hp.1⟩)
    (fun st _ t hp hs _ hf => ?_) fun st ty hp hs hty _ => ?_
  · obtain ⟨_, i, hi, -⟩ := hs.memo.find? hf
    obtain ⟨m, y, ty, ht⟩ := hs.defFv _ hi
    refine ⟨⟨hs.defSyms _ hi, ?_⟩, hp.1⟩
    simp only at ht
    subst ht
    exact ⟨trivial, trivial⟩
  · let d : Def := { sym := mkSym c.pre st.next ty x.name, value := v, idx := st.next }
    have hsub : NameSubset (PathKnown B st) (KnownNames B st.choices (d :: st.defs)) :=
      kn_mono (fun _ h => h) fun _ h => List.mem_cons_of_mem _ h
    have hsym : VarsIn c.pre (KnownNames B st.choices (d :: st.defs))
        (mkSym c.pre st.next ty x.name) := by
      intro p hp'
      simp only [mkSym_eq, LExpr.freeVars_read_identifier, List.mem_singleton] at hp'
      subst hp'
      exact ⟨Or.inr (Or.inr ⟨d, List.mem_cons_self .., by
        simp [d, mkSym_eq]⟩), isSymName_symIdent _ _ _⟩
    obtain ⟨hkf, hbel⟩ := kn_add (n' := KnownNames B st.choices (d :: st.defs)) (name := x.name)
      (ty := ty) hs (hs.types _ _ hty) fun p hp => by
        rcases hp with hp | hp | ⟨d', hd', hv⟩
        · exact Or.inl (Or.inl hp)
        · exact Or.inl (Or.inr (Or.inl hp))
        · rcases List.mem_cons.1 hd' with rfl | hd'
          · simp only [d, mkSym_eq, LExpr.freeVars_read_identifier, List.mem_singleton] at hv
            exact Or.inr hv
          · exact Or.inl (Or.inr (Or.inr ⟨d', hd', hv⟩))
    refine ⟨⟨fun p hp' => (hs.pc p hp').mono hsub, hs.segment, fun newer d' older he => ?_,
      (hs.memo.mono fun d hd => List.mem_cons_of_mem _ hd).insert ⟨_, List.mem_cons_self⟩,
      hkf, hbel, hs.types, fun d' hd' => ?_⟩, hsub, ⟨hsym, trivial, trivial⟩,
      hPre _ _ hsub hkf hp.1⟩
    · cases newer with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        refine ⟨hp.2.1, fun p hp' => ?_⟩
        simp only [mkSym_eq, LExpr.freeVars_read_identifier, List.mem_singleton] at hp'
        subst hp'
        exact isSymName_symIdent _ _ _
      | cons d0 newer =>
        simp only [List.cons_append, List.cons.injEq] at he
        exact hs.defs newer d' older he.2
    · rcases List.mem_cons.1 hd' with rfl | hd'
      · exact ⟨_, _, _, rfl⟩
      · exact hs.defFv d' hd'

/-! ### Commands and statements -/

/-- Every term the store holds has ground annotations and operators annotated consistently with
    `F` (`OpsConsistent`). -/
@[expose] public def StoreValsGround (F : Lambda.Factory CoreLParams) (σ : RStore Expression) :
    Prop :=
  ∀ x u, σ x = some u → u.AnnGround ∧ OpsConsistent F u

/-- The environment's store is `StoreIn pre n` with terms `StoreValsGround`, its factory is `F`,
    which meets `ExplorerFactoryOK`, and `n` gives each name one ground annotation. -/
@[expose] public def EnvIn (c : ExploreCfg) (F : Lambda.Factory CoreLParams) (n : NameSet)
    (ρ : @IEnv Expression (symLang c)) : Prop :=
  StoreIn c.pre n (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) ρ)) ∧
    ExplorerFactoryOK F ∧ KnownFunctional n ∧ @IEnv.factory _ (symLang c) ρ = F ∧
    StoreValsGround F (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) ρ))

/-- An environment's factory meets the conditions of evaluator soundness. -/
theorem EnvIn.sound {n : NameSet} {ρ : @IEnv Expression (symLang c)} (h : EnvIn c F n ρ) :
    Lambda.FactoryG.EvalSoundWF (@IEnv.factory _ (symLang c) ρ) := h.2.2.2.1 ▸ h.2.1.sound

/-- `EnvIn` holds for every larger set that gives each name one annotation. -/
theorem EnvIn.mono {n m : NameSet} {ρ : @IEnv Expression (symLang c)} (h : EnvIn c F n ρ)
    (hnm : NameSubset n m) (hm : KnownFunctional m) : EnvIn c F m ρ :=
  ⟨h.1.mono hnm, h.2.1, hm, h.2.2.2⟩

/-- Binding a name to a term with ground, consistent annotations keeps `StoreValsGround`. -/
private theorem valsG_update {F : Lambda.Factory CoreLParams} {σ : RStore Expression}
    {x : CoreIdent} {v : Expression.Expr} (hσ : StoreValsGround F σ)
    (hv : v.AnnGround ∧ OpsConsistent F v) :
    StoreValsGround F (RStore.update σ x v) := by
  intro y w hy
  unfold RStore.update at hy
  split at hy
  · cases hy; exact hv
  · exact hσ y w hy

/-- Evaluation steps keep a term consistently operator-annotated when the store's terms are,
    under a factory meeting the conditions of evaluator soundness. -/
private theorem stepStar_ops {F : Lambda.Factory CoreLParams} {σ : RStore Expression}
    (hFS : Lambda.FactoryG.EvalSoundWFS F) (hσ : ∀ z u, σ z = some u → OpsConsistent F u)
    {a b : Expression.Expr} (h : Lambda.StepStar F σ a b) : OpsConsistent F a →
    OpsConsistent F b := by
  induction h with
  | refl => exact id
  | step _ _ _ hs _ ih =>
    exact fun h => ih (Step.OpsConsistent_preservedOn hs h hσ (hFS.step []).bodyOps
      (hFS.step []).evalOps)

/-- `symEval` of a term with ground, consistent annotations, on a store `StoreValsGround`, under a
    factory meeting `ExplorerFactoryOK`, gives a term with ground, consistent annotations. -/
private theorem symEval_vals {cfg : ExploreCfg} {F : Lambda.Factory CoreLParams}
    (hF : ExplorerFactoryOK F) {σ : RStore Expression} {e v : Expression.Expr}
    (hσ : StoreValsGround F σ) (he : e.AnnGround) (hops : OpsConsistent F e)
    (h : symEval cfg F σ e = some v) : v.AnnGround ∧ OpsConsistent F v := by
  refine ⟨symEval_annGround hF (fun x u hu => (hσ x u hu).1) (fun x u hu => (hσ x u hu).2) he
    hops h, ?_⟩
  have hFS : Lambda.FactoryG.EvalSoundWFS F := hF.sound
  have hv : v = (LExpr.eval cfg.simpFuel F σ e).fst := by
    unfold symEval at h
    split at h
    · exact (Option.some.inj h).symm
    · cases h
  obtain ⟨e', hsteps, herase⟩ := eval_StepStar F σ e _ cfg.simpFuel hF.wf hv
  exact opsConsistent_of_erase herase
    (stepStar_ops hFS (fun x u hu => (hσ x u hu).2) hsteps hops)

/-- A term known to a set giving each name one ground annotation, with ground annotations, has
    a ground type, if any (`InterpLang.typeOf`). -/
private theorem typeOf_ground {pre : String} {n : NameSet}
    (hk : KnownFunctional n) {F : Lambda.Factory CoreLParams}
    {u : Expression.Expr} (hu : VarsIn pre n u) (hg : u.AnnGround) {ty : Expression.Ty}
    (h : InterpLang.typeOf (P := Expression) F u = some ty) :
    ∀ mty, ty.toMonoType? = some mty → mty.IsGround := by
  intro mty hm
  simp only [InterpLang.typeOf, Option.map_eq_some_iff] at h
  obtain ⟨τ, hτ, rfl⟩ := h
  simp only [LTy.toMonoType?, Option.some.injEq] at hm
  subst hm
  have h1 : u.typeCheck [] = some τ := by
    unfold LExpr.typeCheckWith at hτ
    split at hτ <;> simp_all
  exact (LExpr.typeCheck_to_HasTypeA h1).isGround (fun _ h => by cases h) hg fun x ty hx => by
    obtain ⟨τ', h', hg'⟩ := hk.2 _ (hu _ hx).1
    cases h'
    exact hg'

/-- Binding a name that is not a symbol to a value known keeps `StoreIn`. -/
private theorem storeIn_update {pre : String} {n : NameSet} {σ : RStore Expression}
    {x : CoreIdent} {v : Expression.Expr} (hσ : StoreIn pre n σ)
    (hx : isSymName pre x = false) (hv : VarsIn pre n v) :
    StoreIn pre n (RStore.update σ x v) := by
  intro y w hy
  unfold RStore.update at hy
  split at hy
  · rename_i h; subst h; cases hy; exact ⟨hx, hv⟩
  · exact hσ y w hy

/-- An `exprOKA` term has ground annotations and operators annotated consistently with `F`. -/
private theorem exprOKA_vals {pre : String} {F : Lambda.Factory CoreLParams}
    {e : Expression.Expr} (h : exprOKA pre F e = true) : e.AnnGround ∧ OpsConsistent F e := by
  simp only [exprOKA, Bool.and_eq_true] at h
  exact ⟨DefInline.annGround_ground h.1.2, opsConsistent_of_opsInstantiated h.2⟩

/-- A `tyGroundScheme` type scheme's monotype is ground. -/
private theorem tyG_ground {ty : Expression.Ty} (h : tyGroundScheme ty = true) :
    ∀ mty, ty.toMonoType? = some mty → mty.IsGround := by
  intro mty hm
  simp only [tyGroundScheme, hm, decide_eq_true_eq] at h
  exact h

/-- `symEval` of an `exprOKA` term on an `EnvIn` environment gives a known term with ground,
    consistent annotations. -/
private theorem symEval_ok {n : NameSet} {env : @IEnv Expression
    (symLang c)} {e v : Expression.Expr}
    (hn : EnvIn c F n env) (he : exprOKA c.pre F e = true)
    (hv : symEval c (@IEnv.factory _ (symLang c) env)
      (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)) e = some v) :
    VarsIn c.pre n v ∧ v.AnnGround ∧ OpsConsistent F v := by
  rw [hn.2.2.2.1] at hv
  have hg := exprOKA_vals he
  exact ⟨symEval_varsIn hn.2.1.sound hn.1 hn.2.2.1 he hv,
    symEval_vals hn.2.1 hn.2.2.2.2 hg.1 hg.2 hv⟩

/-- One base command keeps the store `StoreIn` the names the path knows, with terms
    `StoreValsGround`. -/
private theorem fk_stepBase (fuel : Nat) (env : @IEnv Expression (symLang c))
    (base : Imperative.Cmd Expression) (hb : cmdOKA c.pre F (.cmd base) = true) :
    Fk c B (fun n => EnvIn c F n env) (stepBase c fuel env base)
      (fun σ' n => StoreIn c.pre n (@IStore.get Expression (symLang c) _ σ') ∧
        StoreValsGround F (@IStore.get Expression (symLang c) _ σ') ∧ EnvIn c F n env) := by
  letI := symLang c
  have hmono : MonoK (fun n => EnvIn c F n env) := fun _ _ h hk hn => hn.mono h hk
  have hupd : ∀ n (x : CoreIdent) (v : Expression.Expr), EnvIn c F n env →
      isSymName c.pre x = false → VarsIn c.pre n v → v.AnnGround ∧ OpsConsistent F v →
      StoreIn c.pre n (env.store.update x v).get ∧ StoreValsGround F (env.store.update x v).get ∧
        EnvIn c F n env := fun n x v hn hx hv hg =>
    ⟨by rw [IStore.get_update]; exact storeIn_update hn.1 hx hv,
      by rw [IStore.get_update]; exact valsG_update hn.2.2.2.2 hg, hn⟩
  have hsym : ∀ a : Expression.Expr, (∃ k ty' nm, a = mkSym c.pre k ty' nm) →
      a.AnnGround ∧ OpsConsistent F a := by
    rintro a ⟨k, ty', nm, rfl⟩
    exact ⟨trivial, trivial⟩
  letI := forkEffects c (havocName base)
  have hstore : Fk c B (fun n => EnvIn c F n env)
      (stepBaseCmdStore (m := ForkM) fuel env.factory env.store base)
      (fun σ' n => StoreIn c.pre n (@IStore.get Expression (symLang c) _ σ') ∧
        StoreValsGround F (@IStore.get Expression (symLang c) _ σ') ∧ EnvIn c F n env) := by
    unfold stepBaseCmdStore
    cases base with
    | init name ty e md =>
      simp only [cmdOKA, Bool.and_eq_true, Bool.not_eq_true'] at hb
      cases e with
      | det e =>
        simp only [guardOKA] at hb
        dsimp only [InterpMeter.evalE_unmetered]
        split
        · exact ForkM.Triple.throw _
        · split
          · exact ForkM.Triple.throw _
          · rename_i v hv
            split
            · exact ForkM.Triple.pure _ fun n hn =>
                hupd _ name v hn hb.1.1 (symEval_ok hn hb.1.2 hv).1 (symEval_ok hn hb.1.2 hv).2
            · exact ForkM.Triple.throw _
      | nondet =>
        dsimp only
        split
        · exact ForkM.Triple.throw _
        · exact ForkM.Triple.bind (fk_choose hmono _ _ _ _ fun _ _ => tyG_ground hb.2) fun v =>
            ForkM.Triple.pure _ fun n hn => hupd _ name v hn.2 hb.1.1 hn.1.1 (hsym v hn.1.2)
    | set name e md =>
      simp only [cmdOKA] at hb
      cases e with
      | det e =>
        simp only [guardOKA] at hb
        dsimp only [InterpMeter.evalE_unmetered]
        split
        · exact ForkM.Triple.throw _
        · rename_i old hold
          split
          · exact ForkM.Triple.throw _
          · rename_i v hv
            split
            · exact ForkM.Triple.pure _ fun n hn =>
                hupd _ name v hn (hn.1 name old hold).1 (symEval_ok hn hb hv).1
                  (symEval_ok hn hb hv).2
            · exact ForkM.Triple.throw _
      | nondet =>
        dsimp only
        split
        · exact ForkM.Triple.throw _
        · rename_i old hold
          split
          · exact ForkM.Triple.throw _
          · rename_i ty hty
            refine ForkM.Triple.bind (fk_choose hmono _ _ _ _ fun n hn =>
              typeOf_ground hn.2.2.1 (hn.1 name old hold).2 (hn.2.2.2.2 name old hold).1 hty)
              fun v => ?_
            split
            · exact ForkM.Triple.pure _ fun n hn =>
                hupd _ name v hn.2 (hn.2.1 name old hold).1 hn.1.1 (hsym v hn.1.2)
            · exact ForkM.Triple.throw _
    | assert l e md | assume l e md | cover l e md =>
      simp only [cmdOKA] at hb
      dsimp only
      refine ForkM.Triple.bind
        (ForkM.Triple.forM _ _ fun ev hev =>
          fk_emit (B := B) (Pre := fun n => EnvIn c F n env) _ ev fun n hn => ?_) fun _ =>
          ForkM.Triple.pure _ fun n hn => ⟨hn.1, hn.2.2.2.2, hn⟩
      simp only [Cmd.rEmittedEvents, List.mem_cons, List.not_mem_nil, or_false] at hev
      subst hev
      exact ⟨hn.1, hn.2.2.2.1 ▸ hb, hn.sound, hn.2.2.1⟩
  have hmono2 : ∀ σ' : @IStore Expression (symLang c), MonoK (fun n =>
      StoreIn c.pre n (@IStore.get Expression (symLang c) _ σ') ∧
        StoreValsGround F (@IStore.get Expression (symLang c) _ σ') ∧ EnvIn c F n env) :=
    fun _ _ _ h hk hn => ⟨hn.1.mono h, hn.2.1, hn.2.2.mono h hk⟩
  unfold stepBase
  refine ForkM.Triple.bind hstore fun σ' => ?_
  dsimp only
  split
  · rename_i x _
    split
    · rename_i v hv
      refine ForkM.Triple.bind (ForkM.Triple.conseq (fk_nameValue (hmono2 σ') x v F)
        (fun n hn => ⟨hn, (hn.1 x v hv).2, hn.2.1 x v hv⟩) (fun _ _ h => h)) fun t => ?_
      exact ForkM.Triple.pure _ fun n hn => ⟨by
        rw [IStore.get_update]
        exact storeIn_update hn.2.1 (hn.2.1 x v hv).1 hn.1.1, by
        rw [IStore.get_update]
        exact valsG_update hn.2.2.1 hn.1.2, hn.2.2.2⟩
    · exact ForkM.Triple.pure _ fun _ hn => hn
  · exact ForkM.Triple.pure _ fun _ hn => hn

/-- A command step of `symStepCmd` ends at a terminal configuration with the store below the
    counter. -/
private theorem fk_symStepCmd (fuel : Nat) (env : @IEnv Expression (symLang c)) (cmd : Command)
    (hc : cmdOKA c.pre F cmd = true) :
    Fk c B (fun n => EnvIn c F n env) (symStepCmd c fuel env cmd)
      (fun k n => ∃ σ', k = @IConfig.terminal Expression (symLang c) Command
          (@IEnv.mk _ (symLang c) σ' (@IEnv.factory _ (symLang c) env)) ∧
        EnvIn c F n (@IEnv.mk _ (symLang c) σ' (@IEnv.factory _ (symLang c) env))) := by
  letI := symLang c
  cases cmd with
  | call _ _ _ => exact ForkM.Triple.throw _
  | cmd base =>
    show Fk c B _ (stepBase c fuel env base >>= fun store => pure _) _
    exact ForkM.Triple.bind (fk_stepBase fuel env base hc) fun σ' =>
      ForkM.Triple.pure _ fun n hn => ⟨σ', rfl, hn.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2.1,
          hn.2.1⟩

/-! ## Structured configurations -/

/-- The statements a structured configuration has still to run mention no name with the symbol
    prefix, and every store it holds (each environment's and each block's parent store) is
    `StoreIn pre n` under a well-formed factory. -/
@[expose] public def CfgIn (c : ExploreCfg) (F : Lambda.Factory CoreLParams) (n : NameSet) :
    StmtConfig c → Prop
  | @IConfig.stmt _ (symLang c) _ s ρ => Stmt.allSubstmts (stmtOKA c.pre F) s = true ∧
      EnvIn c F n ρ
  | @IConfig.stmts _ (symLang c) _ ss ρ => BlockOKA c.pre F ss ∧ EnvIn c F n ρ
  | @IConfig.terminal _ (symLang c) _ ρ => EnvIn c F n ρ
  | @IConfig.exiting _ (symLang c) _ _ ρ => EnvIn c F n ρ
  | @IConfig.block _ (symLang c) _ _ fr inner =>
    StoreIn c.pre n (@IStore.get _ (symLang c) _ (@ScopeFrame.parent _ (symLang c) fr)) ∧
      CfgIn c F n inner
  | @IConfig.seq _ (symLang c) _ inner rest => CfgIn c F n inner ∧ BlockOKA c.pre F rest
  | @IConfig.seqs _ (symLang c) _ inner _ => CfgIn c F n inner

/-- `CfgIn` holds at every larger counter. -/
theorem CfgIn.mono {n m : NameSet} (hnm : NameSubset n m) (hm : KnownFunctional m) :
    ∀ {k : StmtConfig c}, CfgIn c F n k → CfgIn c F m k := by
  intro k
  induction k with
  | stmt => exact fun h => ⟨h.1, h.2.mono hnm hm⟩
  | stmts => exact fun h => ⟨h.1, h.2.mono hnm hm⟩
  | terminal => exact fun h => EnvIn.mono h hnm hm
  | exiting => exact fun h => EnvIn.mono h hnm hm
  | block _ _ _ ih => exact fun h => ⟨h.1.mono hnm, ih h.2⟩
  | seq _ _ ih => exact fun h => ⟨ih h.1, h.2⟩
  | seqs _ _ ih => exact fun h => ih h

/-- The statement a `CfgIn` configuration runs next is `stmtOKA` throughout. -/
private theorem cfgIn_deepest {n : NameSet} :
    ∀ {k : StmtConfig c} {s : Statement} {env : @IEnv Expression (symLang c)}, CfgIn c F n k →
      deepest k = (letI := symLang c; .stmt s env) →
        Stmt.allSubstmts (stmtOKA c.pre F) s = true := by
  letI := symLang c
  intro k
  induction k with
  | stmt s' e =>
    intro s env h hd
    simp only [deepest, IConfig.stmt.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    exact h.1
  | block _ _ _ ih => exact fun h hd => ih h.2 (by simpa only [deepest] using hd)
  | seq _ _ ih => exact fun h hd => ih h.1 (by simpa only [deepest] using hd)
  | seqs _ _ ih => exact fun h hd => ih h (by simpa only [deepest] using hd)
  | _ => intro s env _ hd; simp [deepest] at hd

/-- The step input of a `CfgIn` configuration records only ground types when the path does. -/
private theorem stepInput_types {n : NameSet} {k : StmtConfig c} {st : PathState} {seed : Nat}
    (h : CfgIn c F n k) (ht : ∀ (y : CoreIdent) (τ : LMonoTy), st.types[y]? = some τ → τ.IsGround) :
    ∀ (y : CoreIdent) (τ : LMonoTy), (stepInput (structuredShape c) k st seed).types[y]? = some τ →
      τ.IsGround := by
  intro y τ hy
  simp only [stepInput] at hy
  split at hy
  · rename_i x mty hdec
    by_cases hyx : x = y
    · subst hyx
      rw [Std.TreeMap.getElem?_insert_self] at hy
      cases hy
      obtain ⟨ty0, e, md, env, hd, hm⟩ := declares_spec hdec
      have h1 := cfgIn_deepest h hd
      rw [Stmt.allSubstmts_cmd] at h1
      simp only [stmtOKA, cmdOKA, Bool.and_eq_true] at h1
      exact tyG_ground h1.2 _ hm
    · rw [Std.TreeMap.getElem?_insert, ite_eq_right (mt Std.LawfulEqCmp.eq_of_compare hyx)] at hy
      exact ht y τ hy
  · exact ht y τ hy

/-- Dropping names keeps `StoreIn`. -/
private theorem storeIn_dropVars {pre : String} {n : NameSet} {σ : RStore Expression}
    (D : List CoreIdent) (h : StoreIn pre n σ) : StoreIn pre n (RStore.dropVars D σ) := by
  intro x v hv
  unfold RStore.dropVars at hv
  split at hv
  · cases hv
  · exact h x v hv

/-- Projecting onto the names of a parent store keeps `StoreIn`. -/
private theorem storeIn_project {pre : String} {n : NameSet} {σ : RStore Expression}
    (σp : RStore Expression) (h : StoreIn pre n σ) :
    StoreIn pre n (RStore.project σp σ) := by
  intro x v hv
  unfold RStore.project at hv
  split at hv
  · exact h x v hv
  · cases hv

/-- The store after leaving a block is `StoreValsGround` when the inner store is. -/
private theorem valsG_exit {F : Lambda.Factory CoreLParams}
    (fr : @ScopeFrame Expression (symLang c))
    (σ : @IStore Expression (symLang c)) (h : StoreValsGround F (@IStore.get _ (symLang c) _ σ)) :
    StoreValsGround F (@IStore.get _ (symLang c) _ (@ScopeFrame.exit _ (symLang c) _ fr σ)) := by
  letI := symLang c
  unfold ScopeFrame.exit
  split
  · rw [IStore.get_drop]
    intro x v hv
    unfold RStore.dropVars at hv
    split at hv
    · cases hv
    · exact h x v hv
  · rw [IStore.get_ofStore]
    intro x v hv
    unfold RStore.project at hv
    split at hv
    · exact h x v hv
    · cases hv

/-- The store after leaving a block is `StoreIn` when the inner store is. -/
private theorem storeIn_exit {n : NameSet} (fr : @ScopeFrame Expression (symLang c))
    (σ : @IStore Expression (symLang c))
    (h : StoreIn c.pre n (@IStore.get _ (symLang c) _ σ)) :
    StoreIn c.pre n (@IStore.get _ (symLang c) _ (@ScopeFrame.exit _ (symLang c) _ fr σ)) := by
  letI := symLang c
  unfold ScopeFrame.exit
  split
  · rw [IStore.get_drop]; exact storeIn_dropVars _ h
  · rw [IStore.get_ofStore]; exact storeIn_project _ h

/-- Resolving a guard that mentions no symbol name, on a store known, keeps a
    monotone precondition. -/
private theorem fk_resolveGuard {Pre : NameSet → Prop} (hPre : MonoK Pre) (fuel : Nat)
    (env : @IEnv Expression (symLang c)) (g : ExprOrNondet Expression)
    (hg : guardOKA c.pre F g = true) (hPE : ∀ n, Pre n → EnvIn c F n env) :
    Fk c B Pre (@resolveGuard Expression ForkM _ _ (symLang c) _ (forkEffects c) _ _ fuel env g)
      (fun _ => Pre) := by
  cases g with
  | det e =>
    simp only [guardOKA] at hg
    unfold resolveGuard
    dsimp only [InterpMeter.evalE_unmetered]
    split
    · rename_i v hv
      split
      · exact ForkM.Triple.pure _ fun _ h => h
      · exact ForkM.Triple.pure _ fun _ h => h
      · exact fk_branch _ _ _ fun n hn => (symEval_ok (hPE n hn) hg hv).1
    · exact ForkM.Triple.throw _
  | nondet =>
    unfold resolveGuard
    dsimp only
    refine ForkM.Triple.bind (fk_choose hPre _ _ _ _ fun _ _ mty h => by
      cases h; decide) fun v => ?_
    split
    · exact ForkM.Triple.pure _ fun _ h => h.2
    · exact ForkM.Triple.pure _ fun _ h => h.2
    · exact ForkM.Triple.throw _

/-- One `stepInterp` step from a configuration `CfgIn` its counter gives configurations
    `CfgIn` theirs. -/
private theorem fk_stepInterp (fuel : Nat) (k : StmtConfig c) :
    Fk c B (fun n => CfgIn c F n k)
      (@stepInterp Expression Command ForkM _ _ _ (symLang c) _ _ (forkEffects c) _ _
        (symStepCmd c) fuel k)
      (fun k' n => CfgIn c F n k') := by
  induction k with
  | stmt stmt env =>
    cases stmt with
    | cmd cmd =>
      refine ForkM.Triple.of_pre (fun n h => h.1) fun ht => ?_
      rw [Stmt.allSubstmts_cmd] at ht
      exact ForkM.Triple.conseq (fk_symStepCmd fuel env cmd ht) (fun _ h => h.2)
        fun _ _ ⟨_, h1, h2⟩ => h1 ▸ h2
    | block l body md =>
      refine ForkM.Triple.pure _ fun n h => ?_
      obtain ⟨h1, h2⟩ := h
      rw [Stmt.allSubstmts_block, Bool.and_eq_true] at h1
      exact ⟨h2.1, h1.2, h2⟩
    | ite g t e md =>
      refine ForkM.Triple.of_pre (fun n h => h.1) fun ht => ?_
      rw [Stmt.allSubstmts_ite, Bool.and_eq_true, Bool.and_eq_true] at ht
      refine ForkM.Triple.bind (fk_resolveGuard
          (fun _ _ h hk hn => CfgIn.mono h hk hn) fuel env g ht.1
        fun _ h => h.2) fun b => ForkM.Triple.pure _ fun n h => ?_
      refine ⟨h.2.1, ?_, h.2⟩
      split
      · exact ht.2.1
      · exact ht.2.2
    | loop g m i body md =>
      refine ForkM.Triple.of_pre (fun n h => h.1)
        fun ht => ?_
      have ht' := ht
      rw [Stmt.allSubstmts_loop, Bool.and_eq_true] at ht'
      refine ForkM.Triple.bind (fk_resolveGuard
          (fun _ _ h hk hn => CfgIn.mono h hk hn) fuel env g ht'.1
        fun _ h => h.2) fun b => ForkM.Triple.pure _ fun n h => ?_
      split
      · exact ⟨⟨h.2.1, ht'.2, h.2⟩, by simp [BlockOKA, Block.allSubstmts_cons, ht,
          Block.allSubstmts_nil]⟩
      · exact h.2
    | exit l md => exact ForkM.Triple.pure _ fun _ h => h.2
  | stmts ss env =>
    match ss with
    | [] => exact ForkM.Triple.pure _ fun _ h => h.2
    | [s] =>
      refine ForkM.Triple.pure _ fun n h => ?_
      have h1 := h.1
      simp only [BlockOKA, Block.allSubstmts_cons, Bool.and_eq_true] at h1
      exact ⟨h1.1, h.2⟩
    | s :: s' :: rest =>
      refine ForkM.Triple.pure _ fun n h => ?_
      have h1 := h.1
      simp only [BlockOKA, Block.allSubstmts_cons, Bool.and_eq_true] at h1
      exact ⟨⟨h1.1, h.2⟩, by simp [BlockOKA, Block.allSubstmts_cons, h1.2]⟩
  | terminal => exact ForkM.Triple.pure _ fun _ h => h
  | exiting => exact ForkM.Triple.pure _ fun _ h => h
  | seq inner rest ih =>
    cases inner with
    | terminal env => exact ForkM.Triple.pure _ fun _ h => ⟨h.2, h.1⟩
    | exiting l env => exact ForkM.Triple.pure _ fun _ h => h.1
    | _ =>
      exact ForkM.Triple.bind (fk_frame ih (R := fun _ => BlockOKA c.pre F rest) fun _ _ _ _ h => h)
        fun _ => ForkM.Triple.pure _ fun _ h => h
  | seqs inner k ih =>
    cases inner with
    | terminal env => cases k <;> exact ForkM.Triple.pure _ fun _ h => ⟨Block.allSubstmts_nil _, h⟩
    | exiting l env => cases k <;> exact ForkM.Triple.pure _ fun _ h => h
    | _ =>
      refine ForkM.Triple.bind ih fun i => ?_
      cases i <;> exact ForkM.Triple.pure _ fun _ h => h
  | block label frame inner ih =>
    cases inner with
    | terminal env =>
      exact ForkM.Triple.pure _ fun _ h => ⟨storeIn_exit frame _ h.2.1, h.2.2.1, h.2.2.2.1,
          h.2.2.2.2.1,
        valsG_exit frame _ h.2.2.2.2.2⟩
    | exiting l env =>
      show Fk c B _ (if label = some l then pure _ else pure _) _
      split
      · exact ForkM.Triple.pure _ fun _ h => ⟨storeIn_exit frame _ h.2.1, h.2.2.1, h.2.2.2.1,
          h.2.2.2.2.1,
        valsG_exit frame _ h.2.2.2.2.2⟩
      · exact ForkM.Triple.pure _ fun _ h => ⟨storeIn_exit frame _ h.2.1, h.2.2.1, h.2.2.2.1,
          h.2.2.2.2.1,
        valsG_exit frame _ h.2.2.2.2.2⟩
    | _ =>
      refine ForkM.Triple.bind (ForkM.Triple.conseq (fk_frame ih (R := fun n => StoreIn c.pre n
          (@IStore.get _ (symLang c) _ (@ScopeFrame.parent _ (symLang c) frame)))
          fun _ _ h _ hn => hn.mono h) (fun _ h => ⟨h.2, h.1⟩) fun _ _ h => h)
        fun _ => ForkM.Triple.pure _ fun _ h => ⟨?_, h.1⟩
      rw [record_parent]; exact h.2

end Known

/-! ### One step -/

/-- From `st` to `st'`: if every obligation of `st` keeps a suffix of `st`'s choices, every
    obligation of `st'` keeps one of `st'`'s, and `st'` extends `st`'s choices. -/
private def ChSuf (st st' : PathState) : Prop :=
  ((∀ o ∈ st.segment, o.choices <:+ st.choices) →
    ∀ o ∈ st'.segment, o.choices <:+ st'.choices) ∧ st.choices <:+ st'.choices

/-- `ChSuf` is a `StepRel`. -/
private instance (c : ExploreCfg) : StepRel c ChSuf where
  refl _ := ⟨id, List.suffix_refl _⟩
  trans h₁ h₂ := ⟨fun h => h₂.1 (h₁.1 h), h₁.2.trans h₂.2⟩
  choose _ _ _ := ⟨fun h o ho => (h o ho).trans (List.suffix_cons _ _), List.suffix_cons _ _⟩
  pc _ _ := ⟨id, List.suffix_refl _⟩
  record st o _ _ hc := ⟨fun h o' ho' => by
    rcases List.mem_cons.1 ho' with rfl | ho'
    · exact hc ▸ List.suffix_refl _
    · exact h o' ho', List.suffix_refl _⟩
  name _ _ _ _ := ⟨id, List.suffix_refl _⟩

/-- **A structured step keeps what a path knows** (`PathIn`, `CfgIn`): every outcome is
    `PathIn`, a continuing outcome's configuration is `CfgIn` the names the outcome knows, and
    the outcome knows every name the start knows. -/
private theorem structured_step_known {c : ExploreCfg} {B : NameSet} (fuel : Nat) (k : StmtConfig c)
    (st : PathState) (hk : CfgIn c F (PathKnown B st) k) (hs : PathIn c.pre B st) :
    ∀ o ∈ (structuredShape c).step fuel k c st,
      PathIn c.pre B o.2 ∧ (∀ k', o.1 = .ok k' → CfgIn c F (PathKnown B o.2) k') ∧
        NameSubset (PathKnown B st) (PathKnown B o.2) :=
  fun o ho =>
    have ⟨h1, h2, h3⟩ := fk_stepInterp fuel k st hk hs o ho
    ⟨h1, h3, h2⟩

/-! ## Scoping in the run -/

/-- Definitions each of a symbol at its own index, below `N`, at distinct indices. -/
@[expose] public def DefForm (pre : String) (N : Nat) (defs : List Def) : Prop :=
  (∀ d ∈ defs, d.idx < N ∧ ∃ ty name, d.sym = mkSym pre d.idx ty name) ∧
    (defs.map (·.idx)).Nodup

/-- `DefForm` holds below every larger bound. -/
private theorem DefForm.mono {pre : String} {N M : Nat} {defs : List Def}
    (h : DefForm pre N defs) (hNM : N ≤ M) : DefForm pre M defs :=
  ⟨fun d hd => ⟨Nat.lt_of_lt_of_le (h.1 d hd).1 hNM, (h.1 d hd).2⟩, h.2⟩

/-- `DefForm` holds of a suffix. -/
private theorem DefForm.suffix {pre : String} {N : Nat} {defs defs' : List Def}
    (h : DefForm pre N defs) (hs : defs' <:+ defs) : DefForm pre N defs' :=
  ⟨fun d hd => h.1 d (hs.subset hd), (hs.sublist.map _).nodup h.2⟩

/-- The names of the symbol `mkSym pre k ty name`. -/
private theorem freeVars_mkSym {pre : String} {k : Nat} {ty : LMonoTy} {name : String}
    {p : CoreIdent × Option LMonoTy} (h : p ∈ LExpr.freeVars (mkSym pre k ty name)) :
    p.1 = symIdent pre k name := by
  simp only [mkSym_eq, LExpr.freeVars_read_identifier, List.mem_singleton] at h
  subst h; rfl

/-- What a step creates, from `st` with definitions `DefForm` its counter: the definitions of
    the outcome `st'` are `DefForm` its counter, each one of `st`'s or at `st`'s counter or
    above; a name of its choices is of `st`'s choices, or the symbol at an index from `st`'s
    counter up to below `st'`'s that no definition of `st'` has. -/
private theorem cr_facts {pre : String} {st st' : PathState} (hc : CounterGrows pre st st')
    (hd : DefForm pre st.next st.defs) :
    DefForm pre st'.next st'.defs ∧ (∀ d ∈ st'.defs, d ∈ st.defs ∨ st.next ≤ d.idx) ∧
      ∀ x, ChVars st'.choices x → ChVars st.choices x ∨
        ∃ k name, st.next ≤ k ∧ k < st'.next ∧ x.1 = symIdent pre k name ∧
          ∀ d ∈ st'.defs, d.idx ≠ k := by
  obtain ⟨hle, nc, nd, hch, hdefs, hnd, hr, hs⟩ := hc
  rw [hdefs]
  have hnd' : (nd.map (·.idx)).Nodup := (List.nodup_append.1 hnd).2.1
  refine ⟨⟨fun d hd' => ?_, ?_⟩, fun d hd' => ?_, fun x hx => ?_⟩
  · rcases List.mem_append.1 hd' with h | h
    · exact ⟨(hs d h).2.1, (hs d h).2.2⟩
    · exact ⟨Nat.lt_of_lt_of_le (hd.1 d h).1 hle, (hd.1 d h).2⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨hnd', hd.2, fun a ha b hb hab => ?_⟩
    obtain ⟨d1, h1, rfl⟩ := List.mem_map.1 ha
    obtain ⟨d2, h2, rfl⟩ := List.mem_map.1 hb
    have := (hs d1 h1).1
    have := (hd.1 d2 h2).1
    omega
  · rcases List.mem_append.1 hd' with h | h
    · exact Or.inr (hs d h).1
    · exact Or.inl h
  · obtain ⟨e, he, hv⟩ := hx
    rw [hch] at he
    rcases List.mem_append.1 he with h | h
    · obtain ⟨t, ht, hte⟩ := List.mem_map.1 h
      cases hte
      refine Or.inr ⟨t.1, t.2.2, (hr t ht).1, (hr t ht).2, freeVars_mkSym hv, fun d hd' => ?_⟩
      rcases List.mem_append.1 hd' with h' | h'
      · intro heq
        exact (List.nodup_append.1 hnd).2.2 _ (List.mem_map.2 ⟨t, ht, rfl⟩) _
          (List.mem_map.2 ⟨d, h', rfl⟩) heq.symm
      · have := (hd.1 d h').1
        have := (hr t ht).1
        omega
    · exact Or.inl ⟨e, h, hv⟩

/-- Every obligation of a chain lies at a point the chain's end extends. -/
private theorem SegChain.mem_ext : ∀ {a b : Snap} {os : List Obl}, SegChain a os b →
    ∀ o ∈ os, SnapExt o.snap b
  | _, _, [], _, o, h => by cases h
  | _, _, _ :: _, h, o, ho => by
    rcases List.mem_cons.1 ho with rfl | ho
    · exact h.2
    · exact (SegChain.mem_ext h.1 o ho).trans h.2

/-! ## The tree -/

/-- A node without its status. -/
private def strip (n : Node) :
    Option Nat × Option Expression.Expr × Snap × Array Obl × Option Nat :=
  (n.parent, n.cond, n.startSnap, n.obls, n.cont)

/-- Two trees that agree at every index up to the nodes' statuses. -/
private def Strip (a b : Array Node) : Prop := ∀ k : Nat, a[k]?.map strip = b[k]?.map strip

/-- `Strip` is reflexive. -/
private theorem Strip.refl (a : Array Node) : Strip a a := fun _ => rfl

/-- `Strip` is symmetric. -/
private theorem Strip.symm {a b : Array Node} (h : Strip a b) : Strip b a := fun k => (h k).symm

/-- `Strip` is transitive. -/
private theorem Strip.trans {a b c : Array Node} (h₁ : Strip a b) (h₂ : Strip b c) : Strip a c :=
  fun k => (h₁ k).trans (h₂ k)

/-- A node of `a` has a node of `b` at its index with the same parts. -/
private theorem Strip.get {a b : Array Node} (h : Strip a b) {k : Nat} {n : Node}
    (hk : a[k]? = some n) : ∃ m, b[k]? = some m ∧ strip m = strip n := by
  have := h k
  rw [hk] at this
  cases hb : b[k]? with
  | none => rw [hb] at this; cases this
  | some m => rw [hb] at this; exact ⟨m, rfl, (Option.some.inj this).symm⟩

/-- Nodes with the same parts have the same parent, points, obligations and continuation. -/
private theorem strip_eq {m n : Node} (h : strip m = strip n) :
    m.parent = n.parent ∧ m.startSnap = n.startSnap ∧ m.obls = n.obls ∧ m.cont = n.cont ∧
      m.lastSnap = n.lastSnap := by
  simp only [strip, Prod.mk.injEq] at h
  obtain ⟨h1, -, h3, h4, h5⟩ := h
  exact ⟨h1, h3, h4, h5, by simp only [Node.lastSnap, h3, h4]⟩

/-- Setting a status keeps the parts of every node. -/
private theorem strip_setStatus (nodes : Array Node) (i : Nat) (st : NodeStatus) :
    Strip (setStatus nodes i st) nodes := by
  intro k
  unfold setStatus
  rw [Array.getElem?_modify]
  split
  · rename_i h; subst h; cases nodes[i]? <;> rfl
  · rfl

/-- `NoCont` depends only on the nodes' parts. -/
private theorem NoCont.strip {a b : Array Node} (h : Strip a b) (hb : NoCont b) : NoCont a :=
  fun i n hi => by
    obtain ⟨m, hm, he⟩ := h.get hi
    exact (strip_eq he).2.2.2.1 ▸ hb i m hm

/-- `IsLeaf` depends only on the nodes' parts. -/
private theorem IsLeaf.strip {a b : Array Node} (h : Strip a b) {i : Nat} (hb : IsLeaf b i) :
    IsLeaf a i := fun k n hk => by
  obtain ⟨m, hm, he⟩ := h.get hk
  exact (strip_eq he).1 ▸ hb k m hm

/-- `TreeShaped` depends only on the nodes' parts. -/
private theorem TreeShaped.strip {a b : Array Node} (h : Strip a b) (hb : TreeShaped b) :
    TreeShaped a where
  inNode i n hi := by
    obtain ⟨m, hm, he⟩ := h.get hi
    obtain ⟨-, h2, h3, -, -⟩ := strip_eq he
    have := hb.inNode i m hm
    rw [h2, h3] at this
    exact this
  parent i n p hi hp := by
    obtain ⟨m, hm, he⟩ := h.get hi
    obtain ⟨h1, h2, -, -, -⟩ := strip_eq he
    obtain ⟨hlt, np, hnp, hx⟩ := hb.parent i m p hm (h1 ▸ hp)
    obtain ⟨na, hna, hea⟩ := h.symm.get hnp
    exact ⟨hlt, na, hna, (strip_eq hea).2.2.2.2 ▸ h2 ▸ hx⟩
  cont i n c hi hc := by
    obtain ⟨m, hm, he⟩ := h.get hi
    obtain ⟨-, -, -, h4, h5⟩ := strip_eq he
    obtain ⟨hlt, nc, hnc, hp, hx⟩ := hb.cont i m c hm (h4 ▸ hc)
    obtain ⟨na, hna, hea⟩ := h.symm.get hnc
    obtain ⟨g1, g2, -, -, -⟩ := strip_eq hea
    exact ⟨hlt, na, hna, g1 ▸ hp, g2 ▸ h5 ▸ hx⟩
  roots i n hi hp := by
    obtain ⟨m, hm, he⟩ := h.get hi
    rcases hb.roots i m hm ((strip_eq he).1 ▸ hp) with h0 | ⟨j, nj, hj, hc⟩
    · exact Or.inl h0
    · obtain ⟨na, hna, hea⟩ := h.symm.get hj
      exact Or.inr ⟨j, na, hna, (strip_eq hea).2.2.2.1 ▸ hc⟩

/-! ### Chains of points -/

/-- Each point of the list extends the one before. -/
private def Chained : List Snap → Prop
  | [] | [_] => True
  | a :: b :: l => SnapExt a b ∧ Chained (b :: l)

/-- `Chained` is `TreeShaped.inNode`'s form. -/
private theorem chained_iff : ∀ l : List Snap,
    Chained l ↔ ∀ a b, (a, b) ∈ l.zip l.tail → SnapExt a b
  | [] => by simp [Chained]
  | [_] => by simp [Chained]
  | a :: b :: l => by
    rw [Chained, chained_iff (b :: l)]
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩ x y (⟨rfl, rfl⟩ | h)
      · exact h1
      · exact h2 x y h
    · intro h
      exact ⟨h a b (Or.inl ⟨rfl, rfl⟩), fun x y hxy => h x y (Or.inr hxy)⟩

/-- A chain stays one with a point at its end that extends its last. -/
private theorem chained_append_single : ∀ (l : List Snap) (x : Snap), Chained l →
    (∀ y, l.getLast? = some y → SnapExt y x) → Chained (l ++ [x])
  | [], _, _, _ => trivial
  | [a], x, _, h => ⟨h a rfl, trivial⟩
  | a :: b :: l, x, hc, h => ⟨hc.1, chained_append_single (b :: l) x hc.2 fun y hy =>
      h y (by rw [List.getLast?_cons_cons]; exact hy)⟩

/-- The obligations of a chain from `a` to `b`, oldest first, extend a chain whose last point
    `a` extends; the result's last point `b` extends. -/
private theorem chained_seg : ∀ (os : List Obl) (l : List Snap) (y a b : Snap), Chained l →
    l.getLast? = some y → SnapExt y a → SegChain a os b →
    Chained (l ++ os.reverse.map Obl.snap) ∧
      ∃ z, (l ++ os.reverse.map Obl.snap).getLast? = some z ∧ SnapExt z b
  | [], l, y, a, b, hc, hy, hya, hs => ⟨by simpa using hc, y, by simpa using hy, hya.trans hs⟩
  | o :: os, l, y, a, b, hc, hy, hya, hs => by
    obtain ⟨h1, z, hz, hzo⟩ := chained_seg os l y a o.snap hc hy hya hs.1
    have he : l ++ (o :: os).reverse.map Obl.snap =
        (l ++ os.reverse.map Obl.snap) ++ [o.snap] := by simp
    rw [he]
    refine ⟨chained_append_single _ _ h1 fun y' hy' => ?_, o.snap, by simp, hs.2⟩
    rw [hz] at hy'
    cases hy'
    exact hzo

/-- The points of a node: its start, then its obligations' in order. -/
private def Node.pts (n : Node) : List Snap := n.startSnap :: n.obls.toList.map Obl.snap

/-- A node's last point is the last of its points. -/
private theorem pts_getLast (n : Node) : n.pts.getLast? = some n.lastSnap := by
  simp only [Node.pts, Node.lastSnap, List.getLast?_cons, ← Array.getLast?_toList,
    List.getLast?_map]

/-! ### Changes to the tree -/

/-- Adding obligations `os` to node `i`. -/
private theorem getElem?_addObls (nodes : Array Node) (i : Nat) (os : List Obl) (k : Nat) :
    (addObls nodes i os)[k]? =
      if i = k then nodes[k]?.map fun n => { n with obls := n.obls ++ os.reverse.toArray }
      else nodes[k]? := by
  unfold addObls
  rw [Array.getElem?_modify]

/-- Adding obligations to a leaf whose points then still form a chain keeps `TreeShaped` and
    `NoCont`. -/
private theorem addObls_tree {nodes : Array Node} {i : Nat} {os : List Obl} {nd : Node}
    (hts : TreeShaped nodes) (hnc : NoCont nodes) (hle : IsLeaf nodes i)
    (hnd : nodes[i]? = some nd) (hch : Chained (nd.pts ++ os.reverse.map Obl.snap)) :
    TreeShaped (addObls nodes i os) ∧ NoCont (addObls nodes i os) := by
  have hget : ∀ (k : Nat) n, (addObls nodes i os)[k]? = some n →
      (k = i ∧ n = { nd with obls := nd.obls ++ os.reverse.toArray }) ∨
        (k ≠ i ∧ nodes[k]? = some n) := by
    intro k n hk
    rw [getElem?_addObls] at hk
    split at hk
    · rename_i h; subst h
      rw [hnd] at hk
      exact Or.inl ⟨rfl, (Option.some.inj hk).symm⟩
    · rename_i h; exact Or.inr ⟨fun h' => h h'.symm, hk⟩
  have hback : ∀ (k : Nat) n, nodes[k]? = some n → k ≠ i → (addObls nodes i os)[k]? = some n := by
    intro k n hk hne
    rw [getElem?_addObls]
    simp only [show ¬ i = k from fun h => hne h.symm, ↓reduceIte, hk]
  have hnc' : NoCont (addObls nodes i os) := fun k n hk => by
    rcases hget k n hk with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hnc _ nd hnd
    · exact hnc k n h
  refine ⟨⟨?_, ?_, fun k n c hk hc => absurd (hnc' k n hk) (by simp [hc]), ?_⟩, hnc'⟩
  · intro k n hk
    rcases hget k n hk with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · have : ({ nd with obls := nd.obls ++ os.reverse.toArray } : Node).startSnap ::
          (nd.obls ++ os.reverse.toArray).toList.map Obl.snap =
          nd.pts ++ os.reverse.map Obl.snap := by simp [Node.pts, Node.startSnap]
      dsimp only
      rw [this]
      exact (chained_iff _).1 hch
    · exact hts.inNode k n h
  · intro k n p hk hp
    rcases hget k n hk with ⟨rfl, rfl⟩ | ⟨hne, h⟩
    · obtain ⟨hlt, np, hnp, hx⟩ := hts.parent _ nd p hnd hp
      exact ⟨hlt, np, hback p np hnp (by omega), hx⟩
    · obtain ⟨hlt, np, hnp, hx⟩ := hts.parent k n p h hp
      have hpi : p ≠ i := fun hpi => hle k n h (hpi ▸ hp)
      exact ⟨hlt, np, hback p np hnp hpi, hx⟩
  · intro k n hk hp
    have hp' : ∀ m : Node, nodes[k]? = some m → m.parent = n.parent → k = 0 := by
      intro m hm hpm
      rcases hts.roots k m hm (hpm ▸ hp) with h0 | ⟨j, nj, hj, hc⟩
      · exact h0
      · exact absurd (hnc j nj hj) (by simp [hc])
    rcases hget k n hk with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact Or.inl (hp' nd hnd rfl)
    · exact Or.inl (hp' n h rfl)

/-- Adding a node with no obligations or continuation whose start extends its parent's last
    point keeps `TreeShaped` and `NoCont`. -/
private theorem push_tree {nodes : Array Node} {nd np : Node} {p : Nat} (hts : TreeShaped nodes)
    (hnc : NoCont nodes) (hpar : nd.parent = some p) (hp : nodes[p]? = some np)
    (hx : SnapExt np.lastSnap nd.startSnap) (hob : nd.obls = #[]) (hco : nd.cont = none) :
    TreeShaped (nodes.push nd) ∧ NoCont (nodes.push nd) := by
  have hpl : p < nodes.size := by
    rcases Nat.lt_or_ge p nodes.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hp; cases hp
  have hget : ∀ (k : Nat) n, (nodes.push nd)[k]? = some n →
      (k = nodes.size ∧ n = nd) ∨ (k < nodes.size ∧ nodes[k]? = some n) := by
    intro k n hk
    rw [Array.getElem?_push] at hk
    split at hk
    · rename_i h; exact Or.inl ⟨h, (Option.some.inj hk).symm⟩
    · rename_i h
      refine Or.inr ⟨?_, hk⟩
      rcases Nat.lt_or_ge k nodes.size with h' | h'
      · exact h'
      · rw [Array.getElem?_eq_none h'] at hk; cases hk
  have hback : ∀ (k : Nat) n, nodes[k]? = some n → (nodes.push nd)[k]? = some n := by
    intro k n hk
    have : k < nodes.size := by
      rcases Nat.lt_or_ge k nodes.size with h' | h'
      · exact h'
      · rw [Array.getElem?_eq_none h'] at hk; cases hk
    rw [Array.getElem?_push]
    simp only [show ¬ k = nodes.size by omega, ↓reduceIte, hk]
  have hnc' : NoCont (nodes.push nd) := fun k n hk => by
    rcases hget k n hk with ⟨-, rfl⟩ | ⟨-, h⟩
    · exact hco
    · exact hnc k n h
  refine ⟨⟨?_, ?_, fun k n c hk hc => absurd (hnc' k n hk) (by simp [hc]), ?_⟩, hnc'⟩
  · intro k n hk
    rcases hget k n hk with ⟨-, rfl⟩ | ⟨-, h⟩
    · simp [hob]
    · exact hts.inNode k n h
  · intro k n q hk hq
    rcases hget k n hk with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · rw [hpar] at hq; cases hq
      exact ⟨hpl, np, hback _ _ hp, hx⟩
    · obtain ⟨hlt, nq, hnq, hx'⟩ := hts.parent k n q h hq
      exact ⟨hlt, nq, hback _ _ hnq, hx'⟩
  · intro k n hk hq
    rcases hget k n hk with ⟨-, rfl⟩ | ⟨-, h⟩
    · rw [hpar] at hq; cases hq
    · rcases hts.roots k n h hq with h0 | ⟨j, nj, hj, hc⟩
      · exact Or.inl h0
      · exact absurd (hnc j nj hj) (by simp [hc])

/-- Adding no obligations keeps every node's parts. -/
private theorem strip_addObls_nil (nodes : Array Node) (i : Nat) :
    Strip (addObls nodes i []) nodes := by
  intro k
  rw [getElem?_addObls]
  split
  · cases nodes[k]? <;> simp [strip]
  · rfl

/-- Adding obligations keeps every node's parent. -/
private theorem parent_addObls {nodes : Array Node} {i : Nat} {os : List Obl} {k : Nat} {n : Node}
    (hk : (addObls nodes i os)[k]? = some n) : ∃ m, nodes[k]? = some m ∧ m.parent = n.parent := by
  rw [getElem?_addObls] at hk
  split at hk
  · cases hm : nodes[k]? with
    | none => rw [hm] at hk; cases hk
    | some m => rw [hm] at hk; cases hk; exact ⟨m, rfl, rfl⟩
  · exact ⟨n, hk, rfl⟩

section Place

variable {C σ : Type}

/-- The fold of `placeInTree` over several outcomes, none with obligations, each at a point
    extending the forking node's last point: it adds one leaf child per outcome, at the
    outcome's point, after the nodes before it, and keeps those up to status. -/
private theorem placeFold_shape (nodes : Array Node) (e : Entry C σ) {nd : Node}
    (hnd : nodes[e.node]? = some nd) :
    ∀ (l : List ((Out C × PathState) × Nat)) (ns : Array Node)
      (ts : List (Out C × PathState × Nat × Bool)),
      (∀ x ∈ l, x.1.2.segment = [] ∧ SnapExt nd.lastSnap x.1.2.snap) →
      TreeShaped ns → NoCont ns → nodes.size ≤ ns.size →
      (∀ j < nodes.size, ns[j]?.map strip = nodes[j]?.map strip) →
      (∀ (k : Nat) n, ns[k]? = some n → nodes.size ≤ k → n.parent = some e.node) →
      (∀ t ∈ ts, nodes.size ≤ t.2.2.1 ∧ ∃ n, ns[t.2.2.1]? = some n ∧ n.lastSnap = t.2.1.snap) →
      let r := l.foldl (fun (acc : Array Node × List (Out C × PathState × Nat × Bool))
        (x : (Out C × PathState) × Nat) =>
          let i := acc.1.size
          let ns := acc.1.push { parent := some e.node, cond := x.1.2.pc.head?.map (·.2.1),
                                 startPc := x.1.2.pc, startDefs := x.1.2.defs }
          (addObls ns i x.1.2.segment, acc.2 ++ [(x.1.1, x.1.2, i, x.2 == 0)])) (ns, ts)
      TreeShaped r.1 ∧ NoCont r.1 ∧
        (∀ j < nodes.size, r.1[j]?.map strip = nodes[j]?.map strip) ∧
        (∀ (k : Nat) n, r.1[k]? = some n → nodes.size ≤ k → n.parent = some e.node) ∧
        ∀ t ∈ r.2, nodes.size ≤ t.2.2.1 ∧ ∃ n, r.1[t.2.2.1]? = some n ∧ n.lastSnap = t.2.1.snap
  | [], _, _, _, h1, h2, _, h4, h5, h6 => ⟨h1, h2, h4, h5, h6⟩
  | x :: l, ns, ts, hl, h1, h2, h3, h4, h5, h6 => by
    simp only [List.foldl_cons]
    have hx := hl x (List.mem_cons_self ..)
    have hlt : e.node < nodes.size := by
      rcases Nat.lt_or_ge e.node nodes.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at hnd; cases hnd
    obtain ⟨np, hnp, hsp⟩ : ∃ np, ns[e.node]? = some np ∧ strip np = strip nd := by
      have := h4 e.node hlt
      rw [hnd] at this
      cases hm : ns[e.node]? with
      | none => rw [hm] at this; cases this
      | some m => rw [hm] at this; exact ⟨m, rfl, Option.some.inj this⟩
    let child : Node := { parent := some e.node, cond := x.1.2.pc.head?.map (·.2.1),
                          startPc := x.1.2.pc, startDefs := x.1.2.defs }
    obtain ⟨t1, n1⟩ := push_tree (nd := child) h1 h2 rfl hnp
      ((strip_eq hsp).2.2.2.2 ▸ hx.2) rfl rfl
    have hseg : x.1.2.segment = [] := hx.1
    rw [hseg]
    have hS := strip_addObls_nil (ns.push child) ns.size
    have hpush : ∀ (k : Nat), k ≠ ns.size → (ns.push child)[k]? = ns[k]? := by
      intro k hk
      rw [Array.getElem?_push]
      simp only [hk, ↓reduceIte]
    refine placeFold_shape nodes e hnd l _ _ (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      (t1.strip hS) (n1.strip hS)
      (by simp only [addObls, Array.size_modify, Array.size_push]; omega)
      (fun j hj => ?_) (fun k n hk hk' => ?_)
      (fun t ht => ?_)
    · rw [hS j, hpush j (by omega)]; exact h4 j hj
    · obtain ⟨m, hm, he⟩ := hS.get hk
      rw [← (strip_eq he).1]
      rw [Array.getElem?_push] at hm
      split at hm
      · cases hm; rfl
      · exact h5 k m hm hk'
    · rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨g1, n, hn, hl⟩ := h6 t ht
        have hne : t.2.2.1 ≠ ns.size := by
          intro h; rw [h, Array.getElem?_eq_none (Nat.le_refl _)] at hn; cases hn
        obtain ⟨m, hm, he⟩ := hS.symm.get (hpush _ hne ▸ hn)
        exact ⟨g1, m, hm, (strip_eq he).2.2.2.2.trans hl⟩
      · simp only [List.mem_singleton] at ht
        subst ht
        obtain ⟨m, hm, he⟩ := hS.symm.get (by
          rw [Array.getElem?_push]; simp only [↓reduceIte] : (ns.push child)[ns.size]? = some child)
        refine ⟨Nat.le_trans h3 (Nat.le_refl _), m, hm, ?_⟩
        rw [(strip_eq he).2.2.2.2]
        rfl

/-- What `placeInTree` does to the tree's shape, for a step from a leaf `e.node` whose last point
    the path's extends, whose outcomes grow from the path (`SegChain`) and record nothing when
    there are several: the tree stays `TreeShaped` without merged continuations, keeps every
    other node of the tree up to status, keeps every other leaf a leaf, and puts each target at
    a leaf whose last point the target's extends. -/
private theorem placeInTree_shape (nodes : Array Node) (e : Entry C σ) (outs : Outcomes C)
    (hts : TreeShaped nodes) (hnc : NoCont nodes) {nd : Node} (hnd : nodes[e.node]? = some nd)
    (hext : SnapExt nd.lastSnap e.st.snap) (hle : IsLeaf nodes e.node)
    (hg : ∀ x ∈ outs, SegChain e.st.snap x.2.segment x.2.snap)
    (h1 : outs.length ≤ 1 ∨ ∀ x ∈ outs, x.2.segment = []) :
    TreeShaped (placeInTree nodes e outs).1 ∧ NoCont (placeInTree nodes e outs).1 ∧
      (∀ j < nodes.size, j ≠ e.node →
        (placeInTree nodes e outs).1[j]?.map strip = nodes[j]?.map strip) ∧
      (∀ j, j ≠ e.node → IsLeaf nodes j → IsLeaf (placeInTree nodes e outs).1 j) ∧
      ∀ t ∈ (placeInTree nodes e outs).2, ∃ n, (placeInTree nodes e outs).1[t.2.2.1]? = some n ∧
        SnapExt n.lastSnap t.2.1.snap ∧ IsLeaf (placeInTree nodes e outs).1 t.2.2.1 := by
  have hlt : e.node < nodes.size := by
    rcases Nat.lt_or_ge e.node nodes.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hnd; cases hnd
  unfold placeInTree
  split
  · rename_i o st
    have hpts : Chained nd.pts := (chained_iff _).2 (hts.inNode _ nd hnd)
    obtain ⟨hch, z, hz, hzb⟩ := chained_seg st.segment nd.pts nd.lastSnap e.st.snap st.snap
      hpts (pts_getLast nd) hext (hg _ (List.mem_singleton_self _))
    obtain ⟨t1, n1⟩ := addObls_tree hts hnc hle hnd hch
    have hleaf : ∀ j, IsLeaf nodes j → IsLeaf (addObls nodes e.node st.segment) j :=
      fun j hj k n hk => by
        obtain ⟨m, hm, hp⟩ := parent_addObls hk
        exact hp ▸ hj k m hm
    refine ⟨t1, n1, fun j _ hj => ?_, fun j _ hj => hleaf j hj, fun t ht => ?_⟩
    · rw [getElem?_addObls]
      simp only [show ¬ e.node = j from fun h => hj h.symm, ↓reduceIte]
    · simp only [List.mem_singleton] at ht
      subst ht
      refine ⟨{ nd with obls := nd.obls ++ st.segment.reverse.toArray }, ?_, ?_, hleaf _ hle⟩
      · rw [getElem?_addObls]; simp [hnd]
      · have hp : ({ nd with obls := nd.obls ++ st.segment.reverse.toArray } : Node).pts =
            nd.pts ++ st.segment.reverse.map Obl.snap := by simp [Node.pts, Node.startSnap]
        have := pts_getLast { nd with obls := nd.obls ++ st.segment.reverse.toArray }
        rw [hp, hz] at this
        cases this
        exact hzb
  · rename_i hns
    have hseg : ∀ x ∈ outs, x.2.segment = [] := by
      rcases h1 with h | h
      · match outs, h, hns with
        | [], _, _ => intro x hx; cases hx
        | [(o, st)], _, hns => exact absurd rfl (hns o st)
      · exact h
    have hS0 := strip_setStatus nodes e.node .forked
    obtain ⟨np, hnp, hsp⟩ := hS0.symm.get hnd
    obtain ⟨g1, g2, g3, g4, g5⟩ := placeFold_shape nodes e hnd outs.zipIdx _ []
      (fun x hx => by
        have hm := List.fst_mem_of_mem_zipIdx hx
        have hs := hseg _ hm
        refine ⟨hs, hext.trans ?_⟩
        have := hg _ hm
        rw [hs] at this
        exact this)
      (hts.strip hS0) (hnc.strip hS0) (by simp [setStatus]) (fun j _ => hS0 j)
      (fun k n hk hk' => by
        rcases Nat.lt_or_ge k nodes.size with h | h
        · omega
        · rw [Array.getElem?_eq_none (by simpa [setStatus] using h)] at hk; cases hk)
      (fun t ht => by cases ht)
    have hleaf : ∀ j < nodes.size, j ≠ e.node → IsLeaf nodes j →
        IsLeaf (outs.zipIdx.foldl (fun (acc : Array Node × List (Out C × PathState × Nat × Bool))
          (x : (Out C × PathState) × Nat) =>
            let i := acc.1.size
            let ns := acc.1.push { parent := some e.node, cond := x.1.2.pc.head?.map (·.2.1),
                                   startPc := x.1.2.pc, startDefs := x.1.2.defs }
            (addObls ns i x.1.2.segment, acc.2 ++ [(x.1.1, x.1.2, i, x.2 == 0)]))
          (setStatus nodes e.node .forked, [])).1 j := by
      intro j _ hj hl k n hk hp
      rcases Nat.lt_or_ge k nodes.size with h | h
      · have := g3 k h
        rw [hk] at this
        cases hm : nodes[k]? with
        | none => rw [hm] at this; cases this
        | some m =>
          rw [hm] at this
          exact hl k m hm ((strip_eq (Option.some.inj this)).1 ▸ hp)
      · rw [g4 k n hk h] at hp; exact hj (Option.some.inj hp).symm
    refine ⟨g1, g2, fun j hj _ => g3 j hj, fun j hj hl => ?_, fun t ht => ?_⟩
    · rcases Nat.lt_or_ge j nodes.size with h | h
      · exact hleaf j h hj hl
      · intro k n hk hp
        have hpk : n.parent = some e.node := by
          rcases Nat.lt_or_ge k nodes.size with h' | h'
          · have := g3 k h'
            rw [hk] at this
            cases hm : nodes[k]? with
            | none => rw [hm] at this; cases this
            | some m =>
              rw [hm] at this
              obtain ⟨hlt', -⟩ := hts.parent k m j hm ((strip_eq (Option.some.inj this)).1 ▸ hp)
              omega
          · exact g4 k n hk h'
        rw [hpk] at hp; exact hj (Option.some.inj hp).symm
    · obtain ⟨hge, n, hn, hl⟩ := g5 t ht
      refine ⟨n, hn, hl ▸ SnapExt.refl _, fun k m hk hp => ?_⟩
      rcases Nat.lt_or_ge k nodes.size with h' | h'
      · have := g3 k h'
        rw [hk] at this
        cases hm : nodes[k]? with
        | none => rw [hm] at this; cases this
        | some m' =>
          rw [hm] at this
          obtain ⟨hlt', -⟩ := hts.parent k m' t.2.2.1 hm
            ((strip_eq (Option.some.inj this)).1 ▸ hp)
          omega
      · rw [g4 k m hk h'] at hp
        have := Option.some.inj hp
        omega

end Place

/-! ## The explorer's loop -/

section Loop

variable {scfg : ExploreCfg} {C σ : Type}

/-- The explorer's state keeps the tree shaped: the tree is `TreeShaped` with no merged
    continuations, no two paths still to run are at the same node, and each is at a leaf whose
    last point its own point extends. -/
private def TreeInv (s : DState C σ) : Prop :=
  TreeShaped s.nodes ∧ NoCont s.nodes ∧ (s.liveKeys.map (·.2.2)).Nodup ∧
    ∀ k ∈ s.liveKeys, ∃ n, s.nodes[k.2.2]? = some n ∧ SnapExt n.lastSnap k.2.1.snap ∧
      IsLeaf s.nodes k.2.2

/-- `TreeInv` carries over to a state with the same tree up to status and the same paths still
    to run up to order. -/
private theorem TreeInv.transfer {s u : DState C σ} (hn : Strip u.nodes s.nodes)
    (hk : u.liveKeys.Perm s.liveKeys) (h : TreeInv s) : TreeInv u := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1.strip hn, h2.strip hn, (hk.map _).nodup_iff.2 h3, fun k hk' => ?_⟩
  obtain ⟨n, hn', hx, hl⟩ := h4 k (hk.mem_iff.1 hk')
  obtain ⟨m, hm, he⟩ := hn.symm.get hn'
  exact ⟨m, hm, (strip_eq he).2.2.2.2 ▸ hx, hl.strip hn⟩

/-- Under the policy that never merges, placing an outcome keeps the tree up to status. -/
private theorem placeOutcome_strip {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) (s : DState C σ) (e : Entry C σ) (b : Nat) (joins : List Join)
    (o : Out C) (st : PathState) (i : Nat) (client : σ) (regions : List OpenRegion) (hs : s.WF)
    (hj : ∀ j ∈ joins, j.fork < s.waiting.size) :
    Strip (placeOutcome R s e b joins o st i client regions).nodes s.nodes := by
  have hend : ∀ (e' : Entry C σ) status, Strip (endPath R s e' status).nodes s.nodes :=
    fun e' status => by
      rw [(endPath_keys hpol hcol s e' status hs).1]; exact strip_setStatus _ _ _
  unfold placeOutcome
  cases o with
  | ok c' =>
    cases infeasibleStatus e.st.pc st with
    | none =>
      simp only [place]
      rw [(placeF_live hpol (·.key) (fun _ _ => rfl) _ s
        { cfg := c', st := { st with segment := [] }, node := i, budget := b, joins, client,
          regions } hs hj).1]
      exact Strip.refl _
    | some status => exact hend _ _
  | stop r => exact hend _ _

/-- Under the policy that never merges, placing a target keeps the tree up to status. -/
private theorem placeTarget_strip {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) (e : Entry C σ) (b : Nat) (outs : Outcomes C)
    (mkJoin : Bool → List Join) (rid N : Nat) (hj : ∀ side, ∀ j ∈ mkJoin side, j.fork < N)
    (t : Out C × PathState × Nat × Bool) (u : DState C σ) (hw : u.WF) (hz : u.waiting.size = N) :
    Strip (placeTarget R e b outs mkJoin rid t u).nodes u.nodes := by
  obtain ⟨o, st, i, side⟩ := t
  have key := fun X client regions => placeOutcome_strip hpol hcol { u with obls := X } e b
    (mkJoin side) o st i client regions hw (fun j h => hz ▸ hj side j h)
  unfold placeTarget
  dsimp only
  simp only [hcol, ↓reduceIte]
  split
  · exact key _ _ _
  · exact key _ _ _

/-- Under the policy that never merges, placing the targets of a step keeps the tree up to
    status. -/
private theorem foldr_strip {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) (e : Entry C σ) (b : Nat) (outs : Outcomes C)
    (mkJoin : Bool → List Join) (rid N : Nat) (hj : ∀ side, ∀ j ∈ mkJoin side, j.fork < N) :
    ∀ (T : List (Out C × PathState × Nat × Bool)) (u : DState C σ), u.WF →
    u.waiting.size = N → Strip (T.foldr (placeTarget R e b outs mkJoin rid) u).nodes u.nodes
  | [], _, _, _ => Strip.refl _
  | t :: T, u, hw, hz => by
    have h1 := foldr_strip hpol hcol e b outs mkJoin rid N hj T u hw hz
    obtain ⟨_, hw', hzw', _⟩ := foldr_kept (E := fun _ _ => True) (N := N)
      (fun _ _ _ _ _ => trivial) T
      (fun t' _ u' hu hzu =>
        let h := placeTarget_ok hpol hcol e b outs mkJoin rid N hj t' u' hu hzu
        ⟨h.1, h.2.1, h.2.2.1, trivial⟩) u hw hz
    simp only [List.foldr_cons]
    exact (placeTarget_strip hpol hcol e b outs mkJoin rid N hj t _ hw' hzw').trans h1

/-- The nodes of the keys the targets are placed with are among the targets' nodes, in order;
    each key is a target's, at its node and point. -/
private theorem outKeys_facts (pc : List PCEntry) :
    ∀ T : List (Out C × PathState × Nat × Bool),
      ((T.flatMap fun t => outKeys pc t.1 t.2.1 t.2.2.1).map (·.2.2)).Sublist
        (T.map (·.2.2.1)) ∧
      ∀ k ∈ T.flatMap (fun t => outKeys pc t.1 t.2.1 t.2.2.1),
        ∃ t ∈ T, k.2.2 = t.2.2.1 ∧ k.2.1.snap = t.2.1.snap
  | [] => ⟨by simp, fun k hk => by simp at hk⟩
  | t :: T => by
    obtain ⟨ih1, ih2⟩ := outKeys_facts pc T
    obtain ⟨o, st, i, side⟩ := t
    have hk : ((outKeys pc o st i).map (·.2.2)).Sublist [i] ∧
        ∀ k ∈ outKeys pc o st i, k.2.2 = i ∧ k.2.1.snap = st.snap := by
      unfold outKeys
      cases o with
      | ok c' =>
        cases infeasibleStatus pc st with
        | none =>
          exact ⟨by simp, fun k hk => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; subst hk; exact ⟨rfl, rfl⟩⟩
        | some _ => exact ⟨by simp, fun k hk => by simp at hk⟩
      | stop _ => exact ⟨by simp, fun k hk => by simp at hk⟩
    refine ⟨?_, fun k hk' => ?_⟩
    · simp only [List.flatMap_cons, List.map_append, List.map_cons]
      exact hk.1.append ih1
    · simp only [List.flatMap_cons, List.mem_append] at hk'
      rcases hk' with h | h
      · obtain ⟨a, b⟩ := hk.2 k h
        exact ⟨_, List.mem_cons_self .., a, b⟩
      · obtain ⟨t', ht', a, b⟩ := ih2 k h
        exact ⟨t', List.mem_cons_of_mem _ ht', a, b⟩

/-- Under the policy that never merges, advancing a path at a leaf whose last point it extends,
    at a node no other path still to run is at, keeps `TreeInv`, when the body's steps grow the
    path (`StepGrows`). -/
private theorem stepPath_tree {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) (hgr : StepGrows R.sh) (s : DState C σ) (e : Entry C σ)
    (hs : s.WF) (he : ∀ j ∈ e.joins, j.fork < s.waiting.size) (hI : TreeInv s)
    (hE : ∃ n, s.nodes[e.node]? = some n ∧ SnapExt n.lastSnap e.st.snap ∧ IsLeaf s.nodes e.node)
    (hfe : e.node ∉ s.liveKeys.map (·.2.2)) :
    TreeInv (stepPath R s e) := by
  have hend : ∀ status, TreeInv (endPath R s e status) := fun status => by
    obtain ⟨hn, -, hl⟩ := endPath_keys hpol hcol s e status hs
    exact hI.transfer (hn ▸ strip_setStatus _ _ _) hl
  unfold stepPath
  split
  · exact hend _
  · split
    · exact hend _
    · rename_i b _
      dsimp only
      generalize houts : R.sh.step (b + 1) e.cfg scfg (stepInput R.sh e.cfg e.st s.next)
        = outs
      split
      · exact hend _
      obtain ⟨hgrow, hone⟩ := hgr (b + 1) e.cfg e.st s.next
      rw [houts] at hgrow hone
      have hg : ∀ x ∈ outs, SegChain e.st.snap x.2.segment x.2.snap := fun x hx => by
        obtain ⟨new, h1, h2⟩ := hgrow x hx
        have : x.2.segment = new := by rw [h1]; exact List.append_nil _
        rw [this]; exact h2
      have hw2 : (recordStep R s e outs).WF := hs
      obtain ⟨_, hw3, _, hj3⟩ := openJoin_ok R.sh (recordStep R s e outs) e outs hw2 he
      obtain ⟨hn3, _, hk3⟩ := openJoin_tree R.sh (recordStep R s e outs) e outs
      generalize hoj : openJoin R.sh (recordStep R s e outs) e outs = oj at hw3 hj3 hn3 hk3
      obtain ⟨s3, mkJoin⟩ := oj
      dsimp only at hw3 hj3 hn3 hk3 ⊢
      have hn3' : s3.nodes = s.nodes := hn3
      have hk3' : s3.liveKeys = s.liveKeys := by unfold DState.liveKeys; rw [hk3]; rfl
      obtain ⟨nd, hnd, hext, hle⟩ := hE
      obtain ⟨hts, hnc, hnd', hkeys⟩ := hI
      have hlt : e.node < s.nodes.size := by
        rcases Nat.lt_or_ge e.node s.nodes.size with h | h
        · exact h
        · rw [Array.getElem?_eq_none h] at hnd; cases hnd
      obtain ⟨p1, p2, p3, p4, p5⟩ :=
        placeInTree_shape s.nodes e outs hts hnc hnd hext hle hg hone
      obtain ⟨-, -, q3, q4⟩ := placeInTree_tree s.nodes e outs hlt
      rw [hn3']
      generalize placeInTree s.nodes e outs = pt at p1 p2 p3 p4 p5 q3 q4
      obtain ⟨nodes, targets⟩ := pt
      dsimp only at p1 p2 p3 p4 p5 q3 q4 ⊢
      have hw4 : ({ s3 with nodes } : DState C σ).WF := hw3
      obtain ⟨-, -, -, f4⟩ := foldr_keys hpol hcol e b outs mkJoin s.nextRegion
        s3.waiting.size hj3 targets { s3 with nodes } hw4 rfl
      have f1 := foldr_strip hpol hcol e b outs mkJoin s.nextRegion s3.waiting.size hj3 targets
        { s3 with nodes } hw4 rfl
      generalize targets.foldr (placeTarget R e b outs mkJoin s.nextRegion) { s3 with nodes } = u
        at f1 f4 ⊢
      have hk4 : u.liveKeys.Perm
          (targets.flatMap (fun t => outKeys e.st.pc t.1 t.2.1 t.2.2.1) ++ s.liveKeys) := by
        have : ({ s3 with nodes } : DState C σ).liveKeys = s3.liveKeys := rfl
        rw [this, hk3'] at f4
        exact f4
      obtain ⟨o1, o2⟩ := outKeys_facts e.st.pc targets
      have hold : ∀ k ∈ s.liveKeys, k.2.2 < s.nodes.size ∧ k.2.2 ≠ e.node := fun k hk => by
        obtain ⟨n, hn, -, -⟩ := hkeys k hk
        refine ⟨?_, fun h => hfe (List.mem_map.2 ⟨k, hk, h⟩)⟩
        rcases Nat.lt_or_ge k.2.2 s.nodes.size with h | h
        · exact h
        · rw [Array.getElem?_eq_none h] at hn; cases hn
      refine ⟨p1.strip f1, p2.strip f1, (hk4.map _).nodup_iff.2 ?_, fun k hk => ?_⟩
      · rw [List.map_append, List.nodup_append]
        refine ⟨o1.nodup q3, hnd', fun a ha b hb hab => ?_⟩
        subst hab
        obtain ⟨t, ht, hte⟩ := List.mem_map.1 (o1.subset ha)
        obtain ⟨k', hk', hke⟩ := List.mem_map.1 hb
        obtain ⟨g1, g2⟩ := hold k' hk'
        rcases (q4 t ht).2 with h | h
        · exact g2 (hke.trans (hte.symm.trans h))
        · omega
      · have hpick : ∃ n, nodes[k.2.2]? = some n ∧ SnapExt n.lastSnap k.2.1.snap ∧
            IsLeaf nodes k.2.2 := by
          rcases List.mem_append.1 (hk4.mem_iff.1 hk) with h | h
          · obtain ⟨t, ht, a, b⟩ := o2 k h
            obtain ⟨n, hn, hx, hl⟩ := p5 t ht
            exact ⟨n, a ▸ hn, b ▸ hx, a ▸ hl⟩
          · obtain ⟨n, hn, hx, hl⟩ := hkeys k h
            obtain ⟨g1, g2⟩ := hold k h
            have := p3 _ g1 g2
            rw [hn] at this
            cases hm : nodes[k.2.2]? with
            | none => rw [hm] at this; cases this
            | some m =>
              rw [hm] at this
              exact ⟨m, rfl, (strip_eq (Option.some.inj this)).2.2.2.2 ▸ hx, p4 _ g2 hl⟩
        obtain ⟨n, hn, hx, hl⟩ := hpick
        obtain ⟨m, hm, hem⟩ := f1.symm.get hn
        exact ⟨m, hm, (strip_eq hem).2.2.2.2 ▸ hx, hl.strip f1⟩

/-- Recording the paths still to run when the run stops early keeps the tree up to status. -/
private theorem markUnfinished_strip (sh : ProcBodyShape scfg C) (s : DState C σ)
    (status : NodeStatus) : Strip (markUnfinished sh s status true).nodes s.nodes := by
  have key : ∀ (l : List (Entry C σ)) (t : DState C σ),
      Strip (l.foldl (fun s e =>
        let status := (sh.ended e.cfg).getD status
        { s with nodes := setStatus s.nodes e.node status,
                 ended := if true then s.ended.push (Ended.ofEntry sh e status)
                   else s.ended }) t).nodes t.nodes := by
    intro l
    induction l with
    | nil => intro t; exact Strip.refl _
    | cons y l ih =>
      intro t
      simp only [List.foldl_cons]
      exact (ih _).trans (strip_setStatus _ _ _)
  exact key _ s

/-- The run's result from the explorer's state, as `exploreWith` builds it. -/
private def finT (s : DState C σ) : Explored σ :=
  { result := done s, ended := s.ended, obls := s.obls, next := s.next }

/-- Under the policy that never merges, with steps that grow the path, the explorer's loop
    keeps `TreeInv` to its end, where the tree is `TreeShaped` with no merged continuations. -/
private theorem go_tree {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) (hgr : StepGrows R.sh) :
    ∀ (fuel : Nat) (s : DState C σ), s.WF → TreeInv s →
      TreeShaped (exploreWith.go R.sh R finT fuel s).result.nodes ∧
        NoCont (exploreWith.go R.sh R finT fuel s).result.nodes := by
  have hfin : ∀ (s : DState C σ) status, TreeInv s →
      TreeShaped (markUnfinished R.sh s status true).nodes ∧
        NoCont (markUnfinished R.sh s status true).nodes := fun s status hI =>
    ⟨hI.1.strip (markUnfinished_strip _ _ _), hI.2.1.strip (markUnfinished_strip _ _ _)⟩
  intro fuel
  induction fuel with
  | zero =>
    intro s _ hI
    simp only [exploreWith.go, hcol]
    exact hfin s _ hI
  | succ fuel ih =>
    intro s hs hI
    simp only [exploreWith.go, hcol]
    split
    · exact hfin s _ hI
    · split
      · rename_i hwork
        split
        · exact ⟨hI.1, hI.2.1⟩
        · obtain ⟨hn, -, hl⟩ := releaseWaiting_live (·.key) (fun _ _ => rfl) s hs
          exact ih _ (releaseWaiting_ok s hs).2 (hI.transfer (hn ▸ Strip.refl _) hl)
      · rename_i e rest hwork
        let s0 : DState C σ := { s with work := rest }
        have hls : s.liveKeys = e.key :: s0.liveKeys := by
          simp [DState.liveKeys, DState.live, hwork, s0]
        have hs0 : s0.WF := ⟨hs.1, fun x hx => hs.2 x (by
          simp only [DState.live, hwork, List.mem_append, List.mem_cons, s0] at hx ⊢
          rcases hx with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr h)⟩
        have he : ∀ j ∈ e.joins, j.fork < s0.waiting.size :=
          hs.2 e (by simp [DState.live, hwork])
        obtain ⟨h1, h2, h3, h4⟩ := hI
        rw [hls, List.map_cons, List.nodup_cons] at h3
        have hI0 : TreeInv s0 :=
          ⟨h1, h2, h3.2, fun k hk => h4 k (hls ▸ List.mem_cons_of_mem _ hk)⟩
        have hE := h4 e.key (hls ▸ List.mem_cons_self ..)
        have hcl0 : StepClosed R.sh (fun _ _ => False) (fun _ _ => False) :=
          fun _ _ h => h.elim
        obtain ⟨_, hw1, _⟩ := stepPath_ok hpol hcol hcl0 s0 e hs0 he
        exact ih _ hw1 (stepPath_tree hpol hcol hgr s0 e hs0 he hI0 hE h3.1)

/-- **The explorer's tree is shaped** for a body whose steps grow the path (`StepGrows`):
    under the policy that never merges, from a start with no open joins, the run's
    tree is `TreeShaped` and has no merged continuations. -/
private theorem exploreWith_treeShaped {sh : ProcBodyShape scfg C} {maxSteps : Nat}
    {start : Entry C σ} {cl : ExplorerClient σ} {proc : String} (hgr : StepGrows sh)
    (hj : start.joins = []) :
    TreeShaped (exploreWith sh maxSteps start cl .never proc).result.nodes ∧
      NoCont (exploreWith sh maxSteps start cl .never proc).result.nodes := by
  have hroot : ∀ (k : Nat) (n : Node),
      (#[{ parent := none, cond := none }] : Array Node)[k]? = some n →
      k = 0 ∧ n = { parent := none, cond := none } := by
    intro k n hk
    cases k with
    | zero =>
      simp only [List.getElem?_toArray, List.getElem?_cons_zero, Option.some.injEq] at hk
      exact ⟨rfl, hk.symm⟩
    | succ k => simp at hk
  have hm := go_tree (R := { sh, cl, pol := .never, proc }) rfl rfl hgr maxSteps
    { work := [{ start with node := 0 }], nodes := #[{ parent := none, cond := none }],
      next := start.st.next }
    ⟨rfl, fun x hx j hjx => by
      simp only [DState.live, List.flatten_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      subst hx; simp [hj] at hjx⟩
    ⟨⟨fun k n hk => (by
        obtain ⟨-, rfl⟩ := hroot k n hk
        simp [Node.startSnap]),
      fun k n p hk hp => (by obtain ⟨-, rfl⟩ := hroot k n hk; cases hp),
      fun k n c hk hc => (by obtain ⟨-, rfl⟩ := hroot k n hk; cases hc),
      fun k n hk _ => Or.inl (hroot k n hk).1⟩,
     fun k n hk => (by obtain ⟨-, rfl⟩ := hroot k n hk; rfl),
     by simp [DState.liveKeys, DState.live],
     fun k hk => by
       simp only [DState.liveKeys, DState.live, List.flatten_nil, List.append_nil,
         List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hk
       subst hk
       refine ⟨{ parent := none, cond := none }, by simp [Entry.key], ?_, ?_⟩
       · exact ⟨List.nil_suffix, List.nil_suffix⟩
       · intro k' n hk' hp
         obtain ⟨-, rfl⟩ := hroot k' n hk'
         cases hp⟩
  unfold exploreWith
  exact hm

/-- What `placeInTree` puts in the tree: each node is one of the tree's, with the same start
    and its obligations or the outcomes', or a new one starting at an outcome's point with that
    outcome's obligations; and each target is an outcome. -/
private theorem placeInTree_content (nodes : Array Node) (e : Entry C σ) (outs : Outcomes C) :
    (∀ (j : Nat) n', (placeInTree nodes e outs).1[j]? = some n' →
      (∃ n, nodes[j]? = some n ∧ n'.startSnap = n.startSnap ∧
        ∀ o ∈ n'.obls.toList, o ∈ n.obls.toList ∨ ∃ t ∈ outs, o ∈ t.2.segment) ∨
      (∃ t ∈ outs, n'.startSnap = t.2.snap ∧ ∀ o ∈ n'.obls.toList, o ∈ t.2.segment)) ∧
    ∀ t ∈ (placeInTree nodes e outs).2, (t.1, t.2.1) ∈ outs := by
  let P : Array Node → Prop := fun ns => ∀ (j : Nat) n', ns[j]? = some n' →
      (∃ n, nodes[j]? = some n ∧ n'.startSnap = n.startSnap ∧
        ∀ o ∈ n'.obls.toList, o ∈ n.obls.toList ∨ ∃ t ∈ outs, o ∈ t.2.segment) ∨
      (∃ t ∈ outs, n'.startSnap = t.2.snap ∧ ∀ o ∈ n'.obls.toList, o ∈ t.2.segment)
  have hfold : ∀ (l : List ((Out C × PathState) × Nat)) (ns : Array Node)
      (ts : List (Out C × PathState × Nat × Bool)), (∀ x ∈ l, x.1 ∈ outs) →
      P ns → (∀ t ∈ ts, (t.1, t.2.1) ∈ outs) →
      let r := l.foldl (fun (acc : Array Node × List (Out C × PathState × Nat × Bool))
        (x : (Out C × PathState) × Nat) =>
          let i := acc.1.size
          let ns := acc.1.push { parent := some e.node, cond := x.1.2.pc.head?.map (·.2.1),
                                 startPc := x.1.2.pc, startDefs := x.1.2.defs }
          (addObls ns i x.1.2.segment, acc.2 ++ [(x.1.1, x.1.2, i, x.2 == 0)])) (ns, ts)
      P r.1 ∧ ∀ t ∈ r.2, (t.1, t.2.1) ∈ outs := by
    intro l
    induction l with
    | nil => intro ns ts _ h1 h2; exact ⟨h1, h2⟩
    | cons x l ih =>
      intro ns ts hl h1 h2
      simp only [List.foldl_cons]
      have hx := hl x (List.mem_cons_self ..)
      refine ih _ _ (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (fun j n' hj => ?_)
        (fun t ht => ?_)
      · rw [getElem?_addObls] at hj
        split at hj
        · rename_i hij
          subst hij
          rw [Array.getElem?_push] at hj
          simp only [↓reduceIte, Option.map_some, Option.some.injEq] at hj
          subst hj
          refine Or.inr ⟨x.1, hx, rfl, fun o ho => ?_⟩
          simpa using ho
        · rename_i hij
          rw [Array.getElem?_push] at hj
          split at hj
          · rename_i h; exact absurd h.symm hij
          · exact h1 j n' hj
      · rcases List.mem_append.1 ht with ht | ht
        · exact h2 t ht
        · simp only [List.mem_singleton] at ht
          subst ht
          exact hx
  unfold placeInTree
  split
  · rename_i o st
    refine ⟨fun j n' hj => ?_, fun t ht => ?_⟩
    · rw [getElem?_addObls] at hj
      split at hj
      · rename_i hij
        subst hij
        cases hn : nodes[e.node]? with
        | none => rw [hn] at hj; cases hj
        | some n =>
          rw [hn] at hj
          simp only [Option.map_some, Option.some.injEq] at hj
          subst hj
          refine Or.inl ⟨n, rfl, rfl, fun ob hob => ?_⟩
          simp only [Array.toList_append, List.mem_append,
            List.mem_reverse] at hob
          rcases hob with h | h
          · exact Or.inl h
          · exact Or.inr ⟨(o, st), List.mem_singleton_self _, h⟩
      · exact Or.inl ⟨n', hj, rfl, fun ob hob => Or.inl hob⟩
    · simp only [List.mem_singleton] at ht
      subst ht
      exact List.mem_singleton_self _
  · exact hfold outs.zipIdx _ [] (fun x hx => List.fst_mem_of_mem_zipIdx hx)
      (fun j n' hj => by
        obtain ⟨m, hm, he⟩ := (strip_setStatus nodes e.node .forked).get hj
        obtain ⟨-, h2, h3, -, -⟩ := strip_eq he
        exact Or.inl ⟨m, hm, h2.symm, fun ob hob => Or.inl (h3 ▸ hob)⟩)
      (by simp)

/-- A definition at a point of the tree. -/
@[expose] public def TreeDef (nodes : Array Node) (d : Def) : Prop :=
  ∃ (i : Nat) (n : Node), nodes[i]? = some n ∧
    (d ∈ n.startDefs ∨ ∃ o ∈ n.obls.toList, d ∈ o.defs)

/-- `k` is the index of a symbol in `G`. -/
@[expose] public def SymIndexIn (pre : String) (G : NameSet) (k : Nat) : Prop :=
  ∃ x name, G x ∧ x.1 = symIdent pre k name

/-- Each definition's value mentions only names in `G` or older definitions' symbols. -/
@[expose] public def DefsScoped (pre : String) (G : NameSet) (defs : List Def) : Prop :=
  ∀ newer d older, defs = newer ++ d :: older →
    VarsIn pre (fun x => G x ∨ DefVars older x) d.value

/-- A point whose path condition mentions only names in `G` or its definitions' symbols, whose
    definitions are `DefsScoped` and `DefForm` below `N`. -/
@[expose] public def PointScoped (pre : String) (G : NameSet) (N : Nat) (Y : Snap) : Prop :=
  (∀ p ∈ Y.1, VarsIn pre (fun x => G x ∨ DefVars Y.2 x) p.2.1) ∧ DefsScoped pre G Y.2 ∧
    DefForm pre N Y.2

/-- An obligation at a point `PointScoped`, whose condition mentions only names in `G` or its
    definitions' symbols. -/
@[expose] public def OblScoped (pre : String) (G : NameSet) (N : Nat) (o : Obl) : Prop :=
  PointScoped pre G N o.snap ∧ VarsIn pre (fun x => G x ∨ DefVars o.defs x) o.cond

/-- `PointScoped` for a larger set and bound. -/
private theorem PointScoped.mono {pre : String} {G G' : NameSet} {N M : Nat} {Y : Snap}
    (h : PointScoped pre G N Y)
    (hG : NameSubset G G') (hNM : N ≤ M) : PointScoped pre G' M Y :=
  ⟨fun p hp => (h.1 p hp).mono fun x hx => hx.imp_left (hG x),
   fun newer d older he => (h.2.1 newer d older he).mono fun x hx => hx.imp_left (hG x),
   h.2.2.mono hNM⟩

/-- `OblScoped` for a larger set and bound. -/
private theorem OblScoped.mono {pre : String} {G G' : NameSet} {N M : Nat} {o : Obl}
    (h : OblScoped pre G N o)
    (hG : NameSubset G G') (hNM : N ≤ M) : OblScoped pre G' M o :=
  ⟨h.1.mono hG hNM, h.2.mono fun x hx => hx.imp_left (hG x)⟩

/-- What a live path of the run keeps, for the havoc names `G` and the run's counter `N`: it is
    `PathIn` and `CfgIn` the names it knows, its choices are in `G`, its counter is at most
    `N`, its definitions are `DefForm` its counter, and none has the index of a symbol in
    `G`. -/
private def LiveG (scfg : ExploreCfg) (B G : NameSet) (N : Nat) (k : StmtConfig scfg × PathState) :
    Prop :=
  PathIn scfg.pre B k.2 ∧ (∃ F, CfgIn scfg F (PathKnown B k.2) k.1) ∧ NameSubset
      (ChVars k.2.choices) G ∧
    k.2.next ≤ N ∧ DefForm scfg.pre k.2.next k.2.defs ∧ ∀ d ∈ k.2.defs,
        ¬ SymIndexIn scfg.pre G d.idx

/-- The explorer's state keeps the tree scoped, for havoc names `G`: `G` holds `B` and only
    symbols below the counter; every path still to run is `LiveG`; every point and obligation
    of the tree is `PointScoped`/`OblScoped`; and no definition of the tree has the index of a
    symbol in `G`. -/
private def ScopeInvG {scfg : ExploreCfg} {σ : Type} (B G : NameSet)
    (s : DState (StmtConfig scfg) σ) : Prop :=
  NameSubset B G ∧ (∀ x, G x → ∃ k < s.next, ∃ name, x.1 = symIdent scfg.pre k name) ∧
    (∀ k ∈ s.liveKeys, LiveG scfg B G s.next (k.1, k.2.1)) ∧
    (∀ (i : Nat) n, s.nodes[i]? = some n → PointScoped scfg.pre G s.next n.startSnap ∧
      ∀ o ∈ n.obls.toList, OblScoped scfg.pre G s.next o) ∧
    (∀ d, TreeDef s.nodes d → ¬ SymIndexIn scfg.pre G d.idx)

/-- `TreeDef` depends only on the nodes' parts. -/
private theorem TreeDef.strip {a b : Array Node} (h : Strip a b) {d : Def} (hd : TreeDef a d) :
    TreeDef b d := by
  obtain ⟨i, n, hn, hdn⟩ := hd
  obtain ⟨m, hm, he⟩ := h.get hn
  obtain ⟨-, h2, h3, -, -⟩ := strip_eq he
  refine ⟨i, m, hm, ?_⟩
  have h2' : m.startDefs = n.startDefs := congrArg Prod.snd h2
  rw [h2', h3]; exact hdn

/-- `ScopeInvG` carries over to a state with the same tree up to status, the same paths still
    to run up to order and the same counter. -/
private theorem ScopeInvG.transfer {scfg : ExploreCfg} {σ : Type} {B G : NameSet}
    {s u : DState (StmtConfig scfg) σ} (hn : Strip u.nodes s.nodes)
    (hk : u.liveKeys.Perm s.liveKeys) (hx : u.next = s.next) (h : ScopeInvG B G s) :
    ScopeInvG B G u := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, hx ▸ h2, fun k hk' => hx ▸ h3 k (hk.mem_iff.1 hk'), fun i n hi => ?_,
    fun d hd => h5 d (hd.strip hn)⟩
  obtain ⟨m, hm, he⟩ := hn.get hi
  obtain ⟨-, h2', h3', -, -⟩ := strip_eq he
  rw [hx, ← h2', ← h3']
  exact h4 i m hm

/-- The keys a continuing outcome is placed with are its configuration and path state, without
    its obligations. -/
private theorem mem_outKeys {C : Type} {pc : List PCEntry} {o : Out C} {st : PathState} {i : Nat}
    {k : C × PathState × Nat} (h : k ∈ outKeys pc o st i) :
    ∃ c', o = .ok c' ∧ k = (c', { st with segment := [] }, i) := by
  unfold outKeys at h
  cases o with
  | ok c' =>
    cases hi : infeasibleStatus pc st with
    | none =>
      rw [hi] at h
      exact ⟨c', rfl, List.mem_singleton.1 h⟩
    | some _ =>
      rw [hi] at h
      cases h
  | stop _ => cases h

/-- A key placed for the targets `T` is a continuing target's configuration, path state without
    obligations and node. -/
private theorem mem_outKeys_flatMap {pc : List PCEntry}
    {T : List (Out C × PathState × Nat × Bool)} {k : C × PathState × Nat}
    (hk : k ∈ T.flatMap fun t => outKeys pc t.1 t.2.1 t.2.2.1) :
    ∃ t ∈ T, ∃ c', t.1 = .ok c' ∧ k = (c', { t.2.1 with segment := [] }, t.2.2.1) := by
  obtain ⟨t, ht, hk⟩ := List.mem_flatMap.1 hk
  obtain ⟨c', hc, rfl⟩ := mem_outKeys hk
  exact ⟨t, ht, c', hc, rfl⟩

/-! ### Placing paths keeps the dead-branch obligations -/

/-- A placement that keeps the dead-branch obligations. -/
private def FrameD (g : DState C σ → Entry C σ → DState C σ) : Prop :=
  ∀ s e, (g s e).dead = s.dead

/-- Folding a placement that keeps the dead-branch obligations keeps them. -/
private theorem foldl_frameD {g : DState C σ → Entry C σ → DState C σ} (hg : FrameD g) :
    ∀ (ps : List (Entry C σ)) (s : DState C σ), (ps.foldl g s).dead = s.dead
  | [], _ => rfl
  | p :: ps, s => by
    simp only [List.foldl_cons]
    exact (foldl_frameD hg ps (g s p)).trans (hg s p)

/-- Under the policy that never merges, letting the paths waiting at a fork continue keeps the
    dead-branch obligations, given that placing with fuel below `n` does. -/
private theorem joinBranchesF_dead {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (n : Nat) (hplace : ∀ m < n, FrameD (placeF R m)) (s : DState C σ) (f : Nat) :
    (joinBranchesF R n s f).dead = s.dead := by
  have hpush : FrameD (fun (s : DState C σ) (p : Entry C σ) =>
      { s with work := { p with joins := p.joins.drop 1 } :: s.work }) := fun _ _ => rfl
  rw [joinBranchesF]
  dsimp only
  split
  · rfl
  · match n with
    | 0 => exact foldl_frameD hpush _ _
    | n + 1 =>
      have hp : FrameD (fun s (p : Entry C σ) =>
          placeF R n s { p with joins := p.joins.drop 1 }) :=
        fun s p => hplace n (by omega) s _
      dsimp only
      split
      · split
        · split
          · exact foldl_frameD hp _ _
          · simp only [hpol, MergePolicy.never, Bool.not_false, ↓reduceIte]
            exact foldl_frameD hp _ _
        · exact foldl_frameD hp _ _
      · exact foldl_frameD hp _ _

/-- Under the policy that never merges, placing a path keeps the dead-branch obligations. -/
private theorem placeF_dead {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never) :
    ∀ n, FrameD (placeF R n) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro s e
  unfold placeF
  split
  · rfl
  · rfl
  · rename_i j js m hj
    have hjoin := joinBranchesF_dead (R := R) hpol (m + 1) (fun k hk => ih k hk)
    split
    · exact hjoin _ _
    · split
      · exact (ih m (by omega) _ { e with joins := js }).trans (hjoin _ _)
      · rfl

/-- Under the policy that never merges, ending a path keeps the dead-branch obligations. -/
private theorem endPath_dead {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (s : DState C σ) (e : Entry C σ) (status : NodeStatus) :
    (endPath R s e status).dead = s.dead := by
  have h : ∀ (js : List Join) (m : Nat) (t : DState C σ),
      (js.foldl (fun s j => joinBranchesF R m
        { s with inBranches := s.inBranches.modify j.fork (· - 1) } j.fork) t).dead =
        t.dead := by
    intro js m
    induction js with
    | nil => intro t; rfl
    | cons j js ih =>
      intro t
      simp only [List.foldl_cons]
      exact (ih _).trans (joinBranchesF_dead (R := R) hpol m (fun k _ => placeF_dead hpol k)
        { t with inBranches := t.inBranches.modify j.fork (· - 1) } j.fork)
  unfold endPath
  exact h _ _ _

/-- Under the policy that never merges, placing a target keeps the dead-branch obligations. -/
private theorem placeTarget_dead {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (e : Entry C σ) (b : Nat) (outs : Outcomes C) (mkJoin : Bool → List Join) (rid : Nat)
    (t : Out C × PathState × Nat × Bool) (u : DState C σ) :
    (placeTarget R e b outs mkJoin rid t u).dead = u.dead := by
  obtain ⟨o, st, i, side⟩ := t
  have key : ∀ (u' : DState C σ) client regions, u'.dead = u.dead →
      (placeOutcome R u' e b (mkJoin side) o st i client regions).dead = u.dead := by
    intro u' client regions hu
    unfold placeOutcome
    cases o with
    | ok c' =>
      cases infeasibleStatus e.st.pc st with
      | none => exact (placeF_dead hpol _ _ _).trans hu
      | some status => exact (endPath_dead hpol _ _ _).trans hu
    | stop r => exact (endPath_dead hpol _ _ _).trans hu
  unfold placeTarget
  dsimp only
  split <;> exact key _ _ _ (by split <;> rfl)

/-- Under the policy that never merges, placing the targets of a step keeps the dead-branch
    obligations. -/
private theorem foldr_dead {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (e : Entry C σ) (b : Nat) (outs : Outcomes C) (mkJoin : Bool → List Join) (rid : Nat) :
    ∀ (T : List (Out C × PathState × Nat × Bool)) (u : DState C σ),
      (T.foldr (placeTarget R e b outs mkJoin rid) u).dead = u.dead
  | [], _ => rfl
  | t :: T, u => by
    simp only [List.foldr_cons]
    exact (placeTarget_dead hpol e b outs mkJoin rid t _).trans
      (foldr_dead hpol e b outs mkJoin rid T u)

/-! ### One annotation per name across the run -/

/-- An obligation that mentions no name and has no definitions. -/
@[expose] public def ClosedObl (o : Obl) : Prop :=
  (∀ q ∈ o.pc, LExpr.freeVars q.2.1 = []) ∧ LExpr.freeVars o.cond = [] ∧ o.defs = []

/-- A dead-branch obligation whose path condition and condition mention only names of `G` or
    `Dg`, and which has no definitions. -/
@[expose] public def DeadOblScoped (G Dg : NameSet) (o : Obl) : Prop :=
  (∀ q ∈ o.pc, ∀ p ∈ LExpr.freeVars q.2.1, G p ∨ Dg p) ∧
    (∀ p ∈ LExpr.freeVars o.cond, G p ∨ Dg p) ∧ o.defs = []

/-- A closed obligation is `DeadOblScoped` for every `G` and `Dg`. -/
public theorem ClosedObl.deadG {o : Obl} (h : ClosedObl o) (G Dg : NameSet) :
    DeadOblScoped G Dg o :=
  ⟨fun q hq p hp => (by rw [h.1 q hq] at hp; cases hp),
    fun p hp => (by rw [h.2.1] at hp; cases hp), h.2.2⟩

/-- What the run keeps of annotations, for the havoc names `G` and the definitions' symbols
    `Dg`: every definition of a path still to run or of the tree has its symbol's names in `Dg`;
    `Dg` holds only symbols below the counter; `G` and `Dg` together give each name one
    annotation; and every dead-branch obligation is closed (`ClosedObl`). -/
private def TypG {scfg : ExploreCfg} {σ : Type} (G Dg : NameSet)
    (s : DState (StmtConfig scfg) σ) : Prop :=
  (∀ k ∈ s.liveKeys, ∀ d ∈ k.2.1.defs, ∀ p ∈ LExpr.freeVars d.sym, Dg p) ∧
    (∀ d, TreeDef s.nodes d → ∀ p ∈ LExpr.freeVars d.sym, Dg p) ∧
    (∀ p, Dg p → ∃ k < s.next, ∃ nm, p.1 = symIdent scfg.pre k nm) ∧
    KnownFunctional (fun p => G p ∨ Dg p) ∧ ∀ o ∈ s.dead, ClosedObl o

/-- `TypG` carries over to a state with the same tree up to status, the same paths still to run
    up to order, the same counter and the same dead-branch obligations. -/
private theorem TypG.transfer {scfg : ExploreCfg} {σ : Type} {G Dg : NameSet}
    {s u : DState (StmtConfig scfg) σ} (hn : Strip u.nodes s.nodes)
    (hk : u.liveKeys.Perm s.liveKeys) (hx : u.next = s.next) (hd : u.dead = s.dead)
    (h : TypG G Dg s) : TypG G Dg u := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨fun k hk' => h1 k (hk.mem_iff.1 hk'), fun d hd' => h2 d (hd'.strip hn), hx ▸ h3, h4,
    hd ▸ h5⟩

/-- A dead-branch obligation of an `if` step is closed: its path condition is the one literal
    entry naming the dead branch, its condition is literal, and it has no definitions. -/
private theorem deadBranchObls_form {scfg : ExploreCfg} (c : StmtConfig scfg)
    (outs : Outcomes (StmtConfig scfg)) :
    ∀ o ∈ deadBranchObls c outs, ClosedObl o := by
  intro o ho
  unfold deadBranchObls at ho
  split at ho
  · dsimp only at ho
    split at ho
    · cases ho
    · simp only [List.mem_flatMap, List.mem_append, List.mem_map] at ho
      obtain ⟨_, -, ho⟩ := ho
      rcases ho with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;>
        refine ⟨fun q hq => ?_, by simp [Core.false, Core.true, LExpr.boolConst], rfl⟩ <;>
        rcases List.mem_singleton.1 hq with rfl <;> exact freeVars_core_false
  · cases ho

/-- Opening a join keeps the dead-branch obligations. -/
private theorem openJoin_dead {scfg : ExploreCfg} {C σ : Type} (sh : ProcBodyShape scfg C)
    (s : DState C σ) (e : Entry C σ) (outs : Outcomes C) :
    (openJoin sh s e outs).1.dead = s.dead := by
  unfold openJoin
  dsimp only
  split
  · rfl
  · split <;> rfl

/-- Under the policy that never merges, a structured step of a path still to run keeps the
    scoping invariant, for the havoc names grown by the symbols the step draws. -/
private theorem stepPath_scope {scfg : ExploreCfg} {σ : Type}
    {R : Run scfg (StmtConfig scfg) σ} (hsh : R.sh = structuredShape scfg)
    (hpol : R.pol = MergePolicy.never) (hcol : R.collect = true) {B G : NameSet}
    (s : DState (StmtConfig scfg) σ) (e : Entry (StmtConfig scfg) σ) (hs : s.WF)
    (he : ∀ j ∈ e.joins, j.fork < s.waiting.size) (hI : ScopeInvG B G s) {Dg : NameSet}
    (hT : TypG G Dg s) (hE : LiveG scfg B G s.next (e.cfg, e.st))
    (hE7 : ∀ d ∈ e.st.defs, ∀ p ∈ LExpr.freeVars d.sym, Dg p) :
    s.next ≤ (stepPath R s e).next ∧ ∃ G' Dg', NameSubset G G' ∧ ScopeInvG B G' (stepPath R s e) ∧
      TypG G' Dg' (stepPath R s e) := by
  have hend : ∀ status, s.next ≤ (endPath R s e status).next ∧
      ∃ G' Dg', NameSubset G G' ∧ ScopeInvG B G' (endPath R s e status) ∧
        TypG G' Dg' (endPath R s e status) := fun status => by
    obtain ⟨hn, -, hl⟩ := endPath_keys hpol hcol s e status hs
    have hx := (endPath_frame (R := R) hpol s e status).2
    exact ⟨Nat.le_of_eq hx.symm, G, Dg, nsub_refl _,
      hI.transfer (hn ▸ strip_setStatus _ _ _) hl hx,
      hT.transfer (hn ▸ strip_setStatus _ _ _) hl hx (endPath_dead hpol s e status)⟩
  obtain ⟨hE1, hE2, hE3, hE4, hE5, hE6⟩ := hE
  unfold stepPath
  split
  · exact hend _
  · split
    · exact hend _
    · rename_i b _
      dsimp only
      generalize houts : R.sh.step (b + 1) e.cfg scfg (stepInput R.sh e.cfg e.st s.next)
        = outs
      split
      · exact hend _
      -- The step's facts, from a start with the path's choices, definitions and condition.
      have hrel : ∀ (Rl : PathState → PathState → Prop) [StepRel scfg Rl],
          (∀ o ∈ outs, Rl (stepInput R.sh e.cfg e.st s.next) o.2) ∧
          (outs.length ≤ 1 ∨ ∀ o ∈ outs, o.2.next = s.next ∧ o.2.segment = [] ∧
            o.2.choices = e.st.choices ∧ o.2.defs = e.st.defs) := by
        intro Rl _
        rw [← houts, hsh]
        exact structured_step_rel (R := Rl) (b + 1) e.cfg _
      obtain ⟨F, hE2⟩ := hE2
      have hK : ∀ o ∈ outs, PathIn scfg.pre B o.2 ∧
          (∀ k', o.1 = .ok k' → CfgIn scfg F (PathKnown B o.2) k') := by
        intro o ho
        rw [← houts, hsh] at ho
        have h := structured_step_known (B := B) (b + 1) e.cfg
          (stepInput (structuredShape scfg) e.cfg e.st s.next) hE2
          ⟨hE1.pc, (fun _ h => by cases h), hE1.defs, hE1.memo, hE1.kfun,
            fun p hp => (hE1.below p hp).imp fun k ⟨hk, h⟩ => ⟨Nat.lt_of_lt_of_le hk hE4, h⟩,
            stepInput_types hE2 hE1.types, hE1.defFv⟩
          o ho
        exact ⟨h.1, h.2.1⟩
      have hsn : (stepInput R.sh e.cfg e.st s.next).next = s.next := rfl
      obtain ⟨hCr, hone⟩ := hrel (CounterGrows scfg.pre)
      have hGr := (hrel Grows).1
      have hCS := (hrel ChSuf).1
      have hD0 : DefForm scfg.pre s.next e.st.defs := hE5.mono hE4
      have hcr : ∀ o ∈ outs, _ := fun o ho => cr_facts (hCr o ho) hD0
      -- The obligations a step records.
      have hob : ∀ o ∈ outs, ∀ ob ∈ o.2.segment, OblIn scfg.pre B ob ∧
          ob.choices <:+ o.2.choices ∧ ob.defs <:+ o.2.defs := by
        intro o ho ob hob
        refine ⟨(hK o ho).1.segment ob hob, (hCS o ho).1 (fun _ h => by cases h) ob hob, ?_⟩
        obtain ⟨new, h1, h2⟩ := hGr o ho
        have : o.2.segment = new := by rw [h1]; exact List.append_nil _
        rw [this] at hob
        exact (h2.mem_ext ob hob).2
      have hN : s.next ≤ (recordStep R s e outs).next ∧
          ∀ x ∈ outs, x.2.next ≤ (recordStep R s e outs).next := by
        unfold recordStep
        exact foldl_max_le _ (fun n x => ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩) outs _
      let G' : NameSet := fun x => G x ∨ ∃ o ∈ outs, ChVars o.2.choices x
      have hGG : NameSubset G G' := fun x h => Or.inl h
      -- A havoc name of `G'` is one of `G`, or a symbol a step's outcome drew.
      have hGo : ∀ x, G' x → G x ∨ ∃ o ∈ outs, ∃ k name, s.next ≤ k ∧ k < o.2.next ∧
          x.1 = symIdent scfg.pre k name ∧ ∀ d ∈ o.2.defs, d.idx ≠ k := by
        intro x hx
        rcases hx with hx | ⟨o, ho, hx⟩
        · exact Or.inl hx
        · rcases (hcr o ho).2.2 x hx with h | ⟨k, name, h1, h2, h3, h4⟩
          · exact Or.inl (hE3 x h)
          · exact Or.inr ⟨o, ho, k, name, h1, h2, h3, h4⟩
      -- An index below the counter not that of a symbol in `G` is not that of one in `G'`.
      have hold : ∀ k, k < s.next → ¬ SymIndexIn scfg.pre G k → ¬ SymIndexIn scfg.pre G' k := by
        intro k hk hng ⟨x, name, hx, hxe⟩
        rcases hGo x hx with h | ⟨o, ho, k', name', h1, -, h3, -⟩
        · exact hng ⟨x, name, h, hxe⟩
        · have := symIdent_index_inj _ _ _ _ _ (hxe.symm.trans h3)
          omega
      -- No definition of an outcome has the index of a symbol in `G'`.
      have hdisj : ∀ o ∈ outs, ∀ d ∈ o.2.defs, ¬ SymIndexIn scfg.pre G' d.idx := by
        intro o ho d hd
        rcases (hcr o ho).2.1 d hd with hd0 | hge
        · exact hold _ (Nat.lt_of_lt_of_le (hE5.1 d hd0).1 hE4) (hE6 d hd0)
        · intro ⟨x, name, hx, hxe⟩
          rcases hGo x hx with h | ⟨o', ho', k, name', h1, -, h3, h4⟩
          · obtain ⟨k', hk', name'', h'⟩ := hI.2.1 x h
            have := symIdent_index_inj _ _ _ _ _ (hxe.symm.trans h')
            omega
          · have hk := symIdent_index_inj _ _ _ _ _ (hxe.symm.trans h3)
            rcases hone with h1' | h1'
            · exact h4 d (List.eq_of_length_le_one h1' ho ho' ▸ hd) hk
            · rw [(h1' o ho).2.2.2] at hd
              have := (hE5.1 d hd).1
              omega
      have hw2 : (recordStep R s e outs).WF := hs
      obtain ⟨_, hw3, _, hj3⟩ := openJoin_ok R.sh (recordStep R s e outs) e outs hw2 he
      obtain ⟨hn3, _, hk3⟩ := openJoin_tree R.sh (recordStep R s e outs) e outs
      have hf3 := openJoin_frame R.sh (recordStep R s e outs) e outs
      have hd3 : (openJoin R.sh (recordStep R s e outs) e outs).1.dead =
          s.dead ++ deadBranchObls e.cfg outs := by
        rw [openJoin_dead]
        show s.dead ++ R.sh.skippedObls e.cfg outs = _
        rw [hsh]
        rfl
      generalize (recordStep R s e outs).next = N at hN hf3
      generalize hoj : openJoin R.sh (recordStep R s e outs) e outs = oj at hw3 hj3 hn3 hk3 hf3 hd3
      obtain ⟨s3, mkJoin⟩ := oj
      dsimp only at hw3 hj3 hn3 hk3 hf3 hd3 ⊢
      have hn3' : s3.nodes = s.nodes := hn3
      have hk3' : s3.liveKeys = s.liveKeys := by unfold DState.liveKeys; rw [hk3]; rfl
      have hx3' : s3.next = N := hf3.2
      obtain ⟨pc1, pc2⟩ := placeInTree_content s.nodes e outs
      rw [hn3']
      generalize placeInTree s.nodes e outs = pt at pc1 pc2
      obtain ⟨nodes, targets⟩ := pt
      dsimp only at pc1 pc2 ⊢
      have hw4 : ({ s3 with nodes } : DState (StmtConfig scfg) σ).WF := hw3
      obtain ⟨-, -, -, f4⟩ := foldr_keys hpol hcol e b outs mkJoin s.nextRegion
        s3.waiting.size hj3 targets { s3 with nodes } hw4 rfl
      have f1 := foldr_strip hpol hcol e b outs mkJoin s.nextRegion s3.waiting.size hj3 targets
        { s3 with nodes } hw4 rfl
      obtain ⟨g1, -, -⟩ := foldr_fresh hpol hcol e b outs mkJoin s.nextRegion
        s3.waiting.size hj3 targets { s3 with nodes } hw4 rfl
      have f5 := foldr_dead hpol e b outs mkJoin s.nextRegion targets { s3 with nodes }
      generalize targets.foldr (placeTarget R e b outs mkJoin s.nextRegion) { s3 with nodes } = u
        at f1 f4 g1 f5 ⊢
      have hu : u.next = N := g1.trans hx3'
      have hud : u.dead = s.dead ++ deadBranchObls e.cfg outs := f5.trans hd3
      have hk4 : u.liveKeys.Perm
          (targets.flatMap (fun t => outKeys e.st.pc t.1 t.2.1 t.2.2.1) ++ s.liveKeys) := by
        have : ({ s3 with nodes } : DState (StmtConfig scfg) σ).liveKeys = s3.liveKeys := rfl
        rw [this, hk3'] at f4
        exact f4
      -- The names an outcome knows are in `G'` or its definitions'.
      have hkn : ∀ o ∈ outs, ∀ (chs : List Choice) (defs : List Def), chs <:+ o.2.choices →
          NameSubset (KnownNames B chs defs) (fun x => G' x ∨ DefVars defs x) := by
        intro o ho chs defs hc x hx
        rcases hx with hx | hx | hx
        · exact Or.inl (Or.inl (hI.1 x hx))
        · obtain ⟨e', he', hv⟩ := hx
          exact Or.inl (Or.inr ⟨o, ho, e', hc.subset he', hv⟩)
        · exact Or.inr hx
      -- A new obligation is `OblScoped`.
      have hoblG : ∀ o ∈ outs, ∀ ob ∈ o.2.segment, OblScoped scfg.pre G' N ob := by
        intro o ho ob hob'
        obtain ⟨⟨h1, h2, h3⟩, hc, hd⟩ := hob o ho ob hob'
        have hsub := hkn o ho ob.choices ob.defs hc
        exact ⟨⟨fun p hp => (h1 p hp).mono hsub,
          fun newer d older he' => ((h3 newer d older he').1).mono
            (hkn o ho ob.choices older hc),
          ((hcr o ho).1.suffix hd).mono (hN.2 o ho)⟩, h2.mono hsub⟩
      -- An outcome's point is `PointScoped`.
      have hptG : ∀ o ∈ outs, PointScoped scfg.pre G' N o.2.snap := by
        intro o ho
        have hp := (hK o ho).1
        exact ⟨fun p hp' => (hp.pc p hp').mono (hkn o ho _ _ (List.suffix_refl _)),
          fun newer d older he' => ((hp.defs newer d older he').1).mono
            (hkn o ho _ older (List.suffix_refl _)),
          (hcr o ho).1.mono (hN.2 o ho)⟩
      let Dg' : NameSet := fun p => Dg p ∨ ∃ o ∈ outs, DefVars o.2.defs p
      -- The names of the path the step starts from are in `G` or `Dg`.
      have hKe : ∀ q, PathKnown B e.st q → G q ∨ Dg q := by
        intro q hq
        rcases hq with hq | hq | ⟨d, hd, hq⟩
        · exact Or.inl (hI.1 q hq)
        · exact Or.inl (hE3 q hq)
        · exact Or.inr (hE7 d hd q hq)
      -- A name of `G'` or `Dg'` is one of `G` or `Dg`, or one an outcome knows at an index from
      -- the counter on.
      have hnew : ∀ q, (G' q ∨ Dg' q) → (G q ∨ Dg q) ∨ ∃ o ∈ outs, PathKnown B o.2 q ∧
          ∃ k, s.next ≤ k ∧ ∃ nm, q.1 = symIdent scfg.pre k nm := by
        intro q hq
        rcases hq with (hq | ⟨o, ho, hq⟩) | (hq | ⟨o, ho, ⟨d, hd, hq⟩⟩)
        · exact Or.inl (Or.inl hq)
        · rcases (hcr o ho).2.2 q hq with h | ⟨k, nm, h1, -, h3, -⟩
          · exact Or.inl (Or.inl (hE3 q h))
          · exact Or.inr ⟨o, ho, Or.inr (Or.inl hq), k, h1, nm, h3⟩
        · exact Or.inl (Or.inr hq)
        · rcases (hcr o ho).2.1 d hd with hd0 | hge
          · exact Or.inl (Or.inr (hE7 d hd0 q hq))
          · obtain ⟨ty, nm, hsy⟩ := ((hcr o ho).1.1 d hd).2
            rw [hsy] at hq
            exact Or.inr ⟨o, ho, Or.inr (Or.inr ⟨d, hd, hsy ▸ hq⟩), d.idx, hge, nm,
              freeVars_mkSym hq⟩
      -- A name of `G` or `Dg` is at an index below the counter.
      have hlow : ∀ q, (G q ∨ Dg q) → ∃ k < s.next, ∃ nm, q.1 = symIdent scfg.pre k nm := by
        intro q hq
        rcases hq with hq | hq
        · exact hI.2.1 q hq
        · exact hT.2.2.1 q hq
      refine ⟨hu ▸ hN.1, G', Dg', hGG, ⟨fun x hx => Or.inl (hI.1 x hx), ?_, ?_, ?_, ?_⟩,
        ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rw [hu]
        rcases hGo x hx with h | ⟨o, ho, k, name, -, h2, h3, -⟩
        · obtain ⟨k, hk, name, h'⟩ := hI.2.1 x h
          exact ⟨k, by omega, name, h'⟩
        · exact ⟨k, Nat.lt_of_lt_of_le h2 (hN.2 o ho), name, h3⟩
      · intro k hk
        rw [hu]
        rcases List.mem_append.1 (hk4.mem_iff.1 hk) with h | h
        · obtain ⟨t, ht, c', hc', rfl⟩ := mem_outKeys_flatMap h
          have hto : (t.1, t.2.1) ∈ outs := pc2 t ht
          have hpk := hK _ hto
          refine ⟨⟨hpk.1.pc, (fun _ h => by cases h), hpk.1.defs, hpk.1.memo, hpk.1.kfun,
            hpk.1.below, hpk.1.types, hpk.1.defFv⟩,
            ⟨F, hpk.2 c' hc'⟩, fun x hx => Or.inr ⟨_, hto, hx⟩, hN.2 _ hto, (hcr _ hto).1,
            hdisj _ hto⟩
        · obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hI.2.2.1 k h
          exact ⟨l1, l2, fun x hx => hGG x (l3 x hx), Nat.le_trans l4 hN.1, l5,
            fun d hd => hold _ (Nat.lt_of_lt_of_le (l5.1 d hd).1 l4) (l6 d hd)⟩
      · intro i n hn
        obtain ⟨m, hm, hem⟩ := f1.get hn
        obtain ⟨-, h2, h3, -, -⟩ := strip_eq hem
        rw [hu, ← h2, ← h3]
        rcases pc1 i m hm with ⟨n0, hn0, hs0, ho0⟩ | ⟨o, ho, hs0, ho0⟩
        · obtain ⟨q1, q2⟩ := hI.2.2.2.1 i n0 hn0
          refine ⟨hs0 ▸ q1.mono hGG (by omega), fun ob hob' => ?_⟩
          rcases ho0 ob hob' with h | ⟨o, ho, h⟩
          · exact (q2 ob h).mono hGG (by omega)
          · exact hoblG o ho ob h
        · exact ⟨hs0 ▸ hptG o ho, fun ob hob' => hoblG o ho ob (ho0 ob hob')⟩
      · intro d hd
        obtain ⟨i, m, hm, hdm⟩ := hd.strip f1
        rcases pc1 i m hm with ⟨n0, hn0, hs0, ho0⟩ | ⟨o, ho, hs0, ho0⟩
        · have hold' : ∀ d', TreeDef s.nodes d' → ¬ SymIndexIn scfg.pre G' d'.idx := by
            intro d' ⟨i', n', hn', hd'⟩
            have hlt : d'.idx < s.next := by
              obtain ⟨q1, q2⟩ := hI.2.2.2.1 i' n' hn'
              rcases hd' with hd' | ⟨o', ho', hd'⟩
              · exact (q1.2.2.1 d' hd').1
              · exact ((q2 o' ho').1.2.2.1 d' hd').1
            exact hold _ hlt (hI.2.2.2.2 d' ⟨i', n', hn', hd'⟩)
          rcases hdm with hdm | ⟨ob, hob', hdm⟩
          · have : m.startDefs = n0.startDefs := congrArg Prod.snd hs0
            exact hold' d ⟨i, n0, hn0, Or.inl (this ▸ hdm)⟩
          · rcases ho0 ob hob' with h | ⟨o, ho, h⟩
            · exact hold' d ⟨i, n0, hn0, Or.inr ⟨ob, h, hdm⟩⟩
            · exact hdisj o ho d ((hob o ho ob h).2.2.subset hdm)
        · rcases hdm with hdm | ⟨ob, hob', hdm⟩
          · have : m.startDefs = o.2.defs := congrArg Prod.snd hs0
            exact hdisj o ho d (this ▸ hdm)
          · exact hdisj o ho d ((hob o ho ob (ho0 ob hob')).2.2.subset hdm)

      · -- Every path still to run has its definitions' symbols in `Dg'`.
        intro k hk d hd q hq
        rcases List.mem_append.1 (hk4.mem_iff.1 hk) with h | h
        · obtain ⟨t, ht, c', -, rfl⟩ := mem_outKeys_flatMap h
          exact Or.inr ⟨_, pc2 t ht, d, hd, hq⟩
        · exact Or.inl (hT.1 k h d hd q hq)
      · -- So does every definition of the tree.
        intro d hd q hq
        obtain ⟨i, m, hm, hdm⟩ := hd.strip f1
        rcases pc1 i m hm with ⟨n0, hn0, hs0, ho0⟩ | ⟨o, ho, hs0, ho0⟩
        · rcases hdm with hdm | ⟨ob, hob', hdm⟩
          · have : m.startDefs = n0.startDefs := congrArg Prod.snd hs0
            exact Or.inl (hT.2.1 d ⟨i, n0, hn0, Or.inl (this ▸ hdm)⟩ q hq)
          · rcases ho0 ob hob' with h | ⟨o, ho, h⟩
            · exact Or.inl (hT.2.1 d ⟨i, n0, hn0, Or.inr ⟨ob, h, hdm⟩⟩ q hq)
            · exact Or.inr ⟨o, ho, d, (hob o ho ob h).2.2.subset hdm, hq⟩
        · rcases hdm with hdm | ⟨ob, hob', hdm⟩
          · have : m.startDefs = o.2.defs := congrArg Prod.snd hs0
            exact Or.inr ⟨o, ho, d, this ▸ hdm, hq⟩
          · exact Or.inr ⟨o, ho, d, (hob o ho ob (ho0 ob hob')).2.2.subset hdm, hq⟩
      · -- `Dg'` holds only symbols below the counter.
        intro q hq
        rw [hu]
        rcases hq with hq | ⟨o, ho, d, hd, hq⟩
        · obtain ⟨k, hk, nm, h⟩ := hT.2.2.1 q hq
          exact ⟨k, by omega, nm, h⟩
        · obtain ⟨hlt, ty, nm, hsy⟩ := (hcr o ho).1.1 d hd
          rw [hsy] at hq
          exact ⟨d.idx, Nat.lt_of_lt_of_le hlt (hN.2 o ho), nm, freeVars_mkSym hq⟩
      · -- `G'` and `Dg'` give each name one annotation.
        refine ⟨fun x t t' h1 h2 => ?_, fun q hq => ?_⟩
        · rcases hnew _ h1 with h1 | ⟨o, ho, k1, n1, hk1, nm1, he1⟩ <;>
            rcases hnew _ h2 with h2 | ⟨o', ho', k2, n2, hk2, nm2, he2⟩
          · exact hT.2.2.2.1.1 x t t' h1 h2
          · obtain ⟨k0, hk0, nm0, he0⟩ := hlow _ h1
            have := symIdent_index_inj _ _ _ _ _ (he0.symm.trans he2)
            omega
          · obtain ⟨k0, hk0, nm0, he0⟩ := hlow _ h2
            have := symIdent_index_inj _ _ _ _ _ (he0.symm.trans he1)
            omega
          · rcases hone with h1' | h1'
            · rw [List.eq_of_length_le_one h1' ho ho'] at k1
              exact (hK o' ho').1.kfun.1 x t t' k1 k2
            · have hke : PathKnown B e.st (x, t) := by
                have := h1' o ho
                rcases k1 with h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl (this.2.2.1 ▸ h))
                · exact Or.inr (Or.inr (this.2.2.2 ▸ h))
              obtain ⟨k0, hk0, nm0, he0⟩ := hE1.below _ hke
              have := symIdent_index_inj _ _ _ _ _ (he0.symm.trans he1)
              omega
        · rcases hnew _ hq with h | ⟨o, ho, h, -⟩
          · exact hT.2.2.2.1.2 q h
          · exact (hK o ho).1.kfun.2 q h
      · -- Every dead-branch obligation is closed.
        intro o ho
        rw [hud, ← Array.mem_toList_iff, Array.toList_appendList, List.mem_append,
          Array.mem_toList_iff] at ho
        rcases ho with ho | ho
        · exact hT.2.2.2.2 o ho
        · exact deadBranchObls_form e.cfg outs o ho

/-- The tree is scoped for some havoc names `G` and bound `N`: every point and obligation is
    `PointScoped`/`OblScoped`, and no definition of the tree has the index of a symbol in `G`. -/
@[expose] public def TreeScoped (pre : String) (nodes : Array Node) : Prop :=
  ∃ (G : NameSet) (N : Nat),
    (∀ (i : Nat) n, nodes[i]? = some n → PointScoped pre G N n.startSnap ∧
      ∀ o ∈ n.obls.toList, OblScoped pre G N o) ∧
    ∀ d, TreeDef nodes d → ¬ SymIndexIn pre G d.idx

/-- `TreeScoped` depends only on the nodes' parts. -/
private theorem TreeScoped.strip {pre : String} {a b : Array Node} (h : Strip a b)
    (hb : TreeScoped pre b) : TreeScoped pre a := by
  obtain ⟨G, N, h1, h2⟩ := hb
  refine ⟨G, N, fun i n hi => ?_, fun d hd => h2 d (hd.strip h)⟩
  obtain ⟨m, hm, he⟩ := h.get hi
  obtain ⟨-, e2, e3, -, -⟩ := strip_eq he
  rw [← e2, ← e3]
  exact h1 i m hm

/-- The tree and the checks no path reached are typed for some havoc names `G` and
    definitions' symbols `Dg`: the tree is scoped (as `TreeScoped`), its definitions' symbols are
    in `Dg`, `G` and `Dg` together give each name one annotation, and every check no path
    reached is closed (`ClosedObl`). -/
@[expose] public def RunTyped (pre : String) (nodes : Array Node) (unreached : List Obl) :
    Prop :=
  ∃ (G Dg : NameSet) (N : Nat),
    (∀ (i : Nat) n, nodes[i]? = some n → PointScoped pre G N n.startSnap ∧
      ∀ o ∈ n.obls.toList, OblScoped pre G N o) ∧
    (∀ d, TreeDef nodes d → ¬ SymIndexIn pre G d.idx) ∧
    (∀ d, TreeDef nodes d → ∀ p ∈ LExpr.freeVars d.sym, Dg p) ∧
    KnownFunctional (fun p => G p ∨ Dg p) ∧ ∀ o ∈ unreached, ClosedObl o

/-- Every check of a typed run that no path reached is closed. -/
public theorem RunTyped.unreached_closed {pre : String} {nodes : Array Node} {unreached : List Obl}
    (h : RunTyped pre nodes unreached) : ∀ o ∈ unreached, ClosedObl o := by
  obtain ⟨_, _, _, -, -, -, -, h5⟩ := h
  exact h5

/-- A typed run's tree is scoped. -/
private theorem RunTyped.treeScoped {pre : String} {nodes : Array Node} {unreached : List Obl}
    (h : RunTyped pre nodes unreached) : TreeScoped pre nodes := by
  obtain ⟨G, -, N, h1, h2, -⟩ := h
  exact ⟨G, N, h1, h2⟩

/-- `RunTyped` depends only on the nodes' parts. -/
private theorem RunTyped.strip {pre : String} {a b : Array Node} {un : List Obl}
    (h : Strip a b) (hb : RunTyped pre b un) : RunTyped pre a un := by
  obtain ⟨G, Dg, N, h1, h2, h3, h4, h5⟩ := hb
  refine ⟨G, Dg, N, fun i n hi => ?_, fun d hd => h2 d (hd.strip h),
    fun d hd => h3 d (hd.strip h), h4, h5⟩
  obtain ⟨m, hm, he⟩ := h.get hi
  obtain ⟨-, e2, e3, -, -⟩ := strip_eq he
  rw [← e2, ← e3]
  exact h1 i m hm

/-- Recording the paths still to run when the run stops early keeps the dead-branch
    obligations. -/
private theorem markUnfinished_dead {scfg : ExploreCfg} {C σ : Type} (sh : ProcBodyShape scfg C)
    (s : DState C σ) (status : NodeStatus) :
    (markUnfinished sh s status true).dead = s.dead := by
  have key : ∀ (l : List (Entry C σ)) (t : DState C σ),
      (l.foldl (fun s e =>
        let status := (sh.ended e.cfg).getD status
        { s with nodes := setStatus s.nodes e.node status,
                 ended := if true then s.ended.push (Ended.ofEntry sh e status)
                   else s.ended }) t).dead = t.dead := by
    intro l
    induction l with
    | nil => intro t; rfl
    | cons y l ih => intro t; simp only [List.foldl_cons]; exact ih _
  exact key _ s

/-- Putting every waiting path back on the worklist keeps the dead-branch obligations. -/
private theorem releaseWaiting_dead {C σ : Type} (s : DState C σ) :
    (releaseWaiting s).dead = s.dead := by
  unfold releaseWaiting
  exact foldl_frameD (g := fun (s : DState C σ) (p : Entry C σ) =>
    { s with work := { p with joins := [] } :: s.work }) (fun _ _ => rfl) _ _

/-- An obligation `firstPerCheck` keeps is one of its input. -/
private theorem mem_of_mem_firstPerCheck {o : Obl}
    {seen : Std.HashMap String (Array (MetaData Expression))} {os : List Obl}
    (h : o ∈ firstPerCheck seen os) : o ∈ os := by
  have key : ∀ (os : List Obl) (p : Std.HashMap String (Array (MetaData Expression)) × List Obl),
      o ∈ (os.foldl (fun p o' => if checkReached p.1 (checkOf o') then p
        else (addCheck p.1 (checkOf o'), o' :: p.2)) p).2 → o ∈ p.2 ∨ o ∈ os := by
    intro os
    induction os with
    | nil => intro p h; exact .inl h
    | cons o' os ih =>
      intro p h
      rw [List.foldl_cons] at h
      rcases ih _ h with h | h
      · split at h
        · exact .inl h
        · rcases List.mem_cons.1 h with rfl | h
          · exact .inr List.mem_cons_self
          · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)
  unfold firstPerCheck at h
  rcases key os _ (List.mem_reverse.1 h) with h | h
  · simp at h
  · exact h

/-- The result of a state `u` with the tree of a state `s` that keeps both invariants, up to
    status, whose unreached checks are dead-branch obligations of `s`, is `RunTyped`. -/
private theorem runTyped_of {scfg : ExploreCfg} {σ : Type} {B G Dg : NameSet}
    {s u : DState (StmtConfig scfg) σ} (hI : ScopeInvG B G s) (hT : TypG G Dg s)
    (hn : Strip u.nodes s.nodes) (hd : u.dead = s.dead) :
    RunTyped scfg.pre (done u).nodes (done u).unreached := by
  refine RunTyped.strip hn ⟨G, Dg, s.next, hI.2.2.2.1, hI.2.2.2.2, hT.2.1, hT.2.2.2.1,
    fun o ho => ?_⟩
  simp only [done] at ho
  exact hT.2.2.2.2 o (Array.mem_toList_iff.1 (hd ▸ mem_of_mem_firstPerCheck ho))

/-- Under the policy that never merges, the explorer's loop over a structured body keeps the
    scoping and annotation invariants to its end, where the run is `RunTyped`. -/
private theorem go_scope {scfg : ExploreCfg} {σ : Type} {R : Run scfg (StmtConfig scfg) σ}
    (hsh : R.sh = structuredShape scfg) (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) {B : NameSet} :
    ∀ (fuel : Nat) (s : DState (StmtConfig scfg) σ), s.WF →
      (∃ G Dg, ScopeInvG B G s ∧ TypG G Dg s) →
      RunTyped scfg.pre (exploreWith.go R.sh R finT fuel s).result.nodes
        (exploreWith.go R.sh R finT fuel s).result.unreached := by
  have hfin : ∀ (s : DState (StmtConfig scfg) σ) status,
      (∃ G Dg, ScopeInvG B G s ∧ TypG G Dg s) →
      RunTyped scfg.pre (done (markUnfinished R.sh s status true)).nodes
        (done (markUnfinished R.sh s status true)).unreached := by
    intro s status ⟨G, Dg, hI, hT⟩
    exact runTyped_of hI hT (markUnfinished_strip R.sh s status) (markUnfinished_dead _ _ _)
  intro fuel
  induction fuel with
  | zero =>
    intro s _ hI
    simp only [exploreWith.go, hcol]
    exact hfin s _ hI
  | succ fuel ih =>
    intro s hs hI
    simp only [exploreWith.go, hcol]
    split
    · exact hfin s _ hI
    · split
      · rename_i hwork
        split
        · obtain ⟨G, Dg, hI, hT⟩ := hI
          exact runTyped_of hI hT (Strip.refl _) rfl
        · obtain ⟨G, Dg, hI, hT⟩ := hI
          obtain ⟨hn, -, hl⟩ := releaseWaiting_live (·.key) (fun _ _ => rfl) s hs
          exact ih _ (releaseWaiting_ok s hs).2
            ⟨G, Dg, hI.transfer (hn ▸ Strip.refl _) hl (releaseWaiting_frame s).2,
              hT.transfer (hn ▸ Strip.refl _) hl (releaseWaiting_frame s).2
                (releaseWaiting_dead s)⟩
      · rename_i e rest hwork
        obtain ⟨G, Dg, hI, hT⟩ := hI
        let s0 : DState (StmtConfig scfg) σ := { s with work := rest }
        have hls : s.liveKeys = e.key :: s0.liveKeys := by
          simp [DState.liveKeys, DState.live, hwork, s0]
        have hs0 : s0.WF := ⟨hs.1, fun x hx => hs.2 x (by
          simp only [DState.live, hwork, List.mem_append, List.mem_cons, s0] at hx ⊢
          rcases hx with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr h)⟩
        have he : ∀ j ∈ e.joins, j.fork < s0.waiting.size :=
          hs.2 e (by simp [DState.live, hwork])
        obtain ⟨h1, h2, h3, h4, h5⟩ := hI
        have hI0 : ScopeInvG B G s0 :=
          ⟨h1, h2, fun k hk => h3 k (hls ▸ List.mem_cons_of_mem _ hk), h4, h5⟩
        obtain ⟨t1, t2, t3, t4, t5⟩ := hT
        have hT0 : TypG G Dg s0 :=
          ⟨fun k hk => t1 k (hls ▸ List.mem_cons_of_mem _ hk), t2, t3, t4, t5⟩
        have hE := h3 e.key (hls ▸ List.mem_cons_self ..)
        have hE7 := t1 e.key (hls ▸ List.mem_cons_self ..)
        have hcl0 : StepClosed R.sh (fun _ _ => False) (fun _ _ => False) :=
          fun _ _ h => h.elim
        obtain ⟨_, hw1, _⟩ := stepPath_ok hpol hcol hcl0 s0 e hs0 he
        obtain ⟨-, G', Dg', -, hI', hT'⟩ := stepPath_scope hsh hpol hcol s0 e hs0 he hI0 hT0 hE hE7
        exact ih _ hw1 ⟨G', Dg', hI', hT'⟩

/-- **The explorer's tree over a structured body is scoped** (`TreeScoped`): under the policy
    that never merges, from a start with no open joins, no choices, definitions,
    path condition or obligations, an empty memo, and a configuration `CfgIn` a set `B` of
    annotated names that gives each name one annotation, below the start's counter. -/
public theorem exploreWith_structured_scoped {scfg : ExploreCfg} {σ : Type} {maxSteps : Nat}
    {start : Entry (StmtConfig scfg) σ} {cl : ExplorerClient σ} {proc : String} {B : NameSet}
    (hj : start.joins = []) (hpc : start.st.pc = [])
    (hch : start.st.choices = []) (hdefs : start.st.defs = []) (hseg : start.st.segment = [])
    (hmemo : MemoSound start.st.memo start.st.defs) (hB : KnownFunctional B)
    (hBb : ∀ p, B p → ∃ k < start.st.next, ∃ nm, p.1 = symIdent scfg.pre k nm)
    {F : Lambda.Factory CoreLParams} (hk : CfgIn scfg F (PathKnown B start.st) start.cfg)
    (htypes : ∀ (y : CoreIdent) (τ : LMonoTy), start.st.types[y]? = some τ → τ.IsGround) :
    RunTyped scfg.pre
      (exploreWith (structuredShape scfg) maxSteps start cl .never proc).result.nodes
      (exploreWith (structuredShape scfg) maxSteps start cl .never proc).result.unreached := by
  have hKB : ∀ p, PathKnown B start.st p → B p := by
    intro p hp
    rcases hp with hp | ⟨e, he, -⟩ | ⟨d, hd, -⟩
    · exact hp
    · rw [hch] at he; cases he
    · rw [hdefs] at hd; cases hd
  have hroot : ∀ (k : Nat) (n : Node),
      (#[{ parent := none, cond := none }] : Array Node)[k]? = some n →
      k = 0 ∧ n = { parent := none, cond := none } := by
    intro k n hk
    cases k with
    | zero =>
      simp only [List.getElem?_toArray, List.getElem?_cons_zero, Option.some.injEq] at hk
      exact ⟨rfl, hk.symm⟩
    | succ k => simp at hk
  have hm := go_scope (R := { sh := structuredShape scfg, cl, pol := .never, proc }) rfl rfl rfl
    (B := B) maxSteps
    { work := [{ start with node := 0 }], nodes := #[{ parent := none, cond := none }],
      next := start.st.next }
    ⟨rfl, fun x hx j hjx => by
      simp only [DState.live, List.flatten_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      subst hx; simp [hj] at hjx⟩
    ⟨B, fun _ => False, ⟨nsub_refl _, hBb, fun k hk => ?_, fun i n hi => ?_, fun d hd => ?_⟩,
      ⟨fun k hk d hd => ?_, fun d hd => ?_, fun p hp => hp.elim,
        ⟨fun x t t' h1 h2 => hB.1 x t t' (h1.resolve_right id) (h2.resolve_right id),
          fun p hp => hB.2 p (hp.resolve_right id)⟩, fun o ho => by simp at ho⟩⟩
  · unfold exploreWith
    exact hm
  · simp only [DState.liveKeys, DState.live, List.flatten_nil, List.append_nil,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hk
    subst hk
    refine ⟨⟨(fun p hp => by simp [Entry.key, hpc] at hp),
      (fun o ho => by simp [Entry.key, hseg] at ho),
      (fun newer d older he => by
        simp only [Entry.key, hdefs] at he
        cases newer <;> simp at he), hmemo,
      ⟨fun x t t' h1 h2 => hB.1 x t t' (hKB _ h1) (hKB _ h2), fun p hp => hB.2 p (hKB _ hp)⟩,
      fun p hp => hBb p (hKB _ hp), htypes, fun d hd => by simp [Entry.key, hdefs] at hd⟩,
      ⟨F, hk⟩, fun x hx => ?_, Nat.le_refl _,
      ⟨(fun d hd => by simp [Entry.key, hdefs] at hd), by simp [Entry.key, hdefs]⟩,
      (fun d hd => by simp [Entry.key, hdefs] at hd)⟩
    obtain ⟨e, he, -⟩ := hx
    simp [Entry.key, hch] at he
  · obtain ⟨-, rfl⟩ := hroot i n hi
    refine ⟨⟨(fun p hp => by simp [Node.startSnap] at hp),
      (fun newer d older he => by simp [Node.startSnap] at he),
      ⟨(fun d hd => by simp [Node.startSnap] at hd), by simp [Node.startSnap]⟩⟩,
      (fun o ho => by simp at ho)⟩
  · obtain ⟨i, n, hi, hd⟩ := hd
    obtain ⟨-, rfl⟩ := hroot i n hi
    simp at hd
  · simp only [DState.liveKeys, DState.live, List.flatten_nil, List.append_nil,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hk
    subst hk
    simp [Entry.key, hdefs] at hd
  · obtain ⟨i, n, hi, hd⟩ := hd
    obtain ⟨-, rfl⟩ := hroot i n hi
    simp at hd

/-! ### The root's start -/

/-- `placeInTree` keeps the start of every node of the tree. -/
private theorem placeInTree_start_lt (nodes : Array Node) (e : Entry C σ) (outs : Outcomes C) :
    ∀ j < nodes.size,
      (placeInTree nodes e outs).1[j]?.map (·.startSnap) = nodes[j]?.map (·.startSnap) := by
  have hfold : ∀ (l : List ((Out C × PathState) × Nat)) (ns : Array Node)
      (ts : List (Out C × PathState × Nat × Bool)), nodes.size ≤ ns.size →
      (∀ j < nodes.size, ns[j]?.map (·.startSnap) = nodes[j]?.map (·.startSnap)) →
      ∀ j < nodes.size, (l.foldl (fun (acc : Array Node × List (Out C × PathState × Nat × Bool))
        (x : (Out C × PathState) × Nat) =>
          let i := acc.1.size
          let ns := acc.1.push { parent := some e.node, cond := x.1.2.pc.head?.map (·.2.1),
                                 startPc := x.1.2.pc, startDefs := x.1.2.defs }
          (addObls ns i x.1.2.segment, acc.2 ++ [(x.1.1, x.1.2, i, x.2 == 0)])) (ns, ts)).1[j]?.map
          (·.startSnap) = nodes[j]?.map (·.startSnap) := by
    intro l
    induction l with
    | nil => intro ns ts _ h; exact h
    | cons x l ih =>
      intro ns ts hsz h
      simp only [List.foldl_cons]
      refine ih _ _ (by simp only [addObls, Array.size_modify, Array.size_push]; omega)
        fun j hj => ?_
      rw [getElem?_addObls, Array.getElem?_push]
      simp only [show ¬ ns.size = j by omega, show ¬ j = ns.size by omega, ↓reduceIte]
      exact h j hj
  unfold placeInTree
  split
  · intro j _
    rw [getElem?_addObls]
    split
    · rename_i h; subst h; cases nodes[e.node]? <;> rfl
    · rfl
  · refine hfold _ _ [] (by simp [setStatus]) fun j _ => ?_
    unfold setStatus
    rw [Array.getElem?_modify]
    split
    · rename_i h; subst h; cases nodes[e.node]? <;> rfl
    · rfl

/-- The tree has a root, and it starts at the empty point. -/
private def RootEmpty (nodes : Array Node) : Prop :=
  ∃ n, nodes[0]? = some n ∧ n.startSnap = ([], [])

/-- `RootEmpty` depends only on the nodes' parts. -/
private theorem RootEmpty.strip {a b : Array Node} (h : Strip a b) (hb : RootEmpty b) :
    RootEmpty a := by
  obtain ⟨m, hm, he⟩ := hb
  obtain ⟨n, hn, hs⟩ := h.symm.get hm
  exact ⟨n, hn, (strip_eq hs).2.1 ▸ he⟩

/-- Under the policy that never merges, advancing a path keeps `RootEmpty`. -/
private theorem stepPath_root {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) (s : DState C σ) (e : Entry C σ) (hs : s.WF)
    (he : ∀ j ∈ e.joins, j.fork < s.waiting.size) (hr : RootEmpty s.nodes) :
    RootEmpty (stepPath R s e).nodes := by
  have hend : ∀ status, RootEmpty (endPath R s e status).nodes := fun status => by
    rw [(endPath_keys hpol hcol s e status hs).1]
    exact hr.strip (strip_setStatus _ _ _)
  unfold stepPath
  split
  · exact hend _
  · split
    · exact hend _
    · rename_i b _
      dsimp only
      generalize R.sh.step (b + 1) e.cfg scfg (stepInput R.sh e.cfg e.st s.next) = outs
      split
      · exact hend _
      have hw2 : (recordStep R s e outs).WF := hs
      obtain ⟨_, hw3, _, hj3⟩ := openJoin_ok R.sh (recordStep R s e outs) e outs hw2 he
      obtain ⟨hn3, _, _⟩ := openJoin_tree R.sh (recordStep R s e outs) e outs
      generalize hoj : openJoin R.sh (recordStep R s e outs) e outs = oj at hw3 hj3 hn3
      obtain ⟨s3, mkJoin⟩ := oj
      dsimp only at hw3 hj3 hn3 ⊢
      have hn3' : s3.nodes = s.nodes := hn3
      have hpt := placeInTree_start_lt s.nodes e outs
      rw [hn3']
      generalize placeInTree s.nodes e outs = pt at hpt
      obtain ⟨nodes, targets⟩ := pt
      dsimp only at hpt ⊢
      have hw4 : ({ s3 with nodes } : DState C σ).WF := hw3
      have f1 := foldr_strip hpol hcol e b outs mkJoin s.nextRegion s3.waiting.size hj3 targets
        { s3 with nodes } hw4 rfl
      refine RootEmpty.strip f1 ?_
      obtain ⟨m, hm, hme⟩ := hr
      have h0 : 0 < s.nodes.size := by
        rcases Nat.lt_or_ge 0 s.nodes.size with h | h
        · exact h
        · rw [Array.getElem?_eq_none h] at hm; cases hm
      have := hpt 0 h0
      rw [hm] at this
      cases hn : nodes[0]? with
      | none => rw [hn] at this; cases this
      | some n =>
        rw [hn] at this
        exact ⟨n, hn, (Option.some.inj this).trans hme⟩

/-- Under the policy that never merges, the explorer's loop keeps `RootEmpty`. -/
private theorem go_root {R : Run scfg C σ} (hpol : R.pol = MergePolicy.never)
    (hcol : R.collect = true) :
    ∀ (fuel : Nat) (s : DState C σ), s.WF → RootEmpty s.nodes →
      RootEmpty (exploreWith.go R.sh R finT fuel s).result.nodes := by
  intro fuel
  induction fuel with
  | zero =>
    intro s _ hr
    simp only [exploreWith.go, hcol]
    exact hr.strip (markUnfinished_strip _ _ _)
  | succ fuel ih =>
    intro s hs hr
    simp only [exploreWith.go, hcol]
    split
    · exact hr.strip (markUnfinished_strip _ _ _)
    · split
      · split
        · exact hr
        · obtain ⟨hn, -, -⟩ := releaseWaiting_live (·.key) (fun _ _ => rfl) s hs
          exact ih _ (releaseWaiting_ok s hs).2 (hn ▸ hr)
      · rename_i e rest hwork
        let s0 : DState C σ := { s with work := rest }
        have hs0 : s0.WF := ⟨hs.1, fun x hx => hs.2 x (by
          simp only [DState.live, hwork, List.mem_append, List.mem_cons, s0] at hx ⊢
          rcases hx with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr h)⟩
        have he : ∀ j ∈ e.joins, j.fork < s0.waiting.size :=
          hs.2 e (by simp [DState.live, hwork])
        have hcl0 : StepClosed R.sh (fun _ _ => False) (fun _ _ => False) :=
          fun _ _ h => h.elim
        obtain ⟨_, hw1, _⟩ := stepPath_ok hpol hcol hcl0 s0 e hs0 he
        exact ih _ hw1 (stepPath_root hpol hcol s0 e hs0 he hr)

/-- **The root of the explorer's tree starts at the empty point**, under the policy that never
    merges. -/
private theorem exploreWith_rootEmpty {sh : ProcBodyShape scfg C} {maxSteps : Nat}
    {start : Entry C σ} {cl : ExplorerClient σ} {proc : String} (hj : start.joins = []) :
    ∀ n, (exploreWith sh maxSteps start cl .never proc).result.nodes[0]? = some n →
      n.startSnap = ([], []) := by
  have hm := go_root (R := { sh, cl, pol := .never, proc }) rfl rfl maxSteps
    { work := [{ start with node := 0 }], nodes := #[{ parent := none, cond := none }],
      next := start.st.next }
    ⟨rfl, fun x hx j hjx => by
      simp only [DState.live, List.flatten_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      subst hx; simp [hj] at hjx⟩
    ⟨_, rfl, rfl⟩
  obtain ⟨m, hm, hme⟩ := hm
  intro n hn
  have hn' : (exploreWith.go sh { sh, cl, pol := .never, proc } finT maxSteps
      { work := [{ start with node := 0 }], nodes := #[{ parent := none, cond := none }],
        next := start.st.next }).result.nodes[0]? = some n := hn
  rw [hm] at hn'
  cases hn'
  exact hme

end Loop

/-! ### The checks no path reached -/

section MapInv

variable {σ : Type} (I : σ → Prop) (mc : Command → StateM σ Command)

mutual
/-- Mapping a statement with `pure` on expressions and a command step that keeps `I` keeps
    `I`. -/
private theorem stmt_mapExprM_inv (hm : ∀ c s, I s → I ((mc c) s).2) (s : Statement) (st : σ)
    (hs : I st) :
    I ((Stmt.mapExprM (pure : Expression.Expr → StateM σ Expression.Expr) mc s) st).2 := by
  match s with
  | .cmd c =>
    simp only [Stmt.mapExprM, bind, pure, stateT_bind_apply, stateT_pure_apply]
    exact hm c st hs
  | .block l ss md =>
    simp only [Stmt.mapExprM, bind, pure, stateT_bind_apply, stateT_pure_apply]
    exact block_mapExprM_inv hm ss st hs
  | .ite (.det c) tss ess md =>
    simp only [Stmt.mapExprM, bind, pure, stateT_bind_apply, stateT_pure_apply]
    exact block_mapExprM_inv hm ess _ (block_mapExprM_inv hm tss st hs)
  | .ite .nondet tss ess md =>
    simp only [Stmt.mapExprM, bind, pure, stateT_bind_apply, stateT_pure_apply]
    exact block_mapExprM_inv hm ess _ (block_mapExprM_inv hm tss st hs)
  | .loop (.det gd) m inv body md =>
    simp only [Stmt.mapExprM, bind, pure, stateT_bind_apply, stateT_pure_apply]
    refine block_mapExprM_inv hm body _ ?_
    rw [mapM_run_snd _ (fun _ _ => rfl), optionMapM_run_snd _ (fun _ _ => rfl)]
    exact hs
  | .loop .nondet m inv body md =>
    simp only [Stmt.mapExprM, bind, pure, stateT_bind_apply, stateT_pure_apply]
    refine block_mapExprM_inv hm body _ ?_
    rw [mapM_run_snd _ (fun _ _ => rfl), optionMapM_run_snd _ (fun _ _ => rfl)]
    exact hs
  | .exit l md => simp only [Stmt.mapExprM, pure, stateT_pure_apply]; exact hs
  termination_by sizeOf s
/-- Mapping a block with `pure` on expressions and a command step that keeps `I` keeps `I`. -/
private theorem block_mapExprM_inv (hm : ∀ c s, I s → I ((mc c) s).2) (ss : List Statement)
    (st : σ) (hs : I st) :
    I ((Block.mapExprM (pure : Expression.Expr → StateM σ Expression.Expr) mc ss) st).2 := by
  match ss with
  | [] => simp only [Block.mapExprM, pure, stateT_pure_apply]; exact hs
  | s :: rest =>
    simp only [Block.mapExprM, bind, pure, stateT_bind_apply, stateT_pure_apply]
    exact block_mapExprM_inv hm rest _ (stmt_mapExprM_inv hm s st hs)
  termination_by sizeOf ss
end

end MapInv

/-- The obligations for the checks of a structured body no path reached are closed. -/
private theorem stmtCheckObls_closed (ss : List Statement) :
    ∀ o ∈ stmtCheckObls ss, ClosedObl o := by
  let collect (c : Command) : StateM (Array Obl) Command := do
    match c with
    | .cmd (.assert label _ md) =>
      modify (·.push (unreachedObl .assert s!"<unreachable_check: {label}>" label md))
    | .cmd (.cover label _ md) =>
      modify (·.push (unreachedObl .cover s!"<unreachable_check: {label}>" label md))
    | _ => pure ()
    pure c
  have hc : ∀ (k : OblKind) (l : String) (md : MetaData Expression),
      ClosedObl (unreachedObl k s!"<unreachable_check: {l}>" l md) := by
    intro k l md
    refine ⟨fun q hq => ?_, ?_, rfl⟩
    · simp only [unreachedObl, List.mem_singleton] at hq
      subst hq; exact freeVars_core_false
    · simp only [unreachedObl]
      split <;> first | exact freeVars_core_false | exact freeVars_core_true
  have h := block_mapExprM_inv (fun (arr : Array Obl) => ∀ o ∈ arr, ClosedObl o) collect
    (fun c arr harr => by
      cases c with
      | cmd c =>
        cases c with
        | assert l e md =>
          intro o ho
          have : (collect (.cmd (.assert l e md)) arr).2 =
              arr.push (unreachedObl .assert s!"<unreachable_check: {l}>" l md) := rfl
          rw [this, Array.mem_push] at ho
          rcases ho with ho | rfl
          · exact harr o ho
          · exact hc _ _ _
        | cover l e md =>
          intro o ho
          have : (collect (.cmd (.cover l e md)) arr).2 =
              arr.push (unreachedObl .cover s!"<unreachable_check: {l}>" l md) := rfl
          rw [this, Array.mem_push] at ho
          rcases ho with ho | rfl
          · exact harr o ho
          · exact hc _ _ _
        | init => exact harr
        | set => exact harr
        | assume => exact harr
      | call => exact harr) ss #[] (fun _ h => by simp at h)
  intro o ho
  exact h o (Array.mem_toList_iff.1 ho)

/-! ### The text of a procedure -/

/-- A command's expressions annotate every free variable. -/
@[expose] public def cmdAnn : Command → Bool
  | .cmd (.init _ _ (.det e) _) | .cmd (.set _ (.det e) _) => exprAnn e
  | .cmd (.init _ _ .nondet _) | .cmd (.set _ .nondet _) => true
  | .cmd (.assert _ e _) | .cmd (.assume _ e _) | .cmd (.cover _ e _) => exprAnn e
  | .call _ _ _ _ => true

/-- A statement's own expressions annotate every free variable. -/
@[expose] public def stmtAnn : Statement → Bool
  | .cmd cmd => cmdAnn cmd
  | .ite (.det g) _ _ _ | .loop (.det g) _ _ _ _ => exprAnn g
  | _ => true

/-- `e` has ground annotations and annotates its operators at instances of `F`'s functions. -/
@[expose] public def exprGT (F : Lambda.Factory CoreLParams) (e : Expression.Expr) : Bool :=
  DefInline.annGround e && opsInstantiated F e

/-- A command's expressions are `exprGT`, and an `init` declares a ground type. -/
@[expose] public def cmdGT (F : Lambda.Factory CoreLParams) : Command → Bool
  | .cmd (.init _ ty (.det e) _) => exprGT F e && tyGroundScheme ty
  | .cmd (.init _ ty .nondet _) => tyGroundScheme ty
  | .cmd (.set _ (.det e) _) => exprGT F e
  | .cmd (.set _ .nondet _) => true
  | .cmd (.assert _ e _) | .cmd (.assume _ e _) | .cmd (.cover _ e _) => exprGT F e
  | .call _ _ _ _ => true

/-- A statement's own expressions and declared types are `exprGT` and ground. -/
@[expose] public def stmtGT (F : Lambda.Factory CoreLParams) : Statement → Bool
  | .cmd cmd => cmdGT F cmd
  | .ite (.det g) _ _ _ | .loop (.det g) _ _ _ _ => exprGT F g
  | _ => true

/-- A statement without symbol names whose expressions annotate every free variable, with
    ground annotations and declared types and operators at instances of `F`, is `stmtOKA`. -/
private theorem stmtOKA_of (pre : String) (F : Lambda.Factory CoreLParams) (s : Statement)
    (h1 : stmtNoSym pre s = true) (h2 : stmtAnn s = true) (h3 : stmtGT F s = true) :
    stmtOKA pre F s = true := by
  match s with
  | .cmd (.cmd (.init x ty (.det e) md)) =>
    simp only [stmtNoSym, cmdNoSym, guardNoSym, stmtAnn, cmdAnn, stmtGT, cmdGT, exprGT, stmtOKA,
      cmdOKA, guardOKA, exprOKA, Bool.and_eq_true] at h1 h2 h3 ⊢
    exact ⟨⟨h1.1, ⟨⟨h1.2, h2⟩, h3.1.1⟩, h3.1.2⟩, h3.2⟩
  | .cmd (.cmd (.init x ty .nondet md)) =>
    simp only [stmtNoSym, cmdNoSym, guardNoSym, stmtGT, cmdGT, stmtOKA, cmdOKA, guardOKA,
      Bool.and_true, Bool.and_eq_true] at h1 h3 ⊢
    exact ⟨h1, h3⟩
  | .cmd (.cmd (.set x (.det e) md)) =>
    simp only [stmtNoSym, cmdNoSym, guardNoSym, stmtAnn, cmdAnn, stmtGT, cmdGT, exprGT, stmtOKA,
      cmdOKA, guardOKA, exprOKA, Bool.and_eq_true] at h1 h2 h3 ⊢
    exact ⟨⟨⟨h1, h2⟩, h3.1⟩, h3.2⟩
  | .cmd (.cmd (.set x .nondet md)) => rfl
  | .cmd (.cmd (.assert l e md)) | .cmd (.cmd (.assume l e md)) | .cmd (.cmd (.cover l e md)) =>
    simp only [stmtNoSym, cmdNoSym, stmtAnn, cmdAnn, stmtGT, cmdGT, exprGT, stmtOKA, cmdOKA,
      exprOKA, Bool.and_eq_true] at h1 h2 h3 ⊢
    exact ⟨⟨⟨h1, h2⟩, h3.1⟩, h3.2⟩
  | .cmd (.call _ _ _ _) => rfl
  | .ite (.det g) _ _ _ =>
    simp only [stmtNoSym, guardNoSym, stmtAnn, stmtGT, exprGT, stmtOKA, guardOKA, exprOKA,
      Bool.and_eq_true] at h1 h2 h3 ⊢
    exact ⟨⟨⟨h1, h2⟩, h3.1⟩, h3.2⟩
  | .ite .nondet _ _ _ => rfl
  | .loop (.det g) _ _ _ _ =>
    simp only [stmtNoSym, guardNoSym, stmtAnn, stmtGT, exprGT, stmtOKA, guardOKA, exprOKA,
      Bool.and_eq_true] at h1 h2 h3 ⊢
    exact ⟨⟨⟨h1, h2⟩, h3.1⟩, h3.2⟩
  | .loop .nondet _ _ _ _ => rfl
  | .block _ _ _ => rfl
  | .exit _ _ => rfl

/-- Statements without symbol names whose expressions annotate every free variable, with ground
    annotations and declared types and operators at instances of `F`, are `BlockOKA`. -/
public theorem blockOKA_of {pre : String} {F : Lambda.Factory CoreLParams} {ss : List Statement}
    (h1 : BlockNoSym pre ss) (h2 : Block.allSubstmts stmtAnn ss = true)
    (h3 : Block.allSubstmts (stmtGT F) ss = true) : BlockOKA pre F ss :=
  Block.allSubstmts_of2 (g := fun s => stmtAnn s && stmtGT F s)
    (fun s ha hb => by
      simp only [Bool.and_eq_true] at hb
      exact stmtOKA_of pre F s ha hb.1 hb.2) ss h1
    (Block.allSubstmts_of2 (fun s ha hb => by simp only [ha, hb, Bool.and_self]) ss h2 h3)

/-! ## Procedures -/

/-- Adding the checks no path reached keeps the tree. -/
private theorem addUnreached_nodes (r : Result) (checks : List Obl) :
    (r.addUnreached checks).nodes = r.nodes := by
  unfold Result.addUnreached
  split <;> rfl

/-- Adding closed checks no path reached keeps a run `RunTyped`. -/
private theorem addUnreached_typed {pre : String} {r : Result} {checks : List Obl}
    (h : RunTyped pre r.nodes r.unreached) (hc : ∀ o ∈ checks, ClosedObl o) :
    RunTyped pre (r.addUnreached checks).nodes (r.addUnreached checks).unreached := by
  rw [addUnreached_nodes]
  obtain ⟨G, Dg, N, h1, h2, h3, h4, h5⟩ := h
  refine ⟨G, Dg, N, h1, h2, h3, h4, fun o ho => ?_⟩
  unfold Result.addUnreached at ho
  split at ho
  · rcases List.mem_append.1 ho with ho | ho
    · exact h5 o ho
    · exact hc o (List.mem_filter.1 ho).1
  · exact h5 o ho

/-- **The tree of a structured procedure's run is shaped**: under the policy that never merges,
    `exploreProcWith` on a structured body gives a `TreeShaped` tree with no merged
    continuations. -/
public theorem exploreProcWith_structured_treeShaped {σ : Type} (cfg : ExploreCfg)
    (maxSteps runFuel : Nat) (F : Lambda.Factory CoreLParams) (p : Procedure)
    (cl : ExplorerClient σ) (start? : Option σ) (extraNames : List String) (tag : String)
    (free : Bool) {body : List Statement} {opq : Bool} (hb : p.body = .structured body opq) :
    TreeShaped (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
        (pol := .never) (procNamesFree := free)).result.nodes ∧
      NoCont (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
        (pol := .never) (procNamesFree := free)).result.nodes := by
  unfold exploreProcWith
  simp only [hb]
  rw [addUnreached_nodes]
  exact exploreWith_treeShaped structured_stepGrows rfl

/-- A tree whose obligations are each replaced by one at the same point stays `TreeShaped`
    without merged continuations. -/
public theorem treeShaped_map_obls {nodes : Array Node} (f : Obl → Obl)
    (hf : ∀ o, (f o).snap = o.snap) (hts : TreeShaped nodes) (hnc : NoCont nodes) :
    TreeShaped (nodes.map fun n => { n with obls := n.obls.map f }) ∧
      NoCont (nodes.map fun n => { n with obls := n.obls.map f }) := by
  have hmap : (Obl.snap ∘ f) = Obl.snap := funext hf
  have hget : ∀ (k : Nat) n, (nodes.map fun n => { n with obls := n.obls.map f })[k]? = some n →
      ∃ m, nodes[k]? = some m ∧ n = { m with obls := m.obls.map f } := by
    intro k n hk
    rw [Array.getElem?_map] at hk
    cases hm : nodes[k]? with
    | none => rw [hm] at hk; cases hk
    | some m => rw [hm] at hk; exact ⟨m, rfl, (Option.some.inj hk).symm⟩
  have hback : ∀ (k : Nat) m, nodes[k]? = some m →
      (nodes.map fun n => { n with obls := n.obls.map f })[k]? =
        some { m with obls := m.obls.map f } := by
    intro k m hm
    rw [Array.getElem?_map, hm]; rfl
  have hlast : ∀ m : Node, ({ m with obls := m.obls.map f } : Node).lastSnap = m.lastSnap := by
    intro m
    simp only [Node.lastSnap, Node.startSnap, Array.back?_map, Option.map_map, hmap]
  have hnc' : NoCont (nodes.map fun n => { n with obls := n.obls.map f }) := fun k n hk => by
    obtain ⟨m, hm, rfl⟩ := hget k n hk
    exact hnc k m hm
  refine ⟨⟨fun k n hk => ?_, fun k n q hk hq => ?_,
    fun k n c hk hc => absurd (hnc' k n hk) (by simp [hc]), fun k n hk hq => ?_⟩, hnc'⟩
  · obtain ⟨m, hm, rfl⟩ := hget k n hk
    have := hts.inNode k m hm
    simp only [Array.toList_map, List.map_map, hmap]
    exact this
  · obtain ⟨m, hm, rfl⟩ := hget k n hk
    obtain ⟨hlt, np, hnp, hx⟩ := hts.parent k m q hm hq
    exact ⟨hlt, _, hback _ _ hnp, (hlast np).symm ▸ hx⟩
  · obtain ⟨m, hm, rfl⟩ := hget k n hk
    rcases hts.roots k m hm hq with h0 | ⟨j, nj, hj, hc⟩
    · exact Or.inl h0
    · exact absurd (hnc j nj hj) (by simp [hc])

/-! ## The scoping the obligation program relies on -/

/-- The names of the symbols of the tree's definitions. -/
@[expose] public def TreeD (nodes : Array Node) : CoreIdent → Prop :=
  fun x => ∃ d, TreeDef nodes d ∧ d.symName? = some x

/-- A definition of the symbol at its index has that symbol's name. -/
private theorem symName_of_form {pre : String} {d : Def} {ty : LMonoTy} {name : String}
    (h : d.sym = mkSym pre d.idx ty name) : d.symName? = some (symIdent pre d.idx name) := by
  simp only [Def.symName?, h, mkSym_eq]

/-- A name of the symbols of definitions `DefForm` is one of their names. -/
private theorem mem_symNames {pre : String} {N : Nat} {defs : List Def}
    (hd : DefForm pre N defs) {x : CoreIdent} {t : Option LMonoTy} (hx : DefVars defs (x, t)) :
    x ∈ defs.filterMap Def.symName? := by
  obtain ⟨d, hdm, hv⟩ := hx
  obtain ⟨ty', name, hs⟩ := (hd.1 d hdm).2
  rw [hs] at hv
  have := freeVars_mkSym hv
  exact List.mem_filterMap.2 ⟨d, hdm, by rw [symName_of_form hs]; exact congrArg some this.symm⟩

/-- The names of definitions `DefForm` are distinct. -/
private theorem symNames_nodup {pre : String} {N : Nat} :
    ∀ {defs : List Def}, DefForm pre N defs → (defs.filterMap Def.symName?).Nodup
  | [], _ => List.nodup_nil
  | d :: defs, hd => by
    have hrest : DefForm pre N defs :=
      ⟨fun d' h => hd.1 d' (List.mem_cons_of_mem _ h), (List.nodup_cons.1 hd.2).2⟩
    obtain ⟨ty, name, hs⟩ := (hd.1 d (List.mem_cons_self ..)).2
    rw [List.filterMap_cons, symName_of_form hs]
    refine List.nodup_cons.2 ⟨fun hm => ?_, symNames_nodup hrest⟩
    obtain ⟨d', hd', he⟩ := List.mem_filterMap.1 hm
    obtain ⟨ty', name', hs'⟩ := (hrest.1 d' hd').2
    rw [symName_of_form hs'] at he
    have hidx := symIdent_index_inj _ _ _ _ _ (Option.some.inj he)
    exact (List.nodup_cons.1 hd.2).1 (List.mem_map.2 ⟨d', hd', hidx⟩)

/-- A name of `TreeD` is not one of the havoc names `G`. -/
private theorem treeD_not_G {pre : String} {nodes : Array Node} {G : NameSet}
    (hdis : ∀ d, TreeDef nodes d → ¬ SymIndexIn pre G d.idx)
    (hform : ∀ d, TreeDef nodes d → ∃ ty name, d.sym = mkSym pre d.idx ty name)
    {x : CoreIdent} (hD : TreeD nodes x) (t : Option LMonoTy) : ¬ G (x, t) := by
  intro hG
  obtain ⟨d, hd, hn⟩ := hD
  obtain ⟨ty, name, hs⟩ := hform d hd
  rw [symName_of_form hs] at hn
  exact hdis d hd ⟨(x, t), name, hG, (Option.some.inj hn).symm⟩

/-- **A scoped tree gives the scoping the obligation program relies on**, for the names `D`
    of its definitions' symbols: every point is `PtScoped`, and every obligation's condition
    mentions a name of `D` only if its definitions define it. -/
public theorem treeScoped_ptScoped {pre : String} {nodes : Array Node}
    (h : TreeScoped pre nodes) :
    (∀ Y, IsTreePoint nodes Y → PtScoped (TreeD nodes) Y) ∧
    (∀ (i : Nat) (n : Node), nodes[i]? = some n → ∀ o ∈ n.obls.toList, ∀ x ty,
      (x, ty) ∈ o.cond.freeVars → TreeD nodes x → x ∈ o.defs.filterMap Def.symName?) := by
  obtain ⟨G, N, hpts, hdis⟩ := h
  have hform : ∀ d, TreeDef nodes d → ∃ ty name, d.sym = mkSym pre d.idx ty name := by
    intro d ⟨i, n, hi, hd⟩
    obtain ⟨q1, q2⟩ := hpts i n hi
    rcases hd with hd | ⟨o, ho, hd⟩
    · exact (q1.2.2.1 d hd).2
    · exact ((q2 o ho).1.2.2.1 d hd).2
  have hnG := fun {x} (hD : TreeD nodes x) => treeD_not_G hdis hform hD
  -- A name of `D` among those of `G` or of definitions `DefForm` is one of their names.
  have hsc : ∀ {defs : List Def}, DefForm pre N defs → ∀ {x : CoreIdent} {t : Option LMonoTy},
      (G (x, t) ∨ DefVars defs (x, t)) → TreeD nodes x → x ∈ defs.filterMap Def.symName? := by
    intro defs hf x t hx hD
    rcases hx with hx | hx
    · exact absurd hx (hnG hD t)
    · exact mem_symNames hf hx
  -- A point of the tree that is `PointScoped` and whose definitions are the tree's is `PtScoped`.
  have hpt : ∀ Y : Snap, PointScoped pre G N Y → (∀ d ∈ Y.2, TreeDef nodes d) →
      PtScoped (TreeD nodes) Y := by
    intro Y hY hT
    obtain ⟨y1, y2, y3⟩ := hY
    refine ⟨fun d hd => ?_, symNames_nodup y3, fun newer older d he x ty hx hD => ?_,
      fun p hp x ty hx hD => ?_⟩
    · obtain ⟨ty, name, hs⟩ := (y3.1 d hd).2
      exact ⟨symExecLoc, symIdent pre d.idx name, ty, by rw [hs, mkSym_eq],
        ⟨d, hT d hd, symName_of_form hs⟩⟩
    · have hold : DefForm pre N older :=
        y3.suffix (by rw [he]; exact (List.suffix_cons d older).trans (List.suffix_append _ _))
      exact hsc hold ((y2 newer d older he) (x, ty) hx).1 hD
    · exact hsc y3 ((y1 p hp) (x, ty) hx).1 hD
  refine ⟨fun Y ⟨i, n, hi, hY⟩ => ?_, fun i n hi o ho x ty hx hD => ?_⟩
  · obtain ⟨q1, q2⟩ := hpts i n hi
    rcases hY with rfl | ⟨o, ho, rfl⟩
    · exact hpt _ q1 fun d hd => ⟨i, n, hi, Or.inl hd⟩
    · exact hpt _ (q2 o ho).1 fun d hd => ⟨i, n, hi, Or.inr ⟨o, ho, hd⟩⟩
  · obtain ⟨-, q2⟩ := hpts i n hi
    exact hsc (q2 o ho).1.2.2 ((q2 o ho).2 (x, ty) hx).1 hD

/-- `TreeScoped` survives replacing each obligation by one at the same point with the same
    condition. -/
public theorem treeScoped_map_obls {pre : String} {nodes : Array Node} (f : Obl → Obl)
    (hf : ∀ o, (f o).pc = o.pc ∧ (f o).defs = o.defs ∧ (f o).cond = o.cond)
    (h : TreeScoped pre nodes) :
    TreeScoped pre (nodes.map fun n => { n with obls := n.obls.map f }) := by
  obtain ⟨G, N, hpts, hdis⟩ := h
  have hget : ∀ (k : Nat) n, (nodes.map fun n => { n with obls := n.obls.map f })[k]? = some n →
      ∃ m, nodes[k]? = some m ∧ n = { m with obls := m.obls.map f } := by
    intro k n hk
    rw [Array.getElem?_map] at hk
    cases hm : nodes[k]? with
    | none => rw [hm] at hk; cases hk
    | some m => rw [hm] at hk; exact ⟨m, rfl, (Option.some.inj hk).symm⟩
  have hsnap : ∀ o, (f o).snap = o.snap := fun o => by
    simp only [Obl.snap, (hf o).1, (hf o).2.1]
  refine ⟨G, N, fun i n hi => ?_, fun d ⟨i, n, hi, hd⟩ => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := hget i n hi
    obtain ⟨q1, q2⟩ := hpts i m hm
    refine ⟨q1, fun o ho => ?_⟩
    simp only [Array.toList_map, List.mem_map] at ho
    obtain ⟨o0, ho0, rfl⟩ := ho
    have := q2 o0 ho0
    exact ⟨hsnap o0 ▸ this.1, by rw [(hf o0).2.2, (hf o0).2.1]; exact this.2⟩
  · obtain ⟨m, hm, rfl⟩ := hget i n hi
    refine hdis d ⟨i, m, hm, ?_⟩
    rcases hd with hd | ⟨o, ho, hd⟩
    · exact Or.inl hd
    · simp only [Array.toList_map, List.mem_map] at ho
      obtain ⟨o0, ho0, rfl⟩ := ho
      exact Or.inr ⟨o0, ho0, (hf o0).2.1 ▸ hd⟩

/-- Every term the store holds is the symbol `mkSym pre k ty name` for some `k < n`, and the
    store holds no other symbol at that index. -/
private def StoreSyms (pre : String) (n : Nat) (σ : RStore Expression) : Prop :=
  ∀ x v, σ x = some v → ∃ k < n, ∃ ty name, v = mkSym pre k ty name ∧
    ∀ x' v' ty' name', σ x' = some v' → v' = mkSym pre k ty' name' → ty' = ty

/-- Symbols at equal indices with equal annotations are equal, and an equality of symbols gives
    equal indices and types. -/
private theorem mkSym_inj {pre : String} {k k' : Nat} {ty ty' : LMonoTy} {name name' : String}
    (h : mkSym pre k ty name = mkSym pre k' ty' name') : k = k' ∧ ty = ty' := by
  simp only [mkSym_eq, LExpr.read.injEq, Option.some.injEq, true_and] at h
  exact ⟨symIdent_index_inj _ _ _ _ _ h.1, h.2⟩

/-- Binding a name to the symbol at the counter keeps `StoreSyms` past it. -/
private theorem storeSyms_fresh {pre : String} {n : Nat} {σ : RStore Expression}
    (h : StoreSyms pre n σ) (x : CoreIdent) (ty : LMonoTy) (name : String) :
    StoreSyms pre (n + 1) (RStore.update σ x (mkSym pre n ty name)) := by
  have hold : ∀ y w, σ y = some w → ∀ ty' name', w ≠ mkSym pre n ty' name' := by
    intro y w hy ty' name' hw
    obtain ⟨k, hk, ty'', name'', rfl, -⟩ := h y w hy
    have := (mkSym_inj hw).1
    omega
  intro y v hy
  unfold RStore.update at hy
  split at hy
  · cases hy
    refine ⟨n, Nat.lt_succ_self _, ty, name, rfl, fun x' v' ty' name' hx' hv' => ?_⟩
    unfold RStore.update at hx'
    split at hx'
    · cases hx'; exact ((mkSym_inj hv').2).symm
    · exact absurd hv' (hold _ _ hx' _ _)
  · obtain ⟨k, hk, ty0, name0, rfl, huniq⟩ := h y v hy
    refine ⟨k, by omega, ty0, name0, rfl, fun x' v' ty' name' hx' hv' => ?_⟩
    unfold RStore.update at hx'
    split at hx'
    · cases hx'
      have := (mkSym_inj hv').1
      omega
    · exact huniq x' v' ty' name' hx' hv'

/-- Binding a name to a term the store already holds keeps `StoreSyms`. -/
private theorem storeSyms_copy {pre : String} {n : Nat} {σ : RStore Expression}
    (h : StoreSyms pre n σ) (x y : CoreIdent) {v : Expression.Expr} (hv : σ y = some v) :
    StoreSyms pre n (RStore.update σ x v) := by
  obtain ⟨k0, hk0, ty0, name0, rfl, hu0⟩ := h y _ hv
  intro z w hz
  have hw : ∃ z', σ z' = some w := by
    unfold RStore.update at hz
    split at hz
    · cases hz; exact ⟨y, hv⟩
    · exact ⟨z, hz⟩
  obtain ⟨z', hz'⟩ := hw
  obtain ⟨k, hk, ty, name, rfl, huniq⟩ := h z' _ hz'
  refine ⟨k, hk, ty, name, rfl, fun x' v' ty' name' hx' hv' => ?_⟩
  unfold RStore.update at hx'
  split at hx'
  · cases hx'
    exact huniq y _ ty' name' hv hv'
  · exact huniq x' v' ty' name' hx' hv'

/-- The store a run of a procedure starts from holds only symbols, each the only one at its
    index, below the start's counter. -/
private theorem procStartStore_syms (cfg : ExploreCfg) (p : Procedure) :
    StoreSyms cfg.pre (procStartStore cfg p).2
      (@IStore.get _ (symLang cfg) _ (procStartStore cfg p).1) := by
  letI := symLang cfg
  unfold procStartStore
  have hf : ∀ (formals : List (CoreIdent × LMonoTy)) (σ0 : IStore Expression) (n0 : Nat),
      StoreSyms cfg.pre n0 σ0.get →
      StoreSyms cfg.pre (formals.foldl (fun x y => (x.1.update y.1 (mkSym cfg.pre x.2 y.2
          y.1.name), x.2 + 1)) (σ0, n0)).2
        (formals.foldl (fun x y => (x.1.update y.1 (mkSym cfg.pre x.2 y.2 y.1.name), x.2 + 1))
          (σ0, n0)).1.get := by
    intro formals
    induction formals with
    | nil => intro _ _ h; exact h
    | cons y ys ih =>
      intro σ0 n0 h
      simp only [List.foldl_cons]
      refine ih _ _ ?_
      rw [IStore.get_update]
      exact storeSyms_fresh h _ _ _
  have h0 : StoreSyms cfg.pre 0 (IStore.ofStore (fun _ => none) : IStore Expression).get :=
    fun _ _ h => by simp at h
  have h1 := hf (procFormals p) _ 0 h0
  generalize (procFormals p).foldl _ _ = r at h1
  obtain ⟨σ1, n1⟩ := r
  dsimp only at h1 ⊢
  have hc : ∀ (keys : List CoreIdent) (σ : IStore Expression), StoreSyms cfg.pre n1 σ.get →
      StoreSyms cfg.pre n1 (keys.foldl (fun σ x =>
        if p.header.outputs.keys.contains x then
          match σ.get x with
          | some v => σ.update (CoreIdent.mkOld x.name) v
          | none => σ
        else σ) σ).get := by
    intro keys
    induction keys with
    | nil => intro _ h; exact h
    | cons x xs ih =>
      intro σ h
      simp only [List.foldl_cons]
      refine ih _ ?_
      split
      · split
        · rename_i v hv
          rw [IStore.get_update]
          exact storeSyms_copy h _ x hv
        · exact h
      · exact h
  exact hc _ _ h1

/-- Every term of a run's start store is a symbol of a ground type, when the formals' types
    are ground. -/
private theorem procStartStore_ground (cfg : ExploreCfg) (p : Procedure)
    (hsig : ∀ xt ∈ procFormals p, xt.2.IsGround) :
    ∀ x v, @IStore.get _ (symLang cfg) _ (procStartStore cfg p).1 x = some v →
      ∃ k ty name, v = mkSym cfg.pre k ty name ∧ ty.IsGround := by
  letI := symLang cfg
  let GS : RStore Expression → Prop := fun σ =>
    ∀ x v, σ x = some v → ∃ k ty name, v = mkSym cfg.pre k ty name ∧ ty.IsGround
  have hupd : ∀ σ x v, GS σ → (∃ k ty name, v = mkSym cfg.pre k ty name ∧ ty.IsGround) →
      GS (RStore.update σ x v) := by
    intro σ x v h hv y w hy
    unfold RStore.update at hy
    split at hy
    · cases hy; exact hv
    · exact h y w hy
  unfold procStartStore
  have hf : ∀ (formals : List (CoreIdent × LMonoTy)), (∀ xt ∈ formals, xt.2.IsGround) →
      ∀ (σ0 : IStore Expression) (n0 : Nat), GS σ0.get →
      GS (formals.foldl (fun x y => (x.1.update y.1 (mkSym cfg.pre x.2 y.2
          y.1.name), x.2 + 1)) (σ0, n0)).1.get := by
    intro formals
    induction formals with
    | nil => intro _ _ _ h; exact h
    | cons y ys ih =>
      intro hg σ0 n0 h
      simp only [List.foldl_cons]
      refine ih (fun xt hxt => hg xt (List.mem_cons_of_mem _ hxt)) _ _ ?_
      rw [IStore.get_update]
      exact hupd _ _ _ h ⟨_, _, _, rfl, hg y List.mem_cons_self⟩
  have h0 : GS (IStore.ofStore (fun _ => none) : IStore Expression).get :=
    fun _ _ h => by simp at h
  have h1 := hf (procFormals p) hsig _ 0 h0
  generalize (procFormals p).foldl _ _ = r at h1
  obtain ⟨σ1, n1⟩ := r
  dsimp only at h1 ⊢
  have hc : ∀ (keys : List CoreIdent) (σ : IStore Expression), GS σ.get →
      GS (keys.foldl (fun σ x =>
        if p.header.outputs.keys.contains x then
          match σ.get x with
          | some v => σ.update (CoreIdent.mkOld x.name) v
          | none => σ
        else σ) σ).get := by
    intro keys
    induction keys with
    | nil => intro _ h; exact h
    | cons x xs ih =>
      intro σ h
      simp only [List.foldl_cons]
      refine ih _ ?_
      split
      · split
        · rename_i v hv
          rw [IStore.get_update]
          exact hupd _ _ _ h (h x v hv)
        · exact h
      · exact h
  exact hc _ _ h1

/-- The declared types a run of a procedure starts with are ground, when the formals' types
    are. -/
private theorem procTypes_ground (p : Procedure) (hsig : ∀ xt ∈ procFormals p, xt.2.IsGround) :
    ∀ (y : CoreIdent) (τ : LMonoTy), (procTypes p)[y]? = some τ → τ.IsGround := by
  unfold procTypes
  have hins : ∀ (tm : Std.TreeMap CoreIdent LMonoTy identCmp) (x : CoreIdent) (ty : LMonoTy),
      (∀ (y : CoreIdent) (τ : LMonoTy), tm[y]? = some τ → τ.IsGround) → ty.IsGround →
      ∀ (y : CoreIdent) (τ : LMonoTy), (tm.insert x ty)[y]? = some τ → τ.IsGround := by
    intro tm x ty ht hty y τ hy
    rw [Std.TreeMap.getElem?_insert] at hy
    split at hy
    · cases hy; exact hty
    · exact ht y τ hy
  have hf : ∀ (formals : List (CoreIdent × LMonoTy)), (∀ xt ∈ formals, xt.2.IsGround) →
      ∀ (tm : Std.TreeMap CoreIdent LMonoTy identCmp),
      (∀ (y : CoreIdent) (τ : LMonoTy), tm[y]? = some τ → τ.IsGround) →
      ∀ (y : CoreIdent) (τ : LMonoTy), (formals.foldl (fun tm (x, ty) =>
        (tm.insert x ty).insert (CoreIdent.mkOld x.name) ty) tm)[y]? = some τ → τ.IsGround := by
    intro formals
    induction formals with
    | nil => intro _ _ h; exact h
    | cons xt ys ih =>
      intro hg tm ht
      simp only [List.foldl_cons]
      have hx := hg xt List.mem_cons_self
      exact ih (fun xt hxt => hg xt (List.mem_cons_of_mem _ hxt)) _
        (hins _ _ _ (hins _ _ _ ht hx) hx)
  exact hf _ hsig _ fun _ _ h => by simp at h

/-- **The run of a structured procedure is typed** (`RunTyped`, for the run's symbol prefix):
    under the policy that never merges, for a factory meeting the conditions of evaluator
    soundness, a procedure none of whose names the run's symbols could take (`ProcNamesFree`),
    and statements that are `BlockOKA` for the run's prefix. -/
public theorem exploreProcWith_structured_typed {σ : Type} (cfg : ExploreCfg)
    (maxSteps runFuel : Nat) (F : Lambda.Factory CoreLParams) (p : Procedure)
    (cl : ExplorerClient σ) (start? : Option σ) (extraNames : List String) (tag : String)
    (free : Bool) {body : List Statement} {opq : Bool} (hb : p.body = .structured body opq)
    (hF : ExplorerFactoryOK F) (hfree : ProcNamesFree free p)
    (hsig : ∀ xt ∈ procFormals p, xt.2.IsGround)
    (htext : BlockOKA (procCfg cfg p extraNames tag free).pre F (p.contractWrapped body)) :
    RunTyped (procCfg cfg p extraNames tag free).pre
      (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
        (pol := .never) (procNamesFree := free)).result.nodes
      (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
        (pol := .never) (procNamesFree := free)).result.unreached := by
  rw [contractWrapped_eq] at htext
  let c := procCfg cfg p extraNames tag free
  letI := symLang c
  have hss := procStartStore_syms c p
  have hbel := procStartStore_below cfg p extraNames tag free hfree
  let σ0 := @IStore.get _ (symLang c) _ (procStartStore c p).1
  let B : NameSet := fun q => ∃ x v, σ0 x = some v ∧ q ∈ LExpr.freeVars v
  have hBv : ∀ q, B q → ∃ k < (procStartStore c p).2, ∃ ty name,
      q = (symIdent c.pre k name, some ty) ∧
      ∀ x' v' ty' name', σ0 x' = some v' → v' = mkSym c.pre k ty' name' → ty' = ty := by
    intro q ⟨x, v, hv, hq⟩
    obtain ⟨k, hk, ty, name, rfl, hu⟩ := hss x v hv
    simp only [mkSym_eq, LExpr.freeVars_read_identifier, List.mem_singleton] at hq
    exact ⟨k, hk, ty, name, hq, hu⟩
  have hB : KnownFunctional B := by
    refine ⟨fun x t t' h1 h2 => ?_, fun q hq => ?_⟩
    · obtain ⟨k, -, ty, name, he, hu⟩ := hBv _ h1
      obtain ⟨x2, v2, hv2, hq2⟩ := h2
      obtain ⟨k2, -, ty2, name2, rfl, -⟩ := hss x2 v2 hv2
      simp only [mkSym_eq, LExpr.freeVars_read_identifier, List.mem_singleton, Prod.mk.injEq] at hq2
      simp only [Prod.mk.injEq] at he
      have hkk := symIdent_index_inj _ _ _ _ _ (he.1.symm.trans hq2.1)
      subst hkk
      rw [he.2, hq2.2, hu x2 _ ty2 name2 hv2 rfl]
    · obtain ⟨x, v, hv, hq'⟩ := hq
      obtain ⟨k, ty, name, rfl, hg⟩ := procStartStore_ground c p hsig x v hv
      simp only [mkSym_eq, LExpr.freeVars_read_identifier, List.mem_singleton] at hq'
      subst hq'
      exact ⟨ty, rfl, hg⟩
  have hKB : ∀ q, KnownNames B [] [] q → B q := by
    intro q hq
    rcases hq with hq | ⟨e, he, -⟩ | ⟨d, hd, -⟩
    · exact hq
    · cases he
    · cases hd
  unfold exploreProcWith
  simp only [hb]
  refine addUnreached_typed ?_ (stmtCheckObls_closed _)
  exact exploreWith_structured_scoped (B := B) rfl rfl rfl rfl rfl (MemoSound.empty _) hB
    (fun q hq => by
      obtain ⟨k, hk, _, name, rfl, _⟩ := hBv q hq
      exact ⟨k, hk, name, rfl⟩)
    ⟨htext, fun x v hv => ⟨(hbel x v hv).1, fun q hq => ⟨Or.inl ⟨x, v, hv, hq⟩,
      ((hbel x v hv).2 q hq).isSymName⟩⟩, hF,
      ⟨fun x t t' h1 h2 => hB.1 x t t' (hKB _ h1) (hKB _ h2), fun q hq => hB.2 q (hKB _ hq)⟩,
      rfl, fun x v hv => by
        obtain ⟨k, ty, name, rfl, -⟩ := procStartStore_ground c p hsig x v hv
        exact ⟨trivial, trivial⟩⟩ (procTypes_ground p hsig)

/-- **The tree of a structured procedure's run is scoped** (`TreeScoped`, for the run's symbol
    prefix), under the conditions of `exploreProcWith_structured_typed`. -/
public theorem exploreProcWith_structured_scoped {σ : Type} (cfg : ExploreCfg)
    (maxSteps runFuel : Nat) (F : Lambda.Factory CoreLParams) (p : Procedure)
    (cl : ExplorerClient σ) (start? : Option σ) (extraNames : List String) (tag : String)
    (free : Bool) {body : List Statement} {opq : Bool} (hb : p.body = .structured body opq)
    (hF : ExplorerFactoryOK F) (hfree : ProcNamesFree free p)
    (hsig : ∀ xt ∈ procFormals p, xt.2.IsGround)
    (htext : BlockOKA (procCfg cfg p extraNames tag free).pre F (p.contractWrapped body)) :
    TreeScoped (procCfg cfg p extraNames tag free).pre
      (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
        (pol := .never) (procNamesFree := free)).result.nodes :=
  (exploreProcWith_structured_typed cfg maxSteps runFuel F p cl start? extraNames tag free hb hF
    hfree hsig htext).treeScoped

/-- **The root of a structured procedure's run starts at the empty point**, under the policy
    that never merges. -/
public theorem exploreProcWith_structured_rootEmpty {σ : Type} (cfg : ExploreCfg)
    (maxSteps runFuel : Nat) (F : Lambda.Factory CoreLParams) (p : Procedure)
    (cl : ExplorerClient σ) (start? : Option σ) (extraNames : List String) (tag : String)
    (free : Bool) {body : List Statement} {opq : Bool} (hb : p.body = .structured body opq) :
    ∀ n, (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
        (pol := .never) (procNamesFree := free)).result.nodes[0]? = some n →
      n.startSnap = ([], []) := by
  unfold exploreProcWith
  simp only [hb]
  rw [addUnreached_nodes]
  exact exploreWith_rootEmpty rfl

/-- `RunTyped` survives replacing each obligation, in the tree and among the checks no path
    reached, by one at the same point with the same condition. -/
public theorem runTyped_map_obls {pre : String} {nodes : Array Node} {un : List Obl}
    (f : Obl → Obl) (hf : ∀ o, (f o).pc = o.pc ∧ (f o).defs = o.defs ∧ (f o).cond = o.cond)
    (h : RunTyped pre nodes un) :
    RunTyped pre (nodes.map fun n => { n with obls := n.obls.map f }) (un.map f) := by
  obtain ⟨G, Dg, N, h1, h2, h3, h4, h5⟩ := h
  have hget : ∀ (k : Nat) n, (nodes.map fun n => { n with obls := n.obls.map f })[k]? = some n →
      ∃ m, nodes[k]? = some m ∧ n = { m with obls := m.obls.map f } := by
    intro k n hk
    rw [Array.getElem?_map] at hk
    cases hm : nodes[k]? with
    | none => rw [hm] at hk; cases hk
    | some m => rw [hm] at hk; exact ⟨m, rfl, (Option.some.inj hk).symm⟩
  have hsnap : ∀ o, (f o).snap = o.snap := fun o => by
    simp only [Obl.snap, (hf o).1, (hf o).2.1]
  have htd : ∀ d, TreeDef (nodes.map fun n => { n with obls := n.obls.map f }) d →
      TreeDef nodes d := by
    intro d ⟨i, n, hi, hd⟩
    obtain ⟨m, hm, rfl⟩ := hget i n hi
    refine ⟨i, m, hm, ?_⟩
    rcases hd with hd | ⟨o, ho, hd⟩
    · exact Or.inl hd
    · simp only [Array.toList_map, List.mem_map] at ho
      obtain ⟨o0, ho0, rfl⟩ := ho
      exact Or.inr ⟨o0, ho0, (hf o0).2.1 ▸ hd⟩
  refine ⟨G, Dg, N, fun i n hi => ?_, fun d hd => h2 d (htd d hd), fun d hd => h3 d (htd d hd),
    h4, fun o ho => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := hget i n hi
    obtain ⟨q1, q2⟩ := h1 i m hm
    refine ⟨q1, fun o ho => ?_⟩
    simp only [Array.toList_map, List.mem_map] at ho
    obtain ⟨o0, ho0, rfl⟩ := ho
    have := q2 o0 ho0
    exact ⟨hsnap o0 ▸ this.1, by rw [(hf o0).2.2, (hf o0).2.1]; exact this.2⟩
  · obtain ⟨o0, ho0, rfl⟩ := List.mem_map.1 ho
    obtain ⟨d1, d2, d3⟩ := h5 o0 ho0
    exact ⟨(hf o0).1 ▸ d1, (hf o0).2.2 ▸ d2, (hf o0).2.1 ▸ d3⟩

end Core.SymExec
