/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import Strata.DL.Lambda.LExprCtorsInProps
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Imperative.CmdSemantics
public import Strata.DL.Imperative.BigStep.Sem
public import Strata.Transform.DeadDefElimProps
public import Strata.DL.Imperative.BigStep.Adequacy
public import Strata.Languages.Core.StmtExtendCallBridgeProps

/-! # Models of a factory whose definitions are rewritten

A factory `G` whose functions correspond one by one to those of `F`, each with the same name,
signature, evaluator and constructor flag, and with definitions that hold wherever `F`'s do
(`LFuncG.Reframes`), has every model of `F` as a model, with the same interpretations of type
constructors and operators (`Interp.reframe`). A runtime factory over `F` so carries over to one
over `G` that evaluates every expression as it does (`ModeledFactory.reframe`). The same holds
when the definitions of `G` hold only in the model's interpretation (`LFuncG.ReframesAt`,
`Interp.reframeAt`, `ModeledFactory.reframeAt`); the forms for `LFuncG.Reframes` are this one
specialized.

## Key definitions

`LFuncG.DefHolds`, `LFuncG.Reframes`, `LFuncG.ReframesAt`, `Interp.reframeAt`,
`ModeledFactory.reframeAt`, `Interp.reframe`, `ModeledFactory.reframe`, `SwapEnv`, `SwapTrace`.

## Key theorems

`brun_sameEval`, `breach_sameEval`, `swap_overapproximatesTraces`. -/

public section

namespace Lambda

variable {T : LExprParams} [DecidableEq T.IDMeta]

/-- The definition of `f` holds in the interpretation `op` of operators of the factory `F`: its
    body and its evaluator are consistent with `op`, and its axioms denote `true`. -/
@[expose] def LFuncG.DefHolds (F : Factory T) (tc : TyConstrInterp) (op : OpInterp tc)
    (f : LFunc T) : Prop :=
  (∀ b, f.body = some b → LFuncG.InterpConsistentBody tc op f b) ∧
  (∀ ce, f.concreteEval = some ce → LFuncG.InterpConsistentEval tc op F f ce) ∧
  (∀ ax ∈ f.axioms, ∀ (vt : TyVarVal) (fv : FreeVarVal T tc) (h : LExpr.HasTypeA [] ax .bool),
    (LExpr.denote tc op fv vt .nil ax .bool h : Bool) = true)

/-- **A function with its definition replaced and its signature kept**: the rewritten functions
    of `LFuncG.Reframes` differ from the originals only here. -/
@[expose] def LFuncG.withDef (f : LFunc T) (b : Option (LExprM T)) (ax : List (LExprM T))
    (pc : List (Strata.DL.Util.FuncPrecondition (LExprM T) T.Metadata))
    (m : Option (LExprM T)) :
    LFunc T :=
  { f with body := b, axioms := ax, preconditions := pc, measure := m }

/-- **`g` is `f` with its definition rewritten**: `g` is `f` but for its body, axioms,
    preconditions and measure, and its definition holds in every interpretation of every
    factory where `f`'s does. -/
structure LFuncG.Reframes (f g : LFunc T) : Prop where
  shape : ∃ b ax pc m, g = f.withDef b ax pc m
  holds : ∀ F tc op, f.DefHolds F tc op → g.DefHolds F tc op

/-- A rewritten definition keeps the function's name. -/
theorem LFuncG.Reframes.name {f g : LFunc T} (h : f.Reframes g) : g.name.name = f.name.name := by
  obtain ⟨_, _, _, _, rfl⟩ := h.shape
  rfl

/-- Every function is a rewrite of itself. -/
theorem LFuncG.Reframes.refl (f : LFunc T) : f.Reframes f :=
  ⟨⟨f.body, f.axioms, f.preconditions, f.measure, rfl⟩, fun _ _ _ h => h⟩

/-- The definition of a function a model's factory finds holds in the model. -/
theorem Interp.defHolds {F : Factory T} (I : Interp F) {n : String} {f : LFunc T}
    (hf : F[n]? = some f) : f.DefHolds F I.tcInterp I.opInterp := by
  have hn : n ∈ F := FactoryG.getElem?_some_implies_mem hf
  have he : F[n]'hn = f := FactoryG.getElem?_some_getElem hf
  exact ⟨fun b hb => he ▸ I.interpConsistent.1 n hn b (he ▸ hb),
    fun ce hc => he ▸ I.interpConsistent.2 n hn ce (he ▸ hc),
    fun ax hax => I.axiomsSatisfied n hn ax (he ▸ hax)⟩

/-- **`g` is `f` with its definition rewritten, in the interpretation `op`**: `g` is `f` but for
    its body, axioms, preconditions and measure, and its definition holds in `op`, at every
    factory, where `f`'s does. -/
structure LFuncG.ReframesAt (tc : TyConstrInterp) (op : OpInterp tc) (f g : LFunc T) : Prop where
  shape : ∃ b ax pc m, g = f.withDef b ax pc m
  holds : ∀ F, f.DefHolds F tc op → g.DefHolds F tc op

/-- A rewritten definition keeps the function's name. -/
theorem LFuncG.ReframesAt.name {tc : TyConstrInterp} {op : OpInterp tc} {f g : LFunc T}
    (h : f.ReframesAt tc op g) : g.name.name = f.name.name := by
  obtain ⟨_, _, _, _, rfl⟩ := h.shape
  rfl

/-- Every function is a rewrite of itself. -/
theorem LFuncG.ReframesAt.refl (tc : TyConstrInterp) (op : OpInterp tc) (f : LFunc T) :
    f.ReframesAt tc op f :=
  ⟨⟨f.body, f.axioms, f.preconditions, f.measure, rfl⟩, fun _ => id⟩

/-- A rewrite in every interpretation is one in each. -/
theorem LFuncG.Reframes.at {f g : LFunc T} (h : f.Reframes g) (tc : TyConstrInterp)
    (op : OpInterp tc) : f.ReframesAt tc op g :=
  ⟨h.shape, fun F => h.holds F tc op⟩

section ReframeAt

variable {F G : Factory T}

omit [DecidableEq T.IDMeta] in
/-- A function of the first of two lists related one by one is related to one of the second. -/
private theorem rel₂_mem_left {R : LFunc T → LFunc T → Prop}
    (h : List.Rel₂ R F.toArray.toList G.toArray.toList) {f : LFunc T} (hf : f ∈ F.toArray) :
    ∃ g ∈ G.toArray, R f g := by
  have key : ∀ {l l' : List (LFunc T)}, List.Rel₂ R l l' → f ∈ l → ∃ g ∈ l', R f g := by
    intro l l' hr
    induction hr with
    | nil => intro h; simp at h
    | cons hab _ ih =>
      intro hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨_, List.mem_cons_self, hab⟩
      · obtain ⟨g, hg, hr⟩ := ih hm
        exact ⟨g, List.mem_cons_of_mem _ hg, hr⟩
  obtain ⟨g, hg, hr⟩ := key h (Array.mem_toList_iff.mpr hf)
  exact ⟨g, Array.mem_toList_iff.mp hg, hr⟩

omit [DecidableEq T.IDMeta] in
/-- A function of the second of two lists related one by one is related to one of the first. -/
private theorem rel₂_mem_right {R : LFunc T → LFunc T → Prop}
    (h : List.Rel₂ R F.toArray.toList G.toArray.toList) {g : LFunc T} (hg : g ∈ G.toArray) :
    ∃ f ∈ F.toArray, R f g := by
  obtain ⟨f, hf, hr⟩ := FactoryG.forall₂_mem_right h (Array.mem_toList_iff.mpr hg)
  exact ⟨f, Array.mem_toList_iff.mp hf, hr⟩

variable {tc : TyConstrInterp} {op : OpInterp tc}
  (h : List.Rel₂ (LFuncG.ReframesAt tc op) F.toArray.toList G.toArray.toList)
include h

/-- A ground constructor of the second of two factories with functions related one by one is one
    of the first. -/
private theorem isGroundConstr_of_right (n : String) (as : List LSort) (s : LSort)
    (hG : G.isGroundConstr n as s = true) : F.isGroundConstr n as s = true := by
  simp only [FactoryG.isGroundConstr] at hG ⊢
  cases hg : G[n]? with
  | none => simp [hg] at hG
  | some g =>
    obtain ⟨f, hf, ⟨⟨_, _, _, _, rfl⟩, -⟩⟩ :=
      FactoryG.getElem?_of_forall₂ (fun _ _ r => r.name) h hg
    simpa [hf, hg, LFuncG.withDef] using hG

/-- Factories with functions related one by one have the same datatype sorts. -/
private theorem isDatatypeSort_iff (s : LSort) : G.IsDatatypeSort s ↔ F.IsDatatypeSort s := by
  constructor
  · rintro ⟨g, hg, hc, vt, hs⟩
    obtain ⟨f, hf, ⟨⟨_, _, _, _, rfl⟩, -⟩⟩ := rel₂_mem_right h hg
    exact ⟨f, hf, hc, vt, hs⟩
  · rintro ⟨f, hf, hc, vt, hs⟩
    obtain ⟨_, hg, ⟨⟨_, _, _, _, rfl⟩, -⟩⟩ := rel₂_mem_left h hf
    exact ⟨_, hg, hc, vt, hs⟩

/-- **A model of `F` is a model of `G`**, when the functions of `G` are those of `F` with their
    definitions rewritten in the model's interpretation (`LFuncG.ReframesAt`), one by one: the
    same interpretations of type constructors and operators. -/
@[expose] noncomputable def Interp.reframeAt (I : Interp F) (hI : tc = I.tcInterp)
    (hop : HEq op I.opInterp) : Interp G where
  tcInterp := I.tcInterp
  opInterp := I.opInterp
  allInhabited := I.allInhabited
  interpConsistent := by
    subst hI
    cases hop
    refine ⟨fun n hn b hb => ?_, fun n hn ce hc => ?_⟩
    · obtain ⟨f, hf, hr⟩ := FactoryG.getElem?_of_forall₂ (fun _ _ r => r.name) h
        (FactoryG.getElem?_of_mem hn)
      exact (hr.holds _ (I.defHolds hf)).1 b hb
    · obtain ⟨f, hf, hr⟩ := FactoryG.getElem?_of_forall₂ (fun _ _ r => r.name) h
        (FactoryG.getElem?_of_mem hn)
      exact LFuncG.InterpConsistentEval.mono (F := F)
        (fun _ he => LExpr.ctorsIn_mono (isGroundConstr_of_right h) he)
        ((hr.holds _ (I.defHolds hf)).2.1 ce hc)
  axiomsSatisfied := by
    subst hI
    cases hop
    intro n hn ax hax
    obtain ⟨f, hf, hr⟩ := FactoryG.getElem?_of_forall₂ (fun _ _ r => r.name) h
      (FactoryG.getElem?_of_mem hn)
    exact (hr.holds _ (I.defHolds hf)).2.2 ax hax
  constrConsistent := by
    have hC := I.constrConsistent
    refine ⟨fun g1 g2 h1 h2 c1 c2 hne => ?_, fun g hg hc => ?_, fun P hP s v hs => ?_⟩
    · obtain ⟨f1, hf1, ⟨⟨_, _, _, _, rfl⟩, -⟩⟩ := rel₂_mem_right h h1
      obtain ⟨f2, hf2, ⟨⟨_, _, _, _, rfl⟩, -⟩⟩ := rel₂_mem_right h h2
      exact hC.constr_disjoint f1 f2 hf1 hf2 c1 c2 hne
    · obtain ⟨f, hf, ⟨⟨_, _, _, _, rfl⟩, -⟩⟩ := rel₂_mem_right h hg
      exact hC.constr_injective f hf hc
    · refine hC.constr_induction (fun s v => G.IsDatatypeSort s → P s v)
        (fun f hf hc vt args ha _ => ?_) s v ((isDatatypeSort_iff h s).1 hs) hs
      obtain ⟨_, hg, ⟨⟨_, _, _, _, rfl⟩, -⟩⟩ := rel₂_mem_left h hf
      exact hP _ hg hc vt args (ha.imp fun _ _ hx hG => hx ((isDatatypeSort_iff h _).1 hG) hG)

end ReframeAt

/-- **A runtime factory carried to a factory with its definitions rewritten in its model**
    (`Interp.reframeAt`), with the same sorts of residual type variables. -/
@[expose] noncomputable def ModeledFactory.reframeAt (M : ModeledFactory T) {G : Factory T}
    (h : List.Rel₂ (LFuncG.ReframesAt M.model.tcInterp M.model.opInterp) M.factory.toArray.toList
      G.toArray.toList) : ModeledFactory T :=
  ⟨G, M.model.reframeAt h rfl HEq.rfl, M.tyVarVal⟩

/-- **A model of `F` is a model of `G`**, when the functions of `G` are those of `F` with their
    definitions rewritten (`LFuncG.Reframes`), one by one: `Interp.reframeAt`, every rewrite in
    every interpretation being one in the model's. -/
@[expose] noncomputable def Interp.reframe {F G : Factory T}
    (h : List.Rel₂ LFuncG.Reframes F.toArray.toList G.toArray.toList) (I : Interp F) : Interp G :=
  I.reframeAt (h.imp fun _ _ r => r.at I.tcInterp I.opInterp) rfl HEq.rfl

/-- **A runtime factory carried to a factory with rewritten definitions** (`Interp.reframe`), with
    the same sorts of residual type variables. -/
@[expose] noncomputable def ModeledFactory.reframe (M : ModeledFactory T) {G : Factory T}
    (h : List.Rel₂ LFuncG.Reframes M.factory.toArray.toList G.toArray.toList) :
    ModeledFactory T :=
  ⟨G, M.model.reframe h, M.tyVarVal⟩

end Lambda

namespace Imperative.BigStep

/-! ## Runs under a factory that evaluates as another -/

variable {P : PureExpr} [HasBool P] [HasFvar P]

/-- **`F'` evaluates as `F`**: every expression has the same value, the Boolean values are the
    same, and the same values are values, and values of each type. -/
structure SameEval (F F' : P.Factory) : Prop where
  eval : ∀ σ e, P.eval F' σ e = P.eval F σ e
  tt : HasBool.ttVal F' = HasBool.ttVal F
  ff : HasBool.ffVal F' = HasBool.ffVal F
  value : ∀ v, HasVal.value F' v ↔ HasVal.value F v
  valueOfTy : ∀ v ty, HasVal.valueOfTy F' v ty ↔ HasVal.valueOfTy F v ty

/-- The event `e` with its condition captured under the factory `F'`. -/
@[expose] def _root_.Imperative.Event.withFactory (F' : P.Factory) : Event P → Event P
  | .assert c => .assert { c with factory := F' }
  | .check c => .check { c with factory := F' }
  | .assume c => .assume { c with factory := F' }
  | .cover c => .cover { c with factory := F' }

omit [HasBool P] [HasFvar P] in
/-- The event the factory `F'` captures has the factory `F'`. -/
theorem _root_.Imperative.Event.withFactory_condition (F' : P.Factory) (e : Event P) :
    (e.withFactory F').condition = { e.condition with factory := F' } := by
  cases e <;> rfl

section

variable {F F' : P.Factory}

/-- A command runs under a factory that evaluates as its own, its events captured under it. -/
theorem evalE_sameEval (h : SameEval F F') {σ σ' : SemanticStore P} {c : CmdExt P}
    {evs : List (Event P)}
    (hc : EvalE F σ c σ' evs) : EvalE F' σ c σ' (evs.map (Event.withFactory F')) := by
  have hvar : WellFormedSemanticEvalVar F → WellFormedSemanticEvalVar F' :=
    fun hv e v σ hw hg => (h.eval σ e).trans (hv e v σ (fun x w hx => (h.value w).1 (hw x w hx)) hg)
  cases c with
  | call => exact hc.elim
  | cmd c =>
    cases hc with
    | eval_init he hi ht hv =>
      exact .eval_init ((h.eval _ _).trans he) hi ((h.valueOfTy _ _).2 ht) (hvar hv)
    | eval_init_unconstrained hi ht hv =>
      exact .eval_init_unconstrained hi ((h.valueOfTy _ _).2 ht) (hvar hv)
    | eval_set he hu hs hv =>
      obtain ⟨pv, ty, hx, hp, hn⟩ := hs
      exact .eval_set ((h.eval _ _).trans he) hu
        ⟨pv, ty, hx, (h.valueOfTy _ _).2 hp, (h.valueOfTy _ _).2 hn⟩ (hvar hv)
    | eval_set_nondet hu hs hv =>
      obtain ⟨pv, ty, hx, hp, hn⟩ := hs
      exact .eval_set_nondet hu ⟨pv, ty, hx, (h.valueOfTy _ _).2 hp, (h.valueOfTy _ _).2 hn⟩
        (hvar hv)
    | eval_assert => exact .eval_assert
    | eval_check => exact .eval_check
    | eval_assume => exact .eval_assume
    | eval_cover => exact .eval_cover

omit [HasFvar P] in
/-- A guard lets a loop enter under a factory that evaluates as its own. -/
theorem guardEnters_sameEval (h : SameEval F F') {σ : SemanticStore P} {g : ExprOrNondet P}
    (hg : guardEnters F σ g) : guardEnters F' σ g := by
  cases g with
  | det g => exact (h.eval σ g).trans (hg.trans (congrArg some h.tt.symm))
  | nondet => trivial

omit [HasFvar P] in
/-- A guard lets a loop stop under a factory that evaluates as its own. -/
theorem guardExits_sameEval (h : SameEval F F') {σ : SemanticStore P} {g : ExprOrNondet P}
    (hg : guardExits F σ g) : guardExits F' σ g := by
  cases g with
  | det g => exact (h.eval σ g).trans (hg.trans (congrArg some h.ff.symm))
  | nondet => trivial

mutual
/-- **A run of a list under a factory that evaluates as its own**, its events captured under
    it. -/
theorem brun_sameEval (h : SameEval F F') :
    ∀ {ss : PStmts P} {σ : SemanticStore P} {evs : List (Event P)}
      {o : Outcome P}, BRun F ss σ evs o → BRun F' ss σ (evs.map (Event.withFactory F')) o
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons_normal h1 h2 => by
    rw [List.map_append]
    exact .cons_normal (brunS_sameEval h h1) (brun_sameEval h h2)
  | _, _, _, _, .cons_exit h1 => .cons_exit (brunS_sameEval h h1)
/-- `brun_sameEval` for one statement. -/
private theorem brunS_sameEval (h : SameEval F F') :
    ∀ {s : PStmt P} {σ : SemanticStore P} {evs : List (Event P)}
      {o : Outcome P}, BRunS F s σ evs o → BRunS F' s σ (evs.map (Event.withFactory F')) o
  | _, _, _, _, .cmd hc => .cmd (evalE_sameEval h hc)
  | _, σ, _, _, .ite_true (c := c) hc hr =>
    .ite_true ((h.eval σ c).trans (hc.trans (congrArg some h.tt.symm))) (brun_sameEval h hr)
  | _, σ, _, _, .ite_false (c := c) hc hr =>
    .ite_false ((h.eval σ c).trans (hc.trans (congrArg some h.ff.symm))) (brun_sameEval h hr)
  | _, _, _, _, .ite_nondet_true hr => .ite_nondet_true (brun_sameEval h hr)
  | _, _, _, _, .ite_nondet_false hr => .ite_nondet_false (brun_sameEval h hr)
  | _, _, _, _, .block hr => .block (brun_sameEval h hr)
  | _, _, _, _, .exit => .exit
  | _, _, _, _, .loop_exit hg => .loop_exit (guardExits_sameEval h hg)
  | _, _, _, _, .loop_iter hg hb hr => by
    rw [List.map_append]
    exact .loop_iter (guardEnters_sameEval h hg) (brun_sameEval h hb) (brunS_sameEval h hr)
  | _, _, _, _, .loop_break hg hb => .loop_break (guardEnters_sameEval h hg) (brun_sameEval h hb)
end

mutual
/-- **A reach of a list under a factory that evaluates as its own**, its events captured under
    it. -/
theorem breach_sameEval (h : SameEval F F') :
    ∀ {ss : PStmts P} {σ : SemanticStore P} {evs : List (Event P)},
    BReach F ss σ evs → BReach F' ss σ (evs.map (Event.withFactory F'))
  | _, _, _, .here hr => .here (breachS_sameEval h hr)
  | _, _, _, .later h1 h2 => by
    rw [List.map_append]
    exact .later (brunS_sameEval h h1) (breach_sameEval h h2)
/-- `breach_sameEval` for one statement. -/
private theorem breachS_sameEval (h : SameEval F F') :
    ∀ {s : PStmt P} {σ : SemanticStore P} {evs : List (Event P)},
    BReachS F s σ evs → BReachS F' s σ (evs.map (Event.withFactory F'))
  | _, _, _, .cmd hc hne => .cmd (evalE_sameEval h hc) (by simpa using hne)
  | _, σ, _, .ite_true (c := c) hc hr =>
    .ite_true ((h.eval σ c).trans (hc.trans (congrArg some h.tt.symm))) (breach_sameEval h hr)
  | _, σ, _, .ite_false (c := c) hc hr =>
    .ite_false ((h.eval σ c).trans (hc.trans (congrArg some h.ff.symm))) (breach_sameEval h hr)
  | _, _, _, .ite_nondet_true hr => .ite_nondet_true (breach_sameEval h hr)
  | _, _, _, .ite_nondet_false hr => .ite_nondet_false (breach_sameEval h hr)
  | _, _, _, .block hr => .block (breach_sameEval h hr)
  | _, _, _, .loop_here hg hr => .loop_here (guardEnters_sameEval h hg) (breach_sameEval h hr)
  | _, _, _, .loop_later hg hb hr => by
    rw [List.map_append]
    exact .loop_later (guardEnters_sameEval h hg) (brun_sameEval h hb) (breachS_sameEval h hr)
end

end

end Imperative.BigStep

namespace Core

open Lambda Imperative

/-- A model of the factory of `M` and the definitions of `G` related function by function, in
    the model's interpretation. -/
abbrev FactoryReframesAt (M : Lambda.ModeledFactory CoreLParams) (G : Lambda.Factory CoreLParams) :
    Prop :=
  List.Rel₂ (LFuncG.ReframesAt (T := CoreLParams) M.model.tcInterp M.model.opInterp)
    M.factory.toArray.toList
    G.toArray.toList

/-- **A carried runtime factory evaluates every expression as the original.** -/
theorem eval_reframeAt (M : Lambda.ModeledFactory CoreLParams) {G : Lambda.Factory CoreLParams}
    (h : FactoryReframesAt M G) (σ : SemanticStore Expression) (e : Expression.Expr) :
    Expression.eval (M.reframeAt h) σ e = Expression.eval M σ e := (rfl)

/-- **A carried runtime factory evaluates as the original** (`Imperative.BigStep.SameEval`). -/
theorem sameEval_reframeAt (M : Lambda.ModeledFactory CoreLParams) {G : Lambda.Factory CoreLParams}
    (h : FactoryReframesAt M G) : Imperative.BigStep.SameEval (P := Expression) M (M.reframeAt h) :=
  ⟨eval_reframeAt M h, rfl, rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- **The well-formedness of evaluation carries to a carried runtime factory.** -/
private theorem wellFormedSemanticEval_reframeAt {M : Lambda.ModeledFactory CoreLParams}
    {G : Lambda.Factory CoreLParams} (h : FactoryReframesAt M G)
    (hw : WellFormedSemanticEval (P := Expression) M) :
    WellFormedSemanticEval (P := Expression) (M.reframeAt h) :=
  ⟨⟨hw.var, ⟨hw.val.1, hw.val.2, hw.val.3⟩, hw.exprCongr, hw.rename⟩, hw.bool, ⟨hw.int.1⟩,
    hw.mono⟩

/-- **The gate of a statement list carries to the carried runtime factory.** -/
theorem blockInitEnvWF_reframeAt {M : Lambda.ModeledFactory CoreLParams}
    {G : Lambda.Factory CoreLParams} (h : FactoryReframesAt M G) {params : Logic.InitEnvWFParams}
    {ss : Statements} {ρ : Imperative.Env Expression} (hM : ρ.factory = M)
    (hwf : Logic.BlockInitEnvWF params ss ρ) :
    Logic.BlockInitEnvWF params ss { ρ with factory := M.reframeAt h } := by
  subst hM
  exact { hwf with
    toWellFormedSemanticEval := wellFormedSemanticEval_reframeAt h hwf.toWellFormedSemanticEval
    runtimeFactoryDeclared := fun f hf =>
      hwf.runtimeFactoryDeclared f ((FactoryG.mem_of_forall₂ (fun _ _ r => r.name) h _).1 hf) }

/-- A model of the factory of `M` and the definitions of `G` related function by function. -/
abbrev FactoryReframes (M : Lambda.ModeledFactory CoreLParams) (G : Lambda.Factory CoreLParams) :
    Prop :=
  List.Rel₂ (LFuncG.Reframes (T := CoreLParams)) M.factory.toArray.toList G.toArray.toList

/-- A rewrite in every interpretation is one in the model's (`LFuncG.Reframes.at`). -/
theorem FactoryReframes.at {M : Lambda.ModeledFactory CoreLParams}
    {G : Lambda.Factory CoreLParams} (h : FactoryReframes M G) : FactoryReframesAt M G :=
  h.imp fun _ _ r => r.at _ _

/-- **A carried runtime factory evaluates every expression as the original.** -/
theorem eval_reframe (M : Lambda.ModeledFactory CoreLParams) {G : Lambda.Factory CoreLParams}
    (h : FactoryReframes M G) (σ : SemanticStore Expression) (e : Expression.Expr) :
    Expression.eval (M.reframe h) σ e = Expression.eval M σ e := (rfl)

/-- **A carried runtime factory evaluates as the original** (`Imperative.BigStep.SameEval`). -/
theorem sameEval_reframe (M : Lambda.ModeledFactory CoreLParams) {G : Lambda.Factory CoreLParams}
    (h : FactoryReframes M G) : Imperative.BigStep.SameEval (P := Expression) M (M.reframe h) :=
  sameEval_reframeAt M h.at

/-- **The well-formedness of evaluation carries to a carried runtime factory.** -/
private theorem wellFormedSemanticEval_reframe {M : Lambda.ModeledFactory CoreLParams}
    {G : Lambda.Factory CoreLParams} (h : FactoryReframes M G)
    (hw : WellFormedSemanticEval (P := Expression) M) :
    WellFormedSemanticEval (P := Expression) (M.reframe h) :=
  wellFormedSemanticEval_reframeAt h.at hw

/-- The environment `ρ` with its runtime factory, which is `M`, carried to `G`. -/
@[expose] def SwapEnv (M : Lambda.ModeledFactory CoreLParams) {G : Lambda.Factory CoreLParams}
    (h : FactoryReframes M G) (ρ ρ' : Imperative.Env Expression) : Prop :=
  ρ.factory = M ∧ ρ' = { ρ with factory := M.reframe h }

/-- The trace `t'` is `t`, every event of which is captured under `M`, with its events captured
    under `M` carried to `G`. -/
@[expose] def SwapTrace (M : Lambda.ModeledFactory CoreLParams) {G : Lambda.Factory CoreLParams}
    (h : FactoryReframes M G) (t t' : List (Imperative.Event Expression)) : Prop :=
  (∀ e ∈ t, e.condition.factory = M) ∧ t' = t.map (Imperative.Event.withFactory (M.reframe h))

/-- **The gate of a statement list carries to the carried runtime factory.** -/
theorem blockInitEnvWF_reframe {M : Lambda.ModeledFactory CoreLParams}
    {G : Lambda.Factory CoreLParams} (h : FactoryReframes M G) {params : Logic.InitEnvWFParams}
    {ss : Statements} {ρ : Imperative.Env Expression} (hM : ρ.factory = M)
    (hwf : Logic.BlockInitEnvWF params ss ρ) :
    Logic.BlockInitEnvWF params ss { ρ with factory := M.reframe h } := by
  subst hM
  exact { hwf with
    toWellFormedSemanticEval := wellFormedSemanticEval_reframe h hwf.toWellFormedSemanticEval
    runtimeFactoryDeclared := fun f hf =>
      hwf.runtimeFactoryDeclared f ((FactoryG.mem_of_forall₂ (fun _ _ r => r.name) h _).1 hf) }

/-- **Carrying the runtime factory to one with rewritten definitions over-approximates the
    traces of a call-free statement list**: from an entry whose runtime factory is `M`, every
    prefix, terminating run and exiting run has one from the entry with its factory carried to
    `G`, with the events carried (`SwapTrace`), ending in the same store with the factory
    carried (`SwapEnv`); the carried entry satisfies the gate. -/
theorem swap_overapproximatesTraces (π : String → Option Procedure)
    (params : Logic.InitEnvWFParams) {M : Lambda.ModeledFactory CoreLParams}
    {G : Lambda.Factory CoreLParams} (h : FactoryReframes M G) :
    Imperative.Specification.Transform.OverapproximatesTracesUptoWhen (SwapTrace M h)
      (SwapEnv M h) (SwapEnv M h) (Logic.EventLang.coreBlock π) (Logic.EventLang.coreBlock π)
      some (fun ss => Statements.noCalls ss = Bool.true) params params := by
  rintro ss st' hT hnc ρ₀ _ ⟨hM, rfl⟩ hwf
  cases hT
  have hS := sameEval_reframe M h
  have hWB : WellFormedSemanticEvalBool (P := Expression) (M.reframe h) := hM ▸ hwf.bool
  obtain ⟨σ₀, F⟩ := ρ₀
  simp only at hM
  subst hM
  refine ⟨fun cfg trace hr => ?_, fun ρ' trace hr => ?_, fun l ρ' trace hr => ?_,
    blockInitEnvWF_reframe h rfl hwf⟩
  all_goals have hF := Logic.star_evalE hr hnc
  all_goals have hev := Logic.coreBlock_events_factory hnc hr
  · rcases Classical.em (trace = []) with rfl | htr
    · exact ⟨_, [], .refl _, fun _ h => absurd h List.not_mem_nil, rfl⟩
    obtain ⟨cfg', hc⟩ := Imperative.BigStep.breach_star hWB
      (Imperative.BigStep.breach_sameEval hS (Imperative.BigStep.star_breach hF htr))
    exact ⟨cfg', _, Logic.star_core π hc, hev, rfl⟩
  all_goals
    have hE := starE_preserves_factory hF
    obtain ⟨σ', F'⟩ := ρ'
    simp only at hE
    subst hE
    first
    | exact ⟨_, _, Logic.star_core π (Imperative.BigStep.brun_star hWB
        (Imperative.BigStep.brun_sameEval hS (Imperative.BigStep.star_brun.1 hF))), ⟨rfl, rfl⟩,
        hev, rfl⟩
    | exact ⟨_, _, Logic.star_core π (Imperative.BigStep.brun_star hWB
        (Imperative.BigStep.brun_sameEval hS (Imperative.BigStep.star_brun.2 hF))), ⟨rfl, rfl⟩,
        hev, rfl⟩

end Core

end -- public section
