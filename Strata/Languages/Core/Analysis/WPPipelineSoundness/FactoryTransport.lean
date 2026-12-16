/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.FactorySwap
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.FactoryRestrict
public import Strata.DL.Lambda.LExprEval
public import Strata.DL.Lambda.LExprWF
public import Strata.DL.Lambda.FactoryWF
public import Strata.DL.Imperative.BigStep.Sem
public import Strata.Transform.DeadDefElimProps
public import Strata.DL.Imperative.BigStep.Adequacy
public import Strata.Languages.Core.StmtExtendCallBridgeProps
public import Strata.Transform.CoreTransformProps
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import Strata.DL.Lambda.LExprCtorsInProps
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Imperative.CmdSemantics
import Strata.Languages.Core.ProgramProps
import all Strata.Transform.CoreTransform
import all Strata.Languages.Core.Program

/-! # Moving models and evaluation between runtime factories

The phases of the default `--vcgen wp` pipeline read a procedure's runs over the runtime factory
of the declarations before it, so a phase that changes the functions a program declares, or the
state's factory, moves models and evaluation from one factory to another. This file gathers the
ways to do so.

- **Rewritten definitions.** A factory `G` whose functions are those of `F`, one by one, with the
  same name, signature, evaluator and constructor flag, and definitions that hold wherever `F`'s
  do (`LFunc.Reframes`; for instance only the preconditions differ), has every model of `F`
  (`Interp.reframe`), and a runtime factory over `F` carried to `G` evaluates every expression
  as it does (`ModeledFactory.reframe`, `eval_reframe`). Runs of call-free lists carry over to a
  factory that evaluates as another (`Imperative.BigStep.SameEval`, `brun_sameEval`,
  `breach_sameEval`, `swap_overapproximatesTraces`). Neither a model (`Interp`) nor evaluation
  reads a function's preconditions or measure.
- **Smaller factories.** A model of `F` is one of a part `G` of it closed under the constructors
  of its datatype sorts (`FactoryRestricts`, `Interp.restrictPart`, `ModeledFactory.restrictPart`,
  `Factory.agreeing`), and a model of a factory extending `F` with no new constructor of its
  datatypes is one of `F` (`FactoryExtends`, `Interp.restrictTo`, `runtimeFactoryOf_extends`).
- **Agreement on the operators an expression mentions.** Factories that give the same function
  to every name a set admits resolve alike the calls whose operators the set admits
  (`Factory.AgreeOn`, `Factory.callOfLFunc_congr`).
- **Phases that keep the state's factory.** A property of the generator state and the factory
  that every step of a pass keeps holds after the pass (`KeepsGF`), and a rewrite of procedure
  bodies keeps the runtime factory and the axioms before every procedure (`eraseBody`,
  `runtimeFactoryOf_eq_of_eraseBody`, `axiomsBefore_eq_of_eraseBody`).

Key definitions: `LFunc.Reframes`, `Interp.reframe`, `ModeledFactory.reframe`, `SameEval`,
`FactoryReframes`, `FactoryRestricts`, `Interp.restrictPart`, `Factory.agreeing`, `FactoryExtends`,
`Interp.restrictTo`, `Factory.AgreeOn`, `KeepsGF`, `eraseBody`.

Key theorems: `eval_reframe`, `sameEval_reframe`, `brun_sameEval`, `breach_sameEval`,
`swap_overapproximatesTraces`, `runtimeFactoryOf_extends`, `Factory.callOfLFunc_congr`,
`runtimeFactoryOf_eq_of_eraseBody`, `axiomsBefore_eq_of_eraseBody`. -/

public section

/-! ## Rewritten preconditions and lemma lists -/

namespace Lambda

variable {T : LExprParams} [DecidableEq T.IDMeta]

/-- **`g` is `f` with other preconditions and another list of lemmas**: neither a model nor
    evaluation reads them. -/
@[expose] def LFunc.Strips (f g : LFunc T) : Prop :=
  ∃ pc ls, g = { f with preconditions := pc, lemmas := ls }

omit [DecidableEq T.IDMeta] in
/-- Rewriting preconditions and lemma lists keeps a function's name. -/
theorem LFunc.Strips.name {f g : LFunc T} (h : f.Strips g) : g.name.name = f.name.name := by
  obtain ⟨_, _, rfl⟩ := h
  rfl

omit [DecidableEq T.IDMeta] in
/-- Every function is its own rewrite. -/
theorem LFunc.Strips.refl (f : LFunc T) : f.Strips f := ⟨f.preconditions, f.lemmas, rfl⟩

/-- The definition of a function holds of its rewrite wherever it holds. -/
theorem LFunc.Strips.defHolds {f g : LFunc T} (h : f.Strips g) {F : Factory T}
    {tc : TyConstrInterp} {op : OpInterp tc} (hd : f.DefHolds F tc op) : g.DefHolds F tc op := by
  obtain ⟨_, _, rfl⟩ := h
  exact hd

section Strip

variable {F G : Factory T} (h : List.Rel₂ LFunc.Strips F.toArray.toList G.toArray.toList)
include h

omit [DecidableEq T.IDMeta] in
/-- A function of the first of two lists related one by one is related to one of the second. -/
private theorem strips_mem_left {f : LFunc T} (hf : f ∈ F.toArray) :
    ∃ g ∈ G.toArray, f.Strips g := by
  have key : ∀ {l l' : List (LFunc T)}, List.Rel₂ LFunc.Strips l l' → f ∈ l →
      ∃ g ∈ l', f.Strips g := by
    intro l l' hr
    induction hr with
    | nil => nofun
    | cons hab _ ih =>
      intro hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨_, List.mem_cons_self, hab⟩
      · exact (ih hm).elim fun g ⟨hg, hr⟩ => ⟨g, List.mem_cons_of_mem _ hg, hr⟩
  exact (key h (Array.mem_toList_iff.mpr hf)).elim fun g ⟨hg, hr⟩ =>
    ⟨g, Array.mem_toList_iff.mp hg, hr⟩

omit [DecidableEq T.IDMeta] in
/-- A function of the second of two lists related one by one is related to one of the first. -/
private theorem strips_mem_right {g : LFunc T} (hg : g ∈ G.toArray) :
    ∃ f ∈ F.toArray, f.Strips g := by
  exact (Factory.forall₂_mem_right h (Array.mem_toList_iff.mpr hg)).elim fun f ⟨hf, hr⟩ =>
    ⟨f, Array.mem_toList_iff.mp hf, hr⟩

omit [DecidableEq T.IDMeta] in
/-- A ground constructor of the second of two factories with functions related one by one is one
    of the first. -/
private theorem strips_isGroundConstr (n : String) (as : List LSort) (s : LSort)
    (hG : G.isGroundConstr n as s = true) : F.isGroundConstr n as s = true := by
  simp only [Factory.isGroundConstr] at hG ⊢
  cases hg : G[n]? with
  | none => simp [hg] at hG
  | some g =>
    obtain ⟨f, hf, _, _, rfl⟩ := Factory.getElem?_of_forall₂ (fun _ _ r => r.name) h hg
    simpa [hf, hg] using hG

omit [DecidableEq T.IDMeta] in
/-- Factories with functions related one by one have the same datatype sorts. -/
private theorem strips_isDatatypeSort_iff (s : LSort) :
    G.IsDatatypeSort s ↔ F.IsDatatypeSort s := by
  constructor
  · rintro ⟨g, hg, hc, vt, hs⟩
    obtain ⟨f, hf, _, _, rfl⟩ := strips_mem_right h hg
    exact ⟨f, hf, hc, vt, hs⟩
  · rintro ⟨f, hf, hc, vt, hs⟩
    obtain ⟨_, hg, _, _, rfl⟩ := strips_mem_left h hf
    exact ⟨_, hg, hc, vt, hs⟩

/-- **A model of `F` is a model of `G`**, when the functions of `G` are those of `F` with other
    preconditions and lemma lists (`LFunc.Strips`), one by one: the same interpretations of type
    constructors and operators. -/
@[expose] noncomputable def Interp.strip (I : Interp F) : Interp G where
  tcInterp := I.tcInterp
  opInterp := I.opInterp
  allInhabited := I.allInhabited
  interpConsistent := by
    refine ⟨fun n hn b hb => ?_, fun n hn ce hc => ?_⟩
    · obtain ⟨f, hf, hr⟩ := Factory.getElem?_of_forall₂ (fun _ _ r => r.name) h
        (Factory.getElem?_of_mem hn)
      exact (hr.defHolds (I.defHolds hf)).1 b hb
    · obtain ⟨f, hf, hr⟩ := Factory.getElem?_of_forall₂ (fun _ _ r => r.name) h
        (Factory.getElem?_of_mem hn)
      exact LFunc.InterpConsistentEval.mono (F := F)
        (fun _ he => LExpr.ctorsIn_mono (strips_isGroundConstr h) he)
        ((hr.defHolds (I.defHolds hf)).2.1 ce hc)
  axiomsSatisfied := by
    intro n hn ax hax
    obtain ⟨f, hf, hr⟩ := Factory.getElem?_of_forall₂ (fun _ _ r => r.name) h
      (Factory.getElem?_of_mem hn)
    exact (hr.defHolds (I.defHolds hf)).2.2 ax hax
  constrConsistent := by
    have hC := I.constrConsistent
    refine ⟨fun g1 g2 h1 h2 c1 c2 hne => ?_, fun g hg hc => ?_, fun P hP s v hs => ?_⟩
    · obtain ⟨f1, hf1, _, _, rfl⟩ := strips_mem_right h h1
      obtain ⟨f2, hf2, _, _, rfl⟩ := strips_mem_right h h2
      exact hC.constr_disjoint f1 f2 hf1 hf2 c1 c2 hne
    · obtain ⟨f, hf, _, _, rfl⟩ := strips_mem_right h hg
      exact hC.constr_injective f hf hc
    · refine hC.constr_induction (fun s v => G.IsDatatypeSort s → P s v)
        (fun f hf hc vt args ha _ => ?_) s v ((strips_isDatatypeSort_iff h s).1 hs) hs
      obtain ⟨_, hg, _, _, rfl⟩ := strips_mem_left h hf
      exact hP _ hg hc vt args
        (ha.imp fun _ _ hx hG => hx ((strips_isDatatypeSort_iff h _).1 hG) hG)

end Strip

/-- **A runtime factory carried to a factory with rewritten preconditions and lemma lists**
    (`Interp.strip`), with the same sorts of residual type variables. -/
@[expose] noncomputable def ModeledFactory.strip (M : ModeledFactory T) {G : Factory T}
    (h : List.Rel₂ LFunc.Strips M.factory.toArray.toList G.toArray.toList) :
    ModeledFactory T :=
  ⟨G, M.model.strip h, M.tyVarVal⟩

end Lambda

namespace Core

open Lambda Imperative

/-- A model of the factory of `M` and the functions of `G`, related function by function by a
    rewrite of their preconditions and lemma lists. -/
abbrev FactoryStrips (M : Lambda.ModeledFactory CoreLParams) (G : Lambda.Factory CoreLParams) :
    Prop :=
  List.Rel₂ (LFunc.Strips (T := CoreLParams)) M.factory.toArray.toList G.toArray.toList

/-- **A carried runtime factory evaluates every expression as the original.** -/
theorem eval_strip (M : Lambda.ModeledFactory CoreLParams) {G : Lambda.Factory CoreLParams}
    (h : FactoryStrips M G) (σ : SemanticStore Expression) (e : Expression.Expr) :
    Expression.eval (M.strip h) σ e = Expression.eval M σ e := (rfl)

/-- **A carried runtime factory evaluates as the original** (`Imperative.BigStep.SameEval`). -/
theorem sameEval_strip (M : Lambda.ModeledFactory CoreLParams) {G : Lambda.Factory CoreLParams}
    (h : FactoryStrips M G) :
    Imperative.BigStep.SameEval (P := Expression) M (M.strip h) :=
  ⟨eval_strip M h, rfl, rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- **The well-formedness of evaluation carries to a carried runtime factory.** -/
theorem wellFormedSemanticEval_strip {M : Lambda.ModeledFactory CoreLParams}
    {G : Lambda.Factory CoreLParams} (h : FactoryStrips M G)
    (hw : WellFormedSemanticEval (P := Expression) M) :
    WellFormedSemanticEval (P := Expression) (M.strip h) :=
  ⟨⟨hw.var, ⟨hw.val.1, hw.val.2, hw.val.3⟩, hw.exprCongr, hw.rename⟩, hw.bool, ⟨hw.int.1⟩,
    hw.mono⟩

end Core


/-! ## Agreement on the operators an expression mentions

The spine lemmas `getLFuncCall_go_ops` and `getLFuncCall_go_args_ops` are public because they are
reused beyond this file. -/

namespace Lambda

variable {T : LExprParams}

/-- **`F` and `G` agree on the names `R` admits**: each such name names the same function, or
    none, in both. -/
@[expose] def Factory.AgreeOn (R : String → Prop) (F G : @Factory T) : Prop :=
  ∀ n, R n → F[n]? = G[n]?

/-- The head of an application spine is one of its subterms, so its operators are among the
    spine's. -/
theorem getLFuncCall_go_ops (e : LExpr T.mono) (acc : List (LExpr T.mono)) :
    ∀ o ∈ LExpr.getOps (getLFuncCall.go e acc).1, o ∈ LExpr.getOps e := by
  fun_induction getLFuncCall.go e acc with
  | case1 m e' a1 m' a2 acc ih =>
    intro o ho
    have h := ih o ho
    simp only [LExpr.getOps, List.mem_append] at h ⊢
    exact .inl (.inl h)
  | case2 => intro o ho; simp_all [LExpr.getOps]
  | case3 => intro o ho; exact ho

/-- The arguments of an application spine are among its subterms and the accumulated ones, so
    their operators are among theirs. -/
theorem getLFuncCall_go_args_ops (e : LExpr T.mono) (acc : List (LExpr T.mono)) :
    ∀ a ∈ (getLFuncCall.go e acc).2, ∀ o ∈ LExpr.getOps a,
      o ∈ LExpr.getOps e ∨ ∃ b ∈ acc, o ∈ LExpr.getOps b := by
  fun_induction getLFuncCall.go e acc with
  | case1 m e' a1 m' a2 acc ih =>
    intro a ha o ho
    rcases ih a ha o ho with h | ⟨b, hb, hob⟩
    · exact .inl (by simp only [LExpr.getOps, List.mem_append]; exact .inl (.inl h))
    · simp only [List.cons_append, List.nil_append, List.mem_cons] at hb
      rcases hb with rfl | rfl | hb
      · exact .inl (by simp only [LExpr.getOps, List.mem_append]; exact .inl (.inr hob))
      · exact .inl (by simp only [LExpr.getOps, List.mem_append]; exact .inr hob)
      · exact .inr ⟨b, hb, hob⟩
  | case2 m m' fn ty a1 acc =>
    intro a ha o ho
    simp only [List.cons_append, List.nil_append, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact .inl (by simp only [LExpr.getOps, List.mem_append]; exact .inr ho)
    · exact .inr ⟨a, ha, ho⟩
  | case3 e acc => intro a ha o ho; exact .inr ⟨a, ha, ho⟩

/-- The arguments of a call have their operators among the call's. -/
private theorem Factory.callOfLFunc_args_ops {F : @Factory T} {e : LExpr T.mono} {b : Bool}
    {op : LExpr T.mono} {args : List (LExpr T.mono)} {f : LFunc T}
    (hc : F.callOfLFunc e b = some (op, args, f)) :
    ∀ a ∈ args, ∀ o ∈ LExpr.getOps a, o ∈ LExpr.getOps e := by
  have hg := getLFuncCall_go_args_ops e []
  unfold Factory.callOfLFunc getLFuncCall at hc
  rcases hgo : getLFuncCall.go e [] with ⟨hd, as⟩
  rw [hgo] at hc hg
  cases hd <;> simp only [reduceCtorEq] at hc
  split at hc
  · cases hc
  · split at hc
    · cases hc
      exact fun a ha o ho => (hg a ha o ho).resolve_right (by simp)
    · cases hc

/-- **A call is resolved alike by factories that agree on its operators.** -/
theorem Factory.callOfLFunc_congr {R : String → Prop} {F G : @Factory T} (h : F.AgreeOn R G)
    {e : LExpr T.mono} (he : e.OpsIn (fun o => R o.name)) (b : Bool) :
    F.callOfLFunc e b = G.callOfLFunc e b := by
  unfold Factory.callOfLFunc getLFuncCall
  have hops := getLFuncCall_go_ops e []
  rcases hg : getLFuncCall.go e [] with ⟨hd, args⟩
  rw [hg] at hops
  cases hd with
  | op m o ty =>
    simp only
    rw [h o.name (he o (hops o (by simp [LExpr.getOps])))]
  | _ => rfl

end Lambda

namespace Core.Specification.Analysis.WPPipeline

open Core Imperative Lambda

/-- `F'` finds every function `F` finds, under the same name. -/
@[expose] def FactoryExtends (F F' : Lambda.Factory CoreLParams) : Prop :=
  ∀ (n : String) (fn : LFunc CoreLParams), F[n]? = some fn → F'[n]? = some fn

/-- A function `F` stores, a factory extending `F` stores. -/
private theorem FactoryExtends.mem_toArray {F F' : Lambda.Factory CoreLParams}
    (h : FactoryExtends F F') {f : LFunc CoreLParams} (hf : f ∈ F.toArray) : f ∈ F'.toArray :=
  Lambda.Factory.getElem?_is_some_implies_mem
    (h _ _ (Lambda.Factory.getElem?_of_mem_toArray F f hf))

/-- A name `F` holds, a factory extending `F` holds, for the same function. -/
private theorem FactoryExtends.getElem {F F' : Lambda.Factory CoreLParams}
    (h : FactoryExtends F F') {n : String} (hn : n ∈ F) :
    ∃ hn' : n ∈ F', F'[n]'hn' = F[n]'hn :=
  have h' := h n _ (Lambda.Factory.getElem?_of_mem hn)
  ⟨Lambda.Factory.getElem?_some_implies_mem h', Lambda.Factory.getElem?_some_getElem h'⟩

/-- **A model of a factory extending `F` with no new constructor of its datatypes is a model of
    `F`**, with the same interpretation. -/
def Interp.restrictTo {F F' : Lambda.Factory CoreLParams} (hext : FactoryExtends F F')
    (hk : ConstrSortsKept F F') (I : Interp F') : Interp F where
  tcInterp := I.tcInterp
  opInterp := I.opInterp
  allInhabited := I.allInhabited
  interpConsistent := by
    refine ⟨fun n hn body hb => ?_, fun n hn ce hce => ?_⟩
    · obtain ⟨hn', he⟩ := hext.getElem hn
      have hc := I.interpConsistent.1 n hn' body (he ▸ hb)
      rwa [he] at hc
    · obtain ⟨hn', he⟩ := hext.getElem hn
      have hc := I.interpConsistent.2 n hn' ce (he ▸ hce)
      rw [he] at hc
      refine LFunc.InterpConsistentEval.mono (fun _ he' => LExpr.ctorsIn_mono ?_ he') hc
      intro m as s hm
      simp only [Lambda.Factory.isGroundConstr] at hm ⊢
      cases hg : F[m]? with
      | none => simp [hg] at hm
      | some g => simpa [hext m g hg, hg] using hm
  axiomsSatisfied := fun n hn => by
    obtain ⟨hn', he⟩ := hext.getElem hn
    have hc := I.axiomsSatisfied n hn'
    rwa [he] at hc
  constrConsistent := by
    have hc := I.constrConsistent
    refine ⟨fun f1 f2 h1 h2 =>
        hc.constr_disjoint f1 f2 (hext.mem_toArray h1) (hext.mem_toArray h2),
      fun f hf => hc.constr_injective f (hext.mem_toArray hf), fun P hstep s v hs => ?_⟩
    have hs' : F'.IsDatatypeSort s := by
      obtain ⟨f, hf, rest⟩ := hs
      exact ⟨f, hext.mem_toArray hf, rest⟩
    refine hc.constr_induction (fun s v => F.IsDatatypeSort s → P s v)
      (fun f hf hcon vt args hall hF => hstep f (hk f hf hcon vt hF) hcon vt args
        (HList.All.imp (fun s x hx hsF => hx ?_ hsF) hall)) s v hs' hs
    obtain ⟨g, hg, rest⟩ := hsF
    exact ⟨g, hext.mem_toArray hg, rest⟩

/-- The runtime factory of declarations over `F` extends `F`. -/
theorem runtimeFactoryOf_extends (F : Lambda.Factory CoreLParams) :
    ∀ ds : List Decl, FactoryExtends F (runtimeFactoryOf F ds) := by
  intro ds
  unfold runtimeFactoryOf
  induction ds generalizing F with
  | nil => exact fun _ _ h => h
  | cons d ds ih =>
    exact fun n fn h => ih _ n fn (Decl.addToRuntimeFactory_getElem?_of_some d h)


end Core.Specification.Analysis.WPPipeline

namespace Core.Specification.Analysis.WPPipeline.LoopElim

open Core Imperative Lambda

/-! ## Runs that keep a property of the generator and the factory -/

/-- Every run of `m`, successful or not, from a state whose generator state and factory satisfy
    `J` ends in one whose generator state and factory satisfy `J`. -/
@[expose] def KeepsGF (J : CoreGenState → Lambda.Factory CoreLParams → Prop) {α : Type}
    (m : Transform.CoreTransformM α) : Prop :=
  ∀ σ r σ', J σ.genState σ.factory → m σ = (r, σ') → J σ'.genState σ'.factory

variable {J : CoreGenState → Lambda.Factory CoreLParams → Prop}

/-- `pure` keeps every property. -/
theorem KeepsGF.pure {α : Type} (a : α) :
    KeepsGF J (Pure.pure a : Transform.CoreTransformM α) :=
  fun _ _ _ hJ h => by cases h; exact hJ

/-- `throw` keeps every property. -/
theorem KeepsGF.throw {α : Type} (e : Transform.Err) :
    KeepsGF J (MonadExcept.throw e : Transform.CoreTransformM α) :=
  fun _ _ _ hJ h => by cases h; exact hJ

/-- A change of the state that keeps its generator state and factory keeps every property. -/
theorem KeepsGF.modify {g : Transform.CoreTransformState → Transform.CoreTransformState}
    (hg : ∀ σ, (g σ).genState = σ.genState ∧ (g σ).factory = σ.factory) :
    KeepsGF J (modify g : Transform.CoreTransformM Unit) :=
  fun σ _ _ hJ h => by
    obtain rfl := (congrArg Prod.snd h).symm
    show J (g σ).genState (g σ).factory
    rw [(hg σ).1, (hg σ).2]
    exact hJ

/-- A sequence of runs that keep a property keeps it. -/
theorem KeepsGF.bind {α β : Type} {x : Transform.CoreTransformM α}
    {f : α → Transform.CoreTransformM β} (hx : KeepsGF J x) (hf : ∀ a, KeepsGF J (f a)) :
    KeepsGF J (x >>= f) := by
  intro σ r σ' hJ h
  rcases h₁ : x σ with ⟨_ | a, σ₁⟩
  · have hred : (x >>= f) σ = (Except.error ‹_›, σ₁) := by
      simp only [Bind.bind, ExceptT.bind, ExceptT.mk, StateT.bind, ExceptT.bindCont, h₁,
        Pure.pure, StateT.pure]
    rw [hred] at h
    cases h
    exact hx _ _ _ hJ h₁
  · have hred : (x >>= f) σ = f a σ₁ := by
      simp only [Bind.bind, ExceptT.bind, ExceptT.mk, StateT.bind, ExceptT.bindCont, h₁]
    rw [hred] at h
    exact hf a _ _ _ (hx _ _ _ hJ h₁) h

/-- A `for` loop over a list whose every step keeps a property keeps it. -/
theorem KeepsGF.forIn {α β : Type} {f : α → β → Transform.CoreTransformM (ForInStep β)}
    (hf : ∀ x b, KeepsGF J (f x b)) :
    ∀ (l : List α) (b : β), KeepsGF J (forIn l b f)
  | [], _ => (List.forIn_nil (m := Transform.CoreTransformM)).symm ▸ KeepsGF.pure _
  | x :: l, b => (List.forIn_cons f x l b).symm ▸ KeepsGF.bind (hf x b) fun
    | .done _ => KeepsGF.pure _
    | .yield c => KeepsGF.forIn hf l c

/-- Counting a statistic keeps every property. -/
theorem KeepsGF.incrementStat (key : String) (n : Nat) :
    KeepsGF J (Transform.incrementStat key n) :=
  KeepsGF.modify fun _ => ⟨rfl, rfl⟩

/-! ## Runs that keep the trust in the recorded prefixes -/

/-- Every run of `m`, successful or not, ends in a state that trusts the recorded prefixes of
    the program's names (`CoreTransformState.identPrefixesTrusted`) exactly when the state it
    starts from does. -/
@[expose] def KeepsTrust {α : Type} (m : Transform.CoreTransformM α) : Prop :=
  ∀ σ r σ', m σ = (r, σ') → σ'.identPrefixesTrusted = σ.identPrefixesTrusted

/-- A run of `x >>= f` keeps the trust in the recorded prefixes when `x` keeps it and `f` keeps
    it on every value `x` may return. -/
theorem KeepsTrust.bind_post {α β : Type} {x : Transform.CoreTransformM α}
    {f : α → Transform.CoreTransformM β} {Q : α → Prop} (hx : KeepsTrust x)
    (hQ : Transform.Post x Q) (hf : ∀ a, Q a → KeepsTrust (f a)) : KeepsTrust (x >>= f) := by
  intro σ r σ' h
  rcases h₁ : x σ with ⟨_ | a, σ₁⟩
  · have hred : (x >>= f) σ = (Except.error ‹_›, σ₁) := by
      simp only [Bind.bind, ExceptT.bind, ExceptT.mk, StateT.bind, ExceptT.bindCont, h₁,
        Pure.pure, StateT.pure]
    rw [hred] at h
    cases h
    exact hx _ _ _ h₁
  · have hred : (x >>= f) σ = f a σ₁ := by
      simp only [Bind.bind, ExceptT.bind, ExceptT.mk, StateT.bind, ExceptT.bindCont, h₁]
    rw [hred] at h
    exact (hf a (hQ _ _ _ h₁) _ _ _ h).trans (hx _ _ _ h₁)

/-- `pure` keeps the trust in the recorded prefixes. -/
theorem KeepsTrust.pure {α : Type} (a : α) :
    KeepsTrust (Pure.pure a : Transform.CoreTransformM α) :=
  fun _ _ _ h => by cases h; rfl

/-- `throw` keeps the trust in the recorded prefixes. -/
theorem KeepsTrust.throw {α : Type} (e : Transform.Err) :
    KeepsTrust (MonadExcept.throw e : Transform.CoreTransformM α) :=
  fun _ _ _ h => by cases h; rfl

/-- Reading the state keeps the trust in the recorded prefixes. -/
theorem KeepsTrust.get : KeepsTrust (MonadState.get : Transform.CoreTransformM _) :=
  fun _ _ _ h => by cases h; rfl

/-- A change of the state that keeps its trust in the recorded prefixes keeps it. -/
theorem KeepsTrust.modify {g : Transform.CoreTransformState → Transform.CoreTransformState}
    (hg : ∀ σ, (g σ).identPrefixesTrusted = σ.identPrefixesTrusted) :
    KeepsTrust (modify g : Transform.CoreTransformM Unit) :=
  fun σ _ _ h => by
    obtain rfl := (congrArg Prod.snd h).symm
    exact hg σ

/-- A sequence of runs that keep the trust in the recorded prefixes keeps it. -/
theorem KeepsTrust.bind {α β : Type} {x : Transform.CoreTransformM α}
    {f : α → Transform.CoreTransformM β} (hx : KeepsTrust x) (hf : ∀ a, KeepsTrust (f a)) :
    KeepsTrust (x >>= f) := by
  intro σ r σ' h
  rcases h₁ : x σ with ⟨_ | a, σ₁⟩
  · have hred : (x >>= f) σ = (Except.error ‹_›, σ₁) := by
      simp only [Bind.bind, ExceptT.bind, ExceptT.mk, StateT.bind, ExceptT.bindCont, h₁,
        Pure.pure, StateT.pure]
    rw [hred] at h
    cases h
    exact hx _ _ _ h₁
  · have hred : (x >>= f) σ = f a σ₁ := by
      simp only [Bind.bind, ExceptT.bind, ExceptT.mk, StateT.bind, ExceptT.bindCont, h₁]
    rw [hred] at h
    exact (hf a _ _ _ h).trans (hx _ _ _ h₁)

/-- A `for` loop over a list whose every step keeps the trust in the recorded prefixes keeps
    it. -/
theorem KeepsTrust.forIn {α β : Type} {f : α → β → Transform.CoreTransformM (ForInStep β)}
    (hf : ∀ x b, KeepsTrust (f x b)) :
    ∀ (l : List α) (b : β), KeepsTrust (forIn l b f)
  | [], _ => (List.forIn_nil (m := Transform.CoreTransformM)).symm ▸ KeepsTrust.pure _
  | x :: l, b => (List.forIn_cons f x l b).symm ▸ KeepsTrust.bind (hf x b) fun
    | .done _ => KeepsTrust.pure _
    | .yield c => KeepsTrust.forIn hf l c

/-- A fold over a list whose every step keeps the trust in the recorded prefixes keeps it. -/
theorem KeepsTrust.foldlM {α β : Type} {f : β → α → Transform.CoreTransformM β}
    (hf : ∀ b x, KeepsTrust (f b x)) :
    ∀ (l : List α) (b : β), KeepsTrust (l.foldlM f b)
  | [], _ => KeepsTrust.pure _
  | x :: l, b => KeepsTrust.bind (hf b x) fun c => KeepsTrust.foldlM hf l c

/-- **A `while` loop keeps the trust in the recorded prefixes** when every iteration keeps it
    and every iteration that continues makes the measure `μ` smaller. -/
theorem KeepsTrust.loop {β : Type} {f : Unit → β → Transform.CoreTransformM (ForInStep β)}
    (μ : β → Nat) (hf : ∀ b, KeepsTrust (f () b))
    (hd : ∀ b, Transform.Post (f () b) fun
      | .yield b' => μ b' < μ b
      | .done _ => True) :
    ∀ b, KeepsTrust (Lean.Loop.forIn Lean.Loop.mk b f) := by
  suffices h : ∀ n b, μ b < n → KeepsTrust (Lean.Loop.forIn Lean.Loop.mk b f) from
    fun b => h _ b (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro b h; omega
  | succ n ih =>
    intro b hlt
    rw [Lean.Loop.forIn_eq_of_monadTail]
    refine KeepsTrust.bind_post (hf b) (hd b) fun r hr => ?_
    cases r with
    | done b' => exact KeepsTrust.pure _
    | yield b' => exact ih b' (by simp only at hr; omega)

/-- Counting a statistic keeps the trust in the recorded prefixes. -/
theorem KeepsTrust.incrementStat (key : String) (n : Nat) :
    KeepsTrust (Transform.incrementStat key n) :=
  KeepsTrust.modify fun _ => rfl

/-- Setting the factory keeps the trust in the recorded prefixes. -/
theorem KeepsTrust.setFactory (F : Lambda.Factory CoreLParams) :
    KeepsTrust (Transform.setFactory F) :=
  KeepsTrust.modify fun _ => rfl

/-- Reading the factory keeps the trust in the recorded prefixes. -/
theorem KeepsTrust.getFactory : KeepsTrust Transform.getFactory :=
  fun _ _ _ h => by cases h; rfl

/-- Taking the factory out of the state keeps the trust in the recorded prefixes. -/
theorem KeepsTrust.takeFactory : KeepsTrust Transform.takeFactory :=
  fun _ _ _ h => by cases h; rfl

/-- Lifting a diagnostic result keeps the trust in the recorded prefixes. -/
theorem KeepsTrust.liftDiag {α : Type} (e : Except Strata.Message α) :
    KeepsTrust (Transform.liftDiag e) := by
  unfold Transform.liftDiag
  split
  · exact KeepsTrust.pure _
  · exact KeepsTrust.throw _

/-- Catching the errors of a run that keeps the trust in the recorded prefixes with a handler
    that keeps it keeps it. -/
theorem KeepsTrust.tryCatch {α : Type} {x : Transform.CoreTransformM α}
    {k : Transform.Err → Transform.CoreTransformM α} (hx : KeepsTrust x)
    (hk : ∀ e, KeepsTrust (k e)) : KeepsTrust (tryCatch x k) := by
  intro σ r σ' h
  rcases h₁ : x σ with ⟨_ | a, σ₁⟩
  · have hred : (MonadExcept.tryCatch x k) σ = k ‹_› σ₁ := by
      simp only [MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch,
        ExceptT.mk, Bind.bind, StateT.bind, h₁]
    rw [hred] at h
    exact (hk _ _ _ _ h).trans (hx _ _ _ h₁)
  · have hred : (MonadExcept.tryCatch x k) σ = (Except.ok a, σ₁) := by
      simp only [MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch,
        ExceptT.mk, Bind.bind, StateT.bind, h₁, Pure.pure, StateT.pure]
    rw [hred] at h
    cases h
    exact hx _ _ _ h₁

/-- Running a pass that keeps the trust in the recorded prefixes, whichever way it is told the
    claimed prefixes are, keeps it when its output's prefixes are recorded
    (`withClaimedPrefixes`): it reads the trust and may only add a warning. -/
theorem KeepsTrust.withClaimedPrefixes {pass : String} {pfxs : List String} {p : Program}
    {t : Bool → Transform.CoreTransformM (Bool × Program)}
    {recorded : Bool → Program → List String} (ht : ∀ b, KeepsTrust (t b)) :
    KeepsTrust (Transform.withClaimedPrefixes pass pfxs p t recorded) := by
  unfold Transform.withClaimedPrefixes
  repeat (first
    | exact KeepsTrust.pure _
    | exact KeepsTrust.get
    | exact KeepsTrust.modify fun _ => rfl
    | exact ht _
    | (refine KeepsTrust.bind ?_ fun _ => ?_)
    | split)

/-- Recording the prefixes of a pass's output keeps the trust in the recorded prefixes when the
    pass does. -/
theorem KeepsTrust.recordIdentPrefixes {pfxs : List String} {p : Program}
    {t : Transform.CoreTransformM (Bool × Program)} (ht : KeepsTrust t) :
    KeepsTrust (Transform.recordIdentPrefixes pfxs p t) :=
  KeepsTrust.bind ht fun ⟨_, _⟩ => KeepsTrust.pure _

/-- Every run of `m`, successful or not, from a state whose trust in the recorded prefixes is `b`
    ends in one whose trust is `b`. -/
@[expose] def KeepsTrustAt (b : Bool) {α : Type} (m : Transform.CoreTransformM α) : Prop :=
  ∀ σ r σ', σ.identPrefixesTrusted = b → m σ = (r, σ') → σ'.identPrefixesTrusted = b

/-- A computation that keeps the trust in the recorded prefixes keeps each value of it. -/
theorem KeepsTrustAt.of {b : Bool} {α : Type} {m : Transform.CoreTransformM α}
    (h : KeepsTrust m) : KeepsTrustAt b m :=
  fun σ r σ' hb he => (h σ r σ' he).trans hb

/-- A computation that keeps each value of the trust in the recorded prefixes keeps the
    trust. -/
theorem KeepsTrust.ofAt {α : Type} {m : Transform.CoreTransformM α}
    (h : ∀ b, KeepsTrustAt b m) : KeepsTrust m :=
  fun σ r σ' he => h _ σ r σ' rfl he

/-- A sequence of runs that keep a value of the trust in the recorded prefixes keeps it. -/
theorem KeepsTrustAt.bind {b : Bool} {α β : Type} {x : Transform.CoreTransformM α}
    {f : α → Transform.CoreTransformM β} (hx : KeepsTrustAt b x)
    (hf : ∀ a, KeepsTrustAt b (f a)) : KeepsTrustAt b (x >>= f) := by
  intro σ r σ' hb h
  rcases h₁ : x σ with ⟨_ | a, σ₁⟩
  · have hred : (x >>= f) σ = (Except.error ‹_›, σ₁) := by
      simp only [Bind.bind, ExceptT.bind, ExceptT.mk, StateT.bind, ExceptT.bindCont, h₁,
        Pure.pure, StateT.pure]
    rw [hred] at h
    cases h
    exact hx _ _ _ hb h₁
  · have hred : (x >>= f) σ = f a σ₁ := by
      simp only [Bind.bind, ExceptT.bind, ExceptT.mk, StateT.bind, ExceptT.bindCont, h₁]
    rw [hred] at h
    exact hf a _ _ _ (hx _ _ _ hb h₁) h

/-- Reading the state, followed by computations that keep a value of the trust in the recorded
    prefixes from a state read with that value, keeps it. -/
theorem keepsTrustAt_get_bind {b : Bool} {β : Type}
    {f : Transform.CoreTransformState → Transform.CoreTransformM β}
    (hf : ∀ σ, σ.identPrefixesTrusted = b → KeepsTrustAt b (f σ)) :
    KeepsTrustAt b (get >>= f : Transform.CoreTransformM β) :=
  fun σ _ _ h hr => hf σ h _ _ _ h hr

/-- A computation returning the state unchanged, followed by computations that keep a value of
    the trust in the recorded prefixes from a state read with that value, keeps it. -/
theorem keepsTrustAt_read_bind {b : Bool} {β : Type}
    {x : Transform.CoreTransformM Transform.CoreTransformState}
    {f : Transform.CoreTransformState → Transform.CoreTransformM β}
    (hx : ∀ σ, x σ = (.ok σ, σ))
    (hf : ∀ σ, σ.identPrefixesTrusted = b → KeepsTrustAt b (f σ)) :
    KeepsTrustAt b (x >>= f) := fun σ r σ' h hr => by
  have hred : (x >>= f) σ = f σ σ := by
    simp only [Bind.bind, ExceptT.bind, ExceptT.mk, StateT.bind, ExceptT.bindCont, hx]
  rw [hred] at hr
  exact hf σ h σ r σ' h hr

/-- Setting a state with a value of the trust in the recorded prefixes keeps that value. -/
theorem keepsTrustAt_set {b : Bool} {σ₀ : Transform.CoreTransformState}
    (h : σ₀.identPrefixesTrusted = b) :
    KeepsTrustAt b (set σ₀ : Transform.CoreTransformM PUnit) := fun _ _ _ _ hr => by
  obtain rfl := (congrArg Prod.snd hr).symm
  exact h

/-- **A run of a phase whose transformation keeps the trust in the recorded prefixes ends in a
    state that trusts them exactly when the state it starts from does.** -/
theorem KeepsTrust.runs {phase : PipelinePhase} {s s' : Transform.CoreTransformState}
    {p p' : Program} (hK : ∀ p, KeepsTrust (phase.transform p)) (h : phase.Runs s p s' p') :
    s'.identPrefixesTrusted = s.identPrefixesTrusted :=
  hK p s _ s' h.choose_spec


/-! ## Declarations a rewrite of procedure bodies keeps -/

/-- A declaration with the body of a procedure forgotten: what a rewrite of procedure bodies
    keeps of it. -/
@[expose] def eraseBody : Decl → Decl
  | .proc q md => .proc { q with body := .abstract } md
  | d => d

/-- Forgetting procedure bodies keeps the functions a declaration adds to a runtime factory. -/
theorem runtimeFactoryOf_map_eraseBody (base : Lambda.Factory CoreLParams) (ds : List Decl) :
    runtimeFactoryOf base (ds.map eraseBody) = runtimeFactoryOf base ds := by
  simp only [runtimeFactoryOf, List.foldl_map]
  congr
  funext F d
  cases d <;> rfl

/-- Forgetting procedure bodies keeps the declarations before a procedure. -/
theorem declsBeforeProcedure_map_eraseBody (p : Program) (n : String) :
    (p.declsBeforeProcedure n).map eraseBody =
      (p.decls.map eraseBody).takeWhile fun d => match d with
        | .proc proc _ => proc.header.name.name != n
        | _ => true := by
  rw [List.takeWhile_map, Program.declsBeforeProcedure]
  congr 2
  funext d
  cases d <;> rfl

/-- Forgetting procedure bodies keeps the axioms and `distinct` declarations an entry
    environment assumes. -/
theorem axiomsBefore_eq_of_eraseBody {p p' : Program}
    (h : p.decls.map eraseBody = p'.decls.map eraseBody) (n : String)
    (ρ : Imperative.Env Expression) :
    Core.Specification.AxiomsBeforeProcedureDecl n p ρ =
      Core.Specification.AxiomsBeforeProcedureDecl n p' ρ := by
  have hb := (declsBeforeProcedure_map_eraseBody p n).trans
    (h ▸ (declsBeforeProcedure_map_eraseBody p' n).symm)
  have he : ∀ q : Program, Core.Specification.AxiomsBeforeProcedureDecl n q ρ =
      ((q.declsBeforeProcedure n).map eraseBody).foldr (fun d acc => match d with
        | .ax a _ => Expression.eval ρ.factory ρ.store a.e = some (HasBool.ttVal ρ.factory) ∧ acc
        | .distinct _ es _ => List.Pairwise (fun e₁ e₂ =>
            Expression.eval ρ.factory ρ.store e₁ ≠ Expression.eval ρ.factory ρ.store e₂) es ∧ acc
        | _ => acc) True := fun q => by
    rw [List.foldr_map, Core.Specification.AxiomsBeforeProcedureDecl]
    congr
    funext d acc
    cases d <;> rfl
  rw [he, he, hb]

/-- Forgetting procedure bodies keeps the runtime factory before a procedure. -/
theorem runtimeFactoryOf_eq_of_eraseBody {p p' : Program}
    (h : p.decls.map eraseBody = p'.decls.map eraseBody) (base : Lambda.Factory CoreLParams)
    (n : String) :
    runtimeFactoryOf base (p.declsBeforeProcedure n) =
      runtimeFactoryOf base (p'.declsBeforeProcedure n) := by
  rw [← runtimeFactoryOf_map_eraseBody, declsBeforeProcedure_map_eraseBody, h,
    ← declsBeforeProcedure_map_eraseBody, runtimeFactoryOf_map_eraseBody]

end Core.Specification.Analysis.WPPipeline.LoopElim

end -- public section
