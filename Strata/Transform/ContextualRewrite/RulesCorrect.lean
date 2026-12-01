/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.ContextualRewrite.RulesCorrect.Boolean
public import Strata.Transform.ContextualRewrite.RulesCorrect.Integers
public import Strata.Transform.ContextualRewrite.RulesCorrect.MapsSeqs
public import Strata.Transform.ContextualRewrite.RulesCorrect.Datatypes
public import Strata.Transform.ContextualRewrite.RulesCorrect.DatatypeTables
public import Strata.Transform.ContextualRewrite.RulesCorrect.Evaluation
import Strata.Transform.ContextualRewrite.RulesCorrect.Connectives
import all Strata.Transform.ContextualRewrite.Engine
import all Strata.Transform.ContextualRewrite.Rules
import all Strata.Languages.Core.CoreOp

/-! # The engine's environment for a function table is sound

The environment `Env.ofFactory F dts` is sound (`Env.Sound`) in every model of `F`
(`ModelOf`) when `F` keeps Core's connectives and integer operations (`BuiltinsKept`) and its
datatype functions are the generated ones (`DatatypeFuncs`) (`Env.ofFactory_sound`):

* each theory's model condition follows from the model's consistency with `F` and from these
  facts (`Theories.ofFactory_model`);
* each rule of each theory is sound for its theory's condition (`allRules_sound`), so the
  environment's rules are;
* the environment is enabled only when `F` has the operators the rules build, with Core's
  signatures (`buildsOk`), so they have their meaning (`builders_of_buildsOk`). -/

namespace Core.ContextualRewrite

open Lambda Imperative

public section

/-! ## The environment's parts -/

/-- Equal by `==`, an optional integer operation kind is equal. -/
private theorem optNumericOpKind_eq_of_beq {a b : Option NumericOpKind} (h : (a == b) = true) :
    a = b := by
  rcases a with _ | a <;> rcases b with _ | b <;> try rfl
  all_goals (try cases a) <;> (try cases b) <;> first | rfl | exact absurd h (by decide)

/-- An operator `opConsistent` accepts is annotated consistently with the table. -/
private theorem opsR_of_opConsistent {F : Lambda.Factory CoreLParams} {e : Expression.Expr}
    (h : opConsistent F e = true) : OpsConsistentR F e := by
  unfold opConsistent at h
  split at h
  · split at h
    · rename_i fn hfn
      split at h
      · exact .op_in hfn (beq_iff_eq.mp h)
      · cases h
    · cases h
  · cases h

/-- What `buildsOk` checks: the connectives and addition the rules build are recognized with
    their kinds, and annotated consistently with the table. -/
private theorem buildsOk_parts {F : Lambda.Factory CoreLParams} {th : Theories}
    (h : buildsOk F th = true) :
    (th.bool.connectives.get? "Bool.Not" = some .Not ∧
      th.bool.connectives.get? "Bool.And" = some .And ∧
      th.bool.connectives.get? "Bool.Or" = some .Or ∧
      th.bool.connectives.get? "Bool.Implies" = some .Implies ∧
      th.ints.ops.get? "Int.Add" = some .Add) ∧
    OpsConsistentR F boolNotOp ∧ OpsConsistentR F boolAndOp ∧ OpsConsistentR F boolOrOp ∧
      OpsConsistentR F boolImpliesOp ∧ OpsConsistentR F intAddOp := by
  simp only [buildsOk, Bool.and_eq_true, List.all_cons, List.all_nil] at h
  obtain ⟨⟨⟨⟨⟨hn, ha⟩, ho⟩, hi⟩, hadd⟩, h1, h2, h3, h4, h5, -⟩ := h
  exact ⟨⟨optBoolOpKind_eq_of_beq hn, optBoolOpKind_eq_of_beq ha, optBoolOpKind_eq_of_beq ho,
      optBoolOpKind_eq_of_beq hi, optNumericOpKind_eq_of_beq hadd⟩,
    opsR_of_opConsistent h1, opsR_of_opConsistent h2, opsR_of_opConsistent h3,
    opsR_of_opConsistent h4, opsR_of_opConsistent h5⟩

/-- The rules `Env.build` indexes by an operator are among the rules it is built with. -/
private theorem byOp_mem {σ : Type} {F : Lambda.Factory CoreLParams}
    {cs : Std.HashMap String BoolOpKind} {th : σ} {rules : List (CondRule σ)} {en : Bool} :
    ∀ (n : String) (l : List (CondRule σ)), (Env.build F cs th rules en).byOp[n]? = some l →
      ∀ r ∈ l, r ∈ rules := by
  unfold Env.build
  dsimp only
  rw [← Array.foldl_toList]
  refine foldl_invariant (fun m : Std.HashMap String (List (CondRule σ)) =>
      ∀ (n : String) (l : List (CondRule σ)), m[n]? = some l → ∀ r ∈ l, r ∈ rules) ?_ ?_
  · intro n l h; simp at h
  · intro m f _ hm n l h
    split at h
    · exact hm n l h
    · rw [Std.HashMap.getElem?_insert] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        exact fun r hr => (List.mem_filter.mp hr).1
      · exact hm n l h

/-- The rules `Env.build` gives a term are among the rules it is built with. -/
private theorem rulesFor_mem {σ : Type} {F : Lambda.Factory CoreLParams}
    {cs : Std.HashMap String BoolOpKind} {th : σ} {rules : List (CondRule σ)} {en : Bool}
    {e : Expression.Expr} {r : CondRule σ} (hr : r ∈ (Env.build F cs th rules en).rulesFor e) :
    r ∈ rules := by
  unfold Env.rulesFor at hr
  split at hr
  · rename_i n _
    rw [Std.HashMap.getD_eq_getD_getElem?] at hr
    cases hget : (Env.build F cs th rules en).byOp[n]? with
    | none => simp [hget] at hr
    | some l =>
      rw [hget, Option.getD_some] at hr
      exact byOp_mem n l hget r hr
  · exact (List.mem_filter.mp hr).1
  · exact (List.mem_filter.mp hr).1
  · exact (List.mem_filter.mp hr).1
  · simp at hr

/-- A rule over `τ` read through `f` is sound for any condition that makes `f`'s result satisfy
    the rule's condition. -/
private theorem CondRule.Sound.lift {σ τ : Type} {F : Lambda.Factory CoreLParams}
    {Model : τ → (tc : TyConstrInterp) → OpInterp tc → Prop}
    {Model' : σ → (tc : TyConstrInterp) → OpInterp tc → Prop} {r : CondRule τ}
    (h : CondRule.Sound F Model r) (f : σ → τ)
    (hM : ∀ s tc op, Model' s tc op → Model (f s) tc op) :
    CondRule.Sound F Model' (r.lift f) :=
  fun s tc op hs e rhs hs' happ => h (f s) tc op (hM s tc op hs) e rhs hs' happ

/-- **Every rule of every theory is sound** wherever the theories' model condition holds. -/
theorem allRules_sound (F : Lambda.Factory CoreLParams) :
    ∀ r ∈ allRules, CondRule.Sound F (Theories.Model F) r := by
  intro r hr
  simp only [allRules, List.mem_append, List.mem_map] at hr
  rcases hr with ((((((⟨r', hr', rfl⟩ | ⟨r', hr', rfl⟩) | ⟨r', hr', rfl⟩) | ⟨r', hr', rfl⟩) |
    ⟨r', hr', rfl⟩) | ⟨r', hr', rfl⟩) | ⟨r', hr', rfl⟩)
  · exact (booleanRules_sound F r' hr').lift _ fun _ _ _ hm => ⟨hm.bool, hm.builders⟩
  · exact (equalityRules_sound F r' hr').lift _ fun _ _ _ _ => trivial
  · exact (datatypeRules_sound F r' hr').lift _ fun _ _ _ hm => ⟨hm.dt, hm.builders⟩
  · exact (mapRules_sound F r' hr').lift _ fun _ _ _ hm => ⟨hm.maps, hm.builders⟩
  · exact (sequenceRules_sound F r' hr').lift _ fun _ _ _ hm => ⟨hm.seqs, hm.builders⟩
  · exact (integerRules_sound F r' hr').lift _ fun _ _ _ hm => ⟨hm.ints, hm.builders⟩
  · exact (evaluationRules_sound F r' hr').lift _ fun _ _ _ hm => hm.eval

/-- When the function table has the operators the rules build, with Core's signatures, and
    the connectives and integer operations have their meaning, so do the operators the rules
    build. -/
theorem builders_of_buildsOk {F : Lambda.Factory CoreLParams} {th : Theories}
    {tc : TyConstrInterp} {op : OpInterp tc} (hb : th.bool.Model F tc op)
    (hi : th.ints.Model F tc op) (h : buildsOk F th = true) : Builders F tc op := by
  obtain ⟨⟨hn, ha, ho, hm, hadd⟩, hops⟩ := buildsOk_parts h
  exact ⟨hops, hb.not _ hn, hb.and _ ha, hb.or _ ho, hb.implies _ hm, hi.add _ hadd⟩

/-- **The theories' model condition holds** in every model of a table that keeps Core's
    connectives and integer operations and whose datatype functions are the generated ones,
    when the table has the operators the rules build. -/
theorem Theories.ofFactory_model {F : Lambda.Factory CoreLParams} {M : Expression.Factory}
    (hM : ModelOf F M) (hk : BuiltinsKept F) {blocks : List (List (LDatatype Unit))}
    (hD : DatatypeFuncs F blocks)
    (hb : buildsOk F (Theories.ofFactory F blocks.flatten) = true) :
    (Theories.ofFactory F blocks.flatten).Model F M.model.tcInterp M.model.opInterp := by
  letI := M.model.allInhabited
  obtain ⟨hI, hC, hA⟩ := hM
  have hbool : (BoolEnv.ofFactory F).Model F M.model.tcInterp M.model.opInterp :=
    BoolEnv.ofFactory_model hI hk
  have hint : (IntEnv.ofFactory F (BoolEnv.ofFactory F)).Model F M.model.tcInterp
      M.model.opInterp :=
    IntEnv.ofFactory_model hI hk hbool
  have hB : Builders F M.model.tcInterp M.model.opInterp := builders_of_buildsOk hbool hint hb
  exact { bool := hbool, dt := DatatypeEnv.ofFactory_model hI hC hD,
          maps := MapEnv.ofFactory_model hA, seqs := SeqEnv.ofFactory_model hA hB.add,
          ints := hint, eval := EvalEnv.ofFactory_model hI, builders := hB }

/-- **The engine's environment for a function table is sound** in every model of the table
    that keeps Core's connectives and integer operations and whose datatype functions are the
    generated ones.

    `BuiltinsKept` and `DatatypeFuncs` are assumptions about how the table was built, not
    proved: their docstrings give the reasons they hold of a type-checked program's table and
    what a proof needs, which belongs in a change of its own. `DatatypeFuncs` relies on copy
    marks (`FuncAttr.monoCopyOf`) being unforgeable: `withoutCopyMarks` and
    `Core.Env.addFactoryFunc` drop the marks on the functions a program declares, and
    `Core.verifyPipeline` those on the functions its caller supplies. -/
theorem Env.ofFactory_sound {F : Lambda.Factory CoreLParams} {M : Expression.Factory}
    (hM : ModelOf F M) (hk : BuiltinsKept F) {blocks : List (List (LDatatype Unit))}
    (hD : DatatypeFuncs F blocks) :
    (Env.ofFactory F blocks.flatten).Sound M.model.tcInterp M.model.opInterp := by
  have hmodel := fun hen => Theories.ofFactory_model hM hk hD hen
  refine ⟨fun hen => (hmodel hen).bool, fun hen => ?_, fun hen e r hr rhs hs happ => ?_⟩
  · obtain ⟨⟨hn, -⟩, hops, -⟩ := buildsOk_parts hen
    exact ⟨hn, hops⟩
  · exact allRules_sound F r (rulesFor_mem hr) _ _ _ (hmodel hen) e rhs hs happ

end -- public section

end Core.ContextualRewrite
