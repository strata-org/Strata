/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness
public import Strata.Languages.Core.FactoryInterp
import all Strata.Languages.Core.FactoryInterp
import all Strata.Languages.Core.Factory
import all Strata.Languages.Core.AggregateTypesFactory
import all Strata.Languages.Core.FactoryWF
import Strata.Languages.Core.FactoryProps
import Strata.DL.Lambda.IntBoolFactoryProps
import Strata.DL.Lambda.ConcreteEvalSubstOpaqueProps
import Strata.Languages.Core.AggregateTypesFactoryProps
import Strata.DL.Lambda.LExprRenameOps
import Strata.DL.Lambda.LExprProps
import Strata.DL.Lambda.LExprCtorsInProps
import all Strata.Transform.MonomorphizeFunctionsProps
import all Strata.DL.Lambda.Denote.LExprDenote

/-! # Standard models exist

The specifications of the `--vcgen wp` pipeline are read over environments with standard models
(`StandardModel`): maps are functions, `Sequence.contains` is membership and regular expressions
are languages. This file shows that `Core.Factory` has such a model.

Core's concrete model (`Core.factoryInterp`) reads the sort `regex` as `Unit` and gives the
regular-expression operators default values. The model here reads `regex` as the languages over
SMT-LIB strings (`Strata.SMT.Regex.Lang`, an extension of the concrete model) and the
regular-expression operators by any interpretation `ro` (`regexOp`), every other operator as the
concrete model does. That it is a model of `Core.Factory` (`regexModel`) rests on the regular-
expression operators having no evaluator, no body and no axiom and appearing in no other
function's axioms, and on every evaluator of `Core.Factory` commuting with renaming operators: a
call whose arguments mention a regular-expression operator evaluates as the same call with that
operator renamed to a fresh name, which the concrete model over an extension can read as `ro`
reads the original (`refOp`, `FactoryInterpModel.consistent_of_agrees`).

## Key definitions

`regexExt`, `regexOp`, `regexModel`, `langOp`.

## Key theorems

`regexModel_standardRegex`, `regexModel_standardMaps`, `regexModel_standardContains`,
`standardModel_exists`. -/

public section

namespace Core.Specification.Analysis.WPPipeline

open Lambda Core.FactoryInterpModel Strata.SMT.Regex

/-- The names of `Core.Factory`'s regular-expression operators: `Str.InRegEx`, `Str.ToRegEx` and
    the `Re.*` operators. -/
@[expose] def regexOpNames : List String :=
  ["Str.InRegEx", "Str.ToRegEx", "Re.None", "Re.All", "Re.AllChar", "Re.Range", "Re.Concat",
    "Re.Union", "Re.Inter", "Re.Star", "Re.Plus", "Re.Comp", "Re.Loop"]

/-- The extension of Core's concrete model reading the sort `regex` as languages, and every other
    type constructor Core does not interpret as `Unit`. -/
@[expose, instance_reducible] def regexExt : Extension where
  carrier
    | "regex", [] => Lang
    | _, _ => Unit
  nonempty n Xs _ := by
    split
    · exact ⟨Lang.none⟩
    · exact ⟨()⟩

attribute [local instance] regexExt

/-- The fresh name a regular-expression operator is renamed to. -/
@[expose] def freshRegexName (n : String) : String := "$regex." ++ n

/-- No fresh name of a regular-expression operator names a built-in. -/
private theorem freshRegexName_not_mem : ∀ n ∈ regexOpNames, freshRegexName n ∉ Core.Factory := by
  have h : (Core.WFFactoryArray.toList.all fun wf =>
      regexOpNames.all fun n => wf.func.name.name != freshRegexName n) = true := by
    simp only [WFFactoryArray, Array.toList_appendList]
    decide +kernel
  intro n hn
  refine not_mem_factory_of_names (List.all_eq_true.2 fun wf hwf => ?_)
  exact List.all_eq_true.1 (List.all_eq_true.1 h wf hwf) n hn

/-- Fresh names are distinct. -/
private theorem freshRegexName_inj {m n : String} (h : freshRegexName m = freshRegexName n) :
    m = n :=
  (String.append_right_inj _).1 h

section Model

variable (ro : OpInterp tcInterp)

/-- **The concrete model, with the fresh names of the regular-expression operators read as `ro`
    reads the operators**: the fresh name `freshRegexName n` of a regular-expression operator `n`
    means `ro n`, every other name what the concrete model (over `regexExt`) gives it. -/
@[expose] noncomputable def refOp : OpInterp tcInterp := fun n s =>
  match regexOpNames.find? (fun m => freshRegexName m == n) with
  | some m => ro m s
  | none => opInterp n s

/-- **The regular-expression operators read as `ro` reads them**, and every other name as
    `refOp ro` reads it: Core's built-ins other than the regular-expression operators as the
    concrete model does. -/
@[expose] noncomputable def regexOp : OpInterp tcInterp := fun n s =>
  if n ∈ regexOpNames then ro n s else refOp ro n s

/-- The renaming of every regular-expression operator to its fresh name. -/
@[expose] def toFresh (o : Identifier Unit) (_ : Option LMonoTy) : Identifier Unit :=
  if o.name ∈ regexOpNames then ⟨freshRegexName o.name, o.metadata⟩ else o

/-- The first name of `l` whose fresh name is that of `n`, a name of `l`, is `n`. -/
private theorem find?_fresh : ∀ (l : List String) {n : String}, n ∈ l →
    l.find? (fun m => freshRegexName m == freshRegexName n) = some n
  | a :: l, n, h => by
    by_cases ha : a = n
    · subst ha; simp
    · rw [List.find?_cons_of_neg (by simpa using fun e => ha (freshRegexName_inj e))]
      exact find?_fresh l ((List.mem_cons.1 h).resolve_left (Ne.symm ha))

/-- `refOp ro` reads each renamed operator as `regexOp ro` reads the original. -/
private theorem refOp_toFresh (o : Identifier Unit) (ty : Option LMonoTy) :
    refOp ro (toFresh o ty).name = regexOp ro o.name := by
  funext s
  by_cases h : o.name ∈ regexOpNames
  · simp only [toFresh, regexOp, h, ↓reduceIte, refOp, find?_fresh _ h]
  · simp only [toFresh, regexOp, h, ↓reduceIte]

/-- `refOp ro` reads every built-in as the concrete model does. -/
private theorem refOp_agrees : ∀ name ∈ Core.Factory, refOp ro name = opInterp name := by
  intro name hn
  funext s
  have hf : regexOpNames.find? (fun m => freshRegexName m == name) = none :=
    List.find?_eq_none.2 fun m hm he =>
      freshRegexName_not_mem m hm (beq_iff_eq.1 he ▸ hn)
  simp only [refOp, hf]

/-- `Core.Factory` has no constructor at any ground signature. -/
private theorem noGround {n : String} {as : List LSort} {s : LSort}
    (hg : Core.Factory.isGroundConstr n as s = true) : False := by
  obtain ⟨f, hf, hcon, -⟩ := Factory.exists_of_isGroundConstr hg
  have hmem := Factory.getElem?_some_getElem hf ▸
    Factory.getElem_mem_toArray Core.Factory _ (Factory.getElem?_some_implies_mem hf)
  rw [all_not_constr f hmem] at hcon
  cases hcon

/-- No datatype value of an expression whose datatype values name constructors of
    `Core.Factory` names any operator: `Core.Factory` has no constructor. -/
private theorem noData {e : LExpr CoreLParams.mono} (he : e.CtorsIn Core.Factory) :
    ∀ c ∈ e.getConsts, ∀ p ∈ c.dataOps, False := fun c hc p hp =>
  let ⟨_, _, hg⟩ := LConst.isGroundConstr_of_mem_dataOps c (he c hc) p hp
  noGround hg

/-- Every concrete evaluator of `Core.Factory` commutes with every renaming of operators that
    keeps the names `keep` admits (`LFunc.ConcreteEvalRenamesOps`). -/
private theorem factory_renamesOps (keep : String → Prop) :
    ∀ f ∈ Core.Factory.toArray, f.ConcreteEvalRenamesOps keep := by
  have hall : ∀ wf ∈ WFFactoryArray.toList, wf.func.ConcreteEvalRenamesOps keep := by
    unfold WFFactoryArray
    simp only [Array.toList_appendList, List.forall_mem_append]
    repeat' apply And.intro
    all_goals
      repeat (refine List.forall_mem_cons.mpr ⟨?_, ?_⟩; rotate_left)
      exact List.forall_mem_nil _
    all_goals
      first
      | exact LFunc.ConcreteEvalRenamesOps.of_none rfl
      | exact binaryOp_concreteEvalRenamesOps
      | exact heteroBinaryOp_concreteEvalRenamesOps
      | exact ternaryOp_concreteEvalRenamesOps
      | exact unaryOp_concreteEvalRenamesOps
      | exact shortCircuitOp_concreteEvalRenamesOps
      | exact polyLitOp_concreteEvalRenamesOps
      | exact mapSelectFunc_concreteEvalRenamesOps
  exact Factory_forall_of_WFFactoryArray hall

/-- No regular-expression operator of `Core.Factory` has a concrete evaluator. -/
private theorem regex_noEval : ∀ f ∈ Core.Factory.toArray, f.concreteEval.isSome = true →
    f.name.name ∉ regexOpNames := by
  have h : (WFFactoryArray.toList.all fun wf =>
      wf.func.concreteEval.isNone || !regexOpNames.contains wf.func.name.name) = true := by
    simp only [WFFactoryArray, Array.toList_appendList]
    decide +kernel
  have hall := Factory_all_of_WFFactoryArray
    (fun f => f.concreteEval.isNone || !regexOpNames.contains f.name.name) h
  intro f hf hs hn
  have hf' := hall f hf
  simp_all [Option.isNone_iff_eq_none]

/-- An expression whose datatype values name constructors of `Core.Factory` denotes under
    `regexOp ro` what its renaming to fresh names denotes under `refOp ro`. -/
private theorem denote_toFresh {fv : FreeVarVal CoreLParams tcInterp} {vt : TyVarVal}
    {e : LExpr CoreLParams.mono} {τ : LMonoTy} (h : e.HasTypeA [] τ)
    (h' : (e.renameOps toFresh).HasTypeA [] τ) (he : e.CtorsIn Core.Factory) :
    LExpr.denote tcInterp (regexOp ro) fv vt .nil e τ h =
      LExpr.denote tcInterp (refOp ro) fv vt .nil (e.renameOps toFresh) τ h' :=
  (denote_renameOps toFresh .nil h h' (fun p _ => refOp_toFresh ro p.1 _)
    fun c hc p hp => (noData he c hc p hp).elim).symm

/-- Arguments whose datatype values name constructors of `Core.Factory` denote under
    `regexOp ro` what their renamings to fresh names denote under `refOp ro`. -/
private theorem denoteArgs_toFresh {fv : FreeVarVal CoreLParams tcInterp} {vt : TyVarVal} :
    ∀ (args : List (LExpr CoreLParams.mono)) (tys : List LMonoTy)
      (h : List.Rel₂ (LExpr.HasTypeA []) args tys)
      (h' : List.Rel₂ (LExpr.HasTypeA []) (args.map (·.renameOps toFresh)) tys),
      (∀ a ∈ args, a.CtorsIn Core.Factory) →
      denoteArgs tcInterp (regexOp ro) fv vt .nil args tys h =
        denoteArgs tcInterp (refOp ro) fv vt .nil (args.map (·.renameOps toFresh)) tys h'
  | [], [], _, _, _ => rfl
  | a :: as, _ :: tys, h, h', hc => by
    simp only [List.map_cons, denoteArgs]
    rw [denote_toFresh ro h.head h'.head (hc a (List.mem_cons_self ..)),
      denoteArgs_toFresh as tys h.tail h'.tail fun b hb => hc b (List.mem_cons_of_mem _ hb)]

/-- Every concrete evaluator of `Core.Factory` agrees with `regexOp ro`. -/
private theorem regexOp_eval : ∀ (f : String), (hf : f ∈ Core.Factory) → ∀ ceval,
    (Core.Factory[f]).concreteEval = some ceval →
    LFunc.InterpConsistentEval tcInterp (regexOp ro) Core.Factory (Core.Factory[f]) ceval := by
  intro f hf ceval hce vt fv md tySubst args res
  dsimp only
  intro hres hargs hresC h_args h_res
  have hm := get_mem f hf
  have hn := regex_noEval (Core.Factory[f]) hm (by rw [hce]; rfl)
  have hC : ∀ e ∈ res :: args, e.CtorsIn Core.Factory := List.forall_mem_cons.2 ⟨hresC, hargs⟩
  have hren := factory_renamesOps (· ∉ regexOpNames) _ hm ceval hce toFresh
    (fun _ _ h => ite_eq_right h) md _ args res
    (fun e he c hc p hp => (noData (hC e he) c hc p hp).elim) hres
  have hgen := MonomorphizeFunctions.ctorsIn_renameOps (F := Core.Factory) (F' := Core.Factory)
    (g := toFresh) fun _ _ _ hg => (noGround hg).elim
  have hcr := (consistent_of_agrees (refOp ro) (refOp_agrees ro)).1.2 f hf ceval hce vt fv md
    tySubst _ _ hren (fun a ha => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact hgen b (hargs b hb)) (hgen res hresC)
    (MonomorphizeFunctions.Rel₂_renameOps toFresh h_args) (LExpr.HasTypeA_renameOps toFresh h_res)
  have hop : regexOp ro (Core.Factory[f]).name.name = refOp ro _ :=
    funext fun _ => ite_eq_right hn
  rw [denote_toFresh ro h_res (LExpr.HasTypeA_renameOps toFresh h_res) hresC, hcr,
    denoteArgs_toFresh ro args _ h_args _ hargs, hop]

/-- Splits a check over the list `WFFactoryArray.toList` into one goal per built-in. -/
local macro "split_per_builtin" : tactic => `(tactic| (
  simp only [WFFactoryArray, Array.toList_appendList, List.forall_mem_append]
  repeat' apply And.intro
  all_goals
    repeat (refine List.forall_mem_cons.mpr ⟨?_, ?_⟩; rotate_left)
    exact List.forall_mem_nil _))

/-- Decides the check on one built-in by `decide +kernel`. The `Sequence` axioms that rename
    `Sequence.select` (`withSelectBang`) are built with hash maps, which the kernel does not
    reduce, so for them `getOps_substOps_rename` first reads the renaming off. -/
local macro "decide_builtin" : tactic =>
  `(tactic| first
    | decide +kernel
    | (simp only [seqAppendFunc, seqBuildFunc, seqContainsFunc, seqDropFunc,
          seqDropUnsafeFunc, seqTakeFunc, seqTakeUnsafeFunc, seqUpdateFunc, seqUpdateUnsafeFunc,
          polyLitOp, withSelectBang, renameOpIn, List.all_append, List.all_map,
          Function.comp_def, List.dropLast_append_cons, List.dropLast_singleton,
          List.append_nil, List.map_append, getOps_substOps_rename]
       decide +kernel))

set_option maxHeartbeats 800000 in
-- One goal per built-in (about 200).
/-- No axiom of `Core.Factory` mentions a regular-expression operator. -/
private theorem axioms_avoid : ∀ fn ∈ Core.Factory.toArray, ∀ ax ∈ fn.axioms, ∀ o ∈ ax.getOps,
    o.name ∉ regexOpNames := by
  have hall : ∀ w ∈ WFFactoryArray.toList,
      w.func.axioms.all (fun ax => ax.getOps.all fun o => !regexOpNames.contains o.name) = true :=
        by
    -- Keep the names folded while splitting, so that `simp` does not unfold them in every goal.
    generalize hN : regexOpNames = N
    split_per_builtin
    all_goals
      subst hN
      decide_builtin
  intro fn hmem ax hax o ho hn
  obtain ⟨w, hw, rfl⟩ := Array.mem_map.mp (Factory.ofArray_mem hmem)
  have hw' := List.all_eq_true.mp
    (List.all_eq_true.mp (hall w (Array.mem_toList_iff.mpr hw)) ax hax) o ho
  simp_all

/-- **Every axiom of `Core.Factory` holds under `regexOp ro`.** -/
theorem regexOp_axioms : Factory.AxiomsSatisfied tcInterp (regexOp ro) Core.Factory := by
  intro f hf ax hax vt fv h
  have hm := get_mem f hf
  have hself : ax.renameOps toFresh = ax :=
    LExpr.renameOps_eq_self (keep := (· ∉ regexOpNames)) (fun _ _ h => ite_eq_right h) ax
      (axioms_avoid _ hm ax hax) fun c hc n hn => by
        rw [LConst.dataOps_eq_nil c (Factory_axioms_noDataLits _ hm ax hax c hc)] at hn
        cases hn
  rw [← denote_renameOps toFresh .nil h (LExpr.HasTypeA_renameOps toFresh h)
    (fun p _ => refOp_toFresh ro p.1 _) fun c hc p hp => by
      rw [LConst.dataOps_eq_nil c (Factory_axioms_noDataLits _ hm ax hax c hc)] at hp
      cases hp]
  have hsat : ∀ e, e = ax → ∀ h' : e.HasTypeA [] .bool,
      (LExpr.denote tcInterp (refOp ro) fv vt .nil e .bool h' : Bool) = true := by
    rintro e rfl h'
    exact (consistent_of_agrees (refOp ro) (refOp_agrees ro)).2 f hf e hax vt fv h'
  exact hsat _ hself _

/-- **`regexOp ro` interprets `Core.Factory` consistently**: no built-in has a body, and every
    concrete evaluator agrees with it. -/
theorem regexOp_consistent : Factory.InterpConsistent tcInterp (regexOp ro) Core.Factory := by
  refine ⟨fun f hf body hb => ?_, regexOp_eval ro⟩
  rw [all_bodies_none (Core.Factory[f]) (get_mem f hf)] at hb
  cases hb

/-- **`regexOp ro` interprets the constructors of `Core.Factory` consistently**: vacuous, since
    no built-in is a constructor. -/
theorem regexOp_constr : ConstrInterpConsistent tcInterp (regexOp ro) Core.Factory := by
  have hnc : ∀ f ∈ Core.Factory.toArray, ¬ f.isConstr = true := fun f hf hc => by
    rw [all_not_constr f hf] at hc
    cases hc
  constructor
  · intro f1 _ hf1 _ hc1 _ _ _; exact absurd hc1 (hnc f1 hf1)
  · intro f hf hc; exact absurd hc (hnc f hf)
  · intro P _ s v hs
    obtain ⟨f, hf, hc, -⟩ := hs
    exact absurd hc (hnc f hf)

/-- **A model of `Core.Factory` reading the regular-expression operators as `ro` does**, at the
    carriers of the concrete model over `regexExt` (`regex` read as languages), and every other
    operator as the concrete model does (`regexOp`). -/
@[expose] noncomputable def regexModel : Interp Core.Factory where
  tcInterp := tcInterp
  opInterp := regexOp ro
  allInhabited := instAllInhab
  interpConsistent := regexOp_consistent ro
  axiomsSatisfied := regexOp_axioms ro
  constrConsistent := regexOp_constr ro

/-- `regexModel ro` reads operators by `regexOp ro`. -/
theorem regexModel_opInterp : (regexModel ro).opInterp = regexOp ro := rfl

/-- `regexOp ro` reads every regular-expression operator as `ro` does. -/
theorem regexOp_of_mem {n : String} (h : n ∈ regexOpNames) : regexOp ro n = ro n :=
  funext fun _ => ite_eq_left h

/-- `regexOp ro` reads a name that is neither a regular-expression operator nor the fresh name of
    one as the concrete model does. -/
private theorem regexOp_plain {n : String} (h : n ∉ regexOpNames)
    (hf : ∀ m ∈ regexOpNames, freshRegexName m ≠ n) : regexOp ro n = opInterp n := by
  funext s
  have hn : regexOpNames.find? (fun m => freshRegexName m == n) = none :=
    List.find?_eq_none.2 fun m hm he => hf m hm (beq_iff_eq.1 he)
  simp only [regexOp, h, ↓reduceIte, refOp, hn]

open Classical Core.ContextualRewrite in
/-- **The model over every `ro` reads maps as functions** (`StandardMaps`). -/
theorem regexModel_standardMaps : StandardMaps (regexModel ro).opInterp where
  select k v := by
    rw [regexModel_opInterp, regexOp_plain ro (by decide) (by decide)]
    funext m x
    rw [opInterp_select, coeS_self, coeS_self]
  update k v := by
    rw [regexModel_opInterp, regexOp_plain ro (by decide) (by decide)]
    funext m x y z
    simp only [opInterp_update, coeS_self]
    by_cases h : z = x
    · exact (ite_eq_left h).trans (ite_eq_left h).symm
    · exact (ite_eq_right h).trans (ite_eq_right h).symm
  mapConst k v := by
    rw [regexModel_opInterp, regexOp_plain ro (by decide) (by decide)]
    funext d z
    rw [opInterp_mapConst, coeS_self]

/-- **The model over every `ro` reads `Sequence.contains` as membership**
    (`StandardContains`). -/
theorem regexModel_standardContains : StandardContains (regexModel ro).opInterp := by
  intro a
  rw [regexModel_opInterp, regexOp_plain ro (by decide) (by decide)]
  funext s x
  rw [opInterp_seqContains]
  refine decide_eq_decide.2 ⟨fun ⟨i, h0, hl, he⟩ => ?_, fun hx => ?_⟩
  · have hi : 0 ≤ i ∧ i.toNat < s.length := ⟨h0, by omega⟩
    simp only [seqGet, dite_eq_left hi, coeS_self] at he
    exact he ▸ List.getElem_mem hi.2
  · obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hx
    have hi : 0 ≤ (n : Int) ∧ (n : Int).toNat < s.length := ⟨Int.natCast_nonneg n, by simpa⟩
    refine ⟨n, hi.1, Int.ofNat_lt.2 hn, ?_⟩
    simp only [seqGet, coeS_self, Int.toNat_natCast]
    exact dite_eq_left ⟨Int.natCast_nonneg n, hn⟩

end Model

/-- The sort `regex`. -/
local notation "reT" => LSort.tcons "regex" []
/-- The sort `string`. -/
local notation "strT" => LSort.tcons "string" []
/-- The sort `int`. -/
local notation "intT" => LSort.tcons "int" []
/-- The sort of functions from `a` to `b`. -/
local notation "arrT" a:max b:max => LSort.tcons "arrow" [a, b]

open Classical in
/-- **SMT-LIB's regular-expression operators on languages**: at its sort, `Str.InRegEx` is
    membership, and each operator building a regular expression builds the language SMT-LIB's
    operator of the same name denotes (`Strata.SMT.Regex.Lang`). Every other name and sort has a
    default value. -/
@[expose] noncomputable def langOp : OpInterp tcInterp
  | "Str.InRegEx", arrT strT (arrT reT (.tcons "bool" [])) =>
    fun (s : Strata.SmtStr) (r : Lang) => decide (r s)
  | "Str.ToRegEx", arrT strT reT => fun (t : Strata.SmtStr) => Lang.str t.cps
  | "Re.None", reT => Lang.none
  | "Re.All", reT => Lang.all
  | "Re.AllChar", reT => Lang.allChar
  | "Re.Range", arrT strT (arrT strT reT) =>
    fun (a b : Strata.SmtStr) => (Re.ofRange a b).den
  | "Re.Concat", arrT reT (arrT reT reT) => Lang.cat
  | "Re.Union", arrT reT (arrT reT reT) => Lang.union
  | "Re.Inter", arrT reT (arrT reT reT) => Lang.inter
  | "Re.Star", arrT reT reT => Lang.star
  | "Re.Plus", arrT reT reT => fun (r : Lang) => Lang.cat r (Lang.star r)
  | "Re.Comp", arrT reT reT => Lang.comp
  | "Re.Loop", arrT reT (arrT intT (arrT intT reT)) =>
    fun (r : Lang) (lo hi : Int) s => ∃ k : Nat, lo ≤ k ∧ k ≤ hi ∧ Lang.pow r k s
  | _, s => (SortDenote.instInhabited s).default

/-- **The model over `langOp` reads regular expressions as languages** (`StandardRegex`), the
    values of the sort `regex` being languages themselves. -/
theorem regexModel_standardRegex : StandardRegex (regexModel langOp).opInterp := by
  refine ⟨id, ?_⟩
  rw [regexModel_opInterp]
  constructor <;> intros <;> rw [regexOp_of_mem langOp (by decide)] <;> rfl

/-- **The standard models are not empty**: some environment over `Core.Factory` has a standard
    model (`StandardModel`), one reading maps as functions, `Sequence.contains` as membership and
    regular expressions as languages. -/
theorem standardModel_exists :
    ∃ ρ : Imperative.Env Expression, ρ.factory.factory = Core.Factory ∧ StandardModel ρ :=
  ⟨⟨fun _ => none, ⟨Core.Factory, regexModel langOp, fun _ => .tcons "bool" []⟩⟩, rfl,
    regexModel_standardMaps langOp, regexModel_standardContains langOp, regexModel_standardRegex⟩

end Core.Specification.Analysis.WPPipeline

end
