/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.TerminationCheckProps
public import Strata.Languages.Core.AbstractCallsProps
public import Strata.DL.Lambda.Denote.LExprDenote
public import Strata.DL.Lambda.Denote.Assumptions
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprAnnotated
import all Strata.DL.Lambda.Denote.LExprDenoteSubst
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.Denote.Assumptions
import all Strata.Languages.Core.CoreOp
import all Strata.Languages.Core.Factory
import Strata.Languages.Core.FactoryOpsEvalProps.BoolEvalProps

/-! # What a termination lemma asserts at its call site

A termination lemma that `termCheck` emits for a call site of a block of int-valued measures, and
that holds, asserts the call site's obligations, that the callee's measure at the call is
non-negative and below the caller's, under the path conditions of the call, quantified over the
binders the call is under, and under the caller's preconditions, for every interpretation of the
functions of the block (`intBlockLemma_obligation`). It rests on the denotation of the
implication chain of the preconditions: an implication chain that holds, with hypotheses that
hold, has a conclusion that holds (`denote_of_wrapImplications`). -/

public section

namespace Core
namespace TermCheck

open Lambda Lemma.AbstractCalls

variable {F : Lambda.Factory CoreLParams} (I : Interp F)
  (fv : FreeVarVal CoreLParams I.tcInterp) (vt : TyVarVal)

/-- An application of a binary connective of Core's factory to two Boolean arguments: the
    arguments are Boolean, and the denotation is the connective's at theirs. -/
private theorem denote_binBool {Δ : List LMonoTy} (bv : BVarVal I.tcInterp vt Δ)
    {md md' m' : ExpressionMetadata} {o : CoreIdent} {a b : Expression.Expr}
    (h : (LExpr.app md (.app md' (.op m' o (some (.arrow .bool (.arrow .bool .bool)))) a) b :
      Expression.Expr).HasTypeA Δ .bool) :
    ∃ (ha : a.HasTypeA Δ .bool) (hb : b.HasTypeA Δ .bool),
      LExpr.denote I.tcInterp I.opInterp fv vt bv _ .bool h =
        (I.opInterp o.name (LSort.mkArrow .bool [.bool, .bool]) : Bool → Bool → Bool)
          (LExpr.denote I.tcInterp I.opInterp fv vt bv a .bool ha)
          (LExpr.denote I.tcInterp I.opInterp fv vt bv b .bool hb) := by
  obtain ⟨aty, hf, hb⟩ := HasTypeA.app_inv h
  obtain ⟨aty', hop, ha⟩ := HasTypeA.app_inv hf
  have hty := HasTypeA.op_inv hop
  simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, true_and, and_true] at hty
  obtain ⟨rfl, rfl⟩ := hty
  exact ⟨ha, hb, by rw [denote_app bv hf hb h, denote_app bv hop ha hf, denote_op]; rfl⟩

/-- **An implication chain `wrapImplications hs ob` that holds, all of whose hypotheses hold,
    has a conclusion that holds**, in a model interpreting `Bool.Implies` as Core's built-in
    implication. -/
theorem denote_of_wrapImplications
    (himp : F["Bool.Implies"]? = some (boolImpliesFunc (T := CoreLParams)).func)
    {Δ : List LMonoTy} (bv : BVarVal I.tcInterp vt Δ) :
    ∀ (hs : List (ExpressionMetadata × Expression.Expr)) (ob : Expression.Expr)
      (h : (wrapImplications (T := CoreLParams) hs ob).HasTypeA Δ .bool)
      (hob : ob.HasTypeA Δ .bool),
      (LExpr.denote I.tcInterp I.opInterp fv vt bv _ .bool h : Bool) = true →
      (∀ p ∈ hs, ∀ hp : p.2.HasTypeA Δ .bool,
        (LExpr.denote I.tcInterp I.opInterp fv vt bv p.2 .bool hp : Bool) = true) →
      (LExpr.denote I.tcInterp I.opInterp fv vt bv ob .bool hob : Bool) = true
  | [], ob, h, hob, hd, _ => hd
  | (md, lhs) :: hs, ob, h, hob, hd, hps => by
    obtain ⟨hl, hr, he⟩ := denote_binBool I fv vt bv (md := md) (b := wrapImplications hs ob) h
    have hd := (boolImplies_opInterp_of_lookup I himp _ _).symm.trans (he.symm.trans hd)
    rw [hps _ List.mem_cons_self hl] at hd
    exact denote_of_wrapImplications himp bv hs ob hr hob hd
      fun p hp => hps p (List.mem_cons_of_mem _ hp)

/-! ## The obligations a termination lemma asserts -/

/-- The preconditions a termination lemma assumes are an implication chain. -/
private theorem foldr_implies_eq (ps : List Expression.Expr) (ob : Expression.Expr) :
    ps.foldr (init := ob) (fun p body => LExpr.mkApp coreLoc boolImpliesOp [p, body]) =
      wrapImplications (T := CoreLParams) (ps.map (coreLoc, ·)) ob := by
  induction ps <;> simp_all [wrapImplications, LExpr.mkApp, boolImpliesOp]

/-- The conclusion of a Boolean implication chain is Boolean. -/
private theorem hasTypeA_of_wrapImplications (fv₁ : FreeVarVal CoreLParams I.tcInterp)
    {Δ : List LMonoTy} (bv : BVarVal I.tcInterp vt Δ) :
    ∀ (hs : List (ExpressionMetadata × Expression.Expr)) (ob : Expression.Expr),
      (wrapImplications (T := CoreLParams) hs ob).HasTypeA Δ .bool → ob.HasTypeA Δ .bool
  | [], _, h => h
  | (md, _) :: hs, ob, h =>
    have ⟨_, hr, _⟩ := denote_binBool I fv₁ vt bv (md := md) (b := wrapImplications hs ob) h
    hasTypeA_of_wrapImplications fv₁ bv hs ob hr

/-- **A termination lemma of a block of int-valued measures asserts its call site's
    obligations.** Let `out` hold a termination lemma for every obligation of every call site of
    the block `fs` (`IntBlockLemmasIn`, which `termCheck_intLemmas` gives for `termCheck`'s
    output), and let the lemmas of `out` hold in the model `I`, which interprets `Bool.Implies` as
    Core's implication. Then at every call site `s` of the beta-reduced body of a member `f` of
    measure `μ`, each obligation `ob` of `s` (`0 ≤ m` and `m < μ` for the callee's measure `m` at
    the call), under the path conditions of `s` and quantified over the binders `s` is under
    (`TermCallSite.close`), holds under every valuation that satisfies `f`'s preconditions. The
    premises on the lemma's body (`termLemmaBody`) are those of
    `denote_of_forallAbstractingCalls`: it is Boolean, has no loose bound variable, the
    occurrences of each input of `f` carry the input's type, and its calls to the block are
    annotated as type checking leaves them. -/
theorem intBlockLemma_obligation
    (himp : F["Bool.Implies"]? = some (boolImpliesFunc (T := CoreLParams)).func)
    {fs : List Function} {tyTaken : Std.HashSet String} {out : List Decl}
    (hout : IntBlockLemmasIn fs tyTaken out)
    (hvalid : ∀ l md, Decl.lemma l md ∈ out → ∀ (h : l.e.HasTypeA [] .bool)
      (fv : FreeVarVal CoreLParams I.tcInterp),
      (LExpr.denote I.tcInterp I.opInterp fv vt .nil l.e .bool h : Bool) = true)
    {f : Function} (hf : f ∈ fs) {μ : Expression.Expr} (hμ : intMeasureOf? f = some μ)
    {body : Expression.Expr} (hb : f.body = some body) {s : TermCallSite}
    (hs : TermCallSite.At (fs.map (·.name.name)) (LExpr.betaReduceRedexesPreservingArgs body)
      [] s)
    {ob : Expression.Expr} (hob : ob ∈ blockSiteObligations fs μ tyTaken s)
    (he : (termLemmaBody f (s.close ob)).HasTypeA [] .bool)
    (hlc : (termLemmaBody f (s.close ob)).lcAt 0 = true)
    (hann : ∀ p ∈ f.inputs.toList, AnnotAs p.1 p.2 (termLemmaBody f (s.close ob)))
    (hcalls : CallsAnnotated fs (termLemmaBody f (s.close ob)))
    (hpre : ∀ p ∈ f.preconditions, ∀ hp : p.expr.HasTypeA [] .bool,
      (LExpr.denote I.tcInterp I.opInterp fv vt .nil p.expr .bool hp : Bool) = true) :
    ∃ h : (s.close ob).HasTypeA [] .bool,
      (LExpr.denote I.tcInterp I.opInterp fv vt .nil (s.close ob) .bool h : Bool) = true := by
  obtain ⟨l, md, hl, -, hle⟩ := (hout f hf μ hμ body hb s hs).2 _ (List.mem_map_of_mem hob)
  have hL : (termLemmaFormula f fs _).HasTypeA [] .bool :=
    hasTypeA_forallAbstractingCalls fs f.typeArgs f.inputs.toList _ he hlc hann hcalls
  have hv := fun fv => (denote_congr_expr I.tcInterp I.opInterp fv vt hle.symm hL
    (hle ▸ hL)).trans (hvalid l md hl (hle ▸ hL) fv)
  have hE := denote_of_forallAbstractingCalls vt fs f.typeArgs f.inputs.toList _ he hlc hann
    hcalls hv fv
  have heq := foldr_implies_eq (f.preconditions.map (·.expr)) (s.close ob)
  have he' : (wrapImplications (T := CoreLParams)
      ((f.preconditions.map (·.expr)).map (coreLoc, ·)) (s.close ob)).HasTypeA [] .bool :=
    heq ▸ he
  have hw := hasTypeA_of_wrapImplications I vt fv .nil _ _ he'
  refine ⟨hw, denote_of_wrapImplications I fv vt himp .nil _ _ he' hw
    ((denote_congr_expr I.tcInterp I.opInterp fv vt heq he he').symm.trans hE) fun p hp hpt => ?_⟩
  simp only [List.map_map, List.mem_map, Function.comp_def] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact hpre q hq hpt

end TermCheck
end Core

end -- public section
