/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.AggregateTypesFactory
public import Strata.DL.Lambda.LExprCtorsInProps
import all Strata.Languages.Core.AggregateTypesFactory
import all Strata.DL.Lambda.LTy
import all Strata.DL.Lambda.LExpr
import Strata.DL.Lambda.LExprProps
public import Strata.DL.Lambda.ConcreteEvalSubstOpaque
import Strata.DL.Lambda.ConcreteEvalSubstOpaqueProps
import Strata.DL.Lambda.Denote.LExprAnnotatedProps
import Strata.DL.Lambda.LTyProps
import Strata.DL.Lambda.LSortProps
import Strata.DL.Lambda.Denote.LExprDenoteConsts
import all Strata.DL.Lambda.ConcreteEvalSubstOpaque

/-! # Properties of Core's factory functions over aggregate types

Properties of the chain `AggregateLitEval.selectChain` that `select` returns on a map literal at a
key sort that is not canonical: an induction principle over its nodes
(`AggregateLitEval.selectChain_ind`), it has no operators (`AggregateLitEval.selectChain_getOps`),
and it has the type naming the value sort (`AggregateLitEval.selectChain_hasType`).

`ctorsIn`: each literal evaluator of the aggregate types keeps the datatype values of its
arguments naming constructors of a factory (`AggregateLitEval.KeepsCtorsIn`, one theorem
`AggregateLitEval.<evaluator>_keepsCtorsIn` per evaluator), and so do `selectChain`
(`AggregateLitEval.selectChain_ctorsIn`) and the evaluator `selectChainEval` that returns
it (`AggregateLitEval.selectChainEval_ctorsIn`); the literals `LExpr.constArgs?` reads off
`ctorsIn` arguments are `ctorsIn` (`AggregateLitEval.constArgs?_ctorsIn`).

Substituting sorts for opaque types: the evaluators built by `polyLitOp` commute with it when
their literal evaluator does (`polyLitOp_concreteEvalNatural`), and so does every function over
the aggregate types (`mapSelectFunc_concreteEvalNatural`, `mapConstFunc_concreteEvalNatural`,
`mapUpdateFunc_concreteEvalNatural`, `seqAppendFunc_concreteEvalNatural`, ... ); they commute with
renaming free variables (`polyLitOp_concreteEvalRenames`, `mapSelectFunc_concreteEvalRenames`)
and with renaming operators that keep the operators of their datatype values
(`polyLitOp_concreteEvalRenamesOps`, `mapSelectFunc_concreteEvalRenamesOps`, with
`polyLitOp_eval_renameOps`).

The operators that build a literal (`litToOpExpr`) are the collection builders
(`litBuilderNames`) or the constructors of its datatype values (`mem_getOps_litToOpExpr`), and
are annotated at ground types (`opAnnots_litToOpExpr_ground`).
-/

namespace Core
open Lambda

public section

namespace AggregateLitEval

/-- A property of expressions that holds of every constant, every equality and every `ite` of
    expressions that have it holds of every `selectChain`. -/
theorem selectChain_ind (P : Expression.Expr → Prop) (hc : ∀ m c, P (.const m c))
    (heq : ∀ m a b, P a → P b → P (.eq m a b))
    (hite : ∀ m c t e, P c → P t → P e → P (.ite m c t e)) (md : CoreExprMetadata)
    (key d : LConst) : ∀ es, P (selectChain md key d es)
  | [] => hc _ _
  | (k, v) :: rest => by
    simp only [selectChain]
    split
    · exact hc _ _
    · exact hite _ _ _ _ (heq _ _ _ (hc _ _) (hc _ _)) (hc _ _) (selectChain_ind P hc heq hite md key d rest)

/-- `selectChain` has no operators. -/
theorem selectChain_getOps (md : CoreExprMetadata) (key d : LConst) :
    ∀ es, LExpr.getOps (selectChain md key d es) = []
  | [] => by simp [selectChain]
  | (k, v) :: rest => by
    simp only [selectChain]
    split
    · simp
    · simp [selectChain_getOps md key d rest]

/-- The `selectChain` of a well-typed key of the key sort and a well-typed map literal has the
    type naming the value sort. -/
theorem selectChain_hasType (md : CoreExprMetadata) {key d : LConst} {k v : LSort}
    (hkw : key.wt = true) (hks : key.sort = k) :
    ∀ {es : List (LConst × LConst)}, (LConst.mapConst k v d ⟨es⟩).wt = true →
      LExpr.HasTypeA [] (selectChain md key d es) v.toMonoTy
  | [], hw => by
    simp only [LConst.wt, LConst.wtEntries, Bool.and_eq_true, decide_eq_true_eq] at hw
    have : d.ty = v.toMonoTy := by rw [LConst.ty_of_wt hw.1.1, hw.1.2]
    exact this ▸ .const hw.1.1
  | (k', v') :: rest, hw => by
    simp only [LConst.wt, LConst.wtEntries, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨hd, hds⟩, ⟨⟨⟨⟨hk', hk's⟩, hv'⟩, hv's⟩, hr⟩⟩ := hw
    have hrw : (LConst.mapConst k v d ⟨rest⟩).wt = true := by
      simp [LConst.wt, hd, hds, hr]
    have hv : v'.ty = v.toMonoTy := by rw [LConst.ty_of_wt hv', hv's]
    have hk : key.ty = k.toMonoTy := by rw [LConst.ty_of_wt hkw, hks]
    have hk'' : k'.ty = k.toMonoTy := by rw [LConst.ty_of_wt hk', hk's]
    simp only [selectChain]
    split
    · exact hv ▸ .const hv'
    · have h₁ : LExpr.HasTypeA (T := CoreLParams) (L := Identifier CoreLParams.IDMeta) (I := CoreLParams.IDMeta) [] (.const md key) k.toMonoTy :=
        hk ▸ .const hkw
      have h₂ : LExpr.HasTypeA (T := CoreLParams) (L := Identifier CoreLParams.IDMeta) (I := CoreLParams.IDMeta) [] (.const md k') k.toMonoTy :=
        hk'' ▸ .const hk'
      exact .ite (.eq h₁ h₂) (hv ▸ .const hv') (selectChain_hasType md hkw hks hrw)

/-! ### `ctorsIn` datatype values

Each literal evaluator of a `polyLitOp` builds its result from parts of its argument literals
(and from sorts of the annotation), so it keeps `ctorsIn` (`KeepsCtorsIn`), at every factory:
every datatype value of the result is one of the arguments'. -/

/-- The literal evaluator `ev` keeps `ctorsIn`: from constants every datatype value of which
    names a constructor of `G` at its ground signature (`LConst.ctorsIn`), it builds a constant
    with the same property. -/
@[expose] def KeepsCtorsIn (ev : Option LMonoTy → List LConst → Option LConst) : Prop :=
  ∀ (G : Lambda.Factory CoreLParams) ty cs r, ev ty cs = some r →
    (∀ c ∈ cs, c.ctorsIn G = true) → r.ctorsIn G = true

/-- `mapConst` keeps `ctorsIn`: its result's only constant is its argument. -/
theorem mapConst_keepsCtorsIn : KeepsCtorsIn mapConst := by
  intro G ty cs r h hcs
  unfold mapConst at h
  split at h
  · split at h
    · cases h
      exact LConst.ctorsIn_mapConst.2 ⟨hcs _ (List.mem_singleton_self _), by simp⟩
    · cases h
  · cases h

/-- `mapSelect` keeps `ctorsIn`: its result is the default or a value of the map literal. -/
theorem mapSelect_keepsCtorsIn : KeepsCtorsIn mapSelect := by
  intro G ty cs r h hcs
  unfold mapSelect at h
  split at h
  · split at h
    · cases h
      obtain ⟨hd, hes⟩ := LConst.ctorsIn_mapConst.1 (hcs _ (.head _))
      unfold LConst.mapSelect
      split
      · exact (hes _ (Array.mem_of_find?_eq_some ‹_›)).2
      · exact hd
    · cases h
  · cases h

/-- `mapUpdate` keeps `ctorsIn`: the entries of its result are entries of the map literal or
    the written key and value. -/
theorem mapUpdate_keepsCtorsIn : KeepsCtorsIn mapUpdate := by
  intro G ty cs r h hcs
  unfold mapUpdate at h
  split at h
  · rename_i key x
    obtain ⟨hd, hes⟩ := LConst.ctorsIn_mapConst.1 (hcs _ (.head _))
    have hkey := hcs key (by simp)
    have hx := hcs x (by simp)
    split at h
    · cases h
    split at h <;> cases h <;> refine LConst.ctorsIn_mapConst.2 ⟨hd, fun p hp => ?_⟩
    · simp only [LConst.mapUpdate] at hp
      split at hp <;> grind
    · simp only [mapUpdateFront] at hp
      grind
  · cases h

/-- `seqEmpty` keeps `ctorsIn`: its result has no constant. -/
theorem seqEmpty_keepsCtorsIn : KeepsCtorsIn seqEmpty := by
  intro G ty cs r h _
  unfold seqEmpty at h
  split at h
  · split at h
    · cases h
      exact LConst.ctorsIn_sequenceConst.2 (by simp)
    · cases h
  · cases h

/-- `seqLength` keeps `ctorsIn`: its result is an integer literal. -/
theorem seqLength_keepsCtorsIn : KeepsCtorsIn seqLength := by
  intro G ty cs r h _
  unfold seqLength at h
  split at h
  · cases h
    simp [LConst.ctorsIn]
  · cases h

/-- `seqContains` keeps `ctorsIn`: its result is a Boolean literal. -/
theorem seqContains_keepsCtorsIn : KeepsCtorsIn seqContains := by
  intro G ty cs r h _
  unfold seqContains at h
  split at h
  · split at h
    · cases h
      simp [LConst.ctorsIn]
    · cases h
  · cases h

/-- `seqAppend` keeps `ctorsIn`: the elements of its result are elements of its arguments. -/
theorem seqAppend_keepsCtorsIn : KeepsCtorsIn seqAppend := by
  intro G ty cs r h hcs
  unfold seqAppend at h
  split at h
  · cases h
    have h1 := LConst.ctorsIn_sequenceConst.1 (hcs _ (.head _))
    have h2 := LConst.ctorsIn_sequenceConst.1 (hcs _ (.tail _ (.head _)))
    exact LConst.ctorsIn_sequenceConst.2 fun c hc => (Array.mem_append.1 hc).elim (h1 c) (h2 c)
  · cases h

/-- `seqSelect` keeps `ctorsIn`: its result is an element of the sequence literal. -/
theorem seqSelect_keepsCtorsIn : KeepsCtorsIn seqSelect := by
  intro G ty cs r h hcs
  unfold seqSelect at h
  split at h
  · split at h
    · cases h
      exact LConst.ctorsIn_sequenceConst.1 (hcs _ (.head _)) _ (Array.getElem_mem _)
    · cases h
  · cases h

/-- `seqBuild` keeps `ctorsIn`: the elements of its result are the sequence literal's and the
    appended element. -/
theorem seqBuild_keepsCtorsIn : KeepsCtorsIn seqBuild := by
  intro G ty cs r h hcs
  unfold seqBuild at h
  split at h
  · rename_i x
    cases h
    have h1 := LConst.ctorsIn_sequenceConst.1 (hcs _ (.head _))
    exact LConst.ctorsIn_sequenceConst.2 fun c hc =>
      (Array.mem_push.1 hc).elim (h1 c) fun he => he ▸ hcs x (by simp)
  · cases h

/-- `seqUpdate` keeps `ctorsIn`: the elements of its result are the sequence literal's and the
    written element. -/
theorem seqUpdate_keepsCtorsIn : KeepsCtorsIn seqUpdate := by
  intro G ty cs r h hcs
  unfold seqUpdate at h
  split at h
  · rename_i x
    split at h
    · cases h
      have h1 := LConst.ctorsIn_sequenceConst.1 (hcs _ (.head _))
      exact LConst.ctorsIn_sequenceConst.2 fun c hc =>
        (Array.mem_or_eq_of_mem_set hc).elim (h1 c) fun he => he ▸ hcs x (by simp)
    · cases h
  · cases h

/-- `seqTake` keeps `ctorsIn`: the elements of its result are the sequence literal's. -/
theorem seqTake_keepsCtorsIn : KeepsCtorsIn seqTake := by
  intro G ty cs r h hcs
  unfold seqTake at h
  split at h
  · split at h
    · cases h
      have h1 := LConst.ctorsIn_sequenceConst.1 (hcs _ (.head _))
      refine LConst.ctorsIn_sequenceConst.2 fun c hc => ?_
      obtain ⟨k, hk, rfl⟩ := Array.mem_extract_iff_getElem.1 hc
      exact h1 _ (Array.getElem_mem _)
    · cases h
  · cases h

/-- `seqDrop` keeps `ctorsIn`: the elements of its result are the sequence literal's. -/
theorem seqDrop_keepsCtorsIn : KeepsCtorsIn seqDrop := by
  intro G ty cs r h hcs
  unfold seqDrop at h
  split at h
  · split at h
    · cases h
      have h1 := LConst.ctorsIn_sequenceConst.1 (hcs _ (.head _))
      refine LConst.ctorsIn_sequenceConst.2 fun c hc => ?_
      obtain ⟨k, hk, rfl⟩ := Array.mem_extract_iff_getElem.1 hc
      exact h1 _ (Array.getElem_mem _)
    · cases h
  · cases h

/-- The chain `selectChain` over `ctorsIn` constants is `ctorsIn` (`LExpr.CtorsIn`). -/
theorem selectChain_ctorsIn {G : Lambda.Factory CoreLParams} (md : CoreExprMetadata)
    {key d : LConst} (hkey : key.ctorsIn G = true) (hd : d.ctorsIn G = true) :
    ∀ {es : List (LConst × LConst)}, (∀ p ∈ es, p.1.ctorsIn G = true ∧ p.2.ctorsIn G = true) →
      (selectChain md key d es).CtorsIn G
  | [], _ => LExpr.ctorsIn_const.2 hd
  | (k, v) :: rest, hes => by
    have hkv := hes (k, v) List.mem_cons_self
    have hrest := selectChain_ctorsIn md hkey hd (es := rest)
      fun p hp => hes p (List.mem_cons_of_mem _ hp)
    simp only [selectChain]
    split
    · exact LExpr.ctorsIn_const.2 hkv.2
    · exact LExpr.ctorsIn_ite.2 ⟨LExpr.ctorsIn_eq.2 ⟨LExpr.ctorsIn_const.2 hkey,
        LExpr.ctorsIn_const.2 hkv.1⟩, LExpr.ctorsIn_const.2 hkv.2, hrest⟩

/-- The literals `LExpr.constArgs?` reads off `ctorsIn` arguments (`LExpr.CtorsIn`) are
    `ctorsIn` (`LConst.ctorsIn`). -/
theorem constArgs?_ctorsIn {G : Lambda.Factory CoreLParams} {args : List Expression.Expr}
    {cs : List LConst} (h : LExpr.constArgs? args = some cs)
    (hargs : ∀ a ∈ args, a.CtorsIn G) : ∀ c ∈ cs, c.ctorsIn G = true := by
  induction args generalizing cs with
  | nil =>
    simp only [LExpr.constArgs?, Option.some.injEq] at h
    subst h
    simp
  | cons a rest ih =>
    cases a <;> simp only [LExpr.constArgs?, reduceCtorEq] at h
    obtain ⟨cs', h', rfl⟩ := Option.map_eq_some_iff.mp h
    intro c' hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact LExpr.ctorsIn_const.1 (hargs _ List.mem_cons_self)
    · exact ih h' (fun a ha => hargs a (List.mem_cons_of_mem _ ha)) c' hc'

/-- `selectChainEval` keeps `ctorsIn` (`LExpr.CtorsIn`): its result is the chain of the
    map literal and key it is given. -/
theorem selectChainEval_ctorsIn {G : Lambda.Factory CoreLParams} {md : CoreExprMetadata}
    {opTy : Option LMonoTy} {args : List Expression.Expr} {r : Expression.Expr}
    (h : selectChainEval md opTy args = some r) (hargs : ∀ a ∈ args, a.CtorsIn G) :
    r.CtorsIn G := by
  obtain ⟨k, v, d, es, key, hc, -, -, -, -, -, -, rfl⟩ := selectChainEval_some h
  have hcs := constArgs?_ctorsIn hc hargs
  obtain ⟨hd, hes⟩ := LConst.ctorsIn_mapConst.1 (hcs _ (.head _))
  exact selectChain_ctorsIn md (hcs key (.tail _ (.head _))) hd fun p hp =>
    hes p (Array.mem_def.2 hp)

end AggregateLitEval

/-! ## Substituting sorts for opaque types

The concrete evaluators of the aggregate operations commute with substituting sorts for opaque
types (`LFuncG.ConcreteEvalNatural`).
-/

/-- The literal evaluator `eval` of a function with input types `inputs` and output type `output`
    commutes with substituting sorts for opaque types: at an instance of the signature, on
    well-typed literals of the instantiated input types whose datatype values keep datatype
    sorts, a well-typed result is matched, at the substituted instance and literals, by a result
    of at most its size that denotes as the substituted result, which is well typed. -/
@[expose] def LitEvalSubstOpaque (inputs : List LMonoTy) (output : LMonoTy)
    (eval : Option LMonoTy → List LConst → Option LConst) : Prop :=
  ∀ (σ : OpaqueTypeSubst), σ.AvoidsBuiltins → ∀ (S : Subst) (cs : List LConst) (r : LConst),
    List.Rel₂ (fun c t => c.wt = true ∧ c.ty = t) cs (inputs.map (LMonoTy.subst S)) →
    (∀ c ∈ cs, c.dataSortsKept σ = true) →
    eval (some (LMonoTy.mkArrow' (output.subst S) (inputs.map (LMonoTy.subst S)))) cs = some r →
    r.wt = true →
    ∃ r', eval (some ((LMonoTy.mkArrow' (output.subst S)
        (inputs.map (LMonoTy.subst S))).substOpaque σ)) (cs.map (LConst.substOpaque σ)) = some r' ∧
      (r.substOpaque σ).wt = true ∧ r'.size ≤ r.size ∧
      ∀ md, (LExpr.const (T := CoreLParams.mono) md r').DenotesAs (.const md (r.substOpaque σ))

/-- A `polyLitOp` whose literal evaluator commutes with substituting sorts for opaque types
    (`LitEvalSubstOpaque`) has a natural concrete evaluator. -/
theorem polyLitOp_concreteEvalNatural {n typeArgs inputs output eval axioms preconditions
    attr h_attr h_nodup h_ta_nodup h_inputs h_output h_precond h_ta_no_gen}
    (h_subst : LitEvalSubstOpaque (inputs.map Prod.snd) output eval) :
    (polyLitOp n typeArgs inputs output eval axioms preconditions attr h_attr h_nodup h_ta_nodup
      h_inputs h_output h_precond h_ta_no_gen).func.ConcreteEvalNatural := by
  intro ceval h σ hσ _ md opTy args res ⟨S, hop, htyped⟩ hkept heval
  simp only [polyLitOp, Option.some.injEq] at h; subst h
  have hop' : opTy = some (LMonoTy.mkArrow' (LMonoTy.subst S output)
      ((inputs.map Prod.snd).map (LMonoTy.subst S))) := hop
  subst hop'
  have hlen : ((inputs.map Prod.snd).map (LMonoTy.subst S)).length = inputs.length := by simp
  revert heval
  simp only []
  intro heval
  split at heval
  · rename_i hl
    obtain ⟨r, hr, hres⟩ := Option.bind_eq_some_iff.mp heval
    obtain ⟨cs, hcs, hev⟩ := Option.bind_eq_some_iff.mp hr
    split at hres
    · rename_i hchk
      simp only [Option.some.injEq] at hres; subst hres
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨hw, hty⟩, hsize⟩ := hchk
      have hcsty := LExpr.constArgs?_typed hcs htyped
      have hcsk := LExpr.constArgs?_forall hcs hkept
      obtain ⟨r', hev', hw', hsz', hden⟩ := h_subst σ hσ S cs r hcsty hcsk hev hw
      obtain ⟨hty', -⟩ := hden md _ (.const hw')
      have hrw : r'.wt = true := HasTypeA.const_wt hty'
      have hrty : (r.substOpaque σ).ty = r'.ty := HasTypeA.const_inv hty'
      have hout : LMonoTy.subst S output = r.ty := by
        simp only [Option.map_some, Option.some.injEq] at hty
        rw [← hty, ← hlen, LMonoTy.arrowResult_mkArrow']
      refine ⟨LExpr.const md r', ?_, hden md⟩
      have hfst : (some ((LMonoTy.mkArrow' (LMonoTy.subst S output)
          ((inputs.map Prod.snd).map (LMonoTy.subst S))).substOpaque σ)).map
          (LMonoTy.arrowResult inputs.length) = some r'.ty := by
        rw [Option.map_some, LMonoTy.mkArrow'_substOpaque, ← hlen,
          ← List.length_map (f := LMonoTy.substOpaque σ), LMonoTy.arrowResult_mkArrow', hout,
          ← hrty, LConst.ty_substOpaque hσ hw hw']
      simp only [List.length_map]
      rw [ite_eq_left_iff.mpr (fun h' => absurd hl h'), LExpr.constArgs?_substOpaque, hcs,
        Option.map_some, Option.bind_some, Option.map_some, hev', Option.bind_some]
      rw [Option.map_some] at hfst
      simp only [Option.map_some, hfst, hrw, Bool.true_and, decide_true,
        decide_eq_true (Nat.le_trans hsz' hsize), ↓reduceIte]
    · cases hres
  · cases heval

namespace AggregateLitEval

/-! ### Substituting sorts for opaque types

The literal evaluators commute with substituting sorts for opaque types
(`LitEvalSubstOpaque`), which `polyLitOp_concreteEvalNatural` turns into
`LFuncG.ConcreteEvalNatural`. -/

/-- A well-typed result whose datatype values keep their sorts is well typed after the
    substitution, and it denotes as itself. -/
private theorem subst_self {σ : OpaqueTypeSubst} (hσ : σ.AvoidsBuiltins) {r : LConst}
    (hw : r.wt = true) (hk : r.dataSortsKept σ = true) :
    (r.substOpaque σ).wt = true ∧ (r.substOpaque σ).size ≤ r.size ∧
      ∀ md, (LExpr.const (T := CoreLParams.mono) md (r.substOpaque σ)).DenotesAs
        (.const md (r.substOpaque σ)) :=
  ⟨LConst.wt_substOpaque hσ r hw hk, Nat.le_of_eq (LConst.substOpaque_shape r).1, fun _ => .refl _⟩

/-- `AggregateLitEval.seqLength` commutes with substituting sorts for opaque types
    (`LitEvalSubstOpaque`). -/
private theorem seqLength_substOpaque (ins : List LMonoTy) (out : LMonoTy) :
    LitEvalSubstOpaque ins out seqLength := by
  intro σ hσ S cs r _ _ hev hw
  unfold seqLength at hev
  split at hev
  · cases hev
    exact ⟨_, by simp [seqLength, LConst.substOpaque_sequenceConst], rfl, Nat.le_refl _,
      fun _ => .refl _⟩
  · cases hev

/-- `AggregateLitEval.seqAppend` commutes with substituting sorts for opaque types
    (`LitEvalSubstOpaque`). -/
private theorem seqAppend_substOpaque (ins : List LMonoTy) (out : LMonoTy) :
    LitEvalSubstOpaque ins out seqAppend := by
  intro σ hσ S cs r _ hk hev hw
  unfold seqAppend at hev
  split at hev
  · cases hev
    rename_i a xs a' xs'
    have hk1 := hk _ List.mem_cons_self
    have hk2 := hk _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [LConst.dataSortsKept_sequenceConst] at hk1 hk2
    obtain ⟨hw', hsz, hden⟩ := subst_self hσ hw (by
      simp [LConst.dataSortsKept_sequenceConst, hk1, hk2])
    refine ⟨_, ?_, hw', hsz, hden⟩
    simp [seqAppend, Array.map_append]
  · cases hev

/-- `AggregateLitEval.seqSelect` commutes with substituting sorts for opaque types
    (`LitEvalSubstOpaque`). -/
private theorem seqSelect_substOpaque (ins : List LMonoTy) (out : LMonoTy) :
    LitEvalSubstOpaque ins out seqSelect := by
  intro σ hσ S cs r _ hk hev hw
  unfold seqSelect at hev
  split at hev
  · rename_i a xs i
    split at hev
    · rename_i hi
      cases hev
      have hk1 := hk _ List.mem_cons_self
      simp only [LConst.dataSortsKept_sequenceConst, List.all_eq_true] at hk1
      obtain ⟨hw', hsz, hden⟩ := subst_self hσ hw (hk1 _ (Array.getElem_mem_toList _))
      refine ⟨_, ?_, hw', hsz, hden⟩
      simp [seqSelect, hi]
    · cases hev
  · cases hev

/-- `AggregateLitEval.seqBuild` commutes with substituting sorts for opaque types
    (`LitEvalSubstOpaque`). -/
private theorem seqBuild_substOpaque (ins : List LMonoTy) (out : LMonoTy) :
    LitEvalSubstOpaque ins out seqBuild := by
  intro σ hσ S cs r _ hk hev hw
  unfold seqBuild at hev
  split at hev
  · cases hev
    rename_i a xs x
    have hk1 := hk _ List.mem_cons_self
    have hk2 := hk _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [LConst.dataSortsKept_sequenceConst] at hk1
    obtain ⟨hw', hsz, hden⟩ := subst_self hσ hw (by
      simp [LConst.dataSortsKept_sequenceConst, hk1, hk2])
    refine ⟨_, ?_, hw', hsz, hden⟩
    simp [seqBuild, Array.map_push]
  · cases hev

/-- `AggregateLitEval.seqUpdate` commutes with substituting sorts for opaque types
    (`LitEvalSubstOpaque`). -/
private theorem seqUpdate_substOpaque (ins : List LMonoTy) (out : LMonoTy) :
    LitEvalSubstOpaque ins out seqUpdate := by
  intro σ hσ S cs r _ hk hev hw
  unfold seqUpdate at hev
  split at hev
  · rename_i a xs i x
    split at hev
    · rename_i hi
      cases hev
      have hk1 := hk _ List.mem_cons_self
      have hk3 := hk _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      simp only [LConst.dataSortsKept_sequenceConst, List.all_eq_true] at hk1
      obtain ⟨hw', hsz, hden⟩ := subst_self hσ hw (by
        simp only [LConst.dataSortsKept_sequenceConst, List.all_eq_true, Array.toList_set]
        intro y hy
        rcases List.mem_or_eq_of_mem_set hy with hy | rfl
        · exact hk1 y hy
        · exact hk3)
      refine ⟨_, ?_, hw', hsz, hden⟩
      simp [seqUpdate, hi, Array.map_set]
    · cases hev
  · cases hev

/-- `AggregateLitEval.seqTake` commutes with substituting sorts for opaque types
    (`LitEvalSubstOpaque`). -/
private theorem seqTake_substOpaque (ins : List LMonoTy) (out : LMonoTy) :
    LitEvalSubstOpaque ins out seqTake := by
  intro σ hσ S cs r _ hk hev hw
  unfold seqTake at hev
  split at hev
  · rename_i a xs n
    split at hev
    · rename_i hn
      cases hev
      have hk1 := hk _ List.mem_cons_self
      simp only [LConst.dataSortsKept_sequenceConst, List.all_eq_true] at hk1
      obtain ⟨hw', hsz, hden⟩ := subst_self hσ hw (by
        simp only [LConst.dataSortsKept_sequenceConst, List.all_eq_true, Array.toList_extract,
          List.extract_eq_take_drop]
        intro y hy; exact hk1 y (List.mem_of_mem_drop (List.mem_of_mem_take hy)))
      refine ⟨_, ?_, hw', hsz, hden⟩
      simp [seqTake, hn, Array.map_extract]
    · cases hev
  · cases hev

/-- `AggregateLitEval.seqDrop` commutes with substituting sorts for opaque types
    (`LitEvalSubstOpaque`). -/
private theorem seqDrop_substOpaque (ins : List LMonoTy) (out : LMonoTy) :
    LitEvalSubstOpaque ins out seqDrop := by
  intro σ hσ S cs r _ hk hev hw
  unfold seqDrop at hev
  split at hev
  · rename_i a xs n
    split at hev
    · rename_i hn
      cases hev
      have hk1 := hk _ List.mem_cons_self
      simp only [LConst.dataSortsKept_sequenceConst, List.all_eq_true] at hk1
      obtain ⟨hw', hsz, hden⟩ := subst_self hσ hw (by
        simp only [LConst.dataSortsKept_sequenceConst, List.all_eq_true, Array.toList_extract,
          List.extract_eq_take_drop]
        intro y hy; exact hk1 y (List.mem_of_mem_drop (List.mem_of_mem_take hy)))
      refine ⟨_, ?_, hw', hsz, hden⟩
      simp [seqDrop, hn, Array.map_extract]
    · cases hev
  · cases hev

/-- `AggregateLitEval.seqEmpty` commutes with substituting sorts for opaque types
    (`LitEvalSubstOpaque`). -/
private theorem seqEmpty_substOpaque (ins : List LMonoTy) (out : LMonoTy) :
    LitEvalSubstOpaque ins out seqEmpty := by
  intro σ hσ S cs r hty hk hev hw
  unfold seqEmpty at hev
  split at hev
  · rename_i t hteq
    cases hteq
    split at hev
    · rename_i a ht
      cases hev
      refine ⟨_, ?_, by simp [LConst.substOpaque_sequenceConst, LConst.wt, LConst.wtElems],
        Nat.le_of_eq (LConst.substOpaque_shape _).1, fun _ => .refl _⟩
      simp [seqEmpty, LMonoTy.toSort?_substOpaque, ht, LSort.substOpaque, LSort.substOpaque.map]
    · cases hev
  · cases hev

/-- `AggregateLitEval.mapConst` commutes with substituting sorts for opaque types
    (`LitEvalSubstOpaque`). -/
private theorem mapConst_substOpaque (ins : List LMonoTy) (out : LMonoTy) :
    LitEvalSubstOpaque ins out mapConst := by
  intro σ hσ S cs r hty hk hev hw
  unfold mapConst at hev
  split at hev
  · rename_i t d hteq
    cases hteq
    split at hev
    · rename_i x ks vs ht
      cases hev
      have hkd := hk _ List.mem_cons_self
      obtain ⟨hw', hsz, hden⟩ := subst_self hσ hw (by
        simp [LConst.dataSortsKept_mapConst, hkd])
      refine ⟨_, ?_, hw', hsz, hden⟩
      simp [mapConst, LMonoTy.toSort?_substOpaque, ht, LSort.substOpaque, LSort.substOpaque.map]
    · cases hev
  · cases hev

/-- `find?` after `map`, for predicates that agree through the map on the list. -/
private theorem find?_map_congr {α β : Type} (f : α → β) (p : β → Bool) (q : α → Bool) :
    ∀ xs : List α, (∀ x ∈ xs, p (f x) = q x) → (xs.map f).find? p = (xs.find? q).map f
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, List.find?_cons, h x List.mem_cons_self]
    cases q x
    · exact find?_map_congr f p q xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    · rfl

/-- The sort of a well-typed literal of type `t.toMonoTy` is `t`. -/
private theorem sort_of_ty {c : LConst} {t : LSort} (hw : c.wt = true) (h : c.ty = t.toMonoTy) :
    c.sort = t :=
  LSort.toMonoTy_injective ((LConst.ty_of_wt hw).symm.trans h)

/-- Substituted literals of one sort compare as the literals, when one holds no datatype
    value. -/
private theorem beq_substOpaque {σ : OpaqueTypeSubst} {a b : LConst}
    (hwa : a.wt = true) (hwb : b.wt = true) (hs : a.sort = b.sort) (hd : b.hasData = false) :
    (a.substOpaque σ == b.substOpaque σ) = (a == b) := by
  by_cases hab : a = b
  · subst hab; simp
  · have : a.substOpaque σ ≠ b.substOpaque σ := fun he =>
      hab (LConst.substOpaque_inj b a hwb hwa hs.symm hd he.symm).symm
    rw [beq_eq_false_iff_ne.mpr this, beq_eq_false_iff_ne.mpr hab]

/-- `AggregateLitEval.mapSelect` commutes with substituting sorts for opaque types
    (`LitEvalSubstOpaque`). -/
private theorem mapSelect_substOpaque :
    LitEvalSubstOpaque [mapTy (.ftvar "k") (.ftvar "v"), .ftvar "k"] (.ftvar "v") mapSelect := by
  intro σ hσ S cs r hty hk hev hw
  unfold mapSelect at hev
  split at hev
  · rename_i kk vv d xs key
    split at hev
    · rename_i hg
      cases hev
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg
      obtain ⟨hkm, hkd⟩ := hg
      obtain ⟨⟨hmw, hmty⟩, ⟨hkw, hkty⟩, -⟩ : _ ∧ _ ∧ True := by
        cases hty with | cons h1 h2 => cases h2 with | cons h3 _ => exact ⟨h1, h3, trivial⟩
      have hmk := hk _ List.mem_cons_self
      obtain ⟨xs⟩ := xs
      simp only [LConst.wt, Bool.and_eq_true, decide_eq_true_eq] at hmw
      simp only [mapTy, LMonoTy.subst_tcons_pair] at hmty
      have hmty' := (LConst.ty_of_wt (c := .mapConst kk vv d ⟨xs⟩)
        (by simp [LConst.wt, hmw.1.1, hmw.1.2, hmw.2])).symm.trans hmty
      simp only [LConst.sort, LSort.toMonoTy, LSort.toMonoTy.map, LMonoTy.tcons.injEq,
        List.cons.injEq, true_and, and_true] at hmty'
      have hks : key.sort = kk := sort_of_ty hkw (hkty.trans hmty'.1.symm)
      simp only [LConst.dataSortsKept_mapConst, Bool.and_eq_true, List.all_eq_true] at hmk
      have hres_k : (LConst.mapSelect d ⟨xs⟩ key).dataSortsKept σ = true := by
        unfold LConst.mapSelect
        split
        · rename_i e he
          have he' : xs.find? (fun e => e.1 == key) = some e := by
            rw [← Array.find?_toList] at he; exact he
          have hm := List.mem_of_find?_eq_some he'
          exact (hmk.2 e hm).2
        · exact hmk.1
      obtain ⟨hw', hsz, hden⟩ := subst_self hσ hw hres_k
      refine ⟨_, ?_, hw', hsz, hden⟩
      have hentries : ∀ e ∈ xs, e.1.wt = true ∧ e.1.sort = kk := by
        have hent := hmw.2
        clear hmk hres_k hw' hsz hden hmw hty hk hw hmty hmty'
        revert hent
        induction xs with
        | nil => intro _ e he; cases he
        | cons e rest ih =>
          intro hent
          simp only [LConst.wtEntries, Bool.and_eq_true, decide_eq_true_eq] at hent
          intro e' he'
          rcases List.mem_cons.mp he' with rfl | he'
          · exact ⟨hent.1.1.1.1, hent.1.1.1.2⟩
          · exact ih hent.2 e' he'
      simp only [List.map_cons, List.map_nil, LConst.substOpaque_mapConst, mapSelect,
        LConst.substOpaque_shape key |>.2.1, LConst.substOpaque_shape key |>.2.2, hkm, hkd,
        Bool.not_false, Bool.and_self, ↓reduceIte, Option.some.injEq]
      unfold LConst.mapSelect
      rw [← Array.find?_toList, ← Array.find?_toList, Array.toList_map,
        find?_map_congr _ _ (fun e => e.1 == key) _ (fun e he =>
          beq_substOpaque (hentries e he).1 hkw ((hentries e he).2.trans hks.symm) hkd)]
      cases xs.find? (fun e => e.1 == key) <;> rfl
    · cases hev
  · cases hev

/-- `contains` after `map`, for an element whose comparisons agree through the map. -/
private theorem contains_map_congr {α : Type} [BEq α] [LawfulBEq α] (f : α → α) (x : α) :
    ∀ l : List α, (∀ e ∈ l, (f e == f x) = (e == x)) → (l.map f).contains (f x) = l.contains x
  | [], _ => rfl
  | e :: l, h => by
    have he := h e List.mem_cons_self
    have ih := contains_map_congr f x l (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    simp only [List.map_cons, List.contains_cons, ih]
    have hs : ∀ a b : α, (a == b) = (b == a) := fun a b => by
      cases h1 : (a == b) <;> cases h2 : (b == a) <;> simp_all
    rw [hs (f x), hs x, he]

/-- The elements of a well-typed sequence literal are well typed at its element sort. -/
private theorem wtElems_mem {s : LSort} : ∀ {es : List LConst}, LConst.wtElems s es = true →
    ∀ e ∈ es, e.wt = true ∧ e.sort = s
  | [], _, e, he => by cases he
  | a :: rest, h, e, he => by
    simp only [LConst.wtElems, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact h.1
    · exact wtElems_mem h.2 e he

/-- The keys of a well-typed map literal are well typed at its key sort. -/
private theorem wtEntries_mem {k v : LSort} : ∀ {es : List (LConst × LConst)},
    LConst.wtEntries k v es = true → ∀ e ∈ es, e.1.wt = true ∧ e.1.sort = k
  | [], _, e, he => by cases he
  | a :: rest, h, e, he => by
    simp only [LConst.wtEntries, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨h.1.1.1.1, h.1.1.1.2⟩
    · exact wtEntries_mem h.2 e he

/-- `AggregateLitEval.seqContains` commutes with substituting sorts for opaque types
    (`LitEvalSubstOpaque`). -/
private theorem seqContains_substOpaque :
    LitEvalSubstOpaque [seqTy (.ftvar "a"), .ftvar "a"] .bool seqContains := by
  intro σ hσ S cs r hty hk hev hw
  unfold seqContains at hev
  split at hev
  · rename_i a xs x
    split at hev
    · rename_i hg
      cases hev
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg
      obtain ⟨hxm, hxd⟩ := hg
      obtain ⟨⟨hsw, hsty⟩, ⟨hxw, hxty⟩, -⟩ : _ ∧ _ ∧ True := by
        cases hty with | cons h1 h2 => cases h2 with | cons h3 _ => exact ⟨h1, h3, trivial⟩
      obtain ⟨xs⟩ := xs
      simp only [seqTy, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, List.map_cons,
        List.map_nil] at hsty
      have hsty' := (LConst.ty_of_wt hsw).symm.trans hsty
      simp only [LConst.sort, LSort.toMonoTy, LSort.toMonoTy.map, LMonoTy.tcons.injEq,
        List.cons.injEq, true_and, and_true] at hsty'
      have hxs : x.sort = a := sort_of_ty hxw (hxty.trans hsty'.symm)
      simp only [LConst.wt] at hsw
      refine ⟨_, ?_, rfl, Nat.le_refl _, fun _ => .refl _⟩
      simp only [List.map_cons, List.map_nil, LConst.substOpaque_sequenceConst, seqContains,
        (LConst.substOpaque_shape x).2.1, (LConst.substOpaque_shape x).2.2, hxm, hxd,
        Bool.not_false, Bool.and_self, ↓reduceIte, Option.some.injEq, LConst.boolConst.injEq]
      rw [← Array.contains_toList, ← Array.contains_toList, Array.toList_map]
      exact contains_map_congr _ x xs (fun e he =>
        beq_substOpaque (wtElems_mem hsw e he).1 hxw ((wtElems_mem hsw e he).2.trans hxs.symm) hxd)
    · cases hev
  · cases hev

/-- `LConst.mapUpdate` commutes with the substitution, for a key holding no datatype value and
    a well-typed literal: comparisons of substituted literals of one sort are comparisons of the
    literals. -/
private theorem mapUpdate_substOpaque_lit {σ : OpaqueTypeSubst} {k v : LSort} {d key x : LConst}
    {xs : List (LConst × LConst)} (hent : LConst.wtEntries k v xs = true) (hdw : d.wt = true)
    (hds : d.sort = v) (hkw : key.wt = true) (hks : key.sort = k) (hkd : key.hasData = false)
    (hxw : x.wt = true) (hxs : x.sort = v) :
    LConst.mapUpdate (d.substOpaque σ) ((⟨xs⟩ : Array (LConst × LConst)).map
        (fun p => (p.1.substOpaque σ, p.2.substOpaque σ))) (key.substOpaque σ) (x.substOpaque σ) =
      (LConst.mapUpdate d ⟨xs⟩ key x).map (fun p => (p.1.substOpaque σ, p.2.substOpaque σ)) := by
  have hfilt : ((⟨xs⟩ : Array (LConst × LConst)).map
      (fun p => (p.1.substOpaque σ, p.2.substOpaque σ))).filter
      (fun e => e.1 != key.substOpaque σ) =
      ((⟨xs⟩ : Array (LConst × LConst)).filter (fun e => e.1 != key)).map
        (fun p => (p.1.substOpaque σ, p.2.substOpaque σ)) := by
    apply Array.toList_inj.mp
    simp only [Array.toList_filter, Array.toList_map, List.filter_map]
    congr 1
    apply List.filter_congr
    intro e he
    simp only [Function.comp, bne]
    rw [beq_substOpaque (wtEntries_mem hent e he).1 hkw
      ((wtEntries_mem hent e he).2.trans hks.symm) hkd]
  have hcond : (x.substOpaque σ = d.substOpaque σ ∧ (x.substOpaque σ).hasData = false) ↔
      (x = d ∧ x.hasData = false) := by
    rw [(LConst.substOpaque_shape x).2.1]
    constructor
    · rintro ⟨he, hxd⟩
      exact ⟨LConst.substOpaque_inj x d hxw hdw (hxs.trans hds.symm) hxd he, hxd⟩
    · rintro ⟨rfl, hxd⟩; exact ⟨rfl, hxd⟩
  unfold LConst.mapUpdate
  simp only [hfilt]
  by_cases hc : x = d ∧ x.hasData = false
  · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
  · have hc' : ¬(x.substOpaque σ = d.substOpaque σ ∧ (x.substOpaque σ).hasData = false) :=
      fun h => hc (hcond.mp h)
    simp only [hc, hc', ↓reduceIte, Array.map_push]

/-- The entries of a well-typed map literal are well typed at its key and value sorts, and a list
    of such entries is well typed. -/
private theorem wtEntries_iff {k v : LSort} : ∀ {es : List (LConst × LConst)},
    LConst.wtEntries k v es = true ↔
      ∀ e ∈ es, e.1.wt = true ∧ e.1.sort = k ∧ e.2.wt = true ∧ e.2.sort = v
  | [] => by simp [LConst.wtEntries]
  | a :: rest => by
    simp only [LConst.wtEntries, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons,
      forall_eq_or_imp, wtEntries_iff (es := rest)]
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩; exact ⟨⟨h1, h2, h3, h4⟩, h5⟩
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩; exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩

/-- Dropping entries does not grow a map literal. -/
private theorem sizeEntries_filter (p : LConst × LConst → Bool) :
    ∀ es : List (LConst × LConst), LConst.sizeEntries (es.filter p) ≤ LConst.sizeEntries es
  | [] => Nat.le_refl _
  | (a, b) :: rest => by
    have ih := sizeEntries_filter p rest
    simp only [List.filter_cons]
    split <;> simp only [LConst.sizeEntries] <;> omega

open Classical in
/-- The entries of a substituted map literal, without those whose key was syntactically `key`
    before the substitution, give the map at every key other than the value of the substituted
    `key`. -/
private theorem constValEntries_filter_subst {tc : TyConstrInterp} {op : OpInterp tc}
    {σ : OpaqueTypeSubst} {k v : LSort} {key : LConst} {xk : SortDenote tc k}
    (hkey : constVal tc op k (key.substOpaque σ) = some xk) (dv : SortDenote tc v) :
    ∀ (es : List (LConst × LConst)) kvs,
      constValEntries tc op k v (es.map (fun p => (p.1.substOpaque σ, p.2.substOpaque σ))) =
        some kvs →
      ∃ kvsF, constValEntries tc op k v ((es.filter (fun e => e.1 != key)).map
          (fun p => (p.1.substOpaque σ, p.2.substOpaque σ))) = some kvsF ∧
        ∀ z, z ≠ xk → SortDenote.mapOf dv kvsF z = SortDenote.mapOf dv kvs z
  | [], kvs, h => by
    simp only [List.map_nil, constValEntries, Option.some.injEq] at h; subst h
    exact ⟨[], rfl, fun _ _ => rfl⟩
  | (a, b) :: rest, kvs, h => by
    simp only [List.map_cons, constValEntries] at h
    split at h
    · rename_i xa xb r ha hb hr
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨kvsF, hF, hFz⟩ := constValEntries_filter_subst hkey dv rest r hr
      by_cases hab : a = key
      · subst hab
        have hxa : xa = xk := Option.some.inj (ha.symm.trans hkey)
        refine ⟨kvsF, by simpa [List.filter_cons] using hF, fun z hz => ?_⟩
        rw [SortDenote.mapOf_cons, hFz z hz]
        simp [hxa, Ne.symm hz]
      · refine ⟨(xa, xb) :: kvsF, ?_, fun z hz => ?_⟩
        · simp only [List.filter_cons, bne_iff_ne, ne_eq, hab, not_false_eq_true, ↓reduceIte,
            List.map_cons, constValEntries, ha, hb, hF]
        · rw [SortDenote.mapOf_cons, SortDenote.mapOf_cons, hFz z hz]
    · cases h

/-- `mapUpdateFront` on a literal array. -/
private theorem mapUpdateFront_mk (l : List (LConst × LConst)) (k v : LConst) :
    mapUpdateFront ⟨l⟩ k v = ⟨(k, v) :: l.filter (fun e => e.1 != k)⟩ := by
  apply Array.toList_inj.mp; simp [mapUpdateFront]

/-- `Array.map` on a literal array. -/
private theorem array_map_mk {α β : Type} (f : α → β) (l : List α) :
    (⟨l⟩ : Array α).map f = ⟨l.map f⟩ := by
  apply Array.toList_inj.mp; simp

/-- After a map, dropping the entries a predicate rejects drops at least the entries whose
    preimages a weaker predicate rejects. -/
private theorem filter_map_filter {α β : Type} (f : α → β) (p : β → Bool) (q : α → Bool)
    (h : ∀ a, p (f a) = true → q a = true) (l : List α) :
    (l.map f).filter p = ((l.filter q).map f).filter p := by
  rw [List.filter_map, List.filter_map, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro a _
  cases hp : p (f a) <;> simp_all [Function.comp]

/-- `AggregateLitEval.mapUpdate` commutes with substituting sorts for opaque types
    (`LitEvalSubstOpaque`). -/
private theorem mapUpdate_substOpaque :
    LitEvalSubstOpaque [mapTy (.ftvar "k") (.ftvar "v"), .ftvar "k", .ftvar "v"]
      (mapTy (.ftvar "k") (.ftvar "v")) mapUpdate := by
  intro σ hσ S cs r hty hk hev hw
  unfold mapUpdate at hev
  split at hev
  · rename_i kk vv d xs key x
    obtain ⟨⟨hmw, hmty⟩, ⟨hkw, hkty⟩, ⟨hxw, hxty⟩, -⟩ : _ ∧ _ ∧ _ ∧ True := by
      cases hty with
      | cons h1 h2 => cases h2 with
        | cons h3 h4 => cases h4 with | cons h5 _ => exact ⟨h1, h3, h5, trivial⟩
    obtain ⟨xs⟩ := xs
    have hmw' := hmw
    simp only [LConst.wt, Bool.and_eq_true, decide_eq_true_eq] at hmw'
    simp only [mapTy, LMonoTy.subst_tcons_pair] at hmty
    have hmty' := (LConst.ty_of_wt hmw).symm.trans hmty
    simp only [LConst.sort, LSort.toMonoTy, LSort.toMonoTy.map, LMonoTy.tcons.injEq,
      List.cons.injEq, true_and, and_true] at hmty'
    have hks : key.sort = kk := sort_of_ty hkw (hkty.trans hmty'.1.symm)
    have hxs : x.sort = vv := sort_of_ty hxw (hxty.trans hmty'.2.symm)
    have hkm : (key.substOpaque σ).hasMapLit = key.hasMapLit := (LConst.substOpaque_shape key).2.2
    have hkd' : (key.substOpaque σ).hasData = key.hasData := (LConst.substOpaque_shape key).2.1
    split at hev
    · cases hev
    · rename_i hkml
      have hmk := hk _ List.mem_cons_self
      have hkk := hk _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hxk := hk _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      simp only [LConst.dataSortsKept_mapConst, Bool.and_eq_true, List.all_eq_true] at hmk
      have hres_k : r.dataSortsKept σ = true := by
        split at hev
        all_goals
          cases hev
          simp only [LConst.dataSortsKept_mapConst, Bool.and_eq_true, List.all_eq_true]
          refine ⟨hmk.1, fun e he => ?_⟩
        · simp only [LConst.mapUpdate] at he
          split at he
          · simp only [Array.toList_filter, List.mem_filter] at he
            exact hmk.2 e he.1
          · simp only [Array.toList_push, Array.toList_filter, List.mem_append, List.mem_filter,
              List.mem_singleton] at he
            rcases he with he | rfl
            · exact hmk.2 e he.1
            · simp [hkk, hxk]
        · simp only [mapUpdateFront, Array.toList_append, Array.toList_filter, List.mem_append,
            List.mem_filter] at he
          rcases he with he | he
          · simp only [List.mem_singleton] at he; subst he; simp [hkk, hxk]
          · exact hmk.2 e he.1
      obtain ⟨hw', hsz, hden⟩ := subst_self hσ hw hres_k
      split at hev
      · rename_i hkd
        cases hev
        refine ⟨_, ?_, hw', hsz, hden⟩
        simp only [Bool.not_eq_true'] at hkd
        simp only [List.map_cons, List.map_nil, LConst.substOpaque_mapConst, mapUpdate, hkm, hkd',
          hkml, hkd, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
        rw [mapUpdate_substOpaque_lit hmw'.2 hmw'.1.1 hmw'.1.2 hkw hks hkd hxw hxs]
      · rename_i hkd
        cases hev
        simp only [Bool.not_eq_true'] at hkd
        have hmk' : (LConst.mapConst kk vv d ⟨xs⟩).dataSortsKept σ = true := by
          simp only [LConst.dataSortsKept_mapConst, Bool.and_eq_true, List.all_eq_true]
          exact ⟨hmk.1, hmk.2⟩
        have hmσ := LConst.wt_substOpaque hσ _ hmw hmk'
        simp only [LConst.substOpaque, LConst.wt, Bool.and_eq_true, decide_eq_true_eq,
          LConst.substOpaqueEntries_eq_map] at hmσ
        have hr : (LConst.mapConst kk vv d (mapUpdateFront ⟨xs⟩ key x)).substOpaque σ =
            .mapConst (kk.substOpaque σ) (vv.substOpaque σ) (d.substOpaque σ)
              ⟨(key.substOpaque σ, x.substOpaque σ) ::
                (xs.filter (fun e => e.1 != key)).map
                  (fun p => (p.1.substOpaque σ, p.2.substOpaque σ))⟩ := by
          rw [mapUpdateFront_mk]
          simp [LConst.substOpaque, LConst.substOpaqueEntries_eq_map]
        have hpost : mapUpdateFront ((⟨xs⟩ : Array (LConst × LConst)).map
            (fun p => (p.1.substOpaque σ, p.2.substOpaque σ)))
            (key.substOpaque σ) (x.substOpaque σ) =
            ⟨(key.substOpaque σ, x.substOpaque σ) ::
              ((xs.filter (fun e => e.1 != key)).map
                (fun p => (p.1.substOpaque σ, p.2.substOpaque σ))).filter
                (fun e => e.1 != key.substOpaque σ)⟩ := by
          rw [array_map_mk, mapUpdateFront_mk, filter_map_filter _ _ (fun e => e.1 != key)
            (fun a ha => by
              simp only [bne_iff_ne, ne_eq] at ha ⊢
              exact fun h => ha (h ▸ rfl))]
        refine ⟨.mapConst (kk.substOpaque σ) (vv.substOpaque σ) (d.substOpaque σ)
          (mapUpdateFront ((⟨xs⟩ : Array (LConst × LConst)).map
            (fun p => (p.1.substOpaque σ, p.2.substOpaque σ))) (key.substOpaque σ)
            (x.substOpaque σ)), ?_, hw', ?_, fun md => ?_⟩
        · simp only [List.map_cons, List.map_nil, LConst.substOpaque_mapConst, mapUpdate, hkm,
            hkd', hkml, hkd, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
        · rw [hpost, show (LConst.mapConst kk vv d (mapUpdateFront ⟨xs⟩ key x)).size =
            ((LConst.mapConst kk vv d (mapUpdateFront ⟨xs⟩ key x)).substOpaque σ).size from
            (LConst.substOpaque_shape _).1.symm, hr]
          simp only [LConst.size, LConst.sizeEntries]
          have := sizeEntries_filter (fun e => e.1 != key.substOpaque σ)
            ((xs.filter (fun e => e.1 != key)).map
              (fun p => (p.1.substOpaque σ, p.2.substOpaque σ)))
          omega
        · rw [hr, hpost]
          generalize (xs.filter (fun e => e.1 != key)).map
            (fun p => (p.1.substOpaque σ, p.2.substOpaque σ)) = LF
          refine LExpr.DenotesAs.const_of_constVal (fun hwr => ?_) (fun tc op hwr => ?_)
          · simp only [LConst.wt, Bool.and_eq_true, decide_eq_true_eq, wtEntries_iff] at hwr
            have hw1 : (LConst.mapConst (kk.substOpaque σ) (vv.substOpaque σ) (d.substOpaque σ)
                ⟨(key.substOpaque σ, x.substOpaque σ) ::
                  LF.filter (fun e => e.1 != key.substOpaque σ)⟩).wt = true := by
              simp only [LConst.wt, Bool.and_eq_true, decide_eq_true_eq, wtEntries_iff]
              refine ⟨hwr.1, fun e he => ?_⟩
              rcases List.mem_cons.mp he with rfl | he
              · exact hwr.2 _ List.mem_cons_self
              · exact hwr.2 e (List.mem_cons_of_mem _ (List.mem_filter.mp he).1)
            refine ⟨hw1, ?_⟩
            rw [LConst.ty_of_wt hw1, LConst.ty_of_wt (by
              simp only [LConst.wt, Bool.and_eq_true, decide_eq_true_eq, wtEntries_iff]
              exact hwr)]
            rfl
          · simp only [LConst.wt, Bool.and_eq_true, decide_eq_true_eq, wtEntries_iff] at hwr
            obtain ⟨⟨hdw, hds⟩, hent⟩ := hwr
            obtain ⟨hkw', hks', hxw', hxs'⟩ := hent _ List.mem_cons_self
            have h1 := constVal_isSome tc op (key.substOpaque σ) hkw'
            have h2 := constVal_isSome tc op (x.substOpaque σ) hxw'
            rw [hks'] at h1; rw [hxs'] at h2
            obtain ⟨xk, hxk⟩ := Option.isSome_iff_exists.mp h1
            obtain ⟨xv, hxv⟩ := Option.isSome_iff_exists.mp h2
            obtain ⟨kvsLF, hLF⟩ := Option.isSome_iff_exists.mp
              (constValEntries_isSome tc op _ _ LF (wtEntries_iff.mpr
                (fun e he => hent e (List.mem_cons_of_mem _ he))))
            simp only [LConst.sort]
            rw [constVal_mapConst, constVal_mapConst]
            cases hdv : constVal tc op (vv.substOpaque σ) (d.substOpaque σ) with
            | none => rfl
            | some dv =>
              obtain ⟨kvs', h', hz⟩ := constValEntries_cons_update (dv := dv) hLF hxk hxv
              have hcons : constValEntries tc op (kk.substOpaque σ) (vv.substOpaque σ)
                  ((key.substOpaque σ, x.substOpaque σ) :: LF) = some ((xk, xv) :: kvsLF) := by
                simp [constValEntries, hxk, hxv, hLF]
              simp only [h', hcons, Option.some.injEq]
              funext z
              rw [hz z, SortDenote.mapOf_cons]
              by_cases hzk : z = xk
              · subst hzk; simp
              · simp [hzk, Ne.symm hzk]
  · cases hev

/-- The chain for the substituted key, default and entries denotes as the substituted chain: where
    a key equals the substituted key only after the substitution, the chain closes with the
    entry's value instead of testing the equality, which holds. -/
private theorem selectChain_substOpaque (σ : OpaqueTypeSubst) (md : CoreExprMetadata)
    (key d : LConst) :
    ∀ es : List (LConst × LConst),
      (selectChain md (key.substOpaque σ) (d.substOpaque σ)
          (es.map (fun p => (p.1.substOpaque σ, p.2.substOpaque σ)))).DenotesAs
        ((selectChain md key d es).substOpaque σ)
  | [] => .refl _
  | (k, v) :: rest => by
    simp only [List.map_cons, selectChain]
    by_cases h1 : k = key
    · subst h1; simp only [↓reduceIte]; exact .refl _
    · simp only [h1, ↓reduceIte]
      by_cases h2 : k.substOpaque σ = key.substOpaque σ
      · simp only [h2, ↓reduceIte]
        simp only [LExpr.substOpaque, h2]
        exact .ite_eq_self
      · simp only [h2, ↓reduceIte, LExpr.substOpaque]
        exact .ite_else (selectChain_substOpaque σ md key d rest)

end AggregateLitEval

/-- `mapConstFunc` has a concrete evaluator that commutes with substituting sorts for
    opaque types (`LFuncG.ConcreteEvalNatural`). -/
theorem mapConstFunc_concreteEvalNatural : mapConstFunc.func.ConcreteEvalNatural :=
  polyLitOp_concreteEvalNatural (AggregateLitEval.mapConst_substOpaque _ _)

/-- `mapSelectLitFunc` has a concrete evaluator that commutes with substituting sorts for
    opaque types (`LFuncG.ConcreteEvalNatural`). -/
theorem mapSelectLitFunc_concreteEvalNatural : mapSelectLitFunc.func.ConcreteEvalNatural :=
  polyLitOp_concreteEvalNatural (AggregateLitEval.mapSelect_substOpaque)

/-- `mapUpdateFunc` has a concrete evaluator that commutes with substituting sorts for
    opaque types (`LFuncG.ConcreteEvalNatural`). -/
theorem mapUpdateFunc_concreteEvalNatural : mapUpdateFunc.func.ConcreteEvalNatural :=
  polyLitOp_concreteEvalNatural (AggregateLitEval.mapUpdate_substOpaque)

/-- `seqLengthFunc` has a concrete evaluator that commutes with substituting sorts for
    opaque types (`LFuncG.ConcreteEvalNatural`). -/
theorem seqLengthFunc_concreteEvalNatural : seqLengthFunc.func.ConcreteEvalNatural :=
  polyLitOp_concreteEvalNatural (AggregateLitEval.seqLength_substOpaque _ _)

/-- `seqEmptyFunc` has a concrete evaluator that commutes with substituting sorts for
    opaque types (`LFuncG.ConcreteEvalNatural`). -/
theorem seqEmptyFunc_concreteEvalNatural : seqEmptyFunc.func.ConcreteEvalNatural :=
  polyLitOp_concreteEvalNatural (AggregateLitEval.seqEmpty_substOpaque _ _)

/-- `seqAppendFunc` has a concrete evaluator that commutes with substituting sorts for
    opaque types (`LFuncG.ConcreteEvalNatural`). -/
theorem seqAppendFunc_concreteEvalNatural : seqAppendFunc.func.ConcreteEvalNatural :=
  polyLitOp_concreteEvalNatural (AggregateLitEval.seqAppend_substOpaque _ _)

/-- `seqSelectFunc` has a concrete evaluator that commutes with substituting sorts for
    opaque types (`LFuncG.ConcreteEvalNatural`). -/
theorem seqSelectFunc_concreteEvalNatural : seqSelectFunc.func.ConcreteEvalNatural :=
  polyLitOp_concreteEvalNatural (AggregateLitEval.seqSelect_substOpaque _ _)

/-- `seqSelectUnsafeFunc` has a concrete evaluator that commutes with substituting sorts for
    opaque types (`LFuncG.ConcreteEvalNatural`). -/
theorem seqSelectUnsafeFunc_concreteEvalNatural : seqSelectUnsafeFunc.func.ConcreteEvalNatural :=
  polyLitOp_concreteEvalNatural (AggregateLitEval.seqSelect_substOpaque _ _)

/-- `seqBuildFunc` has a concrete evaluator that commutes with substituting sorts for
    opaque types (`LFuncG.ConcreteEvalNatural`). -/
theorem seqBuildFunc_concreteEvalNatural : seqBuildFunc.func.ConcreteEvalNatural :=
  polyLitOp_concreteEvalNatural (AggregateLitEval.seqBuild_substOpaque _ _)

/-- `seqUpdateFunc` has a concrete evaluator that commutes with substituting sorts for
    opaque types (`LFuncG.ConcreteEvalNatural`). -/
theorem seqUpdateFunc_concreteEvalNatural : seqUpdateFunc.func.ConcreteEvalNatural :=
  polyLitOp_concreteEvalNatural (AggregateLitEval.seqUpdate_substOpaque _ _)

/-- `seqUpdateUnsafeFunc` has a concrete evaluator that commutes with substituting sorts for
    opaque types (`LFuncG.ConcreteEvalNatural`). -/
theorem seqUpdateUnsafeFunc_concreteEvalNatural : seqUpdateUnsafeFunc.func.ConcreteEvalNatural :=
  polyLitOp_concreteEvalNatural (AggregateLitEval.seqUpdate_substOpaque _ _)

/-- `seqContainsFunc` has a concrete evaluator that commutes with substituting sorts for
    opaque types (`LFuncG.ConcreteEvalNatural`). -/
theorem seqContainsFunc_concreteEvalNatural : seqContainsFunc.func.ConcreteEvalNatural :=
  polyLitOp_concreteEvalNatural (AggregateLitEval.seqContains_substOpaque)

/-- `seqTakeFunc` has a concrete evaluator that commutes with substituting sorts for
    opaque types (`LFuncG.ConcreteEvalNatural`). -/
theorem seqTakeFunc_concreteEvalNatural : seqTakeFunc.func.ConcreteEvalNatural :=
  polyLitOp_concreteEvalNatural (AggregateLitEval.seqTake_substOpaque _ _)

/-- `seqTakeUnsafeFunc` has a concrete evaluator that commutes with substituting sorts for
    opaque types (`LFuncG.ConcreteEvalNatural`). -/
theorem seqTakeUnsafeFunc_concreteEvalNatural : seqTakeUnsafeFunc.func.ConcreteEvalNatural :=
  polyLitOp_concreteEvalNatural (AggregateLitEval.seqTake_substOpaque _ _)

/-- `seqDropFunc` has a concrete evaluator that commutes with substituting sorts for
    opaque types (`LFuncG.ConcreteEvalNatural`). -/
theorem seqDropFunc_concreteEvalNatural : seqDropFunc.func.ConcreteEvalNatural :=
  polyLitOp_concreteEvalNatural (AggregateLitEval.seqDrop_substOpaque _ _)

/-- `seqDropUnsafeFunc` has a concrete evaluator that commutes with substituting sorts for
    opaque types (`LFuncG.ConcreteEvalNatural`). -/
theorem seqDropUnsafeFunc_concreteEvalNatural : seqDropUnsafeFunc.func.ConcreteEvalNatural :=
  polyLitOp_concreteEvalNatural (AggregateLitEval.seqDrop_substOpaque _ _)

/-- The concrete evaluator of `select`, the literal evaluator or else the `selectChain`, is
    natural. -/
theorem mapSelectFunc_concreteEvalNatural : mapSelectFunc.func.ConcreteEvalNatural := by
  unfold LFuncG.ConcreteEvalNatural
  simp only [mapSelectFunc]
  intro fn hfn σ hσ hsig md opTy args res hinst hkept hres
  simp only [Option.some.injEq] at hfn; subst hfn
  simp only [mapSelectEval] at hres ⊢
  cases hr : (mapSelectLitFunc.func.concreteEval.getD fun _ _ _ => none) md opTy args with
  | some r =>
    simp only [hr, Option.orElse, Option.some.injEq] at hres; subst hres
    obtain ⟨r', hr', hden⟩ := mapSelectLitFunc_concreteEvalNatural _ rfl σ hσ hsig md
      opTy args r hinst hkept hr
    exact ⟨r', by simp [show (mapSelectLitFunc.func.concreteEval.getD fun _ _ _ => none) md
      (opTy.map (LMonoTy.substOpaque σ)) (args.map (LExpr.substOpaque σ)) = some r' from hr',
      Option.orElse], hden⟩
  | none =>
    simp only [hr, Option.orElse] at hres
    unfold AggregateLitEval.selectChainEval at hres
    split at hres
    · rename_i k v d es key hc
      split at hres
      · rename_i hchk
        cases hres
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        obtain ⟨⟨⟨⟨⟨hkd, hmw⟩, hkw⟩, hks⟩, hop⟩, hsize⟩ := hchk
        have hmk := LExpr.constArgs?_forall hc hkept _ List.mem_cons_self
        have hmw' := LConst.wt_substOpaque hσ _ hmw hmk
        have hkk := LExpr.constArgs?_forall hc hkept _ (List.mem_cons_of_mem _ List.mem_cons_self)
        obtain ⟨S, hS, htyped⟩ := hinst
        have hkw' := LConst.wt_substOpaque hσ key hkw hkk
        have hc' : LExpr.constArgs? (args.map (LExpr.substOpaque σ)) =
            some [.mapConst (k.substOpaque σ) (v.substOpaque σ) (d.substOpaque σ)
              ⟨es.map (fun p => (p.1.substOpaque σ, p.2.substOpaque σ))⟩, key.substOpaque σ] := by
          rw [LExpr.constArgs?_substOpaque, hc]
          simp
        have hlit : (mapSelectLitFunc.func.concreteEval.getD fun _ _ _ => none) md
            (opTy.map (LMonoTy.substOpaque σ)) (args.map (LExpr.substOpaque σ)) = none := by
          simp only [mapSelectLitFunc, polyLitOp, Option.getD_some]
          split
          · rw [hc']
            simp [AggregateLitEval.mapSelect, (LConst.substOpaque_shape key).2.1, hkd]
          · rfl
        refine ⟨_, ?_, AggregateLitEval.selectChain_substOpaque σ md key d es⟩
        rw [hlit]
        simp only [Option.orElse]
        unfold AggregateLitEval.selectChainEval
        rw [hc']
        have hm' : (LConst.mapConst (k.substOpaque σ) (v.substOpaque σ) (d.substOpaque σ)
            ⟨es.map (fun p => (p.1.substOpaque σ, p.2.substOpaque σ))⟩).wt = true := by
          simpa using hmw'
        have hsz : (LConst.mapConst (k.substOpaque σ) (v.substOpaque σ) (d.substOpaque σ)
            ⟨es.map (fun p => (p.1.substOpaque σ, p.2.substOpaque σ))⟩).size =
            (LConst.mapConst k v d ⟨es⟩).size := by
          rw [← (LConst.substOpaque_shape (σ := σ) (LConst.mapConst k v d ⟨es⟩)).1]; simp
        have hop' : (opTy.map (LMonoTy.substOpaque σ)).map (LMonoTy.arrowResult 2) =
            some (v.substOpaque σ).toMonoTy := by
          subst hS
          simp only [Option.map_some, Option.some.injEq] at hop ⊢
          have h2 : (mapSelectLitFunc.func.inputs.map Prod.snd).length = 2 := rfl
          simp only [LFuncG.instTy] at hop ⊢
          rw [← h2, ← List.length_map (f := LMonoTy.subst S), LMonoTy.arrowResult_mkArrow']
            at hop
          rw [LMonoTy.mkArrow'_substOpaque, ← h2, ← List.length_map (f := LMonoTy.subst S),
            ← List.length_map (f := LMonoTy.substOpaque σ), LMonoTy.arrowResult_mkArrow', hop,
            LSort.toMonoTy_substOpaque]
        simp [(LConst.substOpaque_shape key).2.1, hkd, hm', hkw', LConst.sort_substOpaque hσ,
          hks, hop', hsz, hsize]
      · cases hres
    · cases hres

/-! ### Renaming free variables

The literal evaluators read only literals and build literals, and `select`'s chain is built from
literals, so they commute with renaming free variables (`LFuncG.ConcreteEvalRenames`). -/

/-- A `polyLitOp` evaluator gives the same answer on renamed arguments. -/
theorem polyLitOp_eval_relabelFvars {n typeArgs inputs output eval axioms preconditions
    attr h_attr h_nodup h_ta_nodup h_inputs h_output h_precond h_ta_no_gen}
    {ceval : ConcreteEval CoreLParams}
    (h : (polyLitOp n typeArgs inputs output eval axioms preconditions attr h_attr h_nodup
      h_ta_nodup h_inputs h_output h_precond h_ta_no_gen).func.concreteEval = some ceval)
    (ρ : Identifier Unit → Option LMonoTy → Identifier Unit) (md : CoreExprMetadata)
    (opTy : Option LMonoTy) (args : List Expression.Expr) :
    ceval md opTy (args.map (LExpr.relabelFvars ρ)) = ceval md opTy args := by
  simp only [polyLitOp, Option.some.injEq] at h; subst h
  simp only [List.length_map, LExpr.constArgs?_relabelFvars (T := CoreLParams)]

/-- A `polyLitOp` evaluator returns a literal. -/
theorem polyLitOp_eval_const {n typeArgs inputs output eval axioms preconditions
    attr h_attr h_nodup h_ta_nodup h_inputs h_output h_precond h_ta_no_gen}
    {ceval : ConcreteEval CoreLParams}
    (h : (polyLitOp n typeArgs inputs output eval axioms preconditions attr h_attr h_nodup
      h_ta_nodup h_inputs h_output h_precond h_ta_no_gen).func.concreteEval = some ceval)
    {md : CoreExprMetadata} {opTy : Option LMonoTy} {args : List Expression.Expr}
    {res : Expression.Expr} (heval : ceval md opTy args = some res) :
    ∃ c, res = .const md c := by
  simp only [polyLitOp, Option.some.injEq] at h; subst h
  simp only at heval
  split at heval
  · obtain ⟨r, -, hres⟩ := Option.bind_eq_some_iff.mp heval
    split at hres
    · cases hres; exact ⟨r, rfl⟩
    · cases hres
  · cases heval

/-- A `polyLitOp` evaluator commutes with renaming free variables. -/
theorem polyLitOp_concreteEvalRenames {n typeArgs inputs output eval axioms preconditions
    attr h_attr h_nodup h_ta_nodup h_inputs h_output h_precond h_ta_no_gen} :
    (polyLitOp n typeArgs inputs output eval axioms preconditions attr h_attr h_nodup h_ta_nodup
      h_inputs h_output h_precond h_ta_no_gen).func.ConcreteEvalRenames := by
  intro ceval h ρ md opTy args res heval
  rw [polyLitOp_eval_relabelFvars h, heval]
  obtain ⟨c, rfl⟩ := polyLitOp_eval_const h heval
  rfl

/-- The chain `select` builds from a map literal has no free variable to rename. -/
theorem AggregateLitEval.selectChain_relabelFvars
    (ρ : Identifier Unit → Option LMonoTy → Identifier Unit) (md : CoreExprMetadata)
    (key d : LConst) : ∀ es, (AggregateLitEval.selectChain md key d es).relabelFvars ρ =
      AggregateLitEval.selectChain md key d es
  | [] => rfl
  | (k, v) :: rest => by
    simp only [AggregateLitEval.selectChain]
    split
    · rfl
    · simp only [LExpr.relabelFvars, AggregateLitEval.selectChain_relabelFvars ρ md key d rest]

/-- The concrete evaluator of `select` commutes with renaming free variables. -/
theorem mapSelectFunc_concreteEvalRenames : mapSelectFunc.func.ConcreteEvalRenames := by
  unfold LFuncG.ConcreteEvalRenames
  simp only [mapSelectFunc]
  intro fn hfn ρ md opTy args res hres
  simp only [Option.some.injEq] at hfn; subst hfn
  have hlit : mapSelectLitFunc.func.concreteEval =
      some (mapSelectLitFunc.func.concreteEval.getD fun _ _ _ => none) := rfl
  simp only [mapSelectEval] at hres ⊢
  rw [polyLitOp_eval_relabelFvars hlit]
  have hchain : AggregateLitEval.selectChainEval md opTy (args.map (LExpr.relabelFvars ρ)) =
      AggregateLitEval.selectChainEval md opTy args := by
    unfold AggregateLitEval.selectChainEval
    rw [LExpr.constArgs?_relabelFvars]
  cases hr : (mapSelectLitFunc.func.concreteEval.getD fun _ _ _ => none) md opTy args with
  | some r =>
    simp only [hr, Option.orElse, Option.some.injEq] at hres ⊢
    subst hres
    obtain ⟨c, rfl⟩ := polyLitOp_eval_const hlit hr
    rfl
  | none =>
    simp only [hr, Option.orElse] at hres ⊢
    rw [hchain, hres]
    obtain ⟨k, v, d, es, key, -, -, -, -, -, -, rfl⟩ := AggregateLitEval.selectChainEval_some hres
    rw [AggregateLitEval.selectChain_relabelFvars]

/-! ### Renaming operators

The literal evaluators read the constants of their arguments and return a constant, and
`select`'s chain is built from constants, so they commute with renaming operators by a
renaming that keeps the operators of the datatype values in them
(`LFuncG.ConcreteEvalRenamesOps`). -/

/-- A `polyLitOp` evaluator gives the same answer on arguments with renamed operators, when the
    renaming keeps the operator of every datatype value in them. -/
theorem polyLitOp_eval_renameOps {n typeArgs inputs output eval axioms preconditions
    attr h_attr h_nodup h_ta_nodup h_inputs h_output h_precond h_ta_no_gen} {ceval : ConcreteEval CoreLParams}
    (h : (polyLitOp n typeArgs inputs output eval axioms preconditions attr h_attr h_nodup
      h_ta_nodup h_inputs h_output h_precond h_ta_no_gen).func.concreteEval = some ceval)
    {g : Identifier Unit → Option LMonoTy → Identifier Unit} {keep : String → Prop}
    (hg : ∀ o ty, keep o.name → g o ty = o) (md : CoreExprMetadata) (opTy : Option LMonoTy)
    {args : List Expression.Expr}
    (hargs : ∀ a ∈ args, ∀ c ∈ a.getConsts, ∀ n ∈ c.dataOps, keep n.1) :
    ceval md opTy (args.map (LExpr.renameOps g)) = ceval md opTy args := by
  simp only [polyLitOp, Option.some.injEq] at h; subst h
  simp only [List.length_map, LExpr.constArgs?_renameOps hg args hargs]

/-- A `polyLitOp` evaluator commutes with renaming operators. -/
theorem polyLitOp_concreteEvalRenamesOps {n typeArgs inputs output eval axioms preconditions
    attr h_attr h_nodup h_ta_nodup h_inputs h_output h_precond h_ta_no_gen} {keep : String → Prop} :
    (polyLitOp n typeArgs inputs output eval axioms preconditions attr h_attr h_nodup
      h_ta_nodup h_inputs h_output h_precond h_ta_no_gen).func.ConcreteEvalRenamesOps keep := by
  intro ceval h g hg md opTy args res hk heval
  obtain ⟨c, rfl⟩ := polyLitOp_eval_const h heval
  rw [polyLitOp_eval_renameOps h hg md opTy fun a ha => hk a (.tail _ ha), heval,
    LExpr.renameOps_eq_self hg _ (by simp) (hk _ (.head _))]

/-- The concrete evaluator of `select` commutes with renaming operators. -/
theorem mapSelectFunc_concreteEvalRenamesOps {keep : String → Prop} :
    mapSelectFunc.func.ConcreteEvalRenamesOps keep := by
  unfold LFuncG.ConcreteEvalRenamesOps
  simp only [mapSelectFunc]
  intro fn hfn g hg md opTy args res hk hres
  simp only [Option.some.injEq] at hfn; subst hfn
  have hargs : ∀ a ∈ args, ∀ c ∈ a.getConsts, ∀ n ∈ c.dataOps, keep n.1 :=
    fun a ha => hk a (.tail _ ha)
  have hlit : mapSelectLitFunc.func.concreteEval =
      some (mapSelectLitFunc.func.concreteEval.getD fun _ _ _ => none) := rfl
  simp only [mapSelectEval] at hres ⊢
  rw [polyLitOp_eval_renameOps hlit hg md opTy hargs]
  have hchain : AggregateLitEval.selectChainEval md opTy (args.map (LExpr.renameOps g)) =
      AggregateLitEval.selectChainEval md opTy args := by
    unfold AggregateLitEval.selectChainEval
    rw [LExpr.constArgs?_renameOps hg args hargs]
  have hself : res.renameOps g = res := by
    refine LExpr.renameOps_eq_self hg res ?_ (hk res (.head _))
    cases hr : (mapSelectLitFunc.func.concreteEval.getD fun _ _ _ => none) md opTy args with
    | some r =>
      simp only [hr, Option.orElse, Option.some.injEq] at hres
      subst hres
      obtain ⟨c, rfl⟩ := polyLitOp_eval_const hlit hr
      simp
    | none =>
      simp only [hr, Option.orElse] at hres
      obtain ⟨k, v, d, es, key, -, -, -, -, -, -, rfl⟩ := AggregateLitEval.selectChainEval_some hres
      rw [AggregateLitEval.selectChain_getOps]
      simp
  rw [hself]
  cases hr : (mapSelectLitFunc.func.concreteEval.getD fun _ _ _ => none) md opTy args with
  | some r => simp only [hr, Option.orElse] at hres ⊢; exact hres
  | none => simp only [hr, Option.orElse] at hres ⊢; rw [hchain, hres]

/-! ### The operators that build a literal -/

/-- The names of the operators `litToOpExpr` builds collection literals with. -/
@[expose] def litBuilderNames : List String :=
  ["mapConst", "update", "Sequence.empty", "Sequence.build"]

mutual
/-- **An operator of the expression that builds a constant** is a collection builder or the
    constructor of a datatype value in the constant. -/
theorem mem_getOps_litToOpExpr : ∀ (c : LConst) (o : Expression.Ident),
    o ∈ (litToOpExpr c).getOps → o.name ∈ litBuilderNames ∨ o.name ∈ c.dataOps.map (·.1)
  | .mapConst k v d ⟨xs⟩, o, h => by
    simp only [litToOpExpr] at h
    rcases mem_getOps_litEntriesToOpExpr _ _ _ xs o h with h | h | h
    · simp only [LExpr.getOps, List.mem_append, List.mem_singleton] at h
      rcases h with rfl | h
      · simp [litBuilderNames]
      · rcases mem_getOps_litToOpExpr d o h with h | h <;> simp [LConst.dataOps, h]
    · exact .inl h
    · simp [LConst.dataOps, h]
  | .sequenceConst a ⟨xs⟩, o, h => by
    simp only [litToOpExpr] at h
    rcases mem_getOps_litElemsToOpExpr _ _ xs o h with h | h | h
    · simp only [LExpr.getOps, List.mem_singleton] at h
      subst h
      simp [litBuilderNames]
    · exact .inl h
    · simp [LConst.dataOps, h]
  | .dataConst n as s ⟨xs⟩, o, h => by
    simp only [litToOpExpr] at h
    rcases mem_getOps_litArgsToOpExpr _ xs o h with h | h | h
    · simp only [LExpr.getOps, List.mem_singleton] at h
      subst h
      simp [LConst.dataOps]
    · exact .inl h
    · simp [LConst.dataOps, h]
  | .intConst _, o, h | .strConst _ _, o, h | .rationalConst _, o, h | .bitvecConst _ _, o, h
  | .boolConst _, o, h => by simp [litToOpExpr] at h

/-- An operator of `litEntriesToOpExpr` is one of the base, a builder, or a constructor of a
    datatype value in the entries. -/
private theorem mem_getOps_litEntriesToOpExpr : ∀ (kt vt : LMonoTy) (base : Expression.Expr)
    (xs : List (LConst × LConst)) (o : Expression.Ident),
    o ∈ (litEntriesToOpExpr kt vt base xs).getOps →
      o ∈ base.getOps ∨ o.name ∈ litBuilderNames ∨ o.name ∈ (LConst.dataOpsEntries xs).map (·.1)
  | _, _, _, [], o, h => .inl h
  | kt, vt, base, (key, x) :: rest, o, h => by
    simp only [litEntriesToOpExpr, LExpr.getOps, List.mem_append, List.mem_singleton] at h
    rcases h with ((rfl | h) | h) | h
    · simp [litBuilderNames]
    · rcases mem_getOps_litEntriesToOpExpr kt vt base rest o h with h | h | h <;>
        simp [LConst.dataOpsEntries, h]
    · rcases mem_getOps_litToOpExpr key o h with h | h <;> simp [LConst.dataOpsEntries, h]
    · rcases mem_getOps_litToOpExpr x o h with h | h <;> simp [LConst.dataOpsEntries, h]

/-- An operator of `litArgsToOpExpr` is one of the function, a builder, or a constructor of a
    datatype value in the arguments. -/
private theorem mem_getOps_litArgsToOpExpr : ∀ (f : Expression.Expr) (xs : List LConst)
    (o : Expression.Ident), o ∈ (litArgsToOpExpr f xs).getOps →
      o ∈ f.getOps ∨ o.name ∈ litBuilderNames ∨ o.name ∈ (LConst.dataOpsElems xs).map (·.1)
  | _, [], o, h => .inl h
  | f, x :: rest, o, h => by
    simp only [litArgsToOpExpr] at h
    rcases mem_getOps_litArgsToOpExpr _ rest o h with h | h | h
    · simp only [LExpr.getOps, List.mem_append] at h
      rcases h with h | h
      · exact .inl h
      · rcases mem_getOps_litToOpExpr x o h with h | h <;> simp [LConst.dataOpsElems, h]
    · simp [h]
    · simp [LConst.dataOpsElems, h]

/-- An operator of `litElemsToOpExpr` is one of the accumulator, a builder, or a constructor of a
    datatype value in the elements. -/
private theorem mem_getOps_litElemsToOpExpr : ∀ (et : LMonoTy) (acc : Expression.Expr)
    (xs : List LConst) (o : Expression.Ident), o ∈ (litElemsToOpExpr et acc xs).getOps →
      o ∈ acc.getOps ∨ o.name ∈ litBuilderNames ∨ o.name ∈ (LConst.dataOpsElems xs).map (·.1)
  | _, _, [], o, h => .inl h
  | et, acc, x :: rest, o, h => by
    simp only [litElemsToOpExpr] at h
    rcases mem_getOps_litElemsToOpExpr _ _ rest o h with h | h | h
    · simp only [LExpr.getOps, List.mem_append, List.mem_singleton] at h
      rcases h with (rfl | h) | h
      · simp [litBuilderNames]
      · exact .inl h
      · rcases mem_getOps_litToOpExpr x o h with h | h <;> simp [LConst.dataOpsElems, h]
    · simp [h]
    · simp [LConst.dataOpsElems, h]
end

/-- A type built from sorts with arrows has no type variable. -/
private theorem freeVars_mkArrow'_sorts (s : LSort) (as : List LSort) :
    LMonoTy.freeVars (LMonoTy.mkArrow' s.toMonoTy (as.map (·.toMonoTy))) = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun v hv => by
    rcases freeVars_mkArrow'_cases _ v _ hv with h | ⟨t, ht, hvt⟩
    · simp [LSort.toMonoTy_freeVars] at h
    · obtain ⟨a, -, rfl⟩ := List.mem_map.mp ht
      simp [LSort.toMonoTy_freeVars] at hvt

mutual
/-- **The operators that build a constant are annotated at ground types**: no operator
    annotation of `litToOpExpr c` has a type variable. -/
theorem opAnnots_litToOpExpr_ground : ∀ (c : LConst), ∀ ot ∈ (litToOpExpr c).opAnnots,
    LMonoTy.freeVars ot.2 = []
  | .mapConst k v d ⟨xs⟩, ot, h => by
    simp only [litToOpExpr] at h
    rcases opAnnots_litEntriesToOpExpr_ground _ _ _ xs (LSort.toMonoTy_freeVars k)
      (LSort.toMonoTy_freeVars v) ot h with h | h
    · simp only [LExpr.opAnnots, List.mem_append, Option.toList, List.map_cons, List.map_nil,
        List.mem_singleton] at h
      rcases h with rfl | h
      · simp [LMonoTy.freeVars, LMonoTys.freeVars, LSort.toMonoTy_freeVars]
      · exact opAnnots_litToOpExpr_ground d ot h
    · exact h
  | .sequenceConst a ⟨xs⟩, ot, h => by
    simp only [litToOpExpr] at h
    rcases opAnnots_litElemsToOpExpr_ground _ _ xs (LSort.toMonoTy_freeVars a) ot h with h | h
    · simp only [LExpr.opAnnots, Option.toList, List.map_cons, List.map_nil,
        List.mem_singleton] at h
      subst h
      simp [LMonoTy.freeVars, LMonoTys.freeVars, LSort.toMonoTy_freeVars]
    · exact h
  | .dataConst n as s ⟨xs⟩, ot, h => by
    simp only [litToOpExpr] at h
    rcases opAnnots_litArgsToOpExpr_ground _ xs ot h with h | h
    · simp only [LExpr.opAnnots, Option.toList, List.map_cons, List.map_nil,
        List.mem_singleton] at h
      subst h
      exact freeVars_mkArrow'_sorts s as
    · exact h
  | .intConst _, ot, h | .strConst _ _, ot, h | .rationalConst _, ot, h | .bitvecConst _ _, ot, h
  | .boolConst _, ot, h => by simp [litToOpExpr] at h

/-- An operator annotation of `litEntriesToOpExpr` is one of the base, or has no type variable
    when the key and value types have none. -/
private theorem opAnnots_litEntriesToOpExpr_ground : ∀ (kt vt : LMonoTy) (base : Expression.Expr)
    (xs : List (LConst × LConst)), LMonoTy.freeVars kt = [] → LMonoTy.freeVars vt = [] →
    ∀ ot ∈ (litEntriesToOpExpr kt vt base xs).opAnnots,
      ot ∈ base.opAnnots ∨ LMonoTy.freeVars ot.2 = []
  | _, _, _, [], _, _, ot, h => .inl h
  | kt, vt, base, (key, x) :: rest, hk, hv, ot, h => by
    simp only [litEntriesToOpExpr, LExpr.opAnnots, List.mem_append, Option.toList,
      List.map_cons, List.map_nil, List.mem_singleton] at h
    rcases h with ((rfl | h) | h) | h
    · exact .inr (by simp [LMonoTy.freeVars, LMonoTys.freeVars, hk, hv])
    · exact opAnnots_litEntriesToOpExpr_ground kt vt base rest hk hv ot h
    · exact .inr (opAnnots_litToOpExpr_ground key ot h)
    · exact .inr (opAnnots_litToOpExpr_ground x ot h)

/-- An operator annotation of `litArgsToOpExpr` is one of the function, or has no type
    variable. -/
private theorem opAnnots_litArgsToOpExpr_ground : ∀ (f : Expression.Expr) (xs : List LConst),
    ∀ ot ∈ (litArgsToOpExpr f xs).opAnnots, ot ∈ f.opAnnots ∨ LMonoTy.freeVars ot.2 = []
  | _, [], ot, h => .inl h
  | f, x :: rest, ot, h => by
    simp only [litArgsToOpExpr] at h
    rcases opAnnots_litArgsToOpExpr_ground _ rest ot h with h | h
    · simp only [LExpr.opAnnots, List.mem_append] at h
      rcases h with h | h
      · exact .inl h
      · exact .inr (opAnnots_litToOpExpr_ground x ot h)
    · exact .inr h

/-- An operator annotation of `litElemsToOpExpr` is one of the accumulator, or has no type
    variable when the element type has none. -/
private theorem opAnnots_litElemsToOpExpr_ground : ∀ (et : LMonoTy) (acc : Expression.Expr)
    (xs : List LConst), LMonoTy.freeVars et = [] →
    ∀ ot ∈ (litElemsToOpExpr et acc xs).opAnnots, ot ∈ acc.opAnnots ∨ LMonoTy.freeVars ot.2 = []
  | _, _, [], _, ot, h => .inl h
  | et, acc, x :: rest, he, ot, h => by
    simp only [litElemsToOpExpr] at h
    rcases opAnnots_litElemsToOpExpr_ground _ _ rest he ot h with h | h
    · simp only [LExpr.opAnnots, List.mem_append, Option.toList, List.map_cons, List.map_nil,
        List.mem_singleton] at h
      rcases h with (rfl | h) | h
      · exact .inr (by simp [LMonoTy.freeVars, LMonoTys.freeVars, he])
      · exact .inl h
      · exact .inr (opAnnots_litToOpExpr_ground x ot h)
    · exact .inr h
end

/-- `litElemsToOpExpr` is `seqBuildExpr` at the default metadata, on the expressions of the
    constants. -/
theorem litElemsToOpExpr_eq_seqBuildExpr (et : LMonoTy) (acc : Expression.Expr)
    (xs : List LConst) :
    litElemsToOpExpr et acc xs = seqBuildExpr default et acc (xs.map litToOpExpr) := by
  induction xs generalizing acc with
  | nil => simp [litElemsToOpExpr, seqBuildExpr]
  | cons x rest ih => simp only [litElemsToOpExpr, seqBuildExpr, List.map_cons]; exact ih _

end -- public section
end Core
