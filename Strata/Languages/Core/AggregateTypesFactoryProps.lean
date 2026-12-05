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
  | [] => rfl
  | (k, v) :: rest => by
    simp only [selectChain]
    split
    · rfl
    · simp [LExpr.getOps, selectChain_getOps md key d rest]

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
    · have h₁ : LExpr.HasTypeA (T := CoreLParams) [] (.const md key) k.toMonoTy :=
        hk ▸ .const hkw
      have h₂ : LExpr.HasTypeA (T := CoreLParams) [] (.const md k') k.toMonoTy :=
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

end -- public section
end Core
