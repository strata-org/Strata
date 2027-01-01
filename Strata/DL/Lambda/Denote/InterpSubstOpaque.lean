/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.Denote.LExprDenoteSubstOpaque
import all Strata.DL.Lambda.Denote.LExprDenoteSubstOpaque
public import Strata.DL.Lambda.ConcreteEvalSubstOpaque
import all Strata.DL.Lambda.ConcreteEvalSubstOpaque
import Strata.DL.Lambda.ConcreteEvalSubstOpaqueProps
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.LSort
import all Strata.DL.Lambda.LTy
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import all Strata.DL.Lambda.Denote.LExprDenoteSubst
import Strata.Util.ListMapProps
import all Strata.DL.Lambda.LConstData
import Strata.DL.Lambda.LSortProps
import Strata.DL.Lambda.Denote.LExprAnnotated
import Strata.DL.Lambda.Denote.LExprAnnotatedProps
public import Strata.DL.Lambda.FactoryWF
import all Strata.DL.Lambda.FactoryProps
import Strata.Util.HEqProps
import Strata.Util.HListProps
import Strata.DL.Lambda.LExprCtorsInProps

/-! # Models read through an opaque-type substitution

A model of a factory `F` read through `σ` (`Interp.substOpaque`) is a model of `F`, when `σ`
leaves `F` alone and `F`'s functions are well-formed enough to survive the reading
(`FactoryG.SubstOpaqueOK`): its sorts are read through `σ` (`TyConstrInterp.substOpaque`), and
so are the meanings of its operators (`OpInterp.substOpaque`).

- `LConst.ctorsIn_substOpaque` — constants keep their datatype values naming constructors.
- `interpConsistentBody_substOpaque`, `interpConsistentEval_substOpaque` — the read model is
  consistent with the bodies and the concrete evaluators of `F`.
- `axiomsSatisfied_substOpaque` — it satisfies the axioms of `F`.
- `constr_injective_substOpaque`, `constr_disjoint_substOpaque`, `constr_induction_substOpaque` —
  its constructors are injective, disjoint and inductive.
- `Interp.substOpaque`, `Interp.substOpaque_tcInterp`, `Interp.substOpaque_opInterp` — the read
  model and its type constructors and operators.
-/

namespace Lambda

open Strata.Util (heq_option heq_none heq_some get_heq heq_nil heq_app heq_cons heq_pair list_eq
  hfunext find?_heq heq_snd heq_eq_iff heq_cast_right)

public section

variable {σ : OpaqueTypeSubst}

variable (hσ : σ.AvoidsBuiltins) (tc : TyConstrInterp) (op : OpInterp tc)

variable {T : LExprParams}
/-! ### Datatype values -/

section Ctors
variable {T : LExprParams}

/-- `σ` leaves alone the signature of every function of `F` (`LFuncG.SigFixedBy`). -/
@[expose] def FactoryG.SigsFixedBy (σ : OpaqueTypeSubst) (F : Factory T) : Prop :=
  ∀ f ∈ F.toArray, f.SigFixedBy σ

/-- A sort whose type `σ` leaves alone is a sort `σ` leaves alone. -/
private theorem LSort.substOpaque_eq_of_toMonoTy {s : LSort}
    (h : s.toMonoTy.substOpaque σ = s.toMonoTy) : s.substOpaque σ = s :=
  LSort.toMonoTy_injective (by rw [LSort.toMonoTy_substOpaque, h])

/-- Reading the type variables of a type `σ` leaves alone as the sort `t`, then substituting, is
    reading them as the substituted `t`. -/
private theorem sortAt_substOpaque {τ : LMonoTy} (hτ : τ.substOpaque σ = τ) (t : LSort) :
    (τ.sortAt t).substOpaque σ = τ.sortAt (t.substOpaque σ) := by
  rw [LMonoTy.sortAt_eq_substTyVars, LMonoTy.sortAt_eq_substTyVars,
    LMonoTy.substTyVars_substOpaque, hτ]
  rfl

/-- A sort without arguments that a type `σ` leaves alone names, with its type variables read as
    `bool`, is a sort `σ` leaves alone. -/
private theorem sortAt_bool_fixed (hσ : σ.AvoidsBuiltins) {τ : LMonoTy}
    (hτ : τ.substOpaque σ = τ) {n : String} (h : τ.sortAt .bool = .tcons n []) :
    (LSort.tcons n []).substOpaque σ = .tcons n [] := by
  have hb : ∀ s, σ "bool" ≠ some s := fun _ hs => absurd (hσ _ _ hs) (by decide)
  match τ, h with
  | .ftvar _, h =>
    cases h
    cases hs : σ "bool" with
    | none => simp [LSort.substOpaque, hs]
    | some s => exact absurd hs (hb s)
  | .tcons _ [], h =>
    cases h
    cases hs : σ n with
    | none => simp [LSort.substOpaque, hs]
    | some s =>
      simp only [LMonoTy.substOpaque, hs, Option.map_some, Option.getD_some] at hτ
      simp [LSort.substOpaque, hs, LSort.toMonoTy_injective (s := s) (t := .tcons n []) hτ]
  | .tcons _ (_ :: _), h => simp [LMonoTy.sortAt, LMonoTy.sortAt.map] at h

/-- The datatype value of a ground constructor whose signature `σ` leaves alone, with its sorts
    substituted, is a datatype value of that constructor at a datatype sort exactly when the
    value is. -/
private theorem isGroundConstr_substOpaque (hσ : σ.AvoidsBuiltins) {F : Factory T}
    (hF : F.SigsFixedBy σ) {n : String} {as : List LSort} {s : LSort}
    (h : F.isGroundConstr n as s = true) :
    F.isGroundConstr n (LSort.substOpaque.map σ as) (s.substOpaque σ) = true ∧
      (s.substOpaque σ).isDataSort = s.isDataSort := by
  obtain ⟨f, hf, hc, hout, hin⟩ := FactoryG.exists_of_isGroundConstr h
  have hfix := hF f (FactoryG.getElem?_is_some_implies_mem hf)
  have hbool : LSort.bool.substOpaque σ = .bool := by
    cases hs : σ "bool" with
    | none => simp [LSort.substOpaque, hs]
    | some s => exact absurd (hσ _ _ hs) (by decide)
  have hp : (s.substOpaque σ).paramSort = s.paramSort.substOpaque σ ∧
      (s.substOpaque σ).isDataSort = s.isDataSort := by
    match s, hout with
    | .tcons _ (_ :: _), _ => simp [LSort.substOpaque, LSort.substOpaque.map, LSort.paramSort,
        LSort.isDataSort]
    | .tcons _ [], hout =>
      rw [sortAt_bool_fixed hσ (hfix _ List.mem_cons_self) hout]
      exact ⟨hbool.symm, rfl⟩
    | .bitvec _, _ => exact ⟨hbool.symm, rfl⟩
  refine ⟨?_, hp.2⟩
  have hins : ∀ ts : List LMonoTy, (∀ t ∈ ts, t.substOpaque σ = t) →
      LSort.substOpaque.map σ (ts.map (·.sortAt s.paramSort)) =
        ts.map (·.sortAt (s.paramSort.substOpaque σ)) := by
    intro ts hts
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.map_cons, LSort.substOpaque.map, List.cons.injEq]
      exact ⟨sortAt_substOpaque (hts t List.mem_cons_self) _,
        ih fun u hu => hts u (List.mem_cons_of_mem _ hu)⟩
  simp only [FactoryG.isGroundConstr, hf, hc, hp.1, Bool.true_and, Bool.and_eq_true,
    decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · rw [← sortAt_substOpaque (hfix _ List.mem_cons_self), hout]
  · rw [← hin, hins _ fun t ht => hfix t (List.mem_cons_of_mem _ ht)]

mutual
/-- **A well-typed constant whose datatype values name constructors of `F`, whose signatures `σ`
    leaves alone, keeps its datatype values at datatype sorts and names constructors of `F` after
    the substitution.** -/
theorem LConst.ctorsIn_substOpaque (hσ : σ.AvoidsBuiltins) {F : Factory T}
    (hF : F.SigsFixedBy σ) :
    ∀ c : LConst, c.wt = true → c.ctorsIn F = true →
      c.dataSortsKept σ = true ∧ (c.substOpaque σ).ctorsIn F = true
  | .intConst _, _, _ | .strConst _ _, _, _ | .rationalConst _, _, _ | .bitvecConst _ _, _, _
  | .boolConst _, _, _ => ⟨rfl, rfl⟩
  | .mapConst k v d ⟨es⟩, hw, hc => by
    simp only [LConst.wt, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [LConst.ctorsIn, Bool.and_eq_true] at hc
    have h1 := LConst.ctorsIn_substOpaque hσ hF d hw.1.1 hc.1
    have h2 := LConst.ctorsInEntries_substOpaque hσ hF k v es hw.2 hc.2
    simp only [LConst.dataSortsKept, LConst.substOpaque, LConst.ctorsIn, Bool.and_eq_true]
    exact ⟨⟨h1.1, h2.1⟩, h1.2, h2.2⟩
  | .sequenceConst a ⟨es⟩, hw, hc => by
    simp only [LConst.wt] at hw
    simp only [LConst.ctorsIn] at hc
    have h := LConst.ctorsInElems_substOpaque hσ hF a es hw hc
    simp only [LConst.dataSortsKept, LConst.substOpaque, LConst.ctorsIn]
    exact h
  | .dataConst n as s ⟨es⟩, hw, hc => by
    simp only [LConst.wt, Bool.and_eq_true] at hw
    simp only [LConst.ctorsIn, Bool.and_eq_true] at hc
    obtain ⟨hg, hd⟩ := isGroundConstr_substOpaque hσ hF hc.1
    have h := LConst.ctorsInArgs_substOpaque hσ hF as es hw.2 hc.2
    simp only [LConst.dataSortsKept, LConst.substOpaque, LConst.ctorsIn, Bool.and_eq_true, hd]
    exact ⟨⟨hw.1, h.1⟩, hg, h.2⟩
/-- `LConst.ctorsIn_substOpaque` for the entries of a map literal. -/
theorem LConst.ctorsInEntries_substOpaque (hσ : σ.AvoidsBuiltins) {F : Factory T}
    (hF : F.SigsFixedBy σ) : ∀ (k v : LSort) (es : List (LConst × LConst)),
      LConst.wtEntries k v es = true → LConst.ctorsInEntries F es = true →
      LConst.dataSortsKeptEntries σ es = true ∧
        LConst.ctorsInEntries F (LConst.substOpaqueEntries σ es) = true
  | _, _, [], _, _ => ⟨rfl, rfl⟩
  | k, v, (a, b) :: r, hw, hc => by
    simp only [LConst.wtEntries, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [LConst.ctorsInEntries, Bool.and_eq_true] at hc
    have ha := LConst.ctorsIn_substOpaque hσ hF a hw.1.1.1.1 hc.1.1
    have hb := LConst.ctorsIn_substOpaque hσ hF b hw.1.1.2 hc.1.2
    have hr := LConst.ctorsInEntries_substOpaque hσ hF k v r hw.2 hc.2
    simp only [LConst.dataSortsKeptEntries, LConst.substOpaqueEntries, LConst.ctorsInEntries,
      Bool.and_eq_true]
    exact ⟨⟨⟨ha.1, hb.1⟩, hr.1⟩, ⟨ha.2, hb.2⟩, hr.2⟩
/-- `LConst.ctorsIn_substOpaque` for the elements of a sequence literal. -/
theorem LConst.ctorsInElems_substOpaque (hσ : σ.AvoidsBuiltins) {F : Factory T}
    (hF : F.SigsFixedBy σ) : ∀ (a : LSort) (es : List LConst),
      LConst.wtElems a es = true → LConst.ctorsInElems F es = true →
      LConst.dataSortsKeptElems σ es = true ∧
        LConst.ctorsInElems F (LConst.substOpaqueElems σ es) = true
  | _, [], _, _ => ⟨rfl, rfl⟩
  | a, e :: r, hw, hc => by
    simp only [LConst.wtElems, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [LConst.ctorsInElems, Bool.and_eq_true] at hc
    have he := LConst.ctorsIn_substOpaque hσ hF e hw.1.1 hc.1
    have hr := LConst.ctorsInElems_substOpaque hσ hF a r hw.2 hc.2
    simp only [LConst.dataSortsKeptElems, LConst.substOpaqueElems, LConst.ctorsInElems,
      Bool.and_eq_true]
    exact ⟨⟨he.1, hr.1⟩, he.2, hr.2⟩
/-- `LConst.ctorsIn_substOpaque` for the arguments of a datatype value. -/
theorem LConst.ctorsInArgs_substOpaque (hσ : σ.AvoidsBuiltins) {F : Factory T}
    (hF : F.SigsFixedBy σ) : ∀ (ss : List LSort) (es : List LConst),
      LConst.wtArgs ss es = true → LConst.ctorsInElems F es = true →
      LConst.dataSortsKeptElems σ es = true ∧
        LConst.ctorsInElems F (LConst.substOpaqueElems σ es) = true
  | [], [], _, _ => ⟨rfl, rfl⟩
  | [], _ :: _, hw, _ | _ :: _, [], hw, _ => by simp [LConst.wtArgs] at hw
  | s :: ss, e :: r, hw, hc => by
    simp only [LConst.wtArgs, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [LConst.ctorsInElems, Bool.and_eq_true] at hc
    have he := LConst.ctorsIn_substOpaque hσ hF e hw.1.1 hc.1
    have hr := LConst.ctorsInArgs_substOpaque hσ hF ss r hw.2 hc.2
    simp only [LConst.dataSortsKeptElems, LConst.substOpaqueElems, LConst.ctorsInElems,
      Bool.and_eq_true]
    exact ⟨⟨he.1, hr.1⟩, he.2, hr.2⟩
end

end Ctors

/-! ### Models -/

/-- Lists of sorts denoting equal types position by position. -/
def SortsEq (tc₁ tc₂ : TyConstrInterp) : List LSort → List LSort → Prop
  | [], [] => True
  | a :: as, b :: bs => SortDenote tc₁ a = SortDenote tc₂ b ∧ SortsEq tc₁ tc₂ as bs
  | _, _ => False

/-- Iterated arrows over sorts denoting equal types denote equal types. -/
private theorem mkArrow_denote_eq {tc₁ tc₂ : TyConstrInterp} {r r' : LSort}
    (hr : SortDenote tc₁ r = SortDenote tc₂ r') :
    ∀ (as bs : List LSort), SortsEq tc₁ tc₂ as bs →
      SortDenote tc₁ (LSort.mkArrow r as) = SortDenote tc₂ (LSort.mkArrow r' bs)
  | [], [], _ => hr
  | a :: as, b :: bs, hs => by
    obtain ⟨h, hs⟩ : SortDenote tc₁ a = SortDenote tc₂ b ∧ SortsEq tc₁ tc₂ as bs := hs
    show (SortDenote tc₁ a → SortDenote tc₁ (LSort.mkArrow r as)) =
      (SortDenote tc₂ b → SortDenote tc₂ (LSort.mkArrow r' bs))
    rw [h, mkArrow_denote_eq hr as bs hs]
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- Applying related functions to related arguments gives related results, over sorts denoting
    equal types. -/
theorem applyArgs_heq_of_sortsEq {tc₁ tc₂ : TyConstrInterp} {r r' : LSort}
    (hr : SortDenote tc₁ r = SortDenote tc₂ r') :
    ∀ (as bs : List LSort), SortsEq tc₁ tc₂ as bs →
      ∀ (f : SortDenote tc₁ (LSort.mkArrow r as)) (f' : SortDenote tc₂ (LSort.mkArrow r' bs))
        (xs : HList (SortDenote tc₁) as) (ys : HList (SortDenote tc₂) bs),
        HEq f f' → HList.ArgsHEq xs ys →
        HEq (SortDenote.applyArgs tc₁ f xs) (SortDenote.applyArgs tc₂ f' ys)
  | [], [], _, f, f', .nil, .nil, hf, _ => hf
  | a :: as, b :: bs, hs, f, f', .cons x xs, .cons y ys, hf, hxy => by
    obtain ⟨h, hs⟩ : SortDenote tc₁ a = SortDenote tc₂ b ∧ SortsEq tc₁ tc₂ as bs := hs
    obtain ⟨hxy, hrest⟩ : HEq x y ∧ HList.ArgsHEq xs ys := hxy
    simp only [SortDenote.applyArgs]
    exact applyArgs_heq_of_sortsEq hr as bs hs (f x) (f' y) xs ys
      (heq_app h (mkArrow_denote_eq hr as bs hs) hf hxy) hrest
  | [], _ :: _, h, _, _, _, _, _, _ | _ :: _, [], h, _, _, _, _, _, _ => h.elim

/-- Every list of values of sorts has a related list at sorts denoting the same types. -/
theorem exists_argsHEq {tc₁ tc₂ : TyConstrInterp} :
    ∀ (as bs : List LSort), SortsEq tc₁ tc₂ as bs → ∀ xs : HList (SortDenote tc₁) as,
      ∃ ys : HList (SortDenote tc₂) bs, HList.ArgsHEq xs ys
  | [], [], _, .nil => ⟨.nil, trivial⟩
  | a :: as, b :: bs, hs, .cons x xs => by
    obtain ⟨h, hs⟩ : SortDenote tc₁ a = SortDenote tc₂ b ∧ SortsEq tc₁ tc₂ as bs := hs
    obtain ⟨ys, hys⟩ := exists_argsHEq as bs hs xs
    exact ⟨.cons (cast h x) ys, (cast_heq h x).symm, hys⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim

/-- The value a binding gives a name is the value at its first position. -/
private theorem withArgs_at {T : LExprParams} [DecidableEq T.IDMeta] {tc : TyConstrInterp}
    (fv : IdentInterp T tc) (bs : List (Identifier T.IDMeta × LSort))
    (vals : HList (SortDenote tc) (bs.map Prod.snd)) {x : Identifier T.IDMeta} {s : LSort}
    {i : Nat} (hnd : (bs.map Prod.fst).Nodup) (hx : (bs.map Prod.fst)[i]? = some x)
    (hs : (bs.map Prod.snd)[i]? = some s) :
    (fv.withArgs bs vals) x s = vals.get i hs := by
  refine IdentInterp.withArgs_get tc fv bs vals x s i hx hs fun j hj hjx => ?_
  have hi : i < (bs.map Prod.fst).length := (List.getElem?_eq_some_iff.mp hx).1
  have hj' : j < (bs.map Prod.fst).length := by omega
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hx
  rw [List.getElem?_eq_getElem hj', Option.some.injEq] at hjx
  have := hnd.eq_of_getElem_eq hj' hi (hjx.trans hx.symm)
  omega

include hσ in
/-- The sorts of bindings of types that `σ` leaves alone, valued at `vt` and at
    `vt.substOpaque σ`, denote the same types under the substituted and the original
    interpretation. -/
private theorem sortsEq_bindings (vt : TyVarVal) :
    ∀ (l : List (Identifier T.IDMeta × LMonoTy)), (∀ p ∈ l, p.2.substOpaque σ = p.2) →
      SortsEq (tc.substOpaque σ) tc
        ((l.map fun (id, ty) => (id, LMonoTy.substTyVars vt ty)).map Prod.snd)
        ((l.map fun (id, ty) => (id, LMonoTy.substTyVars (vt.substOpaque σ) ty)).map Prod.snd)
  | [], _ => trivial
  | p :: l, hl => by
    refine ⟨?_, sortsEq_bindings vt l fun q hq => hl q (List.mem_cons_of_mem _ hq)⟩
    show SortDenote _ (p.2.substTyVars vt) = SortDenote _ (p.2.substTyVars (vt.substOpaque σ))
    rw [SortDenote_substOpaque hσ, LMonoTy.substTyVars_substOpaque, hl p List.mem_cons_self]

/-- Substituting the sorts of bindings of types that `σ` leaves alone, valued at `vt`, gives
    their sorts valued at `vt.substOpaque σ`. -/
private theorem substOpaque_map_bindings (vt : TyVarVal) :
    ∀ (l : List (Identifier T.IDMeta × LMonoTy)), (∀ p ∈ l, p.2.substOpaque σ = p.2) →
      LSort.substOpaque.map σ
          ((l.map fun (id, ty) => (id, LMonoTy.substTyVars vt ty)).map Prod.snd) =
        (l.map fun (id, ty) => (id, LMonoTy.substTyVars (vt.substOpaque σ) ty)).map Prod.snd
  | [], _ => rfl
  | p :: l, hl => by
    simp only [List.map_cons, LSort.substOpaque.map, List.cons.injEq]
    exact ⟨by rw [LMonoTy.substTyVars_substOpaque, hl p List.mem_cons_self],
      substOpaque_map_bindings vt l fun q hq => hl q (List.mem_cons_of_mem _ hq)⟩

/-- The name and sort at a position of the bindings of a list of typed names. -/
private theorem bindings_at {L : List (Identifier T.IDMeta × LMonoTy)} {i : Nat}
    {x : Identifier T.IDMeta} {ty : LMonoTy} (vt' : TyVarVal) (hi : L[i]? = some (x, ty)) :
    ((L.map fun x => (x.fst, LMonoTy.substTyVars vt' x.snd)).map Prod.fst)[i]? = some x ∧
    ((L.map fun x => (x.fst, LMonoTy.substTyVars vt' x.snd)).map Prod.snd)[i]? =
      some (ty.substTyVars vt') := by
  simp [List.getElem?_map, hi]

/-- The bindings of a list of typed names with distinct names have distinct names. -/
private theorem nodup_bindings {L : List (Identifier T.IDMeta × LMonoTy)} (vt' : TyVarVal)
    (hnd : (L.map (·.1)).Nodup) :
    ((L.map fun x => (x.fst, LMonoTy.substTyVars vt' x.snd)).map Prod.fst).Nodup := by
  simpa [List.map_map, Function.comp_def] using hnd

section
variable {T : LExprParams} [DecidableEq T.IDMeta]

/-- **Function bodies stay consistent under the substituted interpretation**: when `σ` leaves the
    function's signature and body alone, the body's constants keep their datatype values at
    datatype sorts, the body reads each free variable at its parameter's type, and the parameters
    have distinct names. -/
theorem interpConsistentBody_substOpaque [hinh : TyConstrInterp.AllInhabited tc]
    {f : LFunc T} {body : LExprM T}
    (hsig : f.SigFixedBy σ)
    (hbody : body.substOpaque σ = body) (hk : ∀ c ∈ body.getConsts, c.dataSortsKept σ = true)
    (hann : ∀ x ty, (x, some ty) ∈ body.freeVars → (x, ty) ∈ f.inputs.toList)
    (hnd : (f.inputs.toList.map (·.1)).Nodup)
    (h : LFuncG.InterpConsistentBody tc op f body) :
    LFuncG.InterpConsistentBody (tc.substOpaque σ) (op.substOpaque hσ) f body := by
  intro vt fv'
  dsimp only
  intro hb args'
  have hin : ∀ p ∈ f.inputs.toList, p.2.substOpaque σ = p.2 := fun p hp =>
    hsig p.2 (List.mem_cons_of_mem _ (by
      rw [ListMap.values_eq_map_snd]; exact List.mem_map_of_mem hp))
  have hout : f.output.substOpaque σ = f.output := hsig _ List.mem_cons_self
  obtain ⟨argsσ, hargs⟩ := exists_argsHEq _ _ (sortsEq_bindings hσ tc vt f.inputs hin) args'
  let fv0 : FreeVarVal T tc := fun _ s => (SortDenote.inhabited tc hinh.inhabited s).default
  have hM := h (vt.substOpaque σ) fv0 hb argsσ
  dsimp only at hM
  have hL : HEq
      (SortDenote.applyArgs (tc.substOpaque σ)
        (OpInterp.substOpaque hσ op f.name.name ((LMonoTy.substTyVars vt f.output).mkArrow
          (List.map Prod.snd (List.map (fun x => (x.fst, LMonoTy.substTyVars vt x.snd))
            f.inputs)))) args')
      (SortDenote.applyArgs tc
        (op f.name.name ((LMonoTy.substTyVars (vt.substOpaque σ) f.output).mkArrow
          (List.map Prod.snd (List.map (fun x =>
            (x.fst, LMonoTy.substTyVars (vt.substOpaque σ) x.snd)) f.inputs)))) argsσ) := by
    refine applyArgs_heq_of_sortsEq ?_ _ _ (sortsEq_bindings hσ tc vt f.inputs hin) _ _ _ _ ?_
      hargs
    · rw [SortDenote_substOpaque hσ, LMonoTy.substTyVars_substOpaque, hout]
    · refine (cast_heq _ _).trans ?_
      rw [LSort.mkArrow_substOpaque, LMonoTy.substTyVars_substOpaque, hout,
        substOpaque_map_bindings vt f.inputs hin]
  have hR : HEq
      (LExpr.denote (tc.substOpaque σ) (op.substOpaque hσ)
        (IdentInterp.withArgs fv' (List.map (fun x => (x.fst, LMonoTy.substTyVars vt x.snd))
          f.inputs) args') vt HList.nil body f.output hb)
      (LExpr.denote tc op
        (IdentInterp.withArgs fv0 (List.map (fun x =>
          (x.fst, LMonoTy.substTyVars (vt.substOpaque σ) x.snd)) f.inputs) argsσ)
        (vt.substOpaque σ) HList.nil body f.output hb) := by
    have hnd' := nodup_bindings vt hnd
    have hndσ := nodup_bindings (vt.substOpaque σ) hnd
    rw [denote_ext (tcInterp := tc.substOpaque σ) (vt := vt)
      (fvarVal₂ := IdentInterp.substOpaque hσ (IdentInterp.withArgs fv0 (List.map (fun x =>
          (x.fst, LMonoTy.substTyVars (vt.substOpaque σ) x.snd)) f.inputs) argsσ))
      (fun _ _ _ => rfl) ?_ (fun _ _ h1 _ _ => by simp at h1) (fun _ _ _ _ => rfl) hb hb]
    · refine (denote_substOpaque hσ tc op _ vt body hb (LExpr.HasTypeA.substOpaque hσ hb hk)
        .nil .nil hk trivial).trans ?_
      exact denote_heq_congr hbody hout _ _
    · intro x ty hx
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (hann x ty hx)
      obtain ⟨hk', hs'⟩ := bindings_at vt hi
      obtain ⟨hkσ, hsσ⟩ := bindings_at (vt.substOpaque σ) hi
      have hty : (ty.substTyVars vt).substOpaque σ = ty.substTyVars (vt.substOpaque σ) := by
        rw [LMonoTy.substTyVars_substOpaque, hin (x, ty) (List.mem_of_getElem? hi)]
      apply eq_of_heq
      rw [withArgs_at fv' _ args' hnd' hk' hs']
      refine (hargs.get i hs' hsσ).trans ?_
      refine HEq.trans ?_ (cast_heq _ _).symm
      rw [hty, withArgs_at fv0 _ argsσ hndσ hkσ hsσ]
  exact eq_of_heq (hL.trans ((heq_of_eq hM).trans hR.symm))
end

/-! ### Evaluator consistency -/

section Eval
open Strata.Util (HMap HMaps)
variable {T : LExprParams} [DecidableEq T.IDMeta]

omit [DecidableEq T.IDMeta] in
/-- The constants of a substituted expression are the substituted constants. -/
theorem LExpr.getConsts_substOpaque (e : LExprM T) :
    (e.substOpaque σ).getConsts = e.getConsts.map (LConst.substOpaque σ) := by
  induction e <;> simp_all [LExpr.substOpaque]

omit [DecidableEq T.IDMeta] in
/-- Substituting after a type substitution on types `σ` leaves alone is a type substitution. -/
theorem exists_subst_substOpaque (S : Subst) (tys : List LMonoTy)
    (hfix : ∀ ty ∈ tys, ty.substOpaque σ = ty) :
    ∃ R : Subst, ∀ ty ∈ tys, (ty.subst S).substOpaque σ = ty.subst R := by
  let R : Subst := [HMap.ofList ((tys.flatMap LMonoTy.freeVars).map fun v =>
    (v, ((LMonoTy.ftvar v).subst S).substOpaque σ))]
  refine ⟨R, fun ty hty => LMonoTy.substOpaque_subst S R ty (hfix ty hty) fun v hv => ?_⟩
  rw [LMonoTy.subst_unfold]
  show (match HMaps.find? R v with | some sty => sty | none => LMonoTy.ftvar v) = _
  rw [HMaps.find?_single_scope,
    HMap.find?_ofList_self_map _ _ v (List.mem_flatMap.mpr ⟨ty, hty, hv⟩)]

omit [DecidableEq T.IDMeta] in
/-- Related lists of values of expressions at equal lists of types. -/
theorem denoteArgs_heq_congr {tc : TyConstrInterp} {op : OpInterp tc} {fv : FreeVarVal T tc}
    {vt : TyVarVal} {args : List (LExprM T)} {tys tys' : List LMonoTy} (h : tys = tys')
    (hA : List.Rel₂ (LExpr.HasTypeA []) args tys)
    (hA' : List.Rel₂ (LExpr.HasTypeA []) args tys') :
    HList.ArgsHEq (denoteArgs tc op fv vt .nil args tys hA)
      (denoteArgs tc op fv vt .nil args tys' hA') := by
  subst h
  induction args generalizing tys with
  | nil => cases tys with
    | nil => trivial
    | cons _ _ => cases hA
  | cons a as ih => cases tys with
    | nil => cases hA
    | cons t ts => exact ⟨.rfl, ih hA.tail hA'.tail⟩

end Eval

section Eval2
variable {T : LExprParams}

/-- `denote_substOpaque` for a closed-context expression whose free variables the substituted
    valuation of `fv₀` values as `fv'` does. -/
theorem denote_substOpaque_of_agree (fv' : FreeVarVal T (tc.substOpaque σ)) (fv₀ : FreeVarVal T tc)
    (vt : TyVarVal) {e : LExprM T} {τ : LMonoTy} (h : LExpr.HasTypeA [] e τ)
    (h' : LExpr.HasTypeA [] (e.substOpaque σ) (τ.substOpaque σ))
    (hk : ∀ c ∈ e.getConsts, c.dataSortsKept σ = true)
    (hfv : ∀ x ty, (x, some ty) ∈ e.freeVars →
      fv' x (ty.substTyVars vt) = (fv₀.substOpaque hσ) x (ty.substTyVars vt)) :
    HEq (LExpr.denote (tc.substOpaque σ) (op.substOpaque hσ) fv' vt .nil e τ h)
      (LExpr.denote tc op fv₀ (vt.substOpaque σ) .nil (e.substOpaque σ) (τ.substOpaque σ) h') := by
  rw [denote_ext (tcInterp := tc.substOpaque σ) (vt := vt) (fvarVal₂ := fv₀.substOpaque hσ)
    (fun _ _ _ => rfl) hfv (fun _ _ h1 _ _ => by simp at h1) (fun _ _ _ _ => rfl) h h]
  exact denote_substOpaque hσ tc op fv₀ vt e h h' .nil .nil hk trivial

/-- `denote_substOpaque_of_agree` for lists of arguments. -/
theorem denoteArgs_substOpaque (fv' : FreeVarVal T (tc.substOpaque σ)) (fv₀ : FreeVarVal T tc)
    (vt : TyVarVal) :
    ∀ (args : List (LExprM T)) (tys : List LMonoTy)
      (hA : List.Rel₂ (LExpr.HasTypeA []) args tys)
      (hA' : List.Rel₂ (LExpr.HasTypeA []) (args.map (LExpr.substOpaque σ))
        (tys.map (LMonoTy.substOpaque σ))),
      (∀ a ∈ args, ∀ c ∈ a.getConsts, c.dataSortsKept σ = true) →
      (∀ a ∈ args, ∀ x ty, (x, some ty) ∈ a.freeVars →
        fv' x (ty.substTyVars vt) = (fv₀.substOpaque hσ) x (ty.substTyVars vt)) →
      HList.ArgsHEq (denoteArgs (tc.substOpaque σ) (op.substOpaque hσ) fv' vt .nil args tys hA)
        (denoteArgs tc op fv₀ (vt.substOpaque σ) .nil (args.map (LExpr.substOpaque σ))
          (tys.map (LMonoTy.substOpaque σ)) hA')
  | [], [], _, _, _, _ => trivial
  | a :: as, t :: ts, hA, hA', hk, hfv =>
    ⟨denote_substOpaque_of_agree hσ tc op fv' fv₀ vt hA.head hA'.head (hk a List.mem_cons_self)
        (hfv a List.mem_cons_self),
      denoteArgs_substOpaque fv' fv₀ vt as ts hA.tail hA'.tail
        (fun b hb => hk b (List.mem_cons_of_mem _ hb))
        (fun b hb => hfv b (List.mem_cons_of_mem _ hb))⟩
  | [], _ :: _, hA, _, _, _ | _ :: _, [], hA, _, _, _ => by cases hA

end Eval2

section Eval3
variable {T : LExprParams}

/-- The free-variable occurrences of a call's result and arguments. -/
@[expose] def callOccs (res : LExprM T) (args : List (LExprM T)) :
    List (Identifier T.IDMeta × Option LMonoTy) :=
  (res :: args).flatMap LExpr.freeVars

open Classical in
/-- A valuation for the original interpretation giving each name occurring in `occ` at a single
    type `ty` the value `fv'` gives it at `ty`, read at the substituted sort. -/
noncomputable def pullbackFv [hinh : TyConstrInterp.AllInhabited tc]
    (fv' : FreeVarVal T (tc.substOpaque σ)) (vt : TyVarVal)
    (occ : List (Identifier T.IDMeta × Option LMonoTy)) : FreeVarVal T tc := fun x s =>
  if h : ∃ ty, (x, some ty) ∈ occ ∧ (ty.substTyVars vt).substOpaque σ = s then
    (Classical.choose_spec h).2 ▸
      cast (SortDenote_substOpaque hσ tc _) (fv' x ((Classical.choose h).substTyVars vt))
  else (SortDenote.inhabited tc hinh.inhabited s).default

/-- `pullbackFv`, read through the substitution, values each occurrence as `fv'` does, when each
    name occurs at one type. -/
theorem pullbackFv_agree [TyConstrInterp.AllInhabited tc] (fv' : FreeVarVal T (tc.substOpaque σ))
    (vt : TyVarVal) {occ : List (Identifier T.IDMeta × Option LMonoTy)}
    (hU : ∀ x t₁ t₂, (x, some t₁) ∈ occ → (x, some t₂) ∈ occ → t₁ = t₂) {x : Identifier T.IDMeta}
    {ty : LMonoTy} (hx : (x, some ty) ∈ occ) :
    fv' x (ty.substTyVars vt) =
      ((pullbackFv hσ tc fv' vt occ).substOpaque hσ) x (ty.substTyVars vt) := by
  have hex : ∃ t, (x, some t) ∈ occ ∧ (t.substTyVars vt).substOpaque σ =
      (ty.substTyVars vt).substOpaque σ := ⟨ty, hx, rfl⟩
  have hc : Classical.choose hex = ty := hU _ _ _ (Classical.choose_spec hex).1 hx
  apply eq_of_heq
  show HEq _ (SortDenote.ofSubstOpaque hσ (pullbackFv hσ tc fv' vt occ x _))
  refine HEq.trans ?_ (cast_heq _ _).symm
  unfold pullbackFv
  rw [dite_eq_left hex]
  refine HEq.trans ?_ (eqRec_heq _ _).symm
  refine HEq.trans ?_ (cast_heq _ _).symm
  rw [hc]

end Eval3

section Eval4
variable {T : LExprParams} [DecidableEq T.IDMeta]

omit [DecidableEq T.IDMeta] in
/-- Every element of a list related to another by `R` is related to some element. -/
private theorem rel₂_mem {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Rel₂ R l₁ l₂ → ∀ a ∈ l₁, ∃ b, R a b
  | [], [], .nil, _, ha => by cases ha
  | _ :: _, _ :: _, .cons h hs, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, h⟩
    · exact rel₂_mem hs a ha

omit [DecidableEq T.IDMeta] in
/-- `List.Rel₂` along a map on both sides. -/
private theorem rel₂_map {α β α' β' : Type} {R : α → β → Prop} {R' : α' → β' → Prop}
    {f : α → α'} {g : β → β'} (hfg : ∀ a b, R a b → R' (f a) (g b)) :
    ∀ {l₁ : List α} {l₂ : List β}, List.Rel₂ R l₁ l₂ → List.Rel₂ R' (l₁.map f) (l₂.map g)
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons (hfg _ _ h) (rel₂_map hfg hs)

omit [DecidableEq T.IDMeta] in
/-- Substitution keeps the typing of a list of closed expressions whose constants keep their
    datatype values at datatype sorts. -/
private theorem rel₂_substOpaque (hσ : σ.AvoidsBuiltins) :
    ∀ {args : List (LExprM T)} {tys : List LMonoTy},
      List.Rel₂ (LExpr.HasTypeA []) args tys →
      (∀ a ∈ args, ∀ c ∈ a.getConsts, c.dataSortsKept σ = true) →
      List.Rel₂ (LExpr.HasTypeA []) (args.map (LExpr.substOpaque σ))
        (tys.map (LMonoTy.substOpaque σ))
  | [], [], .nil, _ => .nil
  | a :: _, _ :: _, .cons h hs, hk =>
    .cons (by simpa using LExpr.HasTypeA.substOpaque hσ h (hk a List.mem_cons_self))
      (rel₂_substOpaque hσ hs fun b hb => hk b (List.mem_cons_of_mem _ hb))

omit [DecidableEq T.IDMeta] in
/-- Substituting the sorts of types valued at `vt` is valuing the substituted types at
    `vt.substOpaque σ`. -/
private theorem substOpaque_map_substTyVars (vt : TyVarVal) :
    ∀ l : List LMonoTy, LSort.substOpaque.map σ (l.map (LMonoTy.substTyVars vt)) =
      (l.map (LMonoTy.substOpaque σ)).map (LMonoTy.substTyVars (vt.substOpaque σ))
  | [] => rfl
  | t :: l => by
    simp only [List.map_cons, LSort.substOpaque.map, LMonoTy.substTyVars_substOpaque,
      substOpaque_map_substTyVars vt l]

omit [DecidableEq T.IDMeta] in
include hσ in
/-- The sorts of types valued at `vt` and of their substitutions valued at `vt.substOpaque σ`
    denote the same types under the substituted and the original interpretation. -/
private theorem sortsEq_map (vt : TyVarVal) :
    ∀ l : List LMonoTy, SortsEq (tc.substOpaque σ) tc (l.map (LMonoTy.substTyVars vt))
      ((l.map (LMonoTy.substOpaque σ)).map (LMonoTy.substTyVars (vt.substOpaque σ)))
  | [] => trivial
  | t :: l => ⟨by rw [SortDenote_substOpaque hσ, LMonoTy.substTyVars_substOpaque],
    sortsEq_map vt l⟩

/-- **A call of a concrete evaluator in which each free-variable name has one type is consistent
    under the substituted interpretation**, when the function's signature and the factory's are
    left alone by `σ` and the evaluator is natural and keeps datatype values naming
    constructors. -/
theorem interpConsistentEval_call_substOpaque [hinh : TyConstrInterp.AllInhabited tc]
    {F : Factory T} (hF : F.SigsFixedBy σ) {f : LFunc T} {ceval : ConcreteEval T}
    (hsig : f.SigFixedBy σ)
    (hce : f.concreteEval = some ceval) (hnat : f.ConcreteEvalNatural)
    (hkeep : f.EvalKeepsCtorsIn) (h : LFuncG.InterpConsistentEval tc op F f ceval)
    (vt : TyVarVal) (fv' : FreeVarVal T (tc.substOpaque σ)) (md : T.Metadata) (S : Subst)
    (args : List (LExprM T)) (res : LExprM T)
    (heval : ceval md (some (f.instTy S)) args = some res)
    (hgA : ∀ a ∈ args, a.CtorsIn F) (hgR : res.CtorsIn F)
    (hU : ∀ x t₁ t₂, (x, some t₁) ∈ callOccs res args → (x, some t₂) ∈ callOccs res args →
      t₁ = t₂)
    (hA : List.Rel₂ (LExpr.HasTypeA []) args ((f.inputs.map Prod.snd).map (LMonoTy.subst S)))
    (hR : LExpr.HasTypeA [] res (LMonoTy.subst S f.output)) :
    LExpr.denote (tc.substOpaque σ) (op.substOpaque hσ) fv' vt .nil res (f.output.subst S) hR =
      SortDenote.applyArgs (tc.substOpaque σ) ((op.substOpaque hσ) f.name.name
        (LSort.mkArrow ((f.output.subst S).substTyVars vt)
          (((f.inputs.map Prod.snd).map (LMonoTy.subst S)).map (LMonoTy.substTyVars vt))))
        (denoteArgs (tc.substOpaque σ) (op.substOpaque hσ) fv' vt .nil args _ hA) := by
  let fv₀ := pullbackFv hσ tc fv' vt (callOccs res args)
  have hagR : ∀ x ty, (x, some ty) ∈ res.freeVars →
      fv' x (ty.substTyVars vt) = (fv₀.substOpaque hσ) x (ty.substTyVars vt) := fun x ty hx =>
    pullbackFv_agree hσ tc fv' vt hU (List.mem_flatMap.mpr ⟨res, List.mem_cons_self, hx⟩)
  have hagA : ∀ a ∈ args, ∀ x ty, (x, some ty) ∈ a.freeVars →
      fv' x (ty.substTyVars vt) = (fv₀.substOpaque hσ) x (ty.substTyVars vt) := fun a ha x ty hx =>
    pullbackFv_agree hσ tc fv' vt hU
      (List.mem_flatMap.mpr ⟨a, List.mem_cons_of_mem _ ha, hx⟩)
  have hwA : ∀ a ∈ args, ∀ c ∈ a.getConsts, c.wt = true := fun a ha => by
    obtain ⟨t, ht⟩ := rel₂_mem hA a ha
    exact ht.consts_wt
  have hcA : ∀ a ∈ args, ∀ c ∈ a.getConsts,
      c.dataSortsKept σ = true ∧ (c.substOpaque σ).ctorsIn F = true := fun a ha c hc =>
    LConst.ctorsIn_substOpaque hσ hF c (hwA a ha c hc) (hgA a ha c hc)
  have hcR : ∀ c ∈ res.getConsts,
      c.dataSortsKept σ = true ∧ (c.substOpaque σ).ctorsIn F = true := fun c hc =>
    LConst.ctorsIn_substOpaque hσ hF c (hR.consts_wt c hc) (hgR c hc)
  -- The evaluator on the substituted call.
  obtain ⟨res', heval', hden⟩ := hnat ceval hce σ hσ hsig md _ args res ⟨S, rfl, hA⟩
    (fun a ha c hc => (hcA a ha c hc).1) heval
  obtain ⟨R, hRS⟩ := exists_subst_substOpaque (σ := σ) S (f.output :: f.inputs.values) hsig
  have hin : ∀ ty ∈ f.inputs.map Prod.snd, (ty.subst S).substOpaque σ = ty.subst R :=
    fun ty hty => hRS ty (List.mem_cons_of_mem _ (by rwa [ListMap.values_eq_map_snd]))
  have hout := hRS f.output List.mem_cons_self
  have hinsR : ((f.inputs.map Prod.snd).map (LMonoTy.subst S)).map (LMonoTy.substOpaque σ) =
      (f.inputs.map Prod.snd).map (LMonoTy.subst R) := by
    rw [List.map_map]; exact List.map_congr_left fun ty hty => hin ty hty
  have hinst : (f.instTy S).substOpaque σ = f.instTy R := by
    simp only [LFuncG.instTy, LMonoTy.mkArrow'_substOpaque, hout, hinsR]
  rw [Option.map_some, hinst] at heval'
  have hAso : List.Rel₂ (LExpr.HasTypeA []) (args.map (LExpr.substOpaque σ))
      (((f.inputs.map Prod.snd).map (LMonoTy.subst S)).map (LMonoTy.substOpaque σ)) := by
    exact rel₂_substOpaque hσ hA fun a ha c hc => (hcA a ha c hc).1
  have hRso := LExpr.HasTypeA.substOpaque hσ hR fun c hc => (hcR c hc).1
  obtain ⟨hR', hdenEq⟩ := hden _ hRso
  have hR'' : LExpr.HasTypeA [] res' (LMonoTy.subst R f.output) := hout ▸ hR'
  have hA' : List.Rel₂ (LExpr.HasTypeA []) (args.map (LExpr.substOpaque σ))
      ((f.inputs.map Prod.snd).map (LMonoTy.subst R)) := hinsR ▸ hAso
  have hgA' : ∀ a ∈ args.map (LExpr.substOpaque σ), a.CtorsIn F := by
    intro a ha c hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    rw [LExpr.getConsts_substOpaque] at hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    exact (hcA b hb c' hc').2
  have hgR' := hkeep F ceval hce md _ _ res' heval' hgA'
  have hM := h (vt.substOpaque σ) fv₀ md R (args.map (LExpr.substOpaque σ)) res' heval' hgA' hgR'
    hA' hR''
  have e1 := denote_substOpaque_of_agree hσ tc op fv' fv₀ vt hR hRso
    (fun c hc => (hcR c hc).1) hagR
  have e2 := hdenEq tc op fv₀ (vt.substOpaque σ)
  have e3 := denote_heq_congr (op := op) (fv := fv₀) (vt := vt.substOpaque σ) (bv := .nil)
    (rfl : res' = res') hout hR' hR''
  have hargs := (denoteArgs_substOpaque hσ tc op fv' fv₀ vt args _ hA hAso
    (fun a ha c hc => (hcA a ha c hc).1) hagA).trans (denoteArgs_heq_congr hinsR hAso hA')
  have hop : HEq ((op.substOpaque hσ) f.name.name
      (LSort.mkArrow ((f.output.subst S).substTyVars vt)
        (((f.inputs.map Prod.snd).map (LMonoTy.subst S)).map (LMonoTy.substTyVars vt))))
      (op f.name.name (LSort.mkArrow ((f.output.subst R).substTyVars (vt.substOpaque σ))
        (((f.inputs.map Prod.snd).map (LMonoTy.subst R)).map
          (LMonoTy.substTyVars (vt.substOpaque σ))))) := by
    refine (cast_heq _ _).trans ?_
    rw [LSort.mkArrow_substOpaque, LMonoTy.substTyVars_substOpaque, hout,
      substOpaque_map_substTyVars, hinsR]
  have hr : SortDenote (tc.substOpaque σ) ((f.output.subst S).substTyVars vt) =
      SortDenote tc ((f.output.subst R).substTyVars (vt.substOpaque σ)) := by
    rw [SortDenote_substOpaque hσ, LMonoTy.substTyVars_substOpaque, hout]
  have hsorts := sortsEq_map hσ tc vt ((f.inputs.map Prod.snd).map (LMonoTy.subst S))
  rw [hinsR] at hsorts
  have e4 := applyArgs_heq_of_sortsEq hr _ _ hsorts _ _ _ _ hop hargs
  exact eq_of_heq (e1.trans ((heq_of_eq e2.symm).trans (e3.trans ((heq_of_eq hM).trans e4.symm))))

end Eval4

section Eval5
variable {T : LExprParams} [DecidableEq T.IDMeta]

omit [DecidableEq T.IDMeta] in
/-- The free-variable occurrences of a renamed expression are the renamed occurrences. -/
theorem LExpr.freeVars_relabelFvars (ρ : Identifier T.IDMeta → Option LMonoTy → Identifier T.IDMeta)
    (e : LExprM T) :
    (e.relabelFvars ρ).freeVars = e.freeVars.map fun p => (ρ p.1 p.2, p.2) := by
  induction e <;> simp_all [LExpr.relabelFvars]

/-- A renaming that gives the occurrences of `occ` distinct names, one per name and type: the
    `i`-th occurrence is renamed to a name of `i + 1` letters. -/
noncomputable def apartRenaming (occ : List (Identifier T.IDMeta × Option LMonoTy)) :
    Identifier T.IDMeta → Option LMonoTy → Identifier T.IDMeta := fun x ty =>
  letI : BEq (Identifier T.IDMeta × Option LMonoTy) := instBEqOfDecidableEq
  ⟨String.ofList (List.replicate (occ.idxOf (x, ty) + 1) 'x'), x.metadata⟩

/-- `apartRenaming` is injective on the occurrences it renames apart. -/
theorem apartRenaming_inj {occ : List (Identifier T.IDMeta × Option LMonoTy)}
    {p q : Identifier T.IDMeta × Option LMonoTy} (hp : p ∈ occ) (hq : q ∈ occ)
    (h : apartRenaming occ p.1 p.2 = apartRenaming occ q.1 q.2) : p = q := by
  letI : BEq (Identifier T.IDMeta × Option LMonoTy) := instBEqOfDecidableEq
  simp only [apartRenaming, Identifier.mk.injEq] at h
  have hlen := congrArg List.length (String.ofList_injective h.1)
  simp only [List.length_replicate, Nat.add_right_cancel_iff] at hlen
  have hp' := List.getElem_idxOf (List.idxOf_lt_length_of_mem hp)
  have hq' := List.getElem_idxOf (List.idxOf_lt_length_of_mem hq)
  rw [← hp', ← hq']
  simp only [hlen]

end Eval5

section Eval6
variable {T : LExprParams} [DecidableEq T.IDMeta]

omit [DecidableEq T.IDMeta] in
/-- An occurrence in a renamed call is the renaming of an occurrence in the call. -/
private theorem mem_callOccs_rename
    {ρ : Identifier T.IDMeta → Option LMonoTy → Identifier T.IDMeta} {res : LExprM T}
    {args : List (LExprM T)} {y : Identifier T.IDMeta} {oty : Option LMonoTy}
    (h : (y, oty) ∈ callOccs (res.relabelFvars ρ) (args.map (LExpr.relabelFvars ρ))) :
    ∃ x, (x, oty) ∈ callOccs res args ∧ ρ x oty = y := by
  simp only [callOccs, ← List.map_cons, List.flatMap_map, LExpr.freeVars_relabelFvars] at h
  obtain ⟨e, he, hy⟩ := List.mem_flatMap.mp h
  obtain ⟨p, hp, hpy⟩ := List.mem_map.mp hy
  simp only [Prod.mk.injEq] at hpy
  obtain ⟨h1, h2⟩ := hpy
  subst h2
  exact ⟨p.1, List.mem_flatMap.mpr ⟨e, he, hp⟩, h1⟩

omit [DecidableEq T.IDMeta] in
/-- `denote_relabelFvars` for lists of arguments. -/
private theorem denoteArgs_relabelFvars {tc : TyConstrInterp} {op : OpInterp tc}
    (ρ : Identifier T.IDMeta → Option LMonoTy → Identifier T.IDMeta) {fv fv₀ : FreeVarVal T tc}
    {vt : TyVarVal} :
    ∀ (args : List (LExprM T)) (tys : List LMonoTy)
      (hA : List.Rel₂ (LExpr.HasTypeA []) args tys)
      (hA' : List.Rel₂ (LExpr.HasTypeA []) (args.map (LExpr.relabelFvars ρ)) tys),
      (∀ a ∈ args, ∀ x ty, (x, some ty) ∈ a.freeVars →
        fv (ρ x (some ty)) (ty.substTyVars vt) = fv₀ x (ty.substTyVars vt)) →
      denoteArgs tc op fv vt .nil (args.map (LExpr.relabelFvars ρ)) tys hA' =
        denoteArgs tc op fv₀ vt .nil args tys hA
  | [], [], _, _, _ => rfl
  | a :: as, t :: ts, hA, hA', hfv => by
    simp only [List.map_cons, denoteArgs]
    rw [denote_relabelFvars ρ a hA.head hA'.head .nil (hfv a List.mem_cons_self),
      denoteArgs_relabelFvars ρ as ts hA.tail hA'.tail
        fun b hb => hfv b (List.mem_cons_of_mem _ hb)]
  | [], _ :: _, hA, _, _ | _ :: _, [], hA, _, _ => by cases hA

open Classical in
/-- **Concrete evaluators stay consistent under the substituted interpretation**, when `σ`
    leaves the signatures of `F` alone and the evaluator is natural, commutes with renaming free
    variables and keeps datatype values naming constructors. A call that mentions one name at two
    types is first renamed apart (`apartRenaming`). -/
theorem interpConsistentEval_substOpaque [TyConstrInterp.AllInhabited tc] {F : Factory T}
    (hF : F.SigsFixedBy σ) {f : LFunc T} {ceval : ConcreteEval T}
    (hsig : f.SigFixedBy σ)
    (hce : f.concreteEval = some ceval) (hnat : f.ConcreteEvalNatural)
    (hren : f.ConcreteEvalRenames) (hkeep : f.EvalKeepsCtorsIn)
    (h : LFuncG.InterpConsistentEval tc op F f ceval) :
    LFuncG.InterpConsistentEval (tc.substOpaque σ) (op.substOpaque hσ) F f ceval := by
  intro vt fv' md S args res
  dsimp only
  intro heval hgA hgR hA hR
  let occ := callOccs res args
  let ρ := apartRenaming occ
  have heval_r := hren ceval hce ρ md _ args res heval
  have hA_r : List.Rel₂ (LExpr.HasTypeA []) (args.map (LExpr.relabelFvars ρ))
      ((f.inputs.map Prod.snd).map (LMonoTy.subst S)) := by
    have := rel₂_map (R := LExpr.HasTypeA []) (R' := LExpr.HasTypeA []) (f := LExpr.relabelFvars ρ)
      (g := id) (fun a b hab => hab.relabelFvars ρ) hA
    simpa using this
  have hR_r := hR.relabelFvars ρ
  have hgA_r : ∀ a ∈ args.map (LExpr.relabelFvars ρ), a.CtorsIn F := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    intro c hc
    rw [LExpr.getConsts_relabelFvars] at hc
    exact hgA b hb c hc
  have hgR_r : (res.relabelFvars ρ).CtorsIn F := by
    intro c hc; rw [LExpr.getConsts_relabelFvars] at hc; exact hgR c hc
  have hU_r : ∀ x t₁ t₂,
      (x, some t₁) ∈ callOccs (res.relabelFvars ρ) (args.map (LExpr.relabelFvars ρ)) →
      (x, some t₂) ∈ callOccs (res.relabelFvars ρ) (args.map (LExpr.relabelFvars ρ)) →
      t₁ = t₂ := by
    intro y t₁ t₂ h₁ h₂
    obtain ⟨x₁, hx₁, hρ₁⟩ := mem_callOccs_rename h₁
    obtain ⟨x₂, hx₂, hρ₂⟩ := mem_callOccs_rename h₂
    have := apartRenaming_inj hx₁ hx₂ (hρ₁.trans hρ₂.symm)
    simp only [Prod.mk.injEq, Option.some.injEq] at this
    exact this.2
  let fv_r : FreeVarVal T (tc.substOpaque σ) := fun y s =>
    if hy : ∃ p ∈ occ, ρ p.1 p.2 = y then fv' (Classical.choose hy).1 s else fv' y s
  have hag : ∀ x oty, (x, oty) ∈ occ → ∀ s, fv_r (ρ x oty) s = fv' x s := by
    intro x oty hx s
    have hex : ∃ p ∈ occ, ρ p.1 p.2 = ρ x oty := ⟨(x, oty), hx, rfl⟩
    show (if hy : ∃ p ∈ occ, ρ p.1 p.2 = ρ x oty then fv' (Classical.choose hy).1 s
      else fv' (ρ x oty) s) = _
    rw [dite_eq_left hex]
    have hc := apartRenaming_inj (Classical.choose_spec hex).1 hx (Classical.choose_spec hex).2
    rw [hc]
  have core := interpConsistentEval_call_substOpaque hσ tc op hF hsig hce hnat hkeep h vt fv_r md S
    (args.map (LExpr.relabelFvars ρ)) (res.relabelFvars ρ) heval_r hgA_r hgR_r hU_r hA_r hR_r
  rw [denote_relabelFvars ρ res hR hR_r .nil fun x ty hx =>
      hag x (some ty) (List.mem_flatMap.mpr ⟨res, List.mem_cons_self, hx⟩) _,
    denoteArgs_relabelFvars ρ args _ hA hA_r fun a ha x ty hx =>
      hag x (some ty) (List.mem_flatMap.mpr ⟨a, List.mem_cons_of_mem _ ha, hx⟩) _] at core
  exact core

end Eval6

section Axioms
variable {T : LExprParams} [DecidableEq T.IDMeta]

/-- **The axioms of a factory hold under the substituted interpretation**, when `σ` leaves each
    axiom alone, its constants keep their datatype values at datatype sorts, and it mentions each
    free-variable name at one type. -/
theorem axiomsSatisfied_substOpaque [TyConstrInterp.AllInhabited tc] {F : Factory T}
    (hax : ∀ (f : String) (hf : f ∈ F), ∀ ax ∈ (F[f]).axioms, ax.substOpaque σ = ax ∧
      (∀ c ∈ ax.getConsts, c.dataSortsKept σ = true) ∧
      ∀ x t₁ t₂, (x, some t₁) ∈ ax.freeVars → (x, some t₂) ∈ ax.freeVars → t₁ = t₂)
    (h : FactoryG.AxiomsSatisfied tc op F) :
    FactoryG.AxiomsSatisfied (tc.substOpaque σ) (op.substOpaque hσ) F := by
  intro f hf ax hmem vt fv' hty
  obtain ⟨hfix, hk, hU⟩ := hax f hf ax hmem
  let fv₀ := pullbackFv hσ tc fv' vt ax.freeVars
  have hty' := LExpr.HasTypeA.substOpaque hσ hty hk
  have e1 := denote_substOpaque_of_agree hσ tc op fv' fv₀ vt hty hty' hk
    fun x ty hx => pullbackFv_agree hσ tc fv' vt hU hx
  have e2 := denote_heq_congr (op := op) (fv := fv₀) (vt := vt.substOpaque σ) (bv := .nil) hfix
    (LMonoTy.substOpaque_bool hσ) hty' hty
  have hM := h f hf ax hmem (vt.substOpaque σ) fv₀ hty
  exact eq_of_heq ((e1.trans e2).trans (heq_of_eq hM))

end Axioms

section Constrs
variable {T : LExprParams} [DecidableEq T.IDMeta]

omit [DecidableEq T.IDMeta] in
/-- `SortsEq` read the other way. -/
theorem SortsEq.symm {tc₁ tc₂ : TyConstrInterp} :
    ∀ {as bs : List LSort}, SortsEq tc₁ tc₂ as bs → SortsEq tc₂ tc₁ bs as
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨h.1.symm, SortsEq.symm h.2⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

omit [DecidableEq T.IDMeta] in
/-- Equal lists of sorts denote equal types. -/
theorem SortsEq.of_eq {tc : TyConstrInterp} : ∀ {as bs : List LSort}, as = bs → SortsEq tc tc as bs
  | [], [], _ => trivial
  | a :: as, _ :: _, h => by
    simp only [List.cons.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, SortsEq.of_eq rfl⟩
  | [], _ :: _, h | _ :: _, [], h => by cases h

omit [DecidableEq T.IDMeta] in
include hσ in
/-- A constructor's applications under the substituted and the original interpretation, at the
    substituted valuation, are related on related arguments when `σ` leaves its signature alone. -/
theorem constrApp_substOpaque {f : LFunc T}
    (hsig : f.SigFixedBy σ) (vt : TyVarVal)
    (args' : HList (SortDenote (tc.substOpaque σ)) (f.inputs.values.map (LMonoTy.substTyVars vt)))
    (argsσ : HList (SortDenote tc)
      (f.inputs.values.map (LMonoTy.substTyVars (vt.substOpaque σ))))
    (h : HList.ArgsHEq args' argsσ) :
    HEq (constrApp (tc.substOpaque σ) (op.substOpaque hσ) f vt args')
      (constrApp tc op f (vt.substOpaque σ) argsσ) := by
  have hin : f.inputs.values.map (LMonoTy.substOpaque σ) = f.inputs.values :=
    (List.map_congr_left fun ty hty => hsig ty (List.mem_cons_of_mem _ hty)).trans (List.map_id _)
  have hout := hsig f.output List.mem_cons_self
  have hsorts := sortsEq_map hσ tc vt f.inputs.values
  rw [hin] at hsorts
  refine applyArgs_heq_of_sortsEq ?_ _ _ hsorts _ _ _ _ ?_ h
  · rw [SortDenote_substOpaque hσ, LMonoTy.substTyVars_substOpaque, hout]
  · refine (cast_heq _ _).trans ?_
    rw [LSort.mkArrow_substOpaque, LMonoTy.substTyVars_substOpaque, hout,
      substOpaque_map_substTyVars, hin]

end Constrs

section Constrs2
variable {T : LExprParams}

include hσ in
/-- The argument sorts of a function whose signature `σ` leaves alone, valued at `vt` and at
    `vt.substOpaque σ`, denote the same types under the substituted and original interpretation. -/
private theorem sortsEq_inputs {f : LFunc T}
    (hsig : f.SigFixedBy σ) (vt : TyVarVal) :
    SortsEq (tc.substOpaque σ) tc (f.inputs.values.map (LMonoTy.substTyVars vt))
      (f.inputs.values.map (LMonoTy.substTyVars (vt.substOpaque σ))) := by
  have hin : f.inputs.values.map (LMonoTy.substOpaque σ) = f.inputs.values :=
    (List.map_congr_left fun ty hty => hsig ty (List.mem_cons_of_mem _ hty)).trans (List.map_id _)
  have h := sortsEq_map hσ tc vt f.inputs.values
  rwa [hin] at h

/-- **Constructors stay injective under the substituted interpretation**, when `σ` leaves their
    signatures alone. -/
theorem constr_injective_substOpaque {F : Factory T}
    (hsig : F.SigsFixedBy σ)
    (hM : ConstrInterpConsistent tc op F) :
    ∀ (f : LFunc T), f ∈ F.toArray → f.isConstr = true → ∀ (vt : TyVarVal)
      (args1 args2 : HList (SortDenote (tc.substOpaque σ))
        (f.inputs.values.map (LMonoTy.substTyVars vt))),
      constrApp (tc.substOpaque σ) (op.substOpaque hσ) f vt args1 =
        constrApp (tc.substOpaque σ) (op.substOpaque hσ) f vt args2 → args1 = args2 := by
  intro f hf hc vt args1 args2 heq
  have hs := sortsEq_inputs hσ tc (hsig f hf) vt
  obtain ⟨b1, hb1⟩ := exists_argsHEq _ _ hs args1
  obtain ⟨b2, hb2⟩ := exists_argsHEq _ _ hs args2
  have h1 := constrApp_substOpaque hσ tc op (hsig f hf) vt args1 b1 hb1
  have h2 := constrApp_substOpaque hσ tc op (hsig f hf) vt args2 b2 hb2
  have hb : b1 = b2 := hM.constr_injective f hf hc (vt.substOpaque σ) b1 b2
    (eq_of_heq (h1.symm.trans ((heq_of_eq heq).trans h2)))
  subst hb
  exact HList.ArgsHEq.eq_of hb1 hb2

/-- **Constructors stay disjoint under the substituted interpretation**, when `σ` leaves their
    signatures alone. -/
theorem constr_disjoint_substOpaque {F : Factory T}
    (hsig : F.SigsFixedBy σ)
    (hM : ConstrInterpConsistent tc op F) :
    ∀ (f1 f2 : LFunc T), f1 ∈ F.toArray → f2 ∈ F.toArray → f1.isConstr = true →
      f2.isConstr = true → f1.name.name ≠ f2.name.name → ∀ (vt : TyVarVal)
      (heq : LMonoTy.substTyVars vt f1.output = LMonoTy.substTyVars vt f2.output)
      (args1 : HList (SortDenote (tc.substOpaque σ))
        (f1.inputs.values.map (LMonoTy.substTyVars vt)))
      (args2 : HList (SortDenote (tc.substOpaque σ))
        (f2.inputs.values.map (LMonoTy.substTyVars vt))),
      heq ▸ constrApp (tc.substOpaque σ) (op.substOpaque hσ) f1 vt args1 ≠
        constrApp (tc.substOpaque σ) (op.substOpaque hσ) f2 vt args2 := by
  intro f1 f2 hf1 hf2 hc1 hc2 hne vt heq args1 args2 hcontra
  obtain ⟨b1, hb1⟩ := exists_argsHEq _ _ (sortsEq_inputs hσ tc (hsig f1 hf1) vt) args1
  obtain ⟨b2, hb2⟩ := exists_argsHEq _ _ (sortsEq_inputs hσ tc (hsig f2 hf2) vt) args2
  have h1 := constrApp_substOpaque hσ tc op (hsig f1 hf1) vt args1 b1 hb1
  have h2 := constrApp_substOpaque hσ tc op (hsig f2 hf2) vt args2 b2 hb2
  have heqσ : LMonoTy.substTyVars (vt.substOpaque σ) f1.output =
      LMonoTy.substTyVars (vt.substOpaque σ) f2.output := by
    rw [← hsig f1 hf1 _ List.mem_cons_self, ← hsig f2 hf2 _ List.mem_cons_self,
      ← LMonoTy.substTyVars_substOpaque, ← LMonoTy.substTyVars_substOpaque, heq]
  refine hM.constr_disjoint f1 f2 hf1 hf2 hc1 hc2 hne (vt.substOpaque σ) heqσ b1 b2 ?_
  apply eq_of_heq
  refine (eqRec_heq _ _).trans ?_
  refine h1.symm.trans ?_
  refine HEq.trans ?_ h2
  exact (eqRec_heq _ _).symm.trans (heq_of_eq hcontra)

end Constrs2

section ConstrInduction
variable {T : LExprParams}

/-- Valuing type variables is valuing their names. -/
theorem LMonoTy.substTyVars_map_ftvar (vt : TyVarVal) :
    ∀ xs : List TyIdentifier, LMonoTy.substTyVars.map vt (xs.map .ftvar) = xs.map vt
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, LMonoTy.substTyVars.map, LMonoTy.substTyVars,
      LMonoTy.substTyVars_map_ftvar vt xs]

/-- Distinct type variables can be valued at any sorts. -/
private theorem exists_tyVarVal_map :
    ∀ (xs : List TyIdentifier) (ys : List LSort), xs.Nodup → xs.length = ys.length →
      ∃ ρ : TyVarVal, xs.map ρ = ys
  | [], [], _, _ => ⟨fun _ => .bitvec 0, rfl⟩
  | x :: xs, y :: ys, hnd, hlen => by
    obtain ⟨ρ, hρ⟩ := exists_tyVarVal_map xs ys (List.nodup_cons.mp hnd).2
      (by simpa using hlen)
    refine ⟨fun a => if a = x then y else ρ a, ?_⟩
    simp only [List.map_cons, ite_true, List.cons.injEq, true_and]
    rw [← hρ]
    refine List.map_congr_left fun a ha => ?_
    have : a ≠ x := fun h => (List.nodup_cons.mp hnd).1 (h ▸ ha)
    simp [this]
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h

/-- `LSort.substOpaque.map` is `List.map`. -/
theorem LSort.substOpaque_map_eq :
    ∀ ss : List LSort, LSort.substOpaque.map σ ss = ss.map (LSort.substOpaque σ)
  | [] => rfl
  | s :: ss => by simp [LSort.substOpaque.map, LSort.substOpaque_map_eq ss]

/-- A datatype instance whose type constructor's own type `σ` leaves alone keeps its type
    constructor under `σ`. -/
private theorem LSort.substOpaque_tcons_of_fixed {D : String} {xs : List TyIdentifier}
    (hfix : (LMonoTy.tcons D (xs.map .ftvar)).substOpaque σ = .tcons D (xs.map .ftvar))
    (ss : List LSort) (hlen : ss.length = xs.length) :
    (LSort.tcons D ss).substOpaque σ = .tcons D (ss.map (LSort.substOpaque σ)) := by
  cases ss with
  | cons a as => simp only [LSort.substOpaque, LSort.substOpaque_map_eq, List.map_cons]
  | nil =>
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst hxs
    simp only [List.map_nil, LMonoTy.substOpaque] at hfix
    simp only [LSort.substOpaque, List.map_nil]
    cases hs : σ D with
    | none => rfl
    | some t =>
      rw [hs] at hfix
      cases t with
      | bitvec _ => simp [LSort.toMonoTy] at hfix
      | tcons n args =>
        cases args with
        | nil => simp_all [LSort.toMonoTy, LSort.toMonoTy.map]
        | cons _ _ => simp [LSort.toMonoTy, LSort.toMonoTy.map] at hfix

/-- A sort `s₁` of a datatype result `D₁ xs₁` whose substitution is the datatype result `D₂ xs₂`
    valued at `vt₂` is `D₂ xs₂` valued at a valuation that `σ` sends to `vt₂` on `xs₂`, when `σ`
    leaves `D₁ xs₁` alone and `xs₂` is distinct. -/
private theorem exists_lift_val {D₁ D₂ : String} {xs₁ xs₂ : List TyIdentifier}
    (hfix₁ : (LMonoTy.tcons D₁ (xs₁.map .ftvar)).substOpaque σ = .tcons D₁ (xs₁.map .ftvar))
    (hnd₂ : xs₂.Nodup) (vt₁ vt₂ : TyVarVal)
    (h : ((LMonoTy.tcons D₁ (xs₁.map .ftvar)).substTyVars vt₁).substOpaque σ =
      (LMonoTy.tcons D₂ (xs₂.map .ftvar)).substTyVars vt₂) :
    ∃ vt : TyVarVal, (LMonoTy.tcons D₂ (xs₂.map .ftvar)).substTyVars vt =
        (LMonoTy.tcons D₁ (xs₁.map .ftvar)).substTyVars vt₁ ∧
      ∀ a ∈ xs₂, (vt a).substOpaque σ = vt₂ a := by
  simp only [LMonoTy.substTyVars, LMonoTy.substTyVars_map_ftvar] at h ⊢
  rw [LSort.substOpaque_tcons_of_fixed hfix₁ _ (List.length_map _)] at h
  simp only [LSort.tcons.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have hlen : xs₂.length = (xs₁.map vt₁).length := by
    simpa using (congrArg List.length h).symm
  obtain ⟨ρ, hρ⟩ := exists_tyVarVal_map xs₂ (xs₁.map vt₁) hnd₂ hlen
  refine ⟨ρ, by rw [hρ], fun a ha => ?_⟩
  rw [← hρ, List.map_map] at h
  exact List.map_eq_map_iff.mp h a ha

/-- A predicate holds of every component of a list related to a list whose components satisfy
    a predicate implying it through the substitution of their sorts. -/
private theorem All_of_argsHEq {tc₁ tc₂ : TyConstrInterp}
    {P : (s : LSort) → SortDenote tc₁ s → Prop} {Q : (s : LSort) → SortDenote tc₂ s → Prop}
    (himp : ∀ a (x : SortDenote tc₁ a) (y : SortDenote tc₂ (a.substOpaque σ)),
      HEq x y → Q _ y → P a x) :
    ∀ {as : List LSort} (xs : HList (SortDenote tc₁) as)
      (ys : HList (SortDenote tc₂) (as.map (LSort.substOpaque σ))),
      HList.ArgsHEq xs ys → HList.All Q ys → HList.All P xs
  | [], .nil, .nil, _, _ => trivial
  | _ :: _, .cons x xs, .cons y ys, h, hall =>
    ⟨himp _ x y h.1 hall.1, All_of_argsHEq himp xs ys h.2 hall.2⟩

/-- A sort `σ` sends a datatype sort to is a datatype sort, when `σ` leaves the constructors'
    signatures alone. -/
theorem FactoryG.IsDatatypeSort.substOpaque {F : Factory T}
    (hsig : F.SigsFixedBy σ)
    {s : LSort} (h : F.IsDatatypeSort s) : F.IsDatatypeSort (s.substOpaque σ) := by
  obtain ⟨g, hg, hc, vt, rfl⟩ := h
  exact ⟨g, hg, hc, vt.substOpaque σ, by
    rw [LMonoTy.substTyVars_substOpaque, hsig g hg _ List.mem_cons_self]⟩

/-- Applications of a constructor at valuations that value its signature alike are related on
    related arguments. -/
private theorem constrApp_heq_of_eq {tc : TyConstrInterp} {op : OpInterp tc} {f : LFunc T}
    {vt₁ vt₂ : TyVarVal}
    (hout : f.output.substTyVars vt₁ = f.output.substTyVars vt₂)
    (hin : f.inputs.values.map (LMonoTy.substTyVars vt₁) =
      f.inputs.values.map (LMonoTy.substTyVars vt₂))
    (xs : HList (SortDenote tc) (f.inputs.values.map (LMonoTy.substTyVars vt₁)))
    (ys : HList (SortDenote tc) (f.inputs.values.map (LMonoTy.substTyVars vt₂)))
    (h : HList.ArgsHEq xs ys) : HEq (constrApp tc op f vt₁ xs) (constrApp tc op f vt₂ ys) := by
  have harr : LSort.mkArrow (f.output.substTyVars vt₁)
      (f.inputs.values.map (LMonoTy.substTyVars vt₁)) =
      LSort.mkArrow (f.output.substTyVars vt₂) (f.inputs.values.map (LMonoTy.substTyVars vt₂)) := by
    rw [hout, hin]
  refine applyArgs_heq_of_sortsEq (by rw [hout]) _ _ (by rw [hin]; exact SortsEq.of_eq rfl)
    _ _ _ _ ?_ h
  rw [harr]

include hσ in
/-- **Induction over datatype values holds under the substituted interpretation**, when `σ`
    leaves the constructors' signatures alone, each constructor's result is its type constructor
    applied to its distinct type arguments, and its signature's type variables are type
    arguments. A predicate on values of the substituted interpretation is read, at each sort of
    the original one, as holding at every sort `σ` sends there. -/
theorem constr_induction_substOpaque {F : Factory T}
    (hsig : F.SigsFixedBy σ)
    (hshape : ∀ f ∈ F.toArray, f.isConstr = true →
      ∃ D, f.output = .tcons D (f.typeArgs.map .ftvar))
    (hswf : ∀ f ∈ F.toArray, f.isConstr = true → LFuncSigWF f)
    (hM : ConstrInterpConsistent tc op F) :
    ∀ (P : (s : LSort) → SortDenote (tc.substOpaque σ) s → Prop),
      (∀ f ∈ F.toArray, f.isConstr = true → ∀ (vt : TyVarVal)
        (args : HList (SortDenote (tc.substOpaque σ))
          (f.inputs.values.map (LMonoTy.substTyVars vt))),
          HList.All (fun s x => F.IsDatatypeSort s → P s x) args →
          P _ (constrApp (tc.substOpaque σ) (op.substOpaque hσ) f vt args)) →
      ∀ (s : LSort) (v : SortDenote (tc.substOpaque σ) s), F.IsDatatypeSort s → P s v := by
  intro P hstep
  let Q : (s₀ : LSort) → SortDenote tc s₀ → Prop := fun s₀ v₀ =>
    ∀ s (v : SortDenote (tc.substOpaque σ) s), s.substOpaque σ = s₀ → HEq v v₀ →
      F.IsDatatypeSort s → P s v
  have hQ : ∀ s₀ (v₀ : SortDenote tc s₀), F.IsDatatypeSort s₀ → Q s₀ v₀ := by
    refine hM.constr_induction Q ?_
    intro f hf hc vt args hall s' v' hs' hv' hdt
    obtain ⟨g, hg, hgc, vt', rfl⟩ := hdt
    obtain ⟨Df, hDf⟩ := hshape f hf hc
    obtain ⟨Dg, hDg⟩ := hshape g hg hgc
    have hfixg := hsig g hg _ List.mem_cons_self
    rw [hDg] at hfixg hs'
    rw [hDf] at hs'
    have hwf := hswf f hf hc
    obtain ⟨vt'', hout'', hagree⟩ := exists_lift_val hfixg hwf.typeArgs_nodup vt' vt hs'
    rw [← hDg, ← hDf] at hout''
    have hagree' : ∀ τ : LMonoTy, τ.freeVars ⊆ f.typeArgs →
        τ.substTyVars (vt''.substOpaque σ) = τ.substTyVars vt :=
      fun τ hτ => LMonoTy.substTyVars_congr τ fun a ha => hagree a (hτ ha)
    have hin : f.inputs.values.map (LMonoTy.substTyVars (vt''.substOpaque σ)) =
        f.inputs.values.map (LMonoTy.substTyVars vt) :=
      List.map_congr_left fun τ hτ => hagree' τ (hwf.inputs_typevars_in_typeArgs τ hτ)
    have hsorts := sortsEq_inputs hσ tc (hsig f hf) vt''
    obtain ⟨args', hargs'⟩ := exists_argsHEq _ _ hsorts.symm (hin ▸ args)
    have hl : (f.inputs.values.map (LMonoTy.substTyVars vt'')).map (LSort.substOpaque σ) =
        f.inputs.values.map (LMonoTy.substTyVars vt) := by
      rw [List.map_map, ← hin]
      refine List.map_congr_left fun τ hτ => ?_
      simp only [Function.comp_apply, LMonoTy.substTyVars_substOpaque,
        hsig f hf τ (List.mem_cons_of_mem _ hτ)]
    have hA : HList.All (fun s x => F.IsDatatypeSort s → P s x) args' := by
      refine All_of_argsHEq (Q := fun s x => F.IsDatatypeSort s → Q s x)
        (fun a x y hxy hq hd => hq (hd.substOpaque hsig) a x rfl hxy hd) args' (hl ▸ args)
        (hargs'.symm.trans ((HList.ArgsHEq.cast_left hin.symm args).trans
          (HList.ArgsHEq.cast_left hl.symm args).symm)) ?_
      exact HList.All.cast hl.symm hall
    have hP := hstep f hf hc vt'' args' hA
    have h1 := constrApp_substOpaque hσ tc op (hsig f hf) vt'' args' (hin ▸ args) hargs'.symm
    have h2 := constrApp_heq_of_eq (op := op) (hagree' f.output hwf.output_typevars_in_typeArgs)
      hin (hin ▸ args) args (HList.ArgsHEq.cast_left hin.symm args)
    have hv : HEq (constrApp (tc.substOpaque σ) (op.substOpaque hσ) f vt'' args') v' :=
      (h1.trans h2).trans hv'.symm
    have key : ∀ {s₁ s₂ : LSort}, s₁ = s₂ → ∀ (x : SortDenote (tc.substOpaque σ) s₁)
        (y : SortDenote (tc.substOpaque σ) s₂), HEq x y → P s₁ x → P s₂ y := by
      intro s₁ s₂ h x y hxy hp
      subst h
      exact eq_of_heq hxy ▸ hp
    exact key hout'' _ _ hv hP
  intro s v hs
  exact hQ _ (cast (SortDenote_substOpaque hσ tc s) v) (hs.substOpaque hsig) s v rfl
    (cast_heq _ _).symm hs

end ConstrInduction

section InterpSubst
variable {T : LExprParams} [DecidableEq T.IDMeta]

/-- **The premises under which a model of `F` read through `σ` is a model of `F`**
    (`Interp.substOpaque`): `σ` leaves `F` alone, and `F`'s functions are well-formed enough to
    survive the reading. -/
structure FactoryG.SubstOpaqueOK (σ : OpaqueTypeSubst) (F : Factory T) : Prop where
  /-- `σ` leaves alone the signature of every function of `F`. -/
  sig : F.SigsFixedBy σ
  /-- Every constructor returns its type constructor applied to its type arguments. -/
  shape : ∀ f ∈ F.toArray, f.isConstr = true → ∃ D, f.output = .tcons D (f.typeArgs.map .ftvar)
  /-- Every constructor has a well-formed signature (`LFuncSigWF`). -/
  swf : ∀ f ∈ F.toArray, f.isConstr = true → LFuncSigWF f
  /-- `σ` leaves every body alone, its constants keep datatype sorts, it reads each free
      variable at its parameter's type, and the parameters have distinct names. -/
  body : ∀ f ∈ F.toArray, ∀ body, f.body = some body → body.substOpaque σ = body ∧
    (∀ c ∈ body.getConsts, c.dataSortsKept σ = true) ∧
    (∀ x ty, (x, some ty) ∈ body.freeVars → (x, ty) ∈ f.inputs.toList) ∧
    (f.inputs.toList.map (·.1)).Nodup
  /-- Every concrete evaluator commutes with `σ` and with renaming free variables, and keeps
      datatype values naming constructors of `F`. -/
  eval : ∀ f ∈ F.toArray, f.ConcreteEvalNatural ∧ f.ConcreteEvalRenames ∧ f.EvalKeepsCtorsIn
  /-- `σ` leaves every axiom alone, its constants keep datatype sorts, and it mentions each
      free-variable name at one type. -/
  ax : ∀ f ∈ F.toArray, ∀ ax ∈ f.axioms, ax.substOpaque σ = ax ∧
    (∀ c ∈ ax.getConsts, c.dataSortsKept σ = true) ∧
    ∀ x t₁ t₂, (x, some t₁) ∈ ax.freeVars → (x, some t₂) ∈ ax.freeVars → t₁ = t₂

/-- **A model of `F` read through `σ` is a model of `F`**: the sorts of the model are read through
    `σ` (`TyConstrInterp.substOpaque`), and so are the meanings of the operators
    (`OpInterp.substOpaque`). The premises are `FactoryG.SubstOpaqueOK`. -/
noncomputable def Interp.substOpaque {F : Factory T} (hσ : σ.AvoidsBuiltins)
    (h : F.SubstOpaqueOK σ)
    (I : Interp F) : Interp F :=
  haveI := I.allInhabited
  have hmem : ∀ (f : String) (hf : f ∈ F), F[f] ∈ F.toArray :=
    fun f hf => FactoryG.getElem_mem_toArray F f hf
  { tcInterp := I.tcInterp.substOpaque σ
    opInterp := I.opInterp.substOpaque hσ
    allInhabited := ⟨fun _ _ => SortDenote.inhabited I.tcInterp I.allInhabited.inhabited _⟩
    interpConsistent :=
      ⟨fun f hf body hb =>
        have hb' := h.body _ (hmem f hf) body hb
        interpConsistentBody_substOpaque hσ I.tcInterp I.opInterp (h.sig _ (hmem f hf)) hb'.1
          hb'.2.1 hb'.2.2.1 hb'.2.2.2 (I.interpConsistent.1 f hf body hb),
       fun f hf ceval hce =>
        have he := h.eval _ (hmem f hf)
        interpConsistentEval_substOpaque hσ I.tcInterp I.opInterp h.sig (h.sig _ (hmem f hf)) hce
          he.1 he.2.1 he.2.2 (I.interpConsistent.2 f hf ceval hce)⟩
    axiomsSatisfied := axiomsSatisfied_substOpaque hσ I.tcInterp I.opInterp
      (fun f hf => h.ax _ (hmem f hf)) I.axiomsSatisfied
    constrConsistent :=
      { constr_disjoint := constr_disjoint_substOpaque hσ I.tcInterp I.opInterp h.sig
          I.constrConsistent
        constr_injective := constr_injective_substOpaque hσ I.tcInterp I.opInterp h.sig
          I.constrConsistent
        constr_induction := constr_induction_substOpaque hσ I.tcInterp I.opInterp h.sig h.shape
          h.swf I.constrConsistent } }

/-- The type constructors of a model read through `σ` denote what their substitutions denote. -/
theorem Interp.substOpaque_tcInterp {F : Factory T} (hσ : σ.AvoidsBuiltins)
    {h : F.SubstOpaqueOK σ} (I : Interp F) :
    (Interp.substOpaque hσ h I).tcInterp =
      I.tcInterp.substOpaque σ := by
  unfold Interp.substOpaque; rfl

/-- The operators of a model read through `σ` are the operators of the original model, each
    read through `σ` (`OpInterp.substOpaque`); the two are related by `HEq`. -/
theorem Interp.substOpaque_opInterp {F : Factory T} (hσ : σ.AvoidsBuiltins)
    {h : F.SubstOpaqueOK σ} (I : Interp F) :
    HEq (Interp.substOpaque hσ h I).opInterp
      (I.opInterp.substOpaque hσ) := by
  unfold Interp.substOpaque; exact .rfl

end InterpSubst

end -- public section

end Lambda
