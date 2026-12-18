/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.StringsToSmtTermProps
import Strata.Transform.StringsToSmtProps
import all Strata.Transform.StringsToSmtTermProps
import all Strata.DL.Lambda.LExprTypeEnv
import all Strata.DL.Lambda.TypeFactory
import Strata.DL.Lambda.LTyProps

/-! # The encoding of values is total and backward functional

Step 1 of the proof of `StringsToSmtSound` (`Strata.Transform.StringsToSmtSound`): at every type
the encoding reaches (`encShaped`), every source value has an encoding, and an encoded value
determines the source value it encodes (`encRel_total`, `encRel_functional`). A run of the
translated program can then mirror a run of the source program value for value, and an
operation the phase keeps under a marker can be read as the source operation on the decoded
values.

`encShaped` holds of the non-SMT string types, of functions, maps and sequences built from types
where it holds, and of every type holding no non-SMT string. It fails at a type constructor other
than these applied to a non-SMT string (`Option cpString`): `EncRel` is `HEq` there, between the
values of two sorts the model interprets independently, so it relates no value to its encoding.

Key results: `encRel_total`, `encRel_functional`. -/

public section

namespace Core.StringsToSmt.TermProps

open Lambda Strata.Str

/-- At a type of shape `other`, `encShaped` says the type holds no non-SMT string. -/
theorem encShaped_other {τ : LMonoTy} (h : shape τ = .other) (hs : encShaped τ = true) :
    tyHasNonSmtStr τ = false := by
  unfold encShaped at hs
  split at hs <;> simp_all [shape]

/-- A type with no non-SMT string is one the encoding reaches. -/
theorem encShaped_of_free : ∀ τ : LMonoTy, tyHasNonSmtStr τ = false → encShaped τ = true
  | .ftvar _, _ => rfl
  | .bitvec _, _ => rfl
  | .tcons n args, h => by
    have h' := h
    simp only [tyHasNonSmtStr, Bool.or_eq_false_iff] at h'
    obtain ⟨hn, hargs⟩ := h'
    have hmem : ∀ t ∈ args, tyHasNonSmtStr t = false := by
      intro t ht
      clear h hn
      induction args with
      | nil => cases ht
      | cons x xs ih =>
        simp only [tysHaveNonSmtStr, Bool.or_eq_false_iff] at hargs
        rcases List.mem_cons.1 ht with rfl | ht
        · exact hargs.1
        · exact ih hargs.2 ht
    have hrec : ∀ t ∈ args, encShaped t = true := fun t ht =>
      have : sizeOf t < sizeOf args := List.sizeOf_lt_of_mem ht
      encShaped_of_free t (hmem t ht)
    unfold encShaped
    split
    all_goals first
      | (simp_all [isNonSmtStrTyName]; done)
      | skip
    all_goals
      rename_i heq
      simp only [LMonoTy.tcons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simp only [Bool.and_eq_true]
      first
        | exact ⟨hrec _ (by simp), hrec _ (by simp)⟩
        | exact hrec _ (by simp)
termination_by τ => sizeOf τ
decreasing_by all_goals (simp_wf; omega)

/-- The usual arities of the type constructors the encoding reads: `arrow` and `Map` take two
    arguments, `Sequence` one, and the string types none. -/
@[expose] def StdArities (arity : String → Option Nat) : Prop :=
  arity "arrow" = some 2 ∧ arity "Map" = some 2 ∧ arity "Sequence" = some 1 ∧
    ∀ n, isNonSmtStrTyName n = true → arity n = some 0

/-- **A type the phase translates, at the usual arities, is one the encoding reaches.** -/
theorem encShaped_of_trTy {arity : String → Option Nat} (har : StdArities arity)
    (τ : LMonoTy) (hwk : LMonoTy.WellKinded arity τ) {τ' : LMonoTy} (h : trTy {} τ = .ok τ') :
    encShaped τ = true := by
  have hsub : ∀ n args, τ = .tcons n args →
      arity n = some args.length ∧ ∀ t ∈ args, LMonoTy.WellKinded arity t := by
    intro n args he
    subst he
    unfold LMonoTy.WellKinded at hwk
    simp only [getTypeConsArities] at hwk
    exact ⟨hwk n _ List.mem_cons_self, fun t ht r k hr =>
      hwk r k (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨t, ht, hr⟩))⟩
  obtain ⟨har1, har2, har3, har4⟩ := har
  unfold trTy at h
  split at h
  · rename_i n
    by_cases hc : isNonSmtStrTyName n = true
    · revert hc; unfold encShaped; split <;> simp_all [isNonSmtStrTyName]
    · exact encShaped_of_free _ (by simp [tyHasNonSmtStr, tysHaveNonSmtStr, hc])
  · rename_i k v
    split at h
    · cases h
    · rename_i hk
      simp only [bind_ok, pure_ok] at h
      obtain ⟨v', hv, -⟩ := h
      have hv' := encShaped_of_trTy ⟨har1, har2, har3, har4⟩ v
        ((hsub _ _ rfl).2 v (by simp)) hv
      simp only [encShaped, encShaped_of_free k (Bool.eq_false_iff.2 hk), hv', Bool.and_self]
  · rename_i a
    split at h
    · cases h
    · rename_i ha
      have ha' : tyHasNonSmtStr a = false := Bool.eq_false_iff.2 ha
      exact encShaped_of_free _ (by
        simp [tyHasNonSmtStr, tysHaveNonSmtStr, isNonSmtStrTyName, ha'])
  · rename_i n args hne hmap hset
    obtain ⟨hhead, hsubs⟩ := hsub n args rfl
    unfold trTcons at h
    split at h
    · cases h
    · rename_i hcond
      cases hts : trTys {} args with
      | error => rw [hts] at h; cases h
      | ok as =>
      have each : ∀ t ∈ args, ∃ t', trTy {} t = .ok t' := by
        intro t ht
        clear h hcond hhead hsubs hne hmap hset hsub hwk
        induction args generalizing as with
        | nil => cases ht
        | cons x xs ih =>
          simp only [trTys, bind_ok, pure_ok] at hts
          obtain ⟨x', hx, xs', hxs, -⟩ := hts
          rcases List.mem_cons.1 ht with rfl | ht
          · exact ⟨_, hx⟩
          · exact ih xs' hxs ht
      have hrec : ∀ t ∈ args, encShaped t = true := fun t ht =>
        have : sizeOf t < sizeOf args := List.sizeOf_lt_of_mem ht
        let ⟨_, h'⟩ := each t ht
        encShaped_of_trTy ⟨har1, har2, har3, har4⟩ t (hsubs t ht) h'
      by_cases harr : n = "arrow"
      · subst harr
        rw [har1] at hhead
        match args, hhead, hrec with
        | [a, b], _, hrec =>
          simp only [encShaped, hrec a (by simp), hrec b (by simp), Bool.and_self]
      by_cases hsq : n = "Sequence"
      · subst hsq
        rw [har3] at hhead
        match args, hhead, hrec with
        | [a], _, hrec => simp only [encShaped, hrec a (by simp)]
      have hfa : tysHaveNonSmtStr args = false := by
        have h' : ({} : DtCtx).anyHolds n args = false := by simpa [harr, hsq] using hcond
        exact h'
      by_cases hc : isNonSmtStrTyName n = true
      · rw [har4 n hc] at hhead
        cases args with
        | nil => exact absurd rfl hne
        | cons => simp at hhead
      · exact encShaped_of_free _ (by simp [tyHasNonSmtStr, Bool.eq_false_iff.2 hc, hfa])
  · cases τ with
    | tcons n args =>
      exfalso
      rename_i _ _ _ hgen
      exact hgen n args rfl
    | _ => rfl
termination_by sizeOf τ
decreasing_by all_goals (simp_wf; first | omega | (subst_vars; simp_wf; omega))

/-- **A type whose arrows take two arguments is rebuilt from its pieces**: its last piece, after
    the others as arguments (`destructArrow`). -/
theorem mkArrow'_destructArrow {arity : String → Option Nat}
    (har : arity "arrow" = some 2) (ty : LMonoTy) (hwk : LMonoTy.WellKinded arity ty) :
    LMonoTy.mkArrow' (ty.destructArrow.getLastD ty) ty.destructArrow.dropLast = ty := by
  rcases destructArrow_eq_self_or_arrow ty with h | ⟨t1, trest, rfl⟩
  · rw [h]; rfl
  · have hlen : arity "arrow" = some (trest.length + 1) :=
      hwk "arrow" _ (by simp [getTypeConsArities])
    rw [har] at hlen
    obtain ⟨b, rfl⟩ : ∃ b, trest = [b] := by
      match trest, hlen with
      | [b], _ => exact ⟨b, rfl⟩
    · have hb : LMonoTy.WellKinded arity b := fun r k hr =>
        hwk r k (by simp [getTypeConsArities, hr])
      have ih := mkArrow'_destructArrow har b hb
      have hne := LMonoTy.destructArrow_non_empty b
      have e1 : (LMonoTy.tcons "arrow" [t1, b]).destructArrow = t1 :: b.destructArrow := by
        simp [LMonoTy.destructArrow, LMonoTys.destructArrow]
      rw [e1, List.dropLast_cons_of_ne_nil hne]
      have e2 : (t1 :: b.destructArrow).getLastD (LMonoTy.tcons "arrow" [t1, b]) =
          b.destructArrow.getLastD b := by
        obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
        rw [hx]; rfl
      rw [e2]
      show LMonoTy.arrow t1 _ = _
      rw [ih]; rfl
termination_by sizeOf ty
decreasing_by
  subst_vars
  simp only [LMonoTy.tcons.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]
  omega

variable {tc : TyConstrInterp} (vt : TyVarVal)

/-- **The encoding is total and backward functional** at every type where `encShaped` holds,
    over a type-constructor interpretation whose sorts are inhabited: every value has an
    encoding, and an encoded value determines the value it encodes. -/
private theorem encRel_props (hinh : ∀ s, Nonempty (SortDenote tc s)) (τ : LMonoTy)
    (hτ : encShaped τ = true) :
    (∀ x : TyDenote tc vt τ, ∃ y, EncRel vt τ x y) ∧
      (∀ (x x' : TyDenote tc vt τ) y, EncRel vt τ x y → EncRel vt τ x' y → x = x') := by
  cases hsh : shape τ with
  | carrier c =>
    obtain ⟨rfl, hc⟩ := shape_carrier hsh
    cases c with
    | smt => exact absurd rfl hc
    | codePoints | units | bytes | units32 =>
      exact ⟨fun x => ⟨StrOf.toSmtEnc x, rfl⟩, fun x x' y (h : y = _) (h' : y = _) =>
        StrOf.toSmtEnc_inj (h.symm.trans h')⟩
  | arrow a b =>
    cases shape_arrow hsh
    simp only [encShaped, Bool.and_eq_true] at hτ
    have iha := encRel_props hinh a hτ.1
    have ihb := encRel_props hinh b hτ.2
    refine ⟨fun f => ?_, fun f f' g (hf : ∀ x y, EncRel vt a x y → EncRel vt b (f x) (g y))
        (hf' : ∀ x y, EncRel vt a x y → EncRel vt b (f' x) (g y)) => ?_⟩
    · classical
      let pick : TyDenote tc vt b → TyDenote tc vt (trMono b) :=
        fun z => Classical.choose (ihb.1 z)
      refine ⟨fun y => if h : ∃ x, EncRel vt a x y then pick (f (Classical.choose h))
        else Classical.choice (hinh _), ?_⟩
      show ∀ x y, EncRel vt a x y → EncRel vt b (f x) _
      intro x y hxy
      have h : ∃ x, EncRel vt a x y := ⟨x, hxy⟩
      have hx : Classical.choose h = x := iha.2 _ _ _ (Classical.choose_spec h) hxy
      simp only [h, ↓reduceDIte]
      rw [hx]
      exact Classical.choose_spec (ihb.1 (f x))
    · funext x
      obtain ⟨y, hy⟩ := iha.1 x
      exact ihb.2 _ _ _ (hf x y hy) (hf' x y hy)
  | map k v =>
    cases shape_map hsh
    simp only [encShaped, Bool.and_eq_true] at hτ
    have ihk := encRel_props hinh k hτ.1
    have ihv := encRel_props hinh v hτ.2
    refine ⟨fun f => ?_, fun f f' g (hf : ∀ x y, EncRel vt k x y → EncRel vt v (f x) (g y))
        (hf' : ∀ x y, EncRel vt k x y → EncRel vt v (f' x) (g y)) => ?_⟩
    · classical
      let pick : TyDenote tc vt v → TyDenote tc vt (trMono v) :=
        fun z => Classical.choose (ihv.1 z)
      refine ⟨fun y => if h : ∃ x, EncRel vt k x y then pick (f (Classical.choose h))
        else Classical.choice (hinh _), ?_⟩
      show ∀ x y, EncRel vt k x y → EncRel vt v (f x) _
      intro x y hxy
      have h : ∃ x, EncRel vt k x y := ⟨x, hxy⟩
      have hx : Classical.choose h = x := ihk.2 _ _ _ (Classical.choose_spec h) hxy
      simp only [h, ↓reduceDIte]
      rw [hx]
      exact Classical.choose_spec (ihv.1 (f x))
    · funext x
      obtain ⟨y, hy⟩ := ihk.1 x
      exact ihv.2 _ _ _ (hf x y hy) (hf' x y hy)
  | seq a =>
    cases shape_seq hsh
    simp only [encShaped] at hτ
    have iha := encRel_props hinh a hτ
    refine ⟨fun xs => ⟨xs.map fun x => Classical.choose (iha.1 x), ?_⟩,
      fun xs xs' ys (h : List.Rel₂ (EncRel vt a) xs ys) (h' : List.Rel₂ (EncRel vt a) xs' ys) =>
        rel₂_functional iha.2 h h'⟩
    show List.Rel₂ (EncRel vt a) xs _
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons (Classical.choose_spec (iha.1 x)) ih
  | other =>
    have hfree := encShaped_other hsh hτ
    have hT := tyDenote_trMono_of_free (tc := tc) vt hfree
    refine ⟨fun x => ⟨cast hT.symm x, (encRel_other vt hsh _ _).2 (cast_heq hT.symm x).symm⟩,
      fun x x' y h h' => ?_⟩
    exact eq_of_heq (((encRel_other vt hsh _ _).1 h).trans ((encRel_other vt hsh _ _).1 h').symm)
termination_by sizeOf τ
where
  /-- Lists related pointwise to the same list by a backward functional relation are equal. -/
  rel₂_functional {A B : Type} {R : A → B → Prop} (hR : ∀ x x' y, R x y → R x' y → x = x') :
      ∀ {xs xs' : List A} {ys : List B}, List.Rel₂ R xs ys → List.Rel₂ R xs' ys → xs = xs'
    | _, _, _, .nil, .nil => rfl
    | _, _, _, .cons h t, .cons h' t' => by rw [hR _ _ _ h h', rel₂_functional hR t t']

/-- **Every value has an encoding**, at every type where `encShaped` holds. -/
theorem encRel_total (hinh : ∀ s, Nonempty (SortDenote tc s)) {τ : LMonoTy}
    (hτ : encShaped τ = true) (x : TyDenote tc vt τ) : ∃ y, EncRel vt τ x y :=
  (encRel_props vt hinh τ hτ).1 x

/-- **An encoded value determines the value it encodes**, at every type where `encShaped`
    holds. -/
theorem encRel_functional (hinh : ∀ s, Nonempty (SortDenote tc s)) {τ : LMonoTy}
    (hτ : encShaped τ = true) {x x' : TyDenote tc vt τ} {y : TyDenote tc vt (trMono τ)}
    (h : EncRel vt τ x y) (h' : EncRel vt τ x' y) : x = x' :=
  (encRel_props vt hinh τ hτ).2 x x' y h h'

end Core.StringsToSmt.TermProps

end -- public section
