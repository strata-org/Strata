/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.StringsToSmt
import Strata.Languages.Core.NameManglingProps
import Strata.DL.Lambda.TypeFactoryElimProps
import Strata.DL.Lambda.LTyUnifyProps
import all Strata.Transform.StringsToSmt
public import Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenote
import Strata.DL.Lambda.Denote.LExprDenoteConsts
import all Strata.DL.Lambda.Denote.LExprDenoteEq
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import Strata.DL.Lambda.LExprTProps
import Strata.DL.Lambda.Denote.EvalParametric
public import Strata.DL.Str.PairEncodingProps
import all Strata.DL.Str.PairEncodingProps
public import Strata.DL.Str.ConvertProps
import all Strata.DL.Str.ConvertProps
import all Strata.Languages.Core.Factory
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.Factory

/-! # The expression translation of `stringsToSmt` preserves meaning

`stringsToSmt` (`Strata.Transform.StringsToSmt`) writes every value of `cpString`, `u32String`,
`u16String` and `u8String` as an SMT-LIB string. This module proves that its translation of
*expressions* preserves their meaning, under the denotation of `Strata.DL.Lambda.Denote.LExprDenote`
(`LExpr.denote`, the semantic function the deductive-verification proofs use). Nothing here uses
`sorry`, an axiom or `native_decide`.

## The statement

`trExpr_sound`: let `trExprIn P (some Δ)` (`trExpr` when `Δ` is empty) translate a well-typed
expression `e` (type `τ`, context `Δ`) with no placeholder to `e'`, whose placeholders resolve
(`absRes`) to a clean expression, and let `e` satisfy `Cov` (below). Let the source interpretation `I` give each carrier's string
operations their meaning (`StrOps`), and the target
interpretation `J` give SMT-LIB's string, integer, Boolean and regex operations theirs (`StrOps`,
`IntBoolOps`, `RegexOps`) and interpret every operator the phase keeps on the encodings
(`OpsEncoded`). Then `e'` is well typed at `trMono τ` and, for every free- and bound-variable
valuation of the target related to the source's by the encoding (`FreeVarsEncoded`, `BRel`), the
denotation of `e'` is related to the denotation of `e` by `EncRel τ`: a string of
`cpString`/`u32String` is related to its pair encoding (`StrOf.toSmtEnc`), one of
`u8String`/`u16String` to itself as an SMT-LIB string, a value of any other type to itself
(`HEq`), pointwise through functions, maps and sequences. So a string-typed `e'` denotes the
encoding of `e`'s value, and an `int`- or `bool`-typed one (a length, `contains`, `<`, `indexof`,
`to_code`, a quantifier, an equality) denotes the same value (`trExpr_sound_bool` for a closed
formula).

It is proved in two steps. `trExpr_tr`: what `trExprIn` (with `trAppIn`) produces is related to its
input by `Tr`, the phase's rules written as a relation, with the phase's own `trConst?`,
`constraint?` and `trOp?`. `tr_sound`: `Tr` preserves meaning, by induction on `Tr`.

`Tr` covers every constructor (constants, operators, free and bound variables, lambdas,
applications, `ite`, equality, both quantifier forms) and every rule of `trOp?`: `Concat`,
`Contains`, `PrefixOf`, `SuffixOf`, `Replace`, `Lt`, `Le` at all four carriers; `Length`, `Substr`,
`At`, `IndexOf`, `ToCode`, `FromCode`, `ToInt`, `FromInt` at the identity encodings; `Length`,
`Substr`, `At`, `IndexOf`, `ToCode`, `FromCode` at the pair encodings; the eight per-element
validity predicates at each carrier; `U8Str.WidenU16` and `U16Str.CastU8` (`trOp1_sound`,
`trOp2_sound`, `trOp3_sound`, on the lemmas of `Strata.DL.Str.PairEncodingProps`). Off its
precondition `CastU8` is read through `StringsToSmt.CastU8Off`, which `OffOps` asks to mean, at
the encoding of a string, the encoding of what the source gives there: the source's meaning off
the precondition is not fixed (`StrOps` states `CastU8` on its precondition only).

The quantifier case is relative to the constraint the phase emits: `forall x :: C(x) ==> P'` and
`exists x :: C(x) && P'`, with `C` the range constraint of `constraint?`, which holds exactly on the
encodings (`constraint_denote`, from `RangeCarrier.inRange_iff`/`PairCarrier.pairs_iff` and the
regex lemmas `den_star_anyElem`/`den_star_pairRx`), so the encoded quantifier ranges over the
encodings of the source values (`quant_enc_core`). This is the case a premise under `exists`
would break: `exists x :: C(x) ==> P'` is true at any SMT-LIB string outside the image, whatever
`P` is.

## What is assumed, and what is not covered

* `RegexOps`: `Core.Factory` leaves `Str.InRegEx` and the `Re.*` operators uninterpreted, so their
  SMT-LIB meaning (through a language `rd` of each regex value) is a hypothesis, as the real
  operations are in `Core.RealsAsReal`; it is what the solver is trusted to decide.
* `OffOps`: the function the phase reads `U16Str.CastU8` through off its precondition,
  `StringsToSmt.CastU8Off`, means under `J`, at the encoding of a string outside the bytes' range,
  the encoding of what `CastU8` means there under `I`.
* `OpsEncoded`: an operator the phase keeps at a type holding a non-SMT string (an uninterpreted
  function over `cpString`, `Map.select` at `Map int cpString`) must mean, under `J`, the encoding
  of its meaning under `I`, at every annotation the phase accepts (`trTy`) that is an instance of
  its signature in `Core.Factory` (`FactoryInst`). For a type without one it says that `I` and
  `J` agree.
* `FreeVarsEncoded`: the free variables' values are related at every type `trTy` accepts.
* `Strata.Transform.StringsToSmtModel` shows that `Core.factoryInterp`, as both interpretations,
  satisfies `StrOps`, `IntBoolOps`, `OffOps` and `OpsEncoded` (`Model.strOps`,
  `Model.intBoolOps`, `Model.offOps`, `Model.opsEncoded`). It does not satisfy `RegexOps`: it reads
  the sort `regex` as `Unit`. A model reading regular expressions as languages (such as
  `WPPipeline.regexModel`) should; that is not shown here, nor that the premises of
  `trExpr_sound` hold together (`SeqSiteOps` and `AbsEncoded` included).
* Terms with no exact translation: the phase writes each as an application of an
  uninterpreted function `StringsToSmt.Abs.<n>` to the term's variables (`abstractAt`, then
  `absResolve`; `Tr.abstr`), which the target reads at the encoding of the term's value
  (`AbsEncoded`). Among them is every equality whose operands are not at an `eqSafe` type, and
  `Sequence.contains` on elements that are not: the encoding fixes a function from a non-SMT
  string only on the image, so equal source functions may have unequal encodings. The phase
  reads the operands' type off their annotations (`annotTy?`, `eqDecided`, `cmpUnsafe`) and
  abstracts the term when it is not `eqSafe` or not
  determined; that the type it reads is the operands' type is proved (`annotTy_sound`,
  `eqSafe_of_eqDecided`), so `trExpr_tr` discharges `Tr.eq`'s condition from the phase's check.
* `Cov`, the conditions `trExpr_tr` needs of `e`: every binder is annotated, every operator is
  annotated with an instance of its factory type (`FactoryInst`), every operation of a non-SMT
  carrier is named and annotated as in the factory (`opName`, `opTy`), and none is folded by the
  phase's literal folding (`foldLit?` and `evalLit?`): the folding of closed literal terms is not
  covered. Annotated binders and
  operators at instances of their factory types are what type checking produces
  (`typeAnnotated`); the folding conditions are hypotheses on `e`.
* The partial `Sequence` operations (`select`, `update`, `take`, `drop` and their `!` variants)
  at a carrier site, whose element type holds a non-SMT string (`seqSite?`): the phase writes each
  through a guard it declares (`seqGuardName`), whose body is `if inRange(args') then op'(args')
  else d(args')`, `d` a fallback (`seqOffName`), since the factory axioms fix these operations in
  range only. `Tr.seq2` and `Tr.seq3` relate a site to the guard applied to the translated
  arguments, and `SeqSiteOps` asks `J` to read the guard as the encoding of what `I` gives the
  operation, at every argument (`SeqSiteOps.of_parts` gives it from the guard's body).
-/

public section

namespace Core.StringsToSmt.TermProps

open Lambda Strata.Str

/-- The translation of types. -/
@[expose] def trMono : LMonoTy → LMonoTy
  | .tcons "cpString" [] => .string
  | .tcons "u16String" [] => .string
  | .tcons "u8String" [] => .string
  | .tcons "u32String" [] => .string
  | .tcons n args => .tcons n (trMonos args)
  | t => t
where
  /-- `trMono` of each type. -/
  trMonos : List LMonoTy → List LMonoTy
  | [] => []
  | t :: ts => trMono t :: trMonos ts

variable {tc : TyConstrInterp} (vt : TyVarVal) {F : Lambda.Factory CoreLParams}

-- The root of the names the phase generates (`genRoot`), and the table of the terms it
-- abstracts (`absDecls`).
variable {P : String} {T : Array AbsKey}

/-- The relation between a value and its encoding. -/
@[expose] def EncRel : (τ : LMonoTy) → TyDenote tc vt τ → TyDenote tc vt (trMono τ) → Prop
  | .tcons "cpString" [], x, y => y = StrOf.toSmtEnc (c := .codePoints) x
  | .tcons "u16String" [], x, y => y = StrOf.toSmtEnc (c := .units) x
  | .tcons "u8String" [], x, y => y = StrOf.toSmtEnc (c := .bytes) x
  | .tcons "u32String" [], x, y => y = StrOf.toSmtEnc (c := .units32) x
  | .tcons "arrow" [a, b], f, g => ∀ x y, EncRel a x y → EncRel b (f x) (g y)
  | .tcons "Map" [a, b], f, g => ∀ x y, EncRel a x y → EncRel b (f x) (g y)
  | .tcons "Sequence" [a], xs, ys => List.Rel₂ (EncRel a) xs ys
  | _, x, y => HEq x y

/-! ### Types -/

mutual
/-- A type with no non-SMT string is its own translation. -/
theorem trMono_of_free : ∀ (τ : LMonoTy), tyHasNonSmtStr τ = false → trMono τ = τ
  | .ftvar _, _ => rfl
  | .bitvec _, _ => rfl
  | .tcons n args, h => by
    simp only [tyHasNonSmtStr, Bool.or_eq_false_iff] at h
    obtain ⟨hn, hargs⟩ := h
    have hrest : trMono.trMonos args = args := trMonos_of_free args hargs
    unfold trMono
    split <;> simp_all [isNonSmtStrTyName]
termination_by τ => sizeOf τ
/-- `trMonos_of_free` on lists. -/
theorem trMonos_of_free : ∀ (ts : List LMonoTy), tysHaveNonSmtStr ts = false →
    trMono.trMonos ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [tysHaveNonSmtStr, Bool.or_eq_false_iff] at h
    simp only [trMono.trMonos, trMono_of_free t h.1, trMonos_of_free ts h.2]
termination_by ts => sizeOf ts
end

/-! ### The relation on types without a non-SMT string -/

/-- Functions between equal types are related pointwise by `HEq` exactly when they are `HEq`. -/
theorem heq_fun_iff {A B A' B' : Type} (hA : A = A') (hB : B = B') (f : A → B) (g : A' → B') :
    (∀ x y, HEq x y → HEq (f x) (g y)) ↔ HEq f g := by
  subst hA hB
  constructor
  · intro h; exact heq_of_eq (funext fun x => eq_of_heq (h x x HEq.rfl))
  · intro h x y hxy; cases eq_of_heq h; cases eq_of_heq hxy; rfl

/-- Lists of equal types are related pointwise by `HEq` exactly when they are `HEq`. -/
theorem rel₂_heq_iff {A A' : Type} (hA : A = A') (xs : List A) (ys : List A') :
    List.Rel₂ (fun x y => HEq x y) xs ys ↔ HEq xs ys := by
  subst hA
  constructor
  · intro h
    induction h with
    | nil => rfl
    | cons hab _ ih => cases eq_of_heq hab; cases eq_of_heq ih; rfl
  · intro h
    cases eq_of_heq h
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons HEq.rfl (ih HEq.rfl)

/-- The denotations of a type without a non-SMT string and of its translation are the same. -/
theorem tyDenote_trMono_of_free {τ : LMonoTy} (h : tyHasNonSmtStr τ = false) :
    TyDenote tc vt (trMono τ) = TyDenote tc vt τ := by
  rw [trMono_of_free τ h]

/-- **On a type without a non-SMT string the relation is `HEq`**: such a value is its own
    encoding. -/
theorem encRel_iff_heq (τ : LMonoTy) (h : tyHasNonSmtStr τ = false)
    (x : TyDenote tc vt τ) (y : TyDenote tc vt (trMono τ)) : EncRel vt τ x y ↔ HEq x y := by
  unfold EncRel
  split
  all_goals first
    | (simp [tyHasNonSmtStr, isNonSmtStrTyName] at h; done)
    | skip
  next a b f g =>
    simp only [tyHasNonSmtStr, tysHaveNonSmtStr, Bool.or_false, Bool.or_eq_false_iff] at h
    have iha := encRel_iff_heq a h.2.1
    have ihb := encRel_iff_heq b h.2.2
    simp only [iha, ihb]
    exact heq_fun_iff (tyDenote_trMono_of_free vt h.2.1).symm
      (tyDenote_trMono_of_free vt h.2.2).symm f g
  next a b f g =>
    simp only [tyHasNonSmtStr, tysHaveNonSmtStr, Bool.or_false, Bool.or_eq_false_iff] at h
    have iha := encRel_iff_heq a h.2.1
    have ihb := encRel_iff_heq b h.2.2
    simp only [iha, ihb]
    exact heq_fun_iff (tyDenote_trMono_of_free vt h.2.1).symm
      (tyDenote_trMono_of_free vt h.2.2).symm f g
  next a xs ys =>
    simp only [tyHasNonSmtStr, tysHaveNonSmtStr, Bool.or_false, Bool.or_eq_false_iff] at h
    have iha := encRel_iff_heq a h.2
    have : EncRel vt (tc := tc) a = fun x y => HEq x y := funext fun x => funext fun y =>
      propext (iha x y)
    rw [this]
    exact rel₂_heq_iff (tyDenote_trMono_of_free vt h.2).symm xs ys
  next => exact Iff.rfl
termination_by sizeOf τ
decreasing_by all_goals (simp_wf; subst_vars; simp only [LMonoTy.tcons.sizeOf_spec, List.cons.sizeOf_spec]; omega)

/-! ### Equality is decided on the encodings

The phase translates an equality only at an `eqSafe` type (`Core.StringsToSmt.eqSafe`), and fails
closed elsewhere. -/

/-- **A value of a type with no non-SMT string encodes itself**: an interpretation read at such a
    type and at its translation, which is the same type, is related to itself. -/
theorem encRel_self_free {τ : LMonoTy} (h : tyHasNonSmtStr τ = false)
    (G : (σ : LMonoTy) → TyDenote tc vt σ) : EncRel vt τ (G τ) (G (trMono τ)) := by
  refine (encRel_iff_heq vt τ h _ _).2 ?_
  have e := trMono_of_free τ h
  suffices ∀ σ, σ = τ → HEq (G τ) (G σ) from this _ e
  intro σ hσ; subst hσ; rfl

/-- Values related by `HEq` to two others are equal exactly when the others are. -/
theorem heq_eq_iff {A B : Type} {x1 x2 : A} {y1 y2 : B} (h1 : HEq x1 y1) (h2 : HEq x2 y2) :
    x1 = x2 ↔ y1 = y2 := by
  cases h1; cases h2; exact Iff.rfl

/-- Lists related pointwise by a relation under which equality is decided on either side are
    equal exactly when their images are. -/
theorem rel₂_eq_iff {A B : Type} {R : A → B → Prop}
    (hR : ∀ a1 b1 a2 b2, R a1 b1 → R a2 b2 → (a1 = a2 ↔ b1 = b2)) :
    ∀ {xs1 ys1 xs2 ys2}, List.Rel₂ R xs1 ys1 → List.Rel₂ R xs2 ys2 → (xs1 = xs2 ↔ ys1 = ys2)
  | _, _, _, _, .nil, .nil => by simp
  | _, _, _, _, .nil, .cons _ _ => by simp
  | _, _, _, _, .cons _ _, .nil => by simp
  | _, _, _, _, .cons h1 t1, .cons h2 t2 => by
    simp only [List.cons.injEq]
    rw [hR _ _ _ _ h1 h2, rel₂_eq_iff hR t1 t2]

/-- How `EncRel` reads a type. -/
inductive TyShape where
  /-- A non-SMT string type. -/
  | carrier (c : Carrier)
  /-- A function type. -/
  | arrow (a b : LMonoTy)
  /-- A map type. -/
  | map (a b : LMonoTy)
  /-- A sequence type. -/
  | seq (a : LMonoTy)
  /-- Any other type, where the relation is `HEq`. -/
  | other

/-- The shape of a type, as `EncRel` reads it. -/
@[expose] def shape : LMonoTy → TyShape
  | .tcons "cpString" [] => .carrier .codePoints
  | .tcons "u16String" [] => .carrier .units
  | .tcons "u8String" [] => .carrier .bytes
  | .tcons "u32String" [] => .carrier .units32
  | .tcons "arrow" [a, b] => .arrow a b
  | .tcons "Map" [a, b] => .map a b
  | .tcons "Sequence" [a] => .seq a
  | _ => .other

/-- A type of shape `carrier c` is the string type of `c`, a carrier other than SMT-LIB's. -/
theorem shape_carrier {τ : LMonoTy} {c : Carrier} (h : shape τ = .carrier c) :
    τ = .tcons (strTyName c) [] ∧ c ≠ .smt := by
  unfold shape at h; split at h <;> cases h <;> exact ⟨rfl, by decide⟩

/-- A type of shape `arrow a b` is `a → b`. -/
theorem shape_arrow {τ a b : LMonoTy} (h : shape τ = .arrow a b) : τ = .tcons "arrow" [a, b] := by
  unfold shape at h; split at h <;> cases h; rfl

/-- A type of shape `map a b` is `Map a b`. -/
theorem shape_map {τ a b : LMonoTy} (h : shape τ = .map a b) : τ = .tcons "Map" [a, b] := by
  unfold shape at h; split at h <;> cases h; rfl

/-- A type of shape `seq a` is `Sequence a`. -/
theorem shape_seq {τ a : LMonoTy} (h : shape τ = .seq a) : τ = .tcons "Sequence" [a] := by
  unfold shape at h; split at h <;> cases h; rfl

/-- On a type of shape `other` the relation is `HEq`. -/
theorem encRel_other {τ : LMonoTy} (h : shape τ = .other) (x : TyDenote tc vt τ)
    (y : TyDenote tc vt (trMono τ)) : EncRel vt τ x y ↔ HEq x y := by
  unfold EncRel
  split <;> first | exact Iff.rfl | simp [shape] at h

/-- **Equality is decided on the encodings**, at an `eqSafe` type: two values are equal exactly
    when their encodings are. -/
theorem encRel_eq_iff (τ : LMonoTy) (hs : eqSafe τ = true)
    (x1 x2 : TyDenote tc vt τ) (y1 y2 : TyDenote tc vt (trMono τ))
    (h1 : EncRel vt τ x1 y1) (h2 : EncRel vt τ x2 y2) : x1 = x2 ↔ y1 = y2 := by
  cases hsh : shape τ with
  | carrier c =>
    obtain ⟨rfl, hc⟩ := shape_carrier hsh
    cases c with
    | smt => exact absurd rfl hc
    | codePoints | units | bytes | units32 =>
      have h1 : y1 = StrOf.toSmtEnc x1 := h1
      have h2 : y2 = StrOf.toSmtEnc x2 := h2
      subst h1 h2
      exact ⟨fun e => e ▸ rfl, fun e => StrOf.toSmtEnc_inj e⟩
  | arrow a b =>
    cases shape_arrow hsh
    have h1 : ∀ x y, EncRel vt a x y → EncRel vt b (x1 x) (y1 y) := h1
    have h2 : ∀ x y, EncRel vt a x y → EncRel vt b (x2 x) (y2 y) := h2
    simp only [eqSafe, Bool.and_eq_true, Bool.not_eq_true'] at hs
    have ha := encRel_iff_heq (tc := tc) vt a hs.1
    have hT := tyDenote_trMono_of_free (tc := tc) vt hs.1
    constructor
    · intro e; subst e
      funext y
      have hxy : HEq (cast hT y) y := cast_heq hT y
      exact (encRel_eq_iff b hs.2 _ _ _ _ (h1 _ _ ((ha _ _).2 hxy))
        (h2 _ _ ((ha _ _).2 hxy))).1 rfl
    · intro e; subst e
      funext x
      have hxy : HEq x (cast hT.symm x) := (cast_heq hT.symm x).symm
      exact (encRel_eq_iff b hs.2 _ _ _ _ (h1 _ _ ((ha _ _).2 hxy))
        (h2 _ _ ((ha _ _).2 hxy))).2 rfl
  | map k v =>
    cases shape_map hsh
    have h1 : ∀ x y, EncRel vt k x y → EncRel vt v (x1 x) (y1 y) := h1
    have h2 : ∀ x y, EncRel vt k x y → EncRel vt v (x2 x) (y2 y) := h2
    simp only [eqSafe, Bool.and_eq_true, Bool.not_eq_true'] at hs
    have hk := encRel_iff_heq (tc := tc) vt k hs.1
    have hT := tyDenote_trMono_of_free (tc := tc) vt hs.1
    constructor
    · intro e; subst e
      funext y
      have hxy : HEq (cast hT y) y := cast_heq hT y
      exact (encRel_eq_iff v hs.2 _ _ _ _ (h1 _ _ ((hk _ _).2 hxy))
        (h2 _ _ ((hk _ _).2 hxy))).1 rfl
    · intro e; subst e
      funext x
      have hxy : HEq x (cast hT.symm x) := (cast_heq hT.symm x).symm
      exact (encRel_eq_iff v hs.2 _ _ _ _ (h1 _ _ ((hk _ _).2 hxy))
        (h2 _ _ ((hk _ _).2 hxy))).2 rfl
  | seq a =>
    cases shape_seq hsh
    have h1 : List.Rel₂ (EncRel vt a) x1 y1 := h1
    have h2 : List.Rel₂ (EncRel vt a) x2 y2 := h2
    simp only [eqSafe] at hs
    exact rel₂_eq_iff (fun a1 b1 a2 b2 r1 r2 => encRel_eq_iff a hs a1 a2 b1 b2 r1 r2) h1 h2
  | other =>
    exact heq_eq_iff ((encRel_other vt hsh x1 y1).1 h1) ((encRel_other vt hsh x2 y2).1 h2)
termination_by sizeOf τ
decreasing_by all_goals (simp_wf; subst_vars; simp only [LMonoTy.tcons.sizeOf_spec, List.cons.sizeOf_spec]; omega)

/-! ### The operators the phase emits -/

/-- The type of regular expressions. -/
@[expose] def regexTy : LMonoTy := .tcons "regex" []

/-- `strLengthOp` is the operator `Str.Length`, at its type. -/
private theorem strLengthOp_eq : strLengthOp = .op default ⟨"Str.Length", ()⟩ (some (.arrow .string .int)) := rfl

/-- `strConcatOp` is the operator `Str.Concat`, at its type. -/
private theorem strConcatOp_eq : strConcatOp = .op default ⟨"Str.Concat", ()⟩ (some (.arrow .string (.arrow .string .string))) := rfl

/-- `strSubstrOp` is the operator `Str.Substr`, at its type. -/
private theorem strSubstrOp_eq : strSubstrOp = .op default ⟨"Str.Substr", ()⟩ (some (.arrow .string (.arrow .int (.arrow .int .string)))) := rfl

/-- `strAtOp` is the operator `Str.At`, at its type. -/
private theorem strAtOp_eq : strAtOp = .op default ⟨"Str.At", ()⟩ (some (.arrow .string (.arrow .int .string))) := rfl

/-- `strIndexOfOp` is the operator `Str.IndexOf`, at its type. -/
private theorem strIndexOfOp_eq : strIndexOfOp = .op default ⟨"Str.IndexOf", ()⟩ (some (.arrow .string (.arrow .string (.arrow .int .int)))) := rfl

/-- `strContainsOp` is the operator `Str.Contains`, at its type. -/
private theorem strContainsOp_eq : strContainsOp = .op default ⟨"Str.Contains", ()⟩ (some (.arrow .string (.arrow .string .bool))) := rfl

/-- `strPrefixOfOp` is the operator `Str.PrefixOf`, at its type. -/
private theorem strPrefixOfOp_eq : strPrefixOfOp = .op default ⟨"Str.PrefixOf", ()⟩ (some (.arrow .string (.arrow .string .bool))) := rfl

/-- `strSuffixOfOp` is the operator `Str.SuffixOf`, at its type. -/
private theorem strSuffixOfOp_eq : strSuffixOfOp = .op default ⟨"Str.SuffixOf", ()⟩ (some (.arrow .string (.arrow .string .bool))) := rfl

/-- `strReplaceOp` is the operator `Str.Replace`, at its type. -/
private theorem strReplaceOp_eq : strReplaceOp = .op default ⟨"Str.Replace", ()⟩ (some (.arrow .string (.arrow .string (.arrow .string .string)))) := rfl

/-- `strLtOp` is the operator `Str.Lt`, at its type. -/
private theorem strLtOp_eq : strLtOp = .op default ⟨"Str.Lt", ()⟩ (some (.arrow .string (.arrow .string .bool))) := rfl

/-- `strLeOp` is the operator `Str.Le`, at its type. -/
private theorem strLeOp_eq : strLeOp = .op default ⟨"Str.Le", ()⟩ (some (.arrow .string (.arrow .string .bool))) := rfl

/-- `strToCodeOp` is the operator `Str.ToCode`, at its type. -/
private theorem strToCodeOp_eq : strToCodeOp = .op default ⟨"Str.ToCode", ()⟩ (some (.arrow .string .int)) := rfl

/-- `strFromCodeOp` is the operator `Str.FromCode`, at its type. -/
private theorem strFromCodeOp_eq : strFromCodeOp = .op default ⟨"Str.FromCode", ()⟩ (some (.arrow .int .string)) := rfl

/-- `strToIntOp` is the operator `Str.ToInt`, at its type. -/
private theorem strToIntOp_eq : strToIntOp = .op default ⟨"Str.ToInt", ()⟩ (some (.arrow .string .int)) := rfl

/-- `strFromIntOp` is the operator `Str.FromInt`, at its type. -/
private theorem strFromIntOp_eq : strFromIntOp = .op default ⟨"Str.FromInt", ()⟩ (some (.arrow .int .string)) := rfl

/-- `strInRegexOp` is the operator `Str.InRegEx`, at its type. -/
private theorem strInRegexOp_eq : strInRegexOp = .op default ⟨"Str.InRegEx", ()⟩ (some (.arrow .string (.arrow regexTy .bool))) := rfl

/-- `strToRegexOp` is the operator `Str.ToRegEx`, at its type. -/
private theorem strToRegexOp_eq : strToRegexOp = .op default ⟨"Str.ToRegEx", ()⟩ (some (.arrow .string regexTy)) := rfl

/-- `reNoneOp` is the operator `Re.None`, at its type. -/
private theorem reNoneOp_eq : reNoneOp = .op default ⟨"Re.None", ()⟩ (some (regexTy)) := rfl

/-- `reAllOp` is the operator `Re.All`, at its type. -/
private theorem reAllOp_eq : reAllOp = .op default ⟨"Re.All", ()⟩ (some (regexTy)) := rfl

/-- `reAllCharOp` is the operator `Re.AllChar`, at its type. -/
private theorem reAllCharOp_eq : reAllCharOp = .op default ⟨"Re.AllChar", ()⟩ (some (regexTy)) := rfl

/-- `reRangeOp` is the operator `Re.Range`, at its type. -/
private theorem reRangeOp_eq : reRangeOp = .op default ⟨"Re.Range", ()⟩ (some (.arrow .string (.arrow .string regexTy))) := rfl

/-- `reConcatOp` is the operator `Re.Concat`, at its type. -/
private theorem reConcatOp_eq : reConcatOp = .op default ⟨"Re.Concat", ()⟩ (some (.arrow regexTy (.arrow regexTy regexTy))) := rfl

/-- `reUnionOp` is the operator `Re.Union`, at its type. -/
private theorem reUnionOp_eq : reUnionOp = .op default ⟨"Re.Union", ()⟩ (some (.arrow regexTy (.arrow regexTy regexTy))) := rfl

/-- `reInterOp` is the operator `Re.Inter`, at its type. -/
private theorem reInterOp_eq : reInterOp = .op default ⟨"Re.Inter", ()⟩ (some (.arrow regexTy (.arrow regexTy regexTy))) := rfl

/-- `reStarOp` is the operator `Re.Star`, at its type. -/
private theorem reStarOp_eq : reStarOp = .op default ⟨"Re.Star", ()⟩ (some (.arrow regexTy regexTy)) := rfl

/-- `rePlusOp` is the operator `Re.Plus`, at its type. -/
private theorem rePlusOp_eq : rePlusOp = .op default ⟨"Re.Plus", ()⟩ (some (.arrow regexTy regexTy)) := rfl

/-- `reCompOp` is the operator `Re.Comp`, at its type. -/
private theorem reCompOp_eq : reCompOp = .op default ⟨"Re.Comp", ()⟩ (some (.arrow regexTy regexTy)) := rfl

/-- `reLoopOp` is the operator `Re.Loop`, at its type. -/
private theorem reLoopOp_eq : reLoopOp = .op default ⟨"Re.Loop", ()⟩ (some (.arrow regexTy (.arrow .int (.arrow .int regexTy)))) := rfl

/-- `intAddOp` is the operator `Int.Add`, at its type. -/
private theorem intAddOp_eq : intAddOp = .op default ⟨"Int.Add", ()⟩ (some (.arrow .int (.arrow .int .int))) := rfl

/-- `intSubOp` is the operator `Int.Sub`, at its type. -/
private theorem intSubOp_eq : intSubOp = .op default ⟨"Int.Sub", ()⟩ (some (.arrow .int (.arrow .int .int))) := rfl

/-- `intMulOp` is the operator `Int.Mul`, at its type. -/
private theorem intMulOp_eq : intMulOp = .op default ⟨"Int.Mul", ()⟩ (some (.arrow .int (.arrow .int .int))) := rfl

/-- `intDivOp` is the operator `Int.Div`, at its type. -/
private theorem intDivOp_eq : intDivOp = .op default ⟨"Int.Div", ()⟩ (some (.arrow .int (.arrow .int .int))) := rfl

/-- `intModOp` is the operator `Int.Mod`, at its type. -/
private theorem intModOp_eq : intModOp = .op default ⟨"Int.Mod", ()⟩ (some (.arrow .int (.arrow .int .int))) := rfl

/-- `intLtOp` is the operator `Int.Lt`, at its type. -/
private theorem intLtOp_eq : intLtOp = .op default ⟨"Int.Lt", ()⟩ (some (.arrow .int (.arrow .int .bool))) := rfl

/-- `intLeOp` is the operator `Int.Le`, at its type. -/
private theorem intLeOp_eq : intLeOp = .op default ⟨"Int.Le", ()⟩ (some (.arrow .int (.arrow .int .bool))) := rfl

/-- `boolAndOp` is the operator `Bool.And`, at its type. -/
private theorem boolAndOp_eq : boolAndOp = .op default ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))) := rfl

/-- `boolImpliesOp` is the operator `Bool.Implies`, at its type. -/
private theorem boolImpliesOp_eq : boolImpliesOp = .op default ⟨"Bool.Implies", ()⟩ (some (.arrow .bool (.arrow .bool .bool))) := rfl

/-! ### Reading `Except` computations -/

/-- A bind succeeds exactly when both steps do. -/
theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

/-- `pure a` succeeds with `a`. -/
theorem pure_ok {ε α : Type} {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

/-! ### Typing of the expressions the phase builds -/

open LExpr in
/-- An SMT-LIB string literal has type `string`. -/
theorem smtLit_typed {m : ExprSourceLoc} {l : List Nat} {e : Expr} (Δ : List LMonoTy)
    (h : smtLit m l = .ok e) : LExpr.HasTypeA (T := CoreLParams) Δ e .string := by
  unfold smtLit at h
  split at h
  · cases h; exact .const rfl
  · cases h

open LExpr in
/-- A regex built by `rxToCore` has type `regex`. -/
theorem rxToCore_typed {m : ExprSourceLoc} (Δ : List LMonoTy) :
    ∀ (r : Rx) {e : Expr}, rxToCore m r = .ok e → LExpr.HasTypeA (T := CoreLParams) Δ e regexTy
  | .none, e, h => by cases h; rw [reNoneOp_eq]; exact .op
  | .all, e, h => by cases h; rw [reAllOp_eq]; exact .op
  | .allChar, e, h => by cases h; rw [reAllCharOp_eq]; exact .op
  | .str t, e, h => by
    simp only [rxToCore, bind_ok, pure_ok] at h
    obtain ⟨a, ha, rfl⟩ := h
    rw [app, mkApp, mkApp, strToRegexOp_eq]
    exact .app .op (smtLit_typed Δ ha)
  | .range lo hi, e, h => by
    simp only [rxToCore, bind_ok, pure_ok] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    rw [app, mkApp, mkApp, mkApp, reRangeOp_eq]
    exact .app (.app .op (smtLit_typed Δ ha)) (smtLit_typed Δ hb)
  | .cat a b, e, h => by
    simp only [rxToCore, bind_ok, pure_ok] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    rw [app, mkApp, mkApp, mkApp, reConcatOp_eq]
    exact .app (.app .op (rxToCore_typed Δ a hx)) (rxToCore_typed Δ b hy)
  | .union a b, e, h => by
    simp only [rxToCore, bind_ok, pure_ok] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    rw [app, mkApp, mkApp, mkApp, reUnionOp_eq]
    exact .app (.app .op (rxToCore_typed Δ a hx)) (rxToCore_typed Δ b hy)
  | .inter a b, e, h => by
    simp only [rxToCore, bind_ok, pure_ok] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    rw [app, mkApp, mkApp, mkApp, reInterOp_eq]
    exact .app (.app .op (rxToCore_typed Δ a hx)) (rxToCore_typed Δ b hy)
  | .star a, e, h => by
    simp only [rxToCore, bind_ok, pure_ok] at h
    obtain ⟨x, hx, rfl⟩ := h
    rw [app, mkApp, mkApp, reStarOp_eq]
    exact .app .op (rxToCore_typed Δ a hx)
  | .plus a, e, h => by
    simp only [rxToCore, bind_ok, pure_ok] at h
    obtain ⟨x, hx, rfl⟩ := h
    rw [app, mkApp, mkApp, rePlusOp_eq]
    exact .app .op (rxToCore_typed Δ a hx)
  | .comp a, e, h => by
    simp only [rxToCore, bind_ok, pure_ok] at h
    obtain ⟨x, hx, rfl⟩ := h
    rw [app, mkApp, mkApp, reCompOp_eq]
    exact .app .op (rxToCore_typed Δ a hx)
  | .opt a, e, h => by
    simp only [rxToCore, bind_ok, pure_ok] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    rw [app, mkApp, mkApp, mkApp, reUnionOp_eq, app, mkApp, mkApp, strToRegexOp_eq]
    exact .app (.app .op (.app .op (smtLit_typed Δ hx))) (rxToCore_typed Δ a hy)
  | .diff a b, e, h => by
    simp only [rxToCore, bind_ok, pure_ok] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    rw [app, mkApp, mkApp, mkApp, reInterOp_eq, app, mkApp, mkApp, reCompOp_eq]
    exact .app (.app .op (rxToCore_typed Δ a hx)) (.app .op (rxToCore_typed Δ b hy))
  | .loop a lo hi, e, h => by
    simp only [rxToCore, bind_ok, pure_ok] at h
    obtain ⟨x, hx, rfl⟩ := h
    rw [app, mkApp, mkApp, mkApp, mkApp, reLoopOp_eq]
    exact .app (.app (.app .op (rxToCore_typed Δ a hx)) (.const rfl)) (.const rfl)

open LExpr in
/-- The range constraint built by `constraint?` has type `bool`, on a string. -/
theorem constraint_typed {m : ExprSourceLoc} {c : Carrier} {x cst : Expr} (Δ : List LMonoTy)
    (hx : LExpr.HasTypeA (T := CoreLParams) Δ x .string) (h : constraint? m c x = .ok (some cst)) :
    LExpr.HasTypeA (T := CoreLParams) Δ cst .bool := by
  unfold constraint? at h
  split at h
  · cases h
  · simp only [inRx, bind_ok, pure_ok, Option.some.injEq] at h
    obtain ⟨a, ⟨r, hr, rfl⟩, rfl⟩ := h
    rw [app, mkApp, mkApp, mkApp, strInRegexOp_eq]
    exact .app (.app .op hx) (rxToCore_typed Δ _ hr)
  · simp only [inRx, bind_ok, pure_ok, Option.some.injEq] at h
    obtain ⟨a, ⟨r, hr, rfl⟩, rfl⟩ := h
    simp only [app, mkApp, strInRegexOp_eq, boolAndOp_eq, intModOp_eq, strLengthOp_eq, intLit]
    exact .app (.app .op (.app (.app .op hx) (rxToCore_typed Δ _ hr)))
      (.eq (.app (.app .op (.app .op hx)) (.const rfl)) (.const rfl))

/-- The string type of a carrier. -/
@[expose] def strTy (c : Carrier) : LMonoTy := .tcons (strTyName c) []

/-- The prefix of the names of a carrier's operations in the factory. -/
@[expose] def pfxOf : Carrier → String
  | .smt => "Str"
  | .codePoints => "CpStr"
  | .units => "U16Str"
  | .bytes => "U8Str"
  | .units32 => "U32Str"

/-- The name of the operation `op` of carrier `c` in the factory (`CpStr.Length`). -/
@[expose] def opName (c : Carrier) (op : String) : String := pfxOf c ++ "." ++ op

/-- Whether the validity predicate `p` (one of `predRanges?`) is a function of carrier `c` in
    `Core.Factory` (`Core.StrExtraSpecs`): `CpStr.Scalar` is, `U16Str.Scalar` is not. -/
@[expose] def predAt : Carrier → String → Bool
  | .smt, p => p == "Scalar" || p == "Ascii" || p == "Latin1" || p == "NoAstralHigh"
  | .codePoints, p => p == "Scalar" || p == "InSmt" || p == "EscOnly" || p == "Ascii" ||
      p == "Latin1" || p == "NoAstralHigh"
  | .units, p => p == "Ascii" || p == "Latin1" || p == "NoAstralHigh"
  | .bytes, p => p == "Ascii"
  | .units32, p => p == "Scalar" || p == "InSmt" || p == "Ascii" || p == "Latin1" ||
      p == "FitsU16" || p == "FitsCp"

/-- The type, in the factory, of the operation `op` of carrier `c` that the phase translates. -/
@[expose] def opTy (c : Carrier) (op : String) : Option LMonoTy :=
  let s := strTy c
  match op with
  | "Length" | "ToCode" | "ToInt" => some (.arrow s .int)
  | "Concat" => some (.arrow s (.arrow s s))
  | "Contains" | "PrefixOf" | "SuffixOf" | "Lt" | "Le" => some (.arrow s (.arrow s .bool))
  | "Substr" => some (.arrow s (.arrow .int (.arrow .int s)))
  | "At" => some (.arrow s (.arrow .int s))
  | "IndexOf" => some (.arrow s (.arrow s (.arrow .int .int)))
  | "Replace" => some (.arrow s (.arrow s (.arrow s s)))
  | "FromCode" | "FromInt" => some (.arrow .int s)
  | "WidenU16" => some (.arrow s (strTy .units))
  | "CastU8" => some (.arrow s (strTy .bytes))
  | p => if (predRanges? p).isSome && predAt c p then some (.arrow s .bool) else none

/-- The translation of a function type. -/
@[simp] theorem trMono_arrow (a b : LMonoTy) : trMono (.arrow a b) = .arrow (trMono a) (trMono b) :=
  rfl
/-- The translation of `int`. -/
@[simp] theorem trMono_int : trMono .int = .int := rfl
/-- The translation of `bool`. -/
@[simp] theorem trMono_bool : trMono .bool = .bool := rfl
/-- The translation of `string`. -/
@[simp] theorem trMono_string : trMono .string = .string := rfl
/-- The translation of a non-SMT string type. -/
theorem trMono_strTy {c : Carrier} (hc : c ≠ .smt) : trMono (strTy c) = .string := by
  cases c <;> first | rfl | exact absurd rfl hc
/-- The translation of `cpString`. -/
theorem trMono_cp : trMono (.tcons "cpString" []) = .string := rfl
/-- The translation of `u16String`. -/
theorem trMono_u16 : trMono (.tcons "u16String" []) = .string := rfl
/-- The translation of `u8String`. -/
theorem trMono_u8 : trMono (.tcons "u8String" []) = .string := rfl
/-- The translation of `u32String`. -/
theorem trMono_u32 : trMono (.tcons "u32String" []) = .string := rfl

open LExpr in
/-- A unary operator applied: its argument has the domain, and it has the codomain. -/
theorem hasType_op1 {Δ : List LMonoTy} {m mo : ExprSourceLoc} {o : CoreIdent} {A B R : LMonoTy}
    {x : Expr} :
    LExpr.HasTypeA (T := CoreLParams) Δ (.app m (.op mo o (some (.arrow A B))) x) R ↔ LExpr.HasTypeA (T := CoreLParams) Δ x A ∧ R = B := by
  constructor
  · intro h; cases h with
    | app hf hx => cases hf; exact ⟨hx, rfl⟩
  · rintro ⟨hx, rfl⟩; exact .app .op hx

open LExpr in
/-- A binary operator applied. -/
theorem hasType_op2 {Δ : List LMonoTy} {m m' mo : ExprSourceLoc} {o : CoreIdent}
    {A B C R : LMonoTy} {x y : Expr} :
    LExpr.HasTypeA (T := CoreLParams) Δ (.app m' (.app m (.op mo o (some (.arrow A (.arrow B C)))) x) y) R ↔
      LExpr.HasTypeA (T := CoreLParams) Δ x A ∧ LExpr.HasTypeA (T := CoreLParams) Δ y B ∧ R = C := by
  constructor
  · intro h; cases h with
    | app hf hy => cases hf with
      | app hg hx => cases hg; exact ⟨hx, hy, rfl⟩
  · rintro ⟨hx, hy, rfl⟩; exact .app (.app .op hx) hy

open LExpr in
/-- A ternary operator applied. -/
theorem hasType_op3 {Δ : List LMonoTy} {m m' m'' mo : ExprSourceLoc} {o : CoreIdent}
    {A B C D R : LMonoTy} {x y z : Expr} :
    LExpr.HasTypeA (T := CoreLParams) Δ (.app m'' (.app m' (.app m (.op mo o (some (.arrow A (.arrow B (.arrow C D)))))
      x) y) z) R ↔ LExpr.HasTypeA (T := CoreLParams) Δ x A ∧ LExpr.HasTypeA (T := CoreLParams) Δ y B ∧ LExpr.HasTypeA (T := CoreLParams) Δ z C ∧ R = D := by
  constructor
  · intro h; cases h with
    | app hf hz => cases hf with
      | app hg hy => cases hg with
        | app hk hx => cases hk; exact ⟨hx, hy, hz, rfl⟩
  · rintro ⟨hx, hy, hz, rfl⟩; exact .app (.app (.app .op hx) hy) hz

open LExpr in
/-- A regex membership built by `inRx` has type `bool`, on a string. -/
theorem inRx_typed {m : ExprSourceLoc} {x a : Expr} {r : Rx} (Δ : List LMonoTy)
    (hx : LExpr.HasTypeA (T := CoreLParams) Δ x .string) (h : inRx m x r = .ok a) : LExpr.HasTypeA (T := CoreLParams) Δ a .bool := by
  simp only [inRx, bind_ok, pure_ok] at h
  obtain ⟨e, he, rfl⟩ := h
  rw [app, mkApp, mkApp, mkApp, strInRegexOp_eq]
  exact .app (.app .op hx) (rxToCore_typed Δ _ he)

open LExpr in
/-- The application of `StringsToSmt.CastU8Off` to a string is a string. -/
theorem castU8Off_typed {Δ : List LMonoTy} {m : ExprSourceLoc} {x : Expr}
    (hx : LExpr.HasTypeA (T := CoreLParams) Δ x .string) :
    LExpr.HasTypeA (T := CoreLParams) Δ
      (app m (.op m ⟨castU8OffName P, ()⟩ (some (LMonoTy.arrow .string .string))) [x]) .string := by
  simp only [app, mkApp]
  exact .app .op hx

/-- A regex membership of the application of `StringsToSmt.CastU8Off` to a string has type
    `bool`. -/
theorem inRx_castU8Off_typed {Δ : List LMonoTy} {m : ExprSourceLoc} {x a : Expr} {r : Rx}
    (hx : LExpr.HasTypeA (T := CoreLParams) Δ x .string)
    (h : inRx m (app m (.op m ⟨castU8OffName P, ()⟩ (some (LMonoTy.arrow .string .string))) [x]) r =
      .ok a) : LExpr.HasTypeA (T := CoreLParams) Δ a .bool :=
  inRx_typed Δ (castU8Off_typed hx) h

/-- A validity predicate that the phase translates has type `s → bool` at its carrier. -/
theorem opTy_of_pred {c : Carrier} {p : String} {rs : List (Nat × Nat)}
    (h : predRanges? p = some rs) (hp : predAt c p = true) :
    opTy c p = some (.arrow (strTy c) .bool) := by
  unfold predRanges? at h
  split at h <;> (cases h <;> simp [opTy, predRanges?, hp])

/-- A validity predicate that has a factory type at a carrier is a function of that carrier
    (`predAt`). -/
theorem predAt_of_opTy {c : Carrier} {p : String} {rs : List (Nat × Nat)} {t : LMonoTy}
    (h : predRanges? p = some rs) (ht : opTy c p = some t) : predAt c p = true := by
  revert ht
  unfold predRanges? at h
  split at h <;> (cases h <;> cases hp : predAt c _ <;> simp [opTy, predRanges?, hp])

open LExpr in
/-- **The operations the phase translates are well typed**: when `trOp?` translates the
    operation `op` of `c`, applied to arguments that a function of the translated factory type
    takes, the translation has the type of the application. -/
theorem trOp_typed {m mo : ExprSourceLoc} {c : Carrier} {op : String} {args : List Expr}
    {e' : Expr} {t R : LMonoTy} {n : String} (Δ : List LMonoTy)
    (h : trOp? P m c op args = .ok (some e')) (ht : opTy c op = some t)
    (happ : LExpr.HasTypeA (T := CoreLParams) Δ (mkApp m (.op mo ⟨n, ()⟩ (some (trMono t))) args) R) :
    LExpr.HasTypeA (T := CoreLParams) Δ e' R := by
  unfold trOp? at h
  split at h
  all_goals try (simp [pure_ok] at h; done)
  case' h_23 =>
    split at h
    all_goals try (have hpa := predAt_of_opTy (by assumption) ht
                   rw [opTy_of_pred (by assumption) hpa] at ht)
    all_goals try (split at h <;> try (simp [pure_ok] at h; done))
  case' h_24 =>
    split at h
    all_goals try (have hpa := predAt_of_opTy (by assumption) ht
                   rw [opTy_of_pred (by assumption) hpa] at ht)
    all_goals try (simp [pure_ok] at h; done)
  all_goals ((try cases c) <;> simp only [encOf, reduceCtorEq] at * <;> try (subst_vars))
  all_goals (
    simp only [opTy, strTy, strTyName, Option.some.injEq] at ht
    subst ht
    simp only [mkApp, trMono_arrow, trMono_int, trMono_bool, trMono_cp, trMono_u16,
      trMono_u8, trMono_u32] at happ
    first
      | rw [hasType_op3] at happ
      | rw [hasType_op2] at happ
      | rw [hasType_op1] at happ
    repeat (obtain ⟨_, happ⟩ := happ)
    try subst happ
    simp only [pure_ok, bind_ok, Option.some.injEq] at h
    repeat (obtain ⟨_, _, h⟩ := h)
    try subst h
    try simp only [app, mkApp, strConcatOp_eq, strContainsOp_eq, strPrefixOfOp_eq, strSuffixOfOp_eq,
      strReplaceOp_eq, strLtOp_eq, strLeOp_eq, strLengthOp_eq, strSubstrOp_eq, strAtOp_eq,
      strIndexOfOp_eq, strToCodeOp_eq, strFromCodeOp_eq, strToIntOp_eq, strFromIntOp_eq,
      intDivOp_eq, intMulOp_eq, intAddOp_eq, intSubOp_eq, intModOp_eq, intLtOp_eq, intLeOp_eq,
      boolAndOp_eq, intLit, twice, inBounds]
    repeat' (first
      | exact .op
      | exact .const rfl
      | assumption
      | exact smtLit_typed _ ‹_›
      | exact inRx_typed _ ‹_› ‹_›
      | exact inRx_castU8Off_typed ‹_› ‹_›
      | apply HasTypeA.app
      | apply HasTypeA.eq
      | apply HasTypeA.ite))

/-! ## The translation of expressions, as a relation

`Tr P T F Δ e e'` holds when `e'` is what `trExpr` makes of `e`, in a context of bound variables of
the source types `Δ`, by one of the phase's rules, its placeholders resolved by the table `T`:
each constructor is a rule of `trExpr`/`trApp`, with the phase's own functions (`trConst?`,
`constraint?`, `trOp?`) where it uses them. Metadata is free: the denotation ignores it. -/

/-- **The annotation of an operator is an instance of its type in the factory `F`**: the operator
    is a function of `F`, and the annotation instantiates its signature, what type checking
    produces (`typeAnnotated`) with `F` the runtime factory. -/
@[expose] def FactoryInst (F : Lambda.Factory CoreLParams) (name : String) (ty : LMonoTy) : Prop :=
  ∃ f, F.get? name = some f ∧ ∃ S, ty = f.instTy S

/-- The connective the phase joins a quantifier's range constraint to its body with: a premise
    under `forall`, a conjunct under `exists`. -/
@[expose] def joinOp : QuantifierKind → Expr
  | .all => boolImpliesOp
  | .exist => boolAndOp

/-- The type of a partial `Sequence` operation on sequences of `a`: a sequence, then an integer
    index or count. -/
@[expose] def SeqShape (a t : LMonoTy) : Prop :=
  ∃ r, t = .arrow (.tcons "Sequence" [a]) (.arrow .int r)

/-- Whether `EncRel` relates every value of the type to an encoding: the non-SMT string types,
    functions, maps and sequences of such types, and every type holding no non-SMT string. -/
@[expose] def encShaped : LMonoTy → Bool
  | .tcons "cpString" [] => true
  | .tcons "u16String" [] => true
  | .tcons "u8String" [] => true
  | .tcons "u32String" [] => true
  | .tcons "arrow" [a, b] => encShaped a && encShaped b
  | .tcons "Map" [a, b] => encShaped a && encShaped b
  | .tcons "Sequence" [a] => encShaped a
  | τ => !tyHasNonSmtStr τ

/-- `Sequence.contains` is not the name of a copy: its base is itself. -/
theorem seqContains_base :
    Core.NameMangling.demangledBaseNameAnyPrefix "Sequence.contains" = "Sequence.contains" := by
  simp [Core.NameMangling.demangledBaseNameAnyPrefix, Core.NameMangling.demangleFuncNameAnyPrefix,
    Core.NameMangling.copyPrefixOf?, Core.NameMangling.monoPrefix]

/-! ### Terms equal up to metadata -/

/-- Terms equal up to metadata have the same types. -/
theorem hasTypeA_of_eraseMetadata {Δ : List LMonoTy} {e e₀ : Expr}
    (he : e.eraseMetadata = e₀.eraseMetadata) {τ : LMonoTy}
    (h : LExpr.HasTypeA (T := CoreLParams) Δ e τ) : LExpr.HasTypeA (T := CoreLParams) Δ e₀ τ := by
  rw [LExpr.HasTypeA_iff_typeCheck] at h ⊢
  unfold LExpr.eraseMetadata at he
  rw [Lambda.replaceMetadata_typeCheck (e := e₀) (fun _ => ()), ← he,
    ← Lambda.replaceMetadata_typeCheck]
  exact h

/-- The free variables of a term do not depend on its metadata. -/
theorem freeVars_replaceMetadata {NewMeta : Type} (f : ExpressionMetadata → NewMeta) :
    ∀ (e : Expr), LExpr.freeVars (e.replaceMetadata f) = LExpr.freeVars e
  | .const .. | .op .. | .bvar .. | .read .. => by simp [LExpr.replaceMetadata]
  | .abs _ _ _ b => by simp only [LExpr.replaceMetadata, LExpr.freeVars, freeVars_replaceMetadata f b]
  | .quant _ _ _ _ tr b => by
    simp only [LExpr.replaceMetadata, LExpr.freeVars, freeVars_replaceMetadata f tr,
      freeVars_replaceMetadata f b]
  | .app _ a b => by
    simp only [LExpr.replaceMetadata, LExpr.freeVars, freeVars_replaceMetadata f a,
      freeVars_replaceMetadata f b]
  | .ite _ c t e => by
    simp only [LExpr.replaceMetadata, LExpr.freeVars, freeVars_replaceMetadata f c,
      freeVars_replaceMetadata f t, freeVars_replaceMetadata f e]
  | .eq _ a b => by
    simp only [LExpr.replaceMetadata, LExpr.freeVars, freeVars_replaceMetadata f a,
      freeVars_replaceMetadata f b]

/-- Terms equal up to metadata have the same free variables. -/
theorem freeVars_of_eraseMetadata {e e₀ : Expr} (he : e.eraseMetadata = e₀.eraseMetadata) :
    LExpr.freeVars e₀ = LExpr.freeVars e := by
  unfold LExpr.eraseMetadata at he
  rw [← freeVars_replaceMetadata (fun _ => ()) e₀, ← he, freeVars_replaceMetadata]

/-- Terms equal up to metadata denote the same. -/
theorem denote_of_eraseMetadata {tc : TyConstrInterp} (I : OpInterp tc)
    (fv : FreeVarVal CoreLParams tc) (vt : TyVarVal) {Δ : List LMonoTy} (bv : BVarVal tc vt Δ)
    {e e₀ : Expr} (he : e.eraseMetadata = e₀.eraseMetadata) {τ : LMonoTy}
    (h : LExpr.HasTypeA (T := CoreLParams) Δ e τ) (h₀ : LExpr.HasTypeA (T := CoreLParams) Δ e₀ τ) :
    LExpr.denote tc I fv vt bv e τ h = LExpr.denote tc I fv vt bv e₀ τ h₀ :=
  Lambda.eqModuloMeta_true_implies_denote_eq tc I fv vt bv h h₀
    ((LExpr.beq_eq e.eraseMetadata e₀.eraseMetadata).mpr he)

/-- **The expression translation of `stringsToSmt`**, rule by rule, inside the trigger of a
    quantifier (`inTrigger`) or not. Two rules read the index: an operator that builds triggers
    (`triggerOpNames`) is translated only inside a trigger (`op`), and a quantifier's trigger is
    translated inside one, its body where the quantifier is (`quant`, `quantStr`). Triggers
    denote nothing, so the term theorem holds outside them (`tr_sound`, at `Tr`). -/
inductive TrB (P : String) (T : Array AbsKey) (F : Lambda.Factory CoreLParams) : Bool → List LMonoTy → Expr → Expr → Prop where
  /-- A constant: `trConst?`. -/
  | const {inTrigger Δ m m' c c'} : trConst? c = some c' → c.dataOps = [] →
      TrB P T F inTrigger Δ (.const m c) (.const m' c')
  /-- An operator that is not a non-SMT string operation, at the translated type. -/
  | op {inTrigger Δ m m'} {o : CoreIdent} {ty} : isNonSmtStrOpName o.name = false →
      (inTrigger = false → triggerOpNames.contains o.name = false) →
      cmpUnsafe o.name (some ty) = false →
      seqSite? o.name (some ty) = none →
      (∃ t', trTy ty = .ok t') → FactoryInst F o.name ty →
      TrB P T F inTrigger Δ (.op m o (some ty)) (.op m' (canonOp o (some ty)) (some (trMono ty)))
  /-- A free variable, at the translated type. -/
  | read {inTrigger Δ m m' x ty} : (∃ t', trTy ty = .ok t') →
      TrB P T F inTrigger Δ (.read m x (some ty)) (.read m' x (some (trMono ty)))
  /-- A bound variable. -/
  | bvar {inTrigger Δ m m' i} : TrB P T F inTrigger Δ (.bvar m i) (.bvar m' i)
  /-- A lambda: its binder at the translated type, with no range constraint. -/
  | abs {inTrigger Δ m m' n ty b b'} : TrB P T F inTrigger (ty :: Δ) b b' →
      TrB P T F inTrigger Δ (.abs m n (some ty) b) (.abs m' n (some (trMono ty)) b')
  /-- An application, argument by argument. -/
  | app {inTrigger Δ m m' f f' a a'} : TrB P T F inTrigger Δ f f' → TrB P T F inTrigger Δ a a' →
      TrB P T F inTrigger Δ (.app m f a) (.app m' f' a')
  /-- A conditional. -/
  | ite {inTrigger Δ m m' c c' t t' f f'} : TrB P T F inTrigger Δ c c' → TrB P T F inTrigger Δ t t' →
      TrB P T F inTrigger Δ f f' →
      TrB P T F inTrigger Δ (.ite m c t f) (.ite m' c' t' f')
  /-- An equality, at a type where it is decided on the encodings (`eqSafe`). -/
  | eq {inTrigger Δ m m' a a' b b'} : TrB P T F inTrigger Δ a a' → TrB P T F inTrigger Δ b b' →
      (∀ τ, LExpr.HasTypeA (T := CoreLParams) Δ a τ → LExpr.HasTypeA (T := CoreLParams) Δ b τ →
        eqSafe τ = true) → TrB P T F inTrigger Δ (.eq m a b) (.eq m' a' b')
  /-- A quantifier over a type with no non-SMT string: unchanged (`trMono ty` is `ty`). -/
  | quant {inTrigger Δ m m' k n ty tr tr' b b'} : tyHasNonSmtStr ty = false →
      TrB P T F true (ty :: Δ) tr tr' → TrB P T F inTrigger (ty :: Δ) b b' →
      TrB P T F inTrigger Δ (.quant m k n (some ty) tr b) (.quant m' k n (some (trMono ty)) tr' b')
  /-- **A quantifier over a non-SMT string type**: over SMT-LIB strings (`trMono ty`), with the range
      constraint of the bound variable (`constraint?`) as a premise under `forall` and a conjunct
      under `exists` (`joinOp`). -/
  | quantStr {inTrigger Δ m m' mc k n c ty tr tr' b b' cst} : carrierOfTy? ty = some c →
      constraint? mc c (.bvar mc 0) = .ok (some cst) →
      TrB P T F true (ty :: Δ) tr tr' → TrB P T F inTrigger (ty :: Δ) b b' →
      TrB P T F inTrigger Δ (.quant m k n (some ty) tr b)
        (.quant m' k n (some (trMono ty)) tr' (app mc (joinOp k) [cst, b']))
  /-- `quant` with the trigger dropped (`triggerOf`): no trigger in the translation. -/
  | quantNoTr {inTrigger Δ m m' mt k n ty tr b b'} : tyHasNonSmtStr ty = false →
      TrB P T F inTrigger (ty :: Δ) b b' →
      TrB P T F inTrigger Δ (.quant m k n (some ty) tr b)
        (.quant m' k n (some (trMono ty)) (LExpr.noTrigger mt) b')
  /-- `quantStr` with the trigger dropped (`triggerOf`): no trigger in the translation. -/
  | quantStrNoTr {inTrigger Δ m m' mc mt k n c ty tr b b' cst} : carrierOfTy? ty = some c →
      constraint? mc c (.bvar mc 0) = .ok (some cst) →
      TrB P T F inTrigger (ty :: Δ) b b' →
      TrB P T F inTrigger Δ (.quant m k n (some ty) tr b)
        (.quant m' k n (some (trMono ty)) (LExpr.noTrigger mt) (app mc (joinOp k) [cst, b']))
  /-- **A term with no exact translation**: an application of the `n`-th uninterpreted function
      of the table `T` to the term's translated variables, where `T` records the term and the
      signature at `n` (`abstractAt`, then `absResolve`). -/
  | abstr {inTrigger Δ m ty e e₀ n sig atoms'} : LExpr.HasTypeA (T := CoreLParams) Δ e ty →
      e.eraseMetadata = e₀.eraseMetadata →
      abstractAt P (some Δ) m ty e₀ =
        .ok (LExpr.mkApp m (.op m ⟨absMark P, ()⟩ (some (.arrow ty sig))) (e₀ :: atoms')) →
      T[n]? = some ⟨e₀, sig⟩ →
      TrB P T F inTrigger Δ e (LExpr.mkApp m (.op m ⟨absName P n, ()⟩ (some sig)) atoms')
  /-- A unary operation of a non-SMT carrier, at its factory type, by `trOp?`. -/
  | op1 {inTrigger Δ m mo mt c op t x x' e'} {o : CoreIdent} : o.name = opName c op →
      opTy c op = some t → TrB P T F inTrigger Δ x x' → trOp? P mt c op [x'] = .ok (some e') →
      TrB P T F inTrigger Δ (.app m (.op mo o (some t)) x) e'
  /-- A binary operation of a non-SMT carrier, at its factory type, by `trOp?`. -/
  | op2 {inTrigger Δ m m₁ mo mt c op t x x' y y' e'} {o : CoreIdent} : o.name = opName c op →
      opTy c op = some t → TrB P T F inTrigger Δ x x' → TrB P T F inTrigger Δ y y' →
      trOp? P mt c op [x', y'] = .ok (some e') →
      TrB P T F inTrigger Δ (.app m (.app m₁ (.op mo o (some t)) x) y) e'
  /-- A ternary operation of a non-SMT carrier, at its factory type, by `trOp?`. -/
  | op3 {inTrigger Δ m m₁ m₂ mo mt c op t x x' y y' z z' e'} {o : CoreIdent} :
      o.name = opName c op → opTy c op = some t → TrB P T F inTrigger Δ x x' → TrB P T F inTrigger Δ y y' →
      TrB P T F inTrigger Δ z z' →
      trOp? P mt c op [x', y', z'] = .ok (some e') →
      TrB P T F inTrigger Δ (.app m (.app m₁ (.app m₂ (.op mo o (some t)) x) y) z) e'
  /-- **A partial `Sequence` operation of two arguments at a carrier site** (`select`, `take`,
      `drop`): the operation in range, its fallback out of range (`seqGuarded`). -/
  | seq2 {inTrigger Δ m m₁ mo m' mo' t base b a s s' i i'} {o : CoreIdent} :
      seqSite? o.name (some t) = some (base, b, a) → arity t = 2 → SeqShape a t →
      (∃ t', trTy t = .ok t') → encShaped t = true → FactoryInst F o.name t →
      TrB P T F inTrigger Δ s s' →
      TrB P T F inTrigger Δ i i' →
      TrB P T F inTrigger Δ (.app m (.app m₁ (.op mo o (some t)) s) i)
        (LExpr.mkApp m' (.op mo' ⟨seqGuardName P o.name a, ()⟩ (some (trMono t))) [s', i'])
  /-- **A partial `Sequence` operation of three arguments at a carrier site** (`update`). -/
  | seq3 {inTrigger Δ m m₁ m₂ mo m' mo' t base b a s s' i i' x x'} {o : CoreIdent} :
      seqSite? o.name (some t) = some (base, b, a) → arity t = 3 → SeqShape a t →
      (∃ t', trTy t = .ok t') → encShaped t = true → FactoryInst F o.name t →
      TrB P T F inTrigger Δ s s' →
      TrB P T F inTrigger Δ i i' →
      TrB P T F inTrigger Δ x x' →
      TrB P T F inTrigger Δ (.app m (.app m₁ (.app m₂ (.op mo o (some t)) s) i) x)
        (LExpr.mkApp m' (.op mo' ⟨seqGuardName P o.name a, ()⟩ (some (trMono t))) [s', i', x'])

/-- **The expression translation of `stringsToSmt`**, outside triggers (`TrB`). -/
abbrev Tr (P : String) (T : Array AbsKey) (F : Lambda.Factory CoreLParams) (Δ : List LMonoTy)
    (e e' : Expr) : Prop :=
  TrB P T F false Δ e e'

/-! ### The translation keeps types -/

/-- The type of a constant with no non-SMT string has none. -/
theorem constTy_free {c : LConst} (h : constHasNonSmtStr c = false) :
    tyHasNonSmtStr c.ty = false := by
  cases c with
  | strConst d s =>
    cases d <;> simp_all [constHasNonSmtStr, LConst.ty, LMonoTy.strOf, strTyName,
      tyHasNonSmtStr, tysHaveNonSmtStr, isNonSmtStrTyName]
  | mapConst k v d es =>
    obtain ⟨es⟩ := es
    simp only [constHasNonSmtStr, Bool.or_eq_false_iff] at h
    simp only [LConst.ty]
    cases (LConst.mapConst k v d ⟨es⟩).wt <;>
      simp [tyHasNonSmtStr, tysHaveNonSmtStr, isNonSmtStrTyName, h.1.1.1, h.1.1.2, LMonoTy.bool]
  | sequenceConst a es =>
    obtain ⟨es⟩ := es
    simp only [constHasNonSmtStr, Bool.or_eq_false_iff] at h
    simp only [LConst.ty]
    cases (LConst.sequenceConst a ⟨es⟩).wt <;>
      simp [tyHasNonSmtStr, tysHaveNonSmtStr, isNonSmtStrTyName, h.1, LMonoTy.bool]
  | dataConst n as srt es =>
    obtain ⟨es⟩ := es
    simp only [constHasNonSmtStr, Bool.or_eq_false_iff] at h
    simp only [LConst.ty]
    cases (LConst.dataConst n as srt ⟨es⟩).wt <;>
      simp [tyHasNonSmtStr, tysHaveNonSmtStr, isNonSmtStrTyName, h.1.1, LMonoTy.bool]
  | _ => rfl

/-- What `trTcons` accepts is the type constructor applied to the translated arguments. -/
theorem trTcons_ok {n : String} {args : List LMonoTy} {r : Except String (List LMonoTy)}
    {t : LMonoTy} (h : trTcons n args r = .ok t) : ∃ as, r = .ok as ∧ t = .tcons n as := by
  unfold trTcons at h
  split at h
  · cases h
  · cases r with
    | error e =>
      change Except.error e = Except.ok t at h
      cases h
    | ok as =>
      change Except.ok (LMonoTy.tcons n as) = Except.ok t at h
      exact ⟨as, rfl, (Except.ok.inj h).symm⟩

mutual
/-- **`trTy` is `trMono`** where it succeeds. -/
theorem trTy_ok (t : LMonoTy) {t' : LMonoTy} (h : trTy t = .ok t') : t' = trMono t := by
  unfold trTy at h
  split at h
  · rename_i n
    split at h
    · cases h
      rename_i hn
      simp only [isNonSmtStrTyName, Bool.or_eq_true, beq_iff_eq] at hn
      rcases hn with ((rfl | rfl) | rfl) | rfl <;> rfl
    · cases h
      rename_i hn
      unfold trMono
      split <;> simp_all [isNonSmtStrTyName] <;> rfl
  · rename_i k v
    split at h
    · cases h
    · simp only [bind_ok, pure_ok] at h
      obtain ⟨v', hv, rfl⟩ := h
      rename_i hk
      have e1 := trTy_ok v hv
      subst e1
      show LMonoTy.tcons "Map" [k, trMono v] = LMonoTy.tcons "Map" [trMono k, trMono v]
      rw [trMono_of_free k (Bool.eq_false_iff.mpr hk)]
  · rename_i a
    split at h
    · cases h
    · cases h
      rename_i ha
      show LMonoTy.tcons "Set" [a] = LMonoTy.tcons "Set" [trMono a]
      rw [trMono_of_free a (Bool.eq_false_iff.mpr ha)]
  · rename_i n' args' hne hmap hset
    obtain ⟨as', has, rfl⟩ := trTcons_ok h
    have e1 := trTys_ok args' has
    subst e1
    unfold trMono
    split <;> simp_all
  · cases h; rename_i hn
    cases t <;> simp_all <;> rfl
termination_by sizeOf t
decreasing_by all_goals (simp_wf; subst_vars; simp only [LMonoTy.tcons.sizeOf_spec, List.cons.sizeOf_spec]; omega)
/-- `trTys` is `trMono.trMonos` where it succeeds. -/
theorem trTys_ok (ts : List LMonoTy) {ts' : List LMonoTy} (h : trTys ts = .ok ts') :
    ts' = trMono.trMonos ts := by
  match ts, h with
  | [], h => simp only [trTys, Except.ok.injEq, List.nil_eq] at h; subst h; rfl
  | t :: ts, h =>
    simp only [trTys, bind_ok, pure_ok] at h
    obtain ⟨t', ht, ts', hts, rfl⟩ := h
    rw [trTy_ok t ht, trTys_ok ts hts]; rfl
termination_by sizeOf ts
end

/-- A translated sort is the sort of the translated type. -/
theorem trSort?_toMonoTy {s s' : LSort} (h : trSort? s = some s') :
    s'.toMonoTy = trMono s.toMonoTy := by
  simp only [trSort?, Option.bind_eq_some_iff] at h
  obtain ⟨t, ht, hs⟩ := h
  cases htr : trTy s.toMonoTy with
  | error e => rw [htr] at ht; cases ht
  | ok t' =>
    rw [htr] at ht
    cases ht
    rw [LMonoTy.toSort?_toMonoTy hs, trTy_ok _ htr]

/-- `mapM` in `Option` over the elements of a list of subtypes relates each element's value to
    its image. -/
theorem mapM_subtype_rel {α β : Type} {p : α → Prop} {f : α → Option β} :
    ∀ (l : List {x // p x}) (out : List β), l.mapM (fun x => f x.1) = some out →
      List.Rel₂ (fun a b => f a = some b) (l.map (·.1)) out
  | [], out, h => by simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; exact .nil
  | x :: xs, out, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    exact .cons hb (mapM_subtype_rel xs bs hbs)

/-- `mapM` in `Option` over an array's attached elements relates each element to its image. -/
theorem attach_mapM_rel {α β : Type} {xs : Array α} {f : α → Option β} {out : Array β}
    (h : xs.attach.mapM (fun x => f x.1) = some out) :
    List.Rel₂ (fun a b => f a = some b) xs.toList out.toList := by
  rw [Array.mapM_eq_mapM_toList] at h
  simp only [Functor.map, Option.map_eq_some_iff] at h
  obtain ⟨l, hl, rfl⟩ := h
  have hr := mapM_subtype_rel _ l hl
  simpa [Array.toList_attach] using hr

/-- A list of constants related elementwise to well-typed elements of a sort, each image well
    typed at another sort, is well typed at that sort. -/
theorem wtElems_of_rel {R : LConst → LConst → Prop} {s s' : LSort} :
    ∀ {l l' : List LConst}, List.Rel₂ R l l' →
      (∀ a ∈ l, ∀ b, R a b → a.wt = true → a.sort = s → b.wt = true ∧ b.sort = s') →
      LConst.wtElems s l = true → LConst.wtElems s' l' = true
  | _, _, .nil, _, _ => rfl
  | a :: _, _, .cons hab hr, hf, hw => by
    simp only [LConst.wtElems, Bool.and_eq_true, decide_eq_true_eq] at hw ⊢
    obtain ⟨⟨hwa, hsa⟩, hrest⟩ := hw
    obtain ⟨hwb, hsb⟩ := hf a List.mem_cons_self _ hab hwa hsa
    exact ⟨⟨hwb, hsb⟩, wtElems_of_rel hr (fun x hx => hf x (List.mem_cons_of_mem _ hx)) hrest⟩

/-- Map entries related entry by entry, keys kept and each value's image well typed at another
    sort, are well typed at that value sort. -/
theorem wtEntries_of_rel {R : LConst → LConst → Prop} {k v v' : LSort} :
    ∀ {l l' : List (LConst × LConst)},
      List.Rel₂ (fun a b => b.1 = a.1 ∧ R a.2 b.2) l l' →
      (∀ a ∈ l, ∀ b, R a.2 b → a.2.wt = true → a.2.sort = v → b.wt = true ∧ b.sort = v') →
      LConst.wtEntries k v l = true → LConst.wtEntries k v' l' = true
  | _, _, .nil, _, _ => rfl
  | a :: _, (b1, b2) :: _, .cons ⟨hk, hab⟩ hr, hf, hw => by
    obtain ⟨a1, a2⟩ := a
    simp only at hk hab
    subst hk
    simp only [LConst.wtEntries, Bool.and_eq_true, decide_eq_true_eq] at hw ⊢
    obtain ⟨⟨⟨⟨hwa1, hsa1⟩, hwa2⟩, hsa2⟩, hrest⟩ := hw
    obtain ⟨hwb, hsb⟩ := hf _ List.mem_cons_self _ hab hwa2 hsa2
    exact ⟨⟨⟨⟨hwa1, hsa1⟩, hwb⟩, hsb⟩,
      wtEntries_of_rel hr (fun x hx => hf x (List.mem_cons_of_mem _ hx)) hrest⟩

/-- The well-typedness of a sequence literal is that of its elements. -/
theorem LConst_wt_seq (a : LSort) (xs : Array LConst) :
    (LConst.sequenceConst a xs).wt = LConst.wtElems a xs.toList := by cases xs; rfl

/-- The well-typedness of a map literal is that of its default and its entries. -/
theorem LConst_wt_map (k v : LSort) (d : LConst) (xs : Array (LConst × LConst)) :
    (LConst.mapConst k v d xs).wt = (d.wt && decide (d.sort = v) && LConst.wtEntries k v xs.toList) :=
  by cases xs; rfl

/-- A constant with no non-SMT string has a sort that is its own translation, when well typed. -/
theorem constSort_free {c : LConst} (h : constHasNonSmtStr c = false) (hw : c.wt = true) :
    trMono c.sort.toMonoTy = c.sort.toMonoTy := by
  rw [← LConst.ty_of_wt hw]; exact trMono_of_free _ (constTy_free h)

/-- **A translated constant is well typed, at the translated sort**, when the constant is well
    typed: a string of a carrier other than SMT-LIB's becomes an SMT-LIB string, and a sequence
    or map literal the literal of its translated elements (values and default), at the
    translated sort. -/
theorem trConst_wt (c : LConst) {c' : LConst} (hc : trConst? c = some c') (hw : c.wt = true) :
    c'.wt = true ∧ c'.sort.toMonoTy = trMono c.sort.toMonoTy := by
  unfold trConst? at hc
  generalize hcc : c = cc at hc
  split at hc <;> subst hcc
  · cases hc; exact ⟨rfl, rfl⟩
  · cases hc
    rename_i d s hd
    refine ⟨rfl, ?_⟩
    cases d <;> first | exact absurd rfl hd | rfl
  · rename_i srt es
    split at hc
    · cases hc
      rename_i hf
      exact ⟨hw, (constSort_free (by simpa using hf) hw).symm⟩
    · simp only [Option.bind_eq_some_iff, pure, Option.some.injEq, bind] at hc
      obtain ⟨srt', hsrt, es', hes, rfl⟩ := hc
      have hrel := attach_mapM_rel (f := trConst?) hes
      have hs' := trSort?_toMonoTy hsrt
      rw [LConst_wt_seq] at hw
      refine ⟨?_, ?_⟩
      · rw [LConst_wt_seq]
        refine wtElems_of_rel hrel (fun a ha b hab hwa hsa => ?_) hw
        have hmem : a ∈ es := Array.mem_def.mpr ha
        obtain ⟨hwb, hsb⟩ := trConst_wt a hab hwa
        refine ⟨hwb, LSort.toMonoTy_injective ?_⟩
        rw [hsb, hsa, hs']
      · show LMonoTy.tcons "Sequence" [srt'.toMonoTy] = trMono (.tcons "Sequence" [srt.toMonoTy])
        rw [hs']; rfl
  · rename_i ks vs d es
    split at hc
    · cases hc
      rename_i hf
      exact ⟨hw, (constSort_free (by simpa using hf) hw).symm⟩
    · split at hc
      · cases hc
      · rename_i _ hks
        simp only [Option.bind_eq_some_iff, pure, Option.some.injEq, bind] at hc
        obtain ⟨vs', hvs, d', hd, es', hes, rfl⟩ := hc
        have hrel0 := attach_mapM_rel
          (f := fun (kv : LConst × LConst) => (trConst? kv.2).bind fun v' => some (kv.1, v')) hes
        have hrel : List.Rel₂ (fun a b => b.1 = a.1 ∧ trConst? a.2 = some b.2)
            es.toList es'.toList :=
          hrel0.imp fun {a b} h => by
            simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
            obtain ⟨v', hv, rfl⟩ := h
            exact ⟨rfl, hv⟩
        have hvs' := trSort?_toMonoTy hvs
        rw [LConst_wt_map] at hw
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        obtain ⟨⟨hwd, hsd⟩, hwe⟩ := hw
        obtain ⟨hwd', hsd'⟩ := trConst_wt d hd hwd
        refine ⟨?_, ?_⟩
        · rw [LConst_wt_map]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨hwd', LSort.toMonoTy_injective (by rw [hsd', hsd, hvs'])⟩, ?_⟩
          refine wtEntries_of_rel (R := fun a b => trConst? a = some b) hrel
            (fun a ha b hab hwa hsa => ?_) hwe
          obtain ⟨a1, a2⟩ := a
          have hmem : (a1, a2) ∈ es := Array.mem_def.mpr ha
          obtain ⟨hwb, hsb⟩ := trConst_wt a2 hab hwa
          exact ⟨hwb, LSort.toMonoTy_injective (by rw [hsb, hsa, hvs'])⟩
        · show LMonoTy.tcons "Map" [ks.toMonoTy, vs'.toMonoTy] =
            trMono (.tcons "Map" [ks.toMonoTy, vs.toMonoTy])
          rw [hvs']
          show _ = LMonoTy.tcons "Map" [trMono ks.toMonoTy, trMono vs.toMonoTy]
          rw [trMono_of_free _ (Bool.eq_false_iff.mpr hks)]
  · split at hc
    · cases hc
    · cases hc
      rename_i hf
      exact ⟨hw, (constSort_free (Bool.eq_false_iff.mpr hf) hw).symm⟩
termination_by sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals subst_vars
  all_goals
    first
    | (have := Array.sizeOf_lt_of_mem ‹_›; simp_all; omega)
    | (simp_all; omega)

open LExpr in
/-- A translated constant has the translated type. -/
theorem trConst_typed {Δ Δ' : List LMonoTy} {m m' : ExprSourceLoc} {c c' : LConst} {τ : LMonoTy}
    (hc : trConst? c = some c') (h : LExpr.HasTypeA (T := CoreLParams) Δ (LExpr.const m c : Expr) τ) :
    LExpr.HasTypeA (T := CoreLParams) Δ' (LExpr.const m' c' : Expr) (trMono τ) := by
  cases h with
  | const hw =>
    obtain ⟨hw', hs⟩ := trConst_wt c hc hw
    rw [LConst.ty_of_wt hw, ← hs, ← LConst.ty_of_wt hw']
    exact .const hw'

/-- A type that `carrierOfTy?` reads as a carrier is that carrier's string type. -/
theorem carrierOfTy_some {ty : LMonoTy} {c : Carrier} (h : carrierOfTy? ty = some c) :
    ty = strTy c := by
  unfold carrierOfTy? at h
  split at h
  · rename_i n
    unfold strCarrierOfTyName? at h
    split at h <;> cases h <;> rfl
  · cases h

/-- A carrier with a range constraint is not SMT-LIB's. -/
theorem ne_smt_of_constraint {m : ExprSourceLoc} {c : Carrier} {x cst : Expr}
    (h : constraint? m c x = .ok (some cst)) : c ≠ .smt := by
  rintro rfl
  simp [constraint?, encOf] at h

/-- `trMono` of a sequence type. -/
theorem trMono_tcons_seq (a : LMonoTy) :
    trMono (.tcons "Sequence" [a]) = .tcons "Sequence" [trMono a] := rfl

/-- The range condition of a partial `Sequence` operation is a Boolean. -/
theorem seqInRange_typed {Δ : List LMonoTy} (m : ExprSourceLoc) (name : String) (b : SeqBound)
    (a : LMonoTy) {s i : Expr}
    (hs : LExpr.HasTypeA (T := CoreLParams) Δ s (.tcons "Sequence" [a]))
    (hi : LExpr.HasTypeA (T := CoreLParams) Δ i .int) :
    LExpr.HasTypeA (T := CoreLParams) Δ (seqInRange m name b a s i) .bool := by
  cases b <;>
    simp only [seqInRange, app, LExpr.mkApp, boolAndOp_eq, intLeOp_eq, intLtOp_eq, intLit] <;>
    exact .app (.app .op (.app (.app .op (.const rfl)) hi)) (.app (.app .op hi) (.app .op hs))

/-- The free variables of a range condition are its sequence's and its index's. -/
theorem mem_freeVars_seqInRange {m : ExprSourceLoc} {name : String} {b : SeqBound}
    {a : LMonoTy} {s i : Expr} {p : IdentT LMonoTy CoreLParams.IDMeta} :
    p ∈ LExpr.freeVars (seqInRange m name b a s i) ↔
      p ∈ LExpr.freeVars s ∨ p ∈ LExpr.freeVars i := by
  cases b <;>
    simp only [seqInRange, app, LExpr.mkApp, boolAndOp_eq, intLeOp_eq, intLit, intLtOp_eq,
      LExpr.freeVars, List.append_nil, List.nil_append, List.mem_append, or_self_left] <;>
    exact Or.comm

/-! ### Terms with no exact translation -/

/-- The head of an application and its arguments, in order. -/
@[expose] def spineOf : Expr → Expr × List Expr
  | .app _ f a => ((spineOf f).1, (spineOf f).2 ++ [a])
  | e => (e, [])

/-- The spine of an application built by `mkApp`. -/
theorem spineOf_mkApp (m : ExprSourceLoc) :
    ∀ (f : Expr) (as : List Expr), spineOf (LExpr.mkApp m f as) = ((spineOf f).1, (spineOf f).2 ++ as)
  | f, [] => by simp [LExpr.mkApp]
  | f, a :: as => by
    simp only [LExpr.mkApp]
    rw [spineOf_mkApp m _ as]
    simp [spineOf, List.append_assoc]

/-- **Applications of operators are equal only at equal operators and arguments.** -/
theorem mkApp_op_inj {m m' mo mo' : ExprSourceLoc} {o o' : CoreIdent} {t t' : Option LMonoTy}
    {as bs : List Expr}
    (h : LExpr.mkApp m (.op mo o t : Expr) as = LExpr.mkApp m' (.op mo' o' t' : Expr) bs) :
    (LExpr.op mo o t : Expr) = .op mo' o' t' ∧ as = bs := by
  have := congrArg spineOf h
  rw [spineOf_mkApp, spineOf_mkApp] at this
  simp only [spineOf, List.nil_append, Prod.mk.injEq] at this
  exact this

/-- A term is smaller than an application of an operator to it. -/
theorem sizeOf_lt_mkApp_cons (m mo : ExprSourceLoc) (o : CoreIdent) (t : Option LMonoTy) :
    ∀ (e : Expr) (as : List Expr), sizeOf e < sizeOf (LExpr.mkApp m (.op mo o t : Expr) (e :: as)) := by
  intro e as
  have key : ∀ (f : Expr) (as : List Expr), sizeOf f ≤ sizeOf (LExpr.mkApp m f as) := by
    intro f as
    induction as generalizing f with
    | nil => simp [LExpr.mkApp]
    | cons a as ih =>
      exact Nat.le_trans (by show sizeOf f ≤ sizeOf (LExpr.app m f a); simp; omega) (ih _)
  exact Nat.lt_of_lt_of_le (by show sizeOf e < sizeOf (LExpr.app m (.op mo o t : Expr) e); simp; omega)
    (key _ as)

/-- What a translated variable of a term with no exact translation is: a bound variable at the
    translation of its type in the context, or a free variable at the translation of its
    annotation. -/
@[expose] def AtomTr (Δ : List LMonoTy) (a : Expr × LMonoTy) : Prop :=
  (∃ m i t, a.1 = .bvar m i ∧ Δ[i]? = some t ∧ a.2 = trMono t) ∨
    ∃ m x t, a.1 = .read m x (some (trMono t)) ∧ a.2 = trMono t

/-- The translated variables `abstractAt` builds. -/
theorem absAtoms_mapM_spec {Δ : List LMonoTy} :
    ∀ {as : List Expr} {args : List (Expr × LMonoTy)},
      as.mapM (fun
        | .bvar m' i =>
          match (some Δ).bind (·[i]?) with
          | some t => do pure ((.bvar m' i : Expr), ← trTy t)
          | none => throw "stringsToSmt: a term with no exact translation reads a bound variable of \
              no known type"
        | .read m' x (some t) => do
          let t' ← trTy t
          pure (.read m' x (some t'), t')
        | _ => throw "stringsToSmt: a term with no exact translation reads a variable of no type")
        = .ok args →
      ∀ a ∈ args, AtomTr Δ a := by
  intro as
  induction as with
  | nil => intro args h; simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; simp
  | cons x xs ih =>
    intro args h
    simp only [List.mapM_cons, bind_ok, pure_ok] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · split at hb
      · rename_i m' i
        simp only [Option.bind_some] at hb
        split at hb
        · rename_i t ht
          simp only [bind_ok, pure_ok] at hb
          obtain ⟨t', htt, rfl⟩ := hb
          exact .inl ⟨m', i, t, rfl, ht, trTy_ok t htt⟩
        · cases hb
      · rename_i m' x t
        simp only [bind_ok, pure_ok] at hb
        obtain ⟨t', htt, rfl⟩ := hb
        obtain rfl := trTy_ok t htt
        exact .inr ⟨m', x, t, rfl, rfl⟩
      · cases hb
    · exact ih hbs a ha

/-- **What `abstractAt` writes**, when it writes a placeholder: the placeholder applied to the term
    and to its translated variables, whose types, then the term's translated type, make the
    signature. -/
theorem abstractAt_spec {Δ : List LMonoTy} {m : ExprSourceLoc} {ty sig : LMonoTy} {e : Expr}
    {atoms' : List Expr}
    (h : abstractAt P (some Δ) m ty e =
      .ok (LExpr.mkApp m (.op m ⟨absMark P, ()⟩ (some (.arrow ty sig))) (e :: atoms'))) :
    ∃ args : List (Expr × LMonoTy), atoms' = args.map (·.1) ∧
      sig = args.foldr (fun a acc => LMonoTy.arrow a.2 acc) (trMono ty) ∧
      ∀ a ∈ args, AtomTr Δ a := by
  unfold abstractAt at h
  simp only [bind_ok] at h
  obtain ⟨tgt, htgt, args, hargs, h⟩ := h
  obtain rfl := trTy_ok ty htgt
  split at h
  · split at h
    · simp only [pure_ok] at h
      exact absurd (congrArg sizeOf h) (Nat.ne_of_lt (sizeOf_lt_mkApp_cons _ _ _ _ e atoms'))
    · cases h
  · simp only [pure_ok] at h
    obtain ⟨hop, hargs'⟩ := mkApp_op_inj h
    simp only [LExpr.op.injEq, Option.some.injEq, LMonoTy.arrow, LMonoTy.tcons.injEq,
      List.cons.injEq, true_and, and_true] at hop
    simp only [List.cons.injEq, true_and] at hargs'
    exact ⟨args, hargs'.symm, hop.symm, absAtoms_mapM_spec hargs⟩

/-- The signature of a term with no exact translation, as a curried type. -/
theorem foldr_arrow_mkArrow' (r : LMonoTy) :
    ∀ (args : List (Expr × LMonoTy)),
      args.foldr (fun a acc => LMonoTy.arrow a.2 acc) r = LMonoTy.mkArrow' r (args.map (·.2))
  | [] => rfl
  | a :: as => by
    simp only [List.foldr_cons, List.map_cons]
    rw [foldr_arrow_mkArrow' r as]
    rfl

/-- **The application of the function of a term with no exact translation is typed** at the
    translated type of the term. -/
theorem abstr_typed {Δ : List LMonoTy} {m : ExprSourceLoc} {ty sig : LMonoTy} {e : Expr}
    {atoms' : List Expr} (n : Nat)
    (h : abstractAt P (some Δ) m ty e =
      .ok (LExpr.mkApp m (.op m ⟨absMark P, ()⟩ (some (.arrow ty sig))) (e :: atoms'))) :
    LExpr.HasTypeA (T := CoreLParams) (Δ.map trMono)
      (LExpr.mkApp m (.op m ⟨absName P n, ()⟩ (some sig)) atoms') (trMono ty) := by
  obtain ⟨args, rfl, rfl, hat⟩ := abstractAt_spec h
  refine HasTypeA_mkApp (T := CoreLParams) m (tys := args.map (·.2)) ?_ ?_
  · rw [foldr_arrow_mkArrow']; exact .op
  · have : ∀ (l : List (Expr × LMonoTy)), (∀ a ∈ l, AtomTr Δ a) →
        List.Rel₂ (LExpr.HasTypeA (T := CoreLParams) (Δ.map trMono)) (l.map (·.1)) (l.map (·.2)) := by
      intro l hl
      induction l with
      | nil => exact .nil
      | cons a l ih =>
        refine .cons ?_ (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
        rcases hl a List.mem_cons_self with ⟨m', i, t, h1, h2, h3⟩ | ⟨m', x, t, h1, h3⟩
        · show LExpr.HasTypeA _ a.1 a.2; rw [h1, h3]; exact .bvar (by simp [h2])
        · show LExpr.HasTypeA _ a.1 a.2; rw [h1, h3]; exact .read (fun c hc => by simp at hc)
    exact this args hat

open LExpr in
/-- **The translation keeps types**: an expression of type `τ` in a context `Δ` translates to an
    expression of type `trMono τ` in the translated context. -/
theorem tr_typed {inTrigger : Bool} {Δ : List LMonoTy} {e e' : Expr}
    (ht : TrB P T F inTrigger Δ e e') :
    ∀ {τ : LMonoTy}, LExpr.HasTypeA (T := CoreLParams) Δ e τ → LExpr.HasTypeA (T := CoreLParams) (Δ.map trMono) e' (trMono τ) := by
  induction ht with
  | const hc => exact fun h => trConst_typed hc h
  | op _ _ _ _ _ _ => intro τ h; cases h; exact .op
  | @abstr _ _ _ _ _ _ n _ _ hty _ hab _ =>
    intro τ h
    obtain rfl := HasTypeA_unique h hty
    exact abstr_typed n hab
  | read _ => intro τ h; cases h; exact .read (fun c hc => by simp at hc)
  | bvar => intro τ h; cases h with
    | bvar hl => exact .bvar (by simp [hl])
  | abs _ ih => intro τ h; cases h with
    | abs hb => exact .abs (ih hb)
  | app _ _ ihf iha => intro τ h; cases h with
    | app hf ha => exact .app (ihf hf) (iha ha)
  | ite _ _ _ ihc iht ihf => intro τ h; cases h with
    | ite hc ht hf => exact .ite (ihc hc) (iht ht) (ihf hf)
  | eq _ _ _ iha ihb => intro τ h; cases h with
    | eq ha hb => exact .eq (iha ha) (ihb hb)
  | quant _ _ _ ihtr ihb => intro τ h; cases h with
    | quant htr hb => exact .quant (ihtr htr) (ihb hb)
  | @quantStr _ Δ₀ _ _ _ k _ _ ty _ _ _ _ _ hc hcst _ _ ihtr ihb => intro τ h; cases h with
    | quant htr hb =>
      have e : trMono ty = .string := by
        rw [carrierOfTy_some hc]; exact trMono_strTy (ne_smt_of_constraint hcst)
      have htr' := ihtr htr
      have hb' := ihb hb
      refine .quant htr' ?_
      have hcstT := constraint_typed (trMono ty :: Δ₀.map trMono) (.bvar (by simp [e])) hcst
      cases k <;> simp only [joinOp, app, mkApp, boolImpliesOp_eq, boolAndOp_eq] <;>
        exact .app (.app .op hcstT) hb'
  | quantNoTr _ _ ihb => intro τ h; cases h with
    | quant _ hb => exact .quant (.bvar rfl) (ihb hb)
  | @quantStrNoTr _ Δ₀ _ _ _ _ k _ _ ty _ _ _ _ hc hcst _ ihb => intro τ h; cases h with
    | quant _ hb =>
      have e : trMono ty = .string := by
        rw [carrierOfTy_some hc]; exact trMono_strTy (ne_smt_of_constraint hcst)
      have hb' := ihb hb
      refine .quant (.bvar rfl) ?_
      have hcstT := constraint_typed (trMono ty :: Δ₀.map trMono) (.bvar (by simp [e])) hcst
      cases k <;> simp only [joinOp, app, mkApp, boolImpliesOp_eq, boolAndOp_eq] <;>
        exact .app (.app .op hcstT) hb'
  | op1 _ hty _ hop ihx => intro τ h; cases h with
    | app hf hx =>
      cases hf
      exact trOp_typed _ hop hty (n := "") (mo := default) (.app .op (ihx hx))
  | op2 _ hty _ _ hop ihx ihy => intro τ h; cases h with
    | app hf hy => cases hf with
      | app hg hx =>
        cases hg
        exact trOp_typed _ hop hty (n := "") (mo := default) (.app (.app .op (ihx hx)) (ihy hy))
  | op3 _ hty _ _ _ hop ihx ihy ihz => intro τ h; cases h with
    | app hf hz => cases hf with
      | app hg hy => cases hg with
        | app hk hx =>
          cases hk
          exact trOp_typed _ hop hty (n := "") (mo := default)
            (.app (.app (.app .op (ihx hx)) (ihy hy)) (ihz hz))
  | seq2 _ _ hsh _ _ _ _ _ ihs ihi => intro τ h; cases h with
    | app hf hi => cases hf with
      | app hg hs =>
        cases hg
        obtain ⟨r, hr⟩ := hsh
        simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true] at hr
        obtain ⟨-, rfl, -, rfl, rfl⟩ := hr
        have hs' := ihs hs
        have hi' := ihi hi
        simp only [trMono_arrow, trMono_int] at hs' hi' ⊢
        rw [trMono_tcons_seq] at hs'
        exact .app (.app .op hs') hi'
  | seq3 _ _ hsh _ _ _ _ _ _ ihs ihi ihx => intro τ h; cases h with
    | app hf hx => cases hf with
      | app hg hi => cases hg with
        | app hk hs =>
          cases hk
          obtain ⟨r, hr⟩ := hsh
          simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true] at hr
          obtain ⟨-, rfl, -, rfl, rfl⟩ := hr
          have hs' := ihs hs
          have hi' := ihi hi
          have hx' := ihx hx
          simp only [trMono_arrow, trMono_int] at hs' hi' hx' ⊢
          rw [trMono_tcons_seq] at hs'
          exact .app (.app (.app .op hs') hi') hx'

/-! ## The meaning of the operations

The theorem is stated for any interpretations of the operators that give the operations their
meaning: `StrOps` for the string operations of every carrier, read as the functions of
`Strata.Str.StrOf` (the factory's evaluators), `IntBoolOps` for the integer and Boolean
operations the phase emits, and `RegexOps` for SMT-LIB's regular expressions, which `Core.Factory`
leaves uninterpreted (`Str.InRegEx`, `Re.*`): they are read through a language `rd` of each
regex value, as SMT-LIB defines them, which is what the solver is trusted to decide. -/

section Meaning

variable {tc : TyConstrInterp}

/-- A value of the string type of `c` as a string of `c`. -/
@[expose] def toS (vt : TyVarVal) : (c : Carrier) → TyDenote tc vt (strTy c) → StrOf c
  | .smt, x => x
  | .codePoints, x => x
  | .units, x => x
  | .bytes, x => x
  | .units32, x => x

/-- A string of `c` as a value of the string type of `c`. -/
@[expose] def ofS (vt : TyVarVal) : (c : Carrier) → StrOf c → TyDenote tc vt (strTy c)
  | .smt, x => x
  | .codePoints, x => x
  | .units, x => x
  | .bytes, x => x
  | .units32, x => x

/-- The string operations of every carrier mean the functions of `Strata.Str.StrOf` (the
    factory's evaluators), and the validity predicates (at the carriers where the factory has
    them, `predAt`) and the two conversions the phase translates mean theirs, the checked
    restriction `U16Str.CastU8` on its precondition (`latin1`) only, where its evaluator
    folds. -/
structure StrOps (I : OpInterp tc) : Prop where
  len : ∀ vt c (x : TyDenote tc vt (strTy c)),
    (I (opName c "Length") ((LMonoTy.arrow (strTy c) .int).substTyVars vt) :
      TyDenote tc vt (strTy c) → Int) x = (toS vt c x).len
  concat : ∀ vt c (x y : TyDenote tc vt (strTy c)),
    (I (opName c "Concat") ((LMonoTy.arrow (strTy c) (.arrow (strTy c) (strTy c))).substTyVars vt) :
      TyDenote tc vt (strTy c) → TyDenote tc vt (strTy c) → TyDenote tc vt (strTy c)) x y =
      ofS vt c ((toS vt c x).concat (toS vt c y))
  substr : ∀ vt c (x : TyDenote tc vt (strTy c)) (i n : Int),
    (I (opName c "Substr")
      ((LMonoTy.arrow (strTy c) (.arrow .int (.arrow .int (strTy c)))).substTyVars vt) :
      TyDenote tc vt (strTy c) → Int → Int → TyDenote tc vt (strTy c)) x i n =
      ofS vt c ((toS vt c x).substr i n)
  charAt : ∀ vt c (x : TyDenote tc vt (strTy c)) (i : Int),
    (I (opName c "At") ((LMonoTy.arrow (strTy c) (.arrow .int (strTy c))).substTyVars vt) :
      TyDenote tc vt (strTy c) → Int → TyDenote tc vt (strTy c)) x i =
      ofS vt c ((toS vt c x).charAt i)
  indexOf : ∀ vt c (x y : TyDenote tc vt (strTy c)) (i : Int),
    (I (opName c "IndexOf")
      ((LMonoTy.arrow (strTy c) (.arrow (strTy c) (.arrow .int .int))).substTyVars vt) :
      TyDenote tc vt (strTy c) → TyDenote tc vt (strTy c) → Int → Int) x y i =
      (toS vt c x).indexOf (toS vt c y) i
  contains : ∀ vt c (x y : TyDenote tc vt (strTy c)),
    (I (opName c "Contains") ((LMonoTy.arrow (strTy c) (.arrow (strTy c) .bool)).substTyVars vt) :
      TyDenote tc vt (strTy c) → TyDenote tc vt (strTy c) → Bool) x y =
      (toS vt c x).contains (toS vt c y)
  prefixOf : ∀ vt c (x y : TyDenote tc vt (strTy c)),
    (I (opName c "PrefixOf") ((LMonoTy.arrow (strTy c) (.arrow (strTy c) .bool)).substTyVars vt) :
      TyDenote tc vt (strTy c) → TyDenote tc vt (strTy c) → Bool) x y =
      (toS vt c x).prefixOf (toS vt c y)
  suffixOf : ∀ vt c (x y : TyDenote tc vt (strTy c)),
    (I (opName c "SuffixOf") ((LMonoTy.arrow (strTy c) (.arrow (strTy c) .bool)).substTyVars vt) :
      TyDenote tc vt (strTy c) → TyDenote tc vt (strTy c) → Bool) x y =
      (toS vt c x).suffixOf (toS vt c y)
  replace : ∀ vt c (x y z : TyDenote tc vt (strTy c)),
    (I (opName c "Replace")
      ((LMonoTy.arrow (strTy c) (.arrow (strTy c) (.arrow (strTy c) (strTy c)))).substTyVars vt) :
      TyDenote tc vt (strTy c) → TyDenote tc vt (strTy c) → TyDenote tc vt (strTy c) →
        TyDenote tc vt (strTy c)) x y z =
      ofS vt c ((toS vt c x).replace (toS vt c y) (toS vt c z))
  lt : ∀ vt c (x y : TyDenote tc vt (strTy c)),
    (I (opName c "Lt") ((LMonoTy.arrow (strTy c) (.arrow (strTy c) .bool)).substTyVars vt) :
      TyDenote tc vt (strTy c) → TyDenote tc vt (strTy c) → Bool) x y =
      (toS vt c x).lt (toS vt c y)
  le : ∀ vt c (x y : TyDenote tc vt (strTy c)),
    (I (opName c "Le") ((LMonoTy.arrow (strTy c) (.arrow (strTy c) .bool)).substTyVars vt) :
      TyDenote tc vt (strTy c) → TyDenote tc vt (strTy c) → Bool) x y =
      (toS vt c x).le (toS vt c y)
  toCode : ∀ vt c (x : TyDenote tc vt (strTy c)),
    (I (opName c "ToCode") ((LMonoTy.arrow (strTy c) .int).substTyVars vt) :
      TyDenote tc vt (strTy c) → Int) x = (toS vt c x).toCode
  fromCode : ∀ vt c (n : Int),
    (I (opName c "FromCode") ((LMonoTy.arrow .int (strTy c)).substTyVars vt) :
      Int → TyDenote tc vt (strTy c)) n = ofS vt c (StrOf.fromCode c n)
  toInt : ∀ vt c (x : TyDenote tc vt (strTy c)),
    (I (opName c "ToInt") ((LMonoTy.arrow (strTy c) .int).substTyVars vt) :
      TyDenote tc vt (strTy c) → Int) x = (toS vt c x).toInt
  fromInt : ∀ vt c (n : Int),
    (I (opName c "FromInt") ((LMonoTy.arrow .int (strTy c)).substTyVars vt) :
      Int → TyDenote tc vt (strTy c)) n = ofS vt c (StrOf.fromInt c n)
  pred : ∀ vt c (p : String) (rs : List (Nat × Nat)) (f : List Nat → Bool),
    predRanges? p = some rs → predFn? p = some f → predAt c p = true →
    ∀ (x : TyDenote tc vt (strTy c)),
    (I (opName c p) ((LMonoTy.arrow (strTy c) .bool).substTyVars vt) :
      TyDenote tc vt (strTy c) → Bool) x = f (toS vt c x).val
  widenU16 : ∀ vt (x : StrOf .bytes),
    (I (opName .bytes "WidenU16") ((LMonoTy.arrow (strTy .bytes) (strTy .units)).substTyVars vt) :
      StrOf .bytes → StrOf .units) x = StrOf.bytesToUnits x
  castU8 : ∀ vt (x : StrOf .units), Strata.Str.latin1 x.val = true →
    (I (opName .units "CastU8") ((LMonoTy.arrow (strTy .units) (strTy .bytes)).substTyVars vt) :
      StrOf .units → StrOf .bytes) x = StrOf.unitsToBytes x

/-- Off the precondition of `U16Str.CastU8`, the function the phase reads it through,
    `StringsToSmt.CastU8Off`, means under `J`, at the encoding of a UTF-16 unit string, the
    encoding of what `CastU8` means there under `I`. -/
structure OffOps (P : String) (I J : OpInterp tc) : Prop where
  castU8Off : ∀ vt (x : StrOf .units), Strata.Str.latin1 x.val = false →
    (J (castU8OffName P) ((LMonoTy.arrow .string .string).substTyVars vt) :
      StrOf .smt → StrOf .smt) (StrOf.toSmtEnc x) =
    StrOf.toSmtEnc ((I (opName .units "CastU8")
      ((LMonoTy.arrow (strTy .units) (strTy .bytes)).substTyVars vt) :
        StrOf .units → StrOf .bytes) x)

/-- The integer and Boolean operations the phase emits mean theirs. Division and remainder are
    constrained at a nonzero divisor only, as in `Core.Factory` (their evaluators fold only
    there); the phase divides by `2` and by the carriers' bases. -/
structure IntBoolOps (J : OpInterp tc) : Prop where
  add : ∀ vt, (J "Int.Add" ((LMonoTy.arrow .int (.arrow .int .int)).substTyVars vt) :
    Int → Int → Int) = fun (x y : Int) => x + y
  sub : ∀ vt, (J "Int.Sub" ((LMonoTy.arrow .int (.arrow .int .int)).substTyVars vt) :
    Int → Int → Int) = fun (x y : Int) => x - y
  mul : ∀ vt, (J "Int.Mul" ((LMonoTy.arrow .int (.arrow .int .int)).substTyVars vt) :
    Int → Int → Int) = fun (x y : Int) => x * y
  div : ∀ vt (x y : Int), y ≠ 0 →
    (J "Int.Div" ((LMonoTy.arrow .int (.arrow .int .int)).substTyVars vt) :
      Int → Int → Int) x y = x / y
  mod : ∀ vt (x y : Int), y ≠ 0 →
    (J "Int.Mod" ((LMonoTy.arrow .int (.arrow .int .int)).substTyVars vt) :
      Int → Int → Int) x y = x % y
  lt : ∀ vt, (J "Int.Lt" ((LMonoTy.arrow .int (.arrow .int .bool)).substTyVars vt) :
    Int → Int → Bool) = fun (x y : Int) => decide (x < y)
  le : ∀ vt, (J "Int.Le" ((LMonoTy.arrow .int (.arrow .int .bool)).substTyVars vt) :
    Int → Int → Bool) = fun (x y : Int) => decide (x ≤ y)
  and : ∀ vt, (J "Bool.And" ((LMonoTy.arrow .bool (.arrow .bool .bool)).substTyVars vt) :
    Bool → Bool → Bool) = fun (x y : Bool) => x && y
  implies : ∀ vt, (J "Bool.Implies" ((LMonoTy.arrow .bool (.arrow .bool .bool)).substTyVars vt) :
    Bool → Bool → Bool) = fun (x y : Bool) => !x || y

/-- SMT-LIB's regular expressions, read through the language `rd r` of each regex value `r`:
    membership is `rd`, and the constructors the phase emits (`re.none`, `re.range` of two
    characters, `re.++`, `re.union`, `re.*`) build the languages `Rx.den` gives them. -/
structure RegexOps (J : OpInterp tc) (rd : (vt : TyVarVal) → TyDenote tc vt regexTy → List Nat → Prop) :
    Prop where
  inRe : ∀ vt (x : StrOf .smt) (r : TyDenote tc vt regexTy),
    (J "Str.InRegEx" ((LMonoTy.arrow .string (.arrow regexTy .bool)).substTyVars vt) :
      StrOf .smt → TyDenote tc vt regexTy → Bool) x r = true ↔ rd vt r x.val
  none : ∀ vt, rd vt (J "Re.None" (regexTy.substTyVars vt)) = Rx.den smtBound .none
  range : ∀ vt (s t : StrOf .smt) (a b : Nat), s.val = [a] → t.val = [b] →
    rd vt ((J "Re.Range" ((LMonoTy.arrow .string (.arrow .string regexTy)).substTyVars vt) :
      StrOf .smt → StrOf .smt → TyDenote tc vt regexTy) s t) = Rx.den smtBound (.range a b)
  cat : ∀ vt (r1 r2 : TyDenote tc vt regexTy),
    rd vt ((J "Re.Concat" ((LMonoTy.arrow regexTy (.arrow regexTy regexTy)).substTyVars vt) :
      TyDenote tc vt regexTy → TyDenote tc vt regexTy → TyDenote tc vt regexTy) r1 r2) =
      fun l => ∃ v w, l = v ++ w ∧ rd vt r1 v ∧ rd vt r2 w
  union : ∀ vt (r1 r2 : TyDenote tc vt regexTy),
    rd vt ((J "Re.Union" ((LMonoTy.arrow regexTy (.arrow regexTy regexTy)).substTyVars vt) :
      TyDenote tc vt regexTy → TyDenote tc vt regexTy → TyDenote tc vt regexTy) r1 r2) =
      fun l => rd vt r1 l ∨ rd vt r2 l
  star : ∀ vt (r : TyDenote tc vt regexTy),
    rd vt ((J "Re.Star" ((LMonoTy.arrow regexTy regexTy).substTyVars vt) :
      TyDenote tc vt regexTy → TyDenote tc vt regexTy) r) = Rx.Star (rd vt r)

/-! ### Denotations of the terms the phase builds -/

section Denote

variable {opI : OpInterp tc} {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal} {Δ : List LMonoTy}
  {bv : BVarVal tc vt Δ}

/-- A unary operator applied denotes its interpretation applied. -/
theorem denote_op1 {m mo : ExprSourceLoc} {o : CoreIdent} {A B : LMonoTy} {a : Expr}
    (ha : LExpr.HasTypeA (T := CoreLParams) Δ a A)
    (h : LExpr.HasTypeA (T := CoreLParams) Δ (.app m (.op mo o (some (.arrow A B))) a) B) :
    LExpr.denote tc opI fv vt bv (.app m (.op mo o (some (.arrow A B))) a) B h =
      (opI o.name ((LMonoTy.arrow A B).substTyVars vt) : TyDenote tc vt A → TyDenote tc vt B)
        (LExpr.denote tc opI fv vt bv a A ha) := by
  rw [denote_app bv .op ha h, denote_op]

/-- A binary operator applied denotes its interpretation applied. -/
theorem denote_op2 {m m' mo : ExprSourceLoc} {o : CoreIdent} {A B C : LMonoTy} {a b : Expr}
    (ha : LExpr.HasTypeA (T := CoreLParams) Δ a A) (hb : LExpr.HasTypeA (T := CoreLParams) Δ b B)
    (h : LExpr.HasTypeA (T := CoreLParams) Δ
      (.app m' (.app m (.op mo o (some (.arrow A (.arrow B C)))) a) b) C) :
    LExpr.denote tc opI fv vt bv (.app m' (.app m (.op mo o (some (.arrow A (.arrow B C)))) a) b)
      C h =
      (opI o.name ((LMonoTy.arrow A (.arrow B C)).substTyVars vt) :
        TyDenote tc vt A → TyDenote tc vt B → TyDenote tc vt C)
        (LExpr.denote tc opI fv vt bv a A ha) (LExpr.denote tc opI fv vt bv b B hb) := by
  rw [denote_app bv (.app .op ha) hb h, denote_app bv .op ha (.app .op ha), denote_op]

/-- A ternary operator applied denotes its interpretation applied. -/
theorem denote_op3 {m m' m'' mo : ExprSourceLoc} {o : CoreIdent} {A B C D : LMonoTy}
    {a b d : Expr} (ha : LExpr.HasTypeA (T := CoreLParams) Δ a A)
    (hb : LExpr.HasTypeA (T := CoreLParams) Δ b B) (hd : LExpr.HasTypeA (T := CoreLParams) Δ d C)
    (h : LExpr.HasTypeA (T := CoreLParams) Δ (.app m'' (.app m' (.app m (.op mo o
      (some (.arrow A (.arrow B (.arrow C D))))) a) b) d) D) :
    LExpr.denote tc opI fv vt bv (.app m'' (.app m' (.app m (.op mo o
      (some (.arrow A (.arrow B (.arrow C D))))) a) b) d) D h =
      (opI o.name ((LMonoTy.arrow A (.arrow B (.arrow C D))).substTyVars vt) :
        TyDenote tc vt A → TyDenote tc vt B → TyDenote tc vt C → TyDenote tc vt D)
        (LExpr.denote tc opI fv vt bv a A ha) (LExpr.denote tc opI fv vt bv b B hb)
        (LExpr.denote tc opI fv vt bv d C hd) := by
  rw [denote_app bv (.app (.app .op ha) hb) hd h, denote_app bv (.app .op ha) hb (.app (.app .op ha) hb),
    denote_app bv .op ha (.app .op ha), denote_op]

/-- An operator with no argument denotes its interpretation. -/
theorem denote_op0 {mo : ExprSourceLoc} {o : CoreIdent} {A : LMonoTy}
    (h : LExpr.HasTypeA (T := CoreLParams) Δ (.op mo o (some A) : Expr) A) :
    LExpr.denote tc opI fv vt bv (.op mo o (some A) : Expr) A h = opI o.name (A.substTyVars vt) := by
  rw [denote_op]

/-- An integer literal denotes its value. -/
theorem denote_int {m : ExprSourceLoc} {i : Int}
    (h : LExpr.HasTypeA (T := CoreLParams) Δ (.const m (.intConst i) : Expr) .int) :
    LExpr.denote tc opI fv vt bv (.const m (.intConst i) : Expr) .int h = i := by
  rw [denote_const]; rfl

/-- An SMT-LIB string literal denotes its value. -/
theorem denote_smtStr {m : ExprSourceLoc} {s : StrOf .smt}
    (h : LExpr.HasTypeA (T := CoreLParams) Δ (.const m (.strConst .smt s) : Expr) .string) :
    LExpr.denote tc opI fv vt bv (.const m (.strConst .smt s) : Expr) .string h = s := by
  rw [denote_const]; rfl

open LExpr in
/-- The application of `StringsToSmt.CastU8Off` to a string denotes its interpretation applied. -/
theorem denote_castU8Off {m : ExprSourceLoc} {x : Expr} {s : StrOf .smt}
    (hxT : LExpr.HasTypeA (T := CoreLParams) Δ x .string)
    (hx : ∀ h, LExpr.denote tc opI fv vt bv x .string h = s) :
    ∀ h, LExpr.denote tc opI fv vt bv
      (app m (.op m ⟨castU8OffName P, ()⟩ (some (LMonoTy.arrow .string .string))) [x]) .string h =
      (opI (castU8OffName P) ((LMonoTy.arrow .string .string).substTyVars vt) :
        StrOf .smt → StrOf .smt) s := by
  simp only [app, mkApp]
  intro h
  rw [denote_op1 hxT h, hx]

/-- An equality of integers denotes whether their values are equal. -/
theorem denote_eqInt {m : ExprSourceLoc} {a b : Expr}
    (ha : LExpr.HasTypeA (T := CoreLParams) Δ a .int) (hb : LExpr.HasTypeA (T := CoreLParams) Δ b .int)
    (h : LExpr.HasTypeA (T := CoreLParams) Δ (.eq m a b : Expr) .bool) :
    LExpr.denote tc opI fv vt bv (.eq m a b : Expr) .bool h =
      @decide (@Eq Int (LExpr.denote tc opI fv vt bv a .int ha) (LExpr.denote tc opI fv vt bv b .int hb))
        (Int.decEq _ _) := by
  by_cases e : @Eq Int (LExpr.denote tc opI fv vt bv a .int ha) (LExpr.denote tc opI fv vt bv b .int hb)
  · rw [denote_eq_true bv ha hb h e]; exact (@decide_eq_true _ (Int.decEq _ _) e).symm
  · rw [denote_eq_false bv ha hb h e]; exact (@decide_eq_false _ (Int.decEq _ _) e).symm

end Denote

end Meaning

/-! ### SMT-LIB's string operations, by their names in the factory -/

section SmtNames

variable {tc : TyConstrInterp} {J : OpInterp tc}

/-- `Str.Length` means `StrOf.length` at SMT-LIB's carrier. -/
theorem StrOps.smtLen (hJ : StrOps J) (vt : TyVarVal) (x : StrOf .smt) :
    (J "Str.Length" ((LMonoTy.arrow .string .int).substTyVars vt) : StrOf .smt → Int) x = x.len :=
  hJ.len vt .smt x

/-- `Str.Concat` means `StrOf.concat` at SMT-LIB's carrier. -/
theorem StrOps.smtConcat (hJ : StrOps J) (vt : TyVarVal) (x y : StrOf .smt) :
    (J "Str.Concat" ((LMonoTy.arrow .string (.arrow .string .string)).substTyVars vt) : StrOf .smt → StrOf .smt → StrOf .smt) x y = x.concat y :=
  hJ.concat vt .smt x y

/-- `Str.Substr` means `StrOf.substr` at SMT-LIB's carrier. -/
theorem StrOps.smtSubstr (hJ : StrOps J) (vt : TyVarVal) (x : StrOf .smt) (i n : Int) :
    (J "Str.Substr" ((LMonoTy.arrow .string (.arrow .int (.arrow .int .string))).substTyVars vt) : StrOf .smt → Int → Int → StrOf .smt) x i n = x.substr i n :=
  hJ.substr vt .smt x i n

/-- `Str.At` means `StrOf.at` at SMT-LIB's carrier. -/
theorem StrOps.smtAt (hJ : StrOps J) (vt : TyVarVal) (x : StrOf .smt) (i : Int) :
    (J "Str.At" ((LMonoTy.arrow .string (.arrow .int .string)).substTyVars vt) : StrOf .smt → Int → StrOf .smt) x i = x.charAt i :=
  hJ.charAt vt .smt x i

/-- `Str.IndexOf` means `StrOf.indexOf` at SMT-LIB's carrier. -/
theorem StrOps.smtIndexOf (hJ : StrOps J) (vt : TyVarVal) (x y : StrOf .smt) (i : Int) :
    (J "Str.IndexOf" ((LMonoTy.arrow .string (.arrow .string (.arrow .int .int))).substTyVars vt) : StrOf .smt → StrOf .smt → Int → Int) x y i = x.indexOf y i :=
  hJ.indexOf vt .smt x y i

/-- `Str.Contains` means `StrOf.contains` at SMT-LIB's carrier. -/
theorem StrOps.smtContains (hJ : StrOps J) (vt : TyVarVal) (x y : StrOf .smt) :
    (J "Str.Contains" ((LMonoTy.arrow .string (.arrow .string .bool)).substTyVars vt) : StrOf .smt → StrOf .smt → Bool) x y = x.contains y :=
  hJ.contains vt .smt x y

/-- `Str.PrefixOf` means `StrOf.prefixOf` at SMT-LIB's carrier. -/
theorem StrOps.smtPrefixOf (hJ : StrOps J) (vt : TyVarVal) (x y : StrOf .smt) :
    (J "Str.PrefixOf" ((LMonoTy.arrow .string (.arrow .string .bool)).substTyVars vt) : StrOf .smt → StrOf .smt → Bool) x y = x.prefixOf y :=
  hJ.prefixOf vt .smt x y

/-- `Str.SuffixOf` means `StrOf.suffixOf` at SMT-LIB's carrier. -/
theorem StrOps.smtSuffixOf (hJ : StrOps J) (vt : TyVarVal) (x y : StrOf .smt) :
    (J "Str.SuffixOf" ((LMonoTy.arrow .string (.arrow .string .bool)).substTyVars vt) : StrOf .smt → StrOf .smt → Bool) x y = x.suffixOf y :=
  hJ.suffixOf vt .smt x y

/-- `Str.Replace` means `StrOf.replace` at SMT-LIB's carrier. -/
theorem StrOps.smtReplace (hJ : StrOps J) (vt : TyVarVal) (x y z : StrOf .smt) :
    (J "Str.Replace" ((LMonoTy.arrow .string (.arrow .string (.arrow .string .string))).substTyVars vt) : StrOf .smt → StrOf .smt → StrOf .smt → StrOf .smt) x y z = x.replace y z :=
  hJ.replace vt .smt x y z

/-- `Str.Lt` means `StrOf.lt` at SMT-LIB's carrier. -/
theorem StrOps.smtLt (hJ : StrOps J) (vt : TyVarVal) (x y : StrOf .smt) :
    (J "Str.Lt" ((LMonoTy.arrow .string (.arrow .string .bool)).substTyVars vt) : StrOf .smt → StrOf .smt → Bool) x y = x.lt y :=
  hJ.lt vt .smt x y

/-- `Str.Le` means `StrOf.le` at SMT-LIB's carrier. -/
theorem StrOps.smtLe (hJ : StrOps J) (vt : TyVarVal) (x y : StrOf .smt) :
    (J "Str.Le" ((LMonoTy.arrow .string (.arrow .string .bool)).substTyVars vt) : StrOf .smt → StrOf .smt → Bool) x y = x.le y :=
  hJ.le vt .smt x y

/-- `Str.ToCode` means `StrOf.toCode` at SMT-LIB's carrier. -/
theorem StrOps.smtToCode (hJ : StrOps J) (vt : TyVarVal) (x : StrOf .smt) :
    (J "Str.ToCode" ((LMonoTy.arrow .string .int).substTyVars vt) : StrOf .smt → Int) x = x.toCode :=
  hJ.toCode vt .smt x

/-- `Str.FromCode` means `StrOf.fromCode` at SMT-LIB's carrier. -/
theorem StrOps.smtFromCode (hJ : StrOps J) (vt : TyVarVal) (n : Int) :
    (J "Str.FromCode" ((LMonoTy.arrow .int .string).substTyVars vt) : Int → StrOf .smt) n = StrOf.fromCode .smt n :=
  hJ.fromCode vt .smt n

/-- `Str.ToInt` means `StrOf.toInt` at SMT-LIB's carrier. -/
theorem StrOps.smtToInt (hJ : StrOps J) (vt : TyVarVal) (x : StrOf .smt) :
    (J "Str.ToInt" ((LMonoTy.arrow .string .int).substTyVars vt) : StrOf .smt → Int) x = x.toInt :=
  hJ.toInt vt .smt x

/-- `Str.FromInt` means `StrOf.fromInt` at SMT-LIB's carrier. -/
theorem StrOps.smtFromInt (hJ : StrOps J) (vt : TyVarVal) (n : Int) :
    (J "Str.FromInt" ((LMonoTy.arrow .int .string).substTyVars vt) : Int → StrOf .smt) n = StrOf.fromInt .smt n :=
  hJ.fromInt vt .smt n

end SmtNames

/-- The translation of the string type of code points. -/
theorem trMono_strTy_cp : trMono (strTy .codePoints) = .string := rfl
/-- The translation of the string type of UTF-16 units. -/
theorem trMono_strTy_u16 : trMono (strTy .units) = .string := rfl
/-- The translation of the string type of bytes. -/
theorem trMono_strTy_u8 : trMono (strTy .bytes) = .string := rfl
/-- The translation of the string type of 32-bit units. -/
theorem trMono_strTy_u32 : trMono (strTy .units32) = .string := rfl


section EncRelAt

variable {tc : TyConstrInterp} (vt : TyVarVal)

/-- The relation at `cpString`. -/
theorem encRel_cp (x : TyDenote tc vt (strTy .codePoints)) (y : TyDenote tc vt (trMono (strTy .codePoints))) :
    EncRel vt (strTy .codePoints) x y ↔ y = StrOf.toSmtEnc (c := .codePoints) x := Iff.rfl
/-- The relation at `u16String`. -/
theorem encRel_u16 (x : TyDenote tc vt (strTy .units)) (y : TyDenote tc vt (trMono (strTy .units))) :
    EncRel vt (strTy .units) x y ↔ y = StrOf.toSmtEnc (c := .units) x := Iff.rfl
/-- The relation at `u8String`. -/
theorem encRel_u8 (x : TyDenote tc vt (strTy .bytes)) (y : TyDenote tc vt (trMono (strTy .bytes))) :
    EncRel vt (strTy .bytes) x y ↔ y = StrOf.toSmtEnc (c := .bytes) x := Iff.rfl
/-- The relation at `u32String`. -/
theorem encRel_u32 (x : TyDenote tc vt (strTy .units32)) (y : TyDenote tc vt (trMono (strTy .units32))) :
    EncRel vt (strTy .units32) x y ↔ y = StrOf.toSmtEnc (c := .units32) x := Iff.rfl
/-- The relation at `int`: equality. -/
theorem encRel_int (x : TyDenote tc vt .int) (y : TyDenote tc vt (trMono .int)) :
    EncRel vt .int x y ↔ y = x :=
  ⟨fun h => (eq_of_heq h).symm, fun h => by subst h; exact HEq.rfl⟩
/-- The relation at `bool`: equality. -/
theorem encRel_bool (x : TyDenote tc vt .bool) (y : TyDenote tc vt (trMono .bool)) :
    EncRel vt .bool x y ↔ y = x :=
  ⟨fun h => (eq_of_heq h).symm, fun h => by subst h; exact HEq.rfl⟩

end EncRelAt

/-- Close a typing goal of a term built from operators, literals and typed arguments. -/
local macro "type_tac" : tactic => `(tactic| repeat' (first
      | exact .op
      | exact .const rfl
      | assumption
      | exact inRx_typed _ (by assumption) (by assumption)
      | apply LExpr.HasTypeA.app
      | apply LExpr.HasTypeA.eq
      | apply LExpr.HasTypeA.ite))

/-- Rewrite the denotations of the terms the phase builds into the operators' interpretations. -/
local macro "denote_tac" : tactic => `(tactic| (
  repeat (first
    | rw [denote_op3] | rw [denote_op2] | rw [denote_op1] | rw [denote_op0]
    | rw [denote_int] | rw [denote_smtStr] | rw [denote_eqInt] | rw [denote_ite])
  all_goals try type_tac))

/-! ### Literals, regular expressions and range constraints -/

/-- `smtLit` builds the literal of the SMT-LIB string of its code points. -/
theorem smtLit_eq {m : ExprSourceLoc} {l : List Nat} {w : Expr} (h : smtLit m l = .ok w) :
    ∃ s : StrOf .smt, s.val = l ∧ w = .const m (.strConst .smt s) := by
  unfold smtLit at h
  split at h
  · rename_i s hs
    cases h
    exact ⟨s, StrOf.val_of_ofList? hs, rfl⟩
  · cases h

/-- The regular expressions the phase emits: `re.none`, ranges, concatenations, unions and
    stars. -/
inductive SimpleRx : Rx → Prop where
  /-- `re.none`. -/
  | none : SimpleRx .none
  /-- A range of one-character strings. -/
  | range (lo hi : Nat) : SimpleRx (.range lo hi)
  /-- A concatenation. -/
  | cat {a b : Rx} : SimpleRx a → SimpleRx b → SimpleRx (.cat a b)
  /-- A union. -/
  | union {a b : Rx} : SimpleRx a → SimpleRx b → SimpleRx (.union a b)
  /-- A star. -/
  | star {a : Rx} : SimpleRx a → SimpleRx (.star a)

/-- A union of ranges is simple. -/
theorem simpleRx_ofRanges : ∀ (rs : List (Nat × Nat)), SimpleRx (Rx.ofRanges rs)
  | [] => .none
  | _ :: rs => .union (.range _ _) (simpleRx_ofRanges rs)

/-- The identity encoding's translation of a simple regex is simple. -/
theorem simpleRx_rangeTr (rc : RangeCarrier) : ∀ {r : Rx}, SimpleRx r → SimpleRx (rc.tr r)
  | _, .none => .none
  | _, .range _ _ => .range _ _
  | _, .cat a b => .cat (simpleRx_rangeTr rc a) (simpleRx_rangeTr rc b)
  | _, .union a b => .union (simpleRx_rangeTr rc a) (simpleRx_rangeTr rc b)
  | _, .star a => .star (simpleRx_rangeTr rc a)

/-- The pair encoding's translation of a simple regex is simple. -/
theorem simpleRx_pairTr (pc : PairCarrier) : ∀ {r : Rx}, SimpleRx r → SimpleRx (pc.tr r)
  | _, .none => .none
  | _, .range lo hi => by
    simp only [PairCarrier.tr, PairCarrier.rangeTr, PairCarrier.splitRange]
    split
    · split
      · exact .cat (.range _ _) (.range _ _)
      · refine .union (.cat (.range _ _) (.range _ _)) (.union ?_ (.cat (.range _ _) (.range _ _)))
        split
        · exact .cat (.range _ _) (.range _ _)
        · exact .none
    · exact .none
  | _, .cat a b => .cat (simpleRx_pairTr pc a) (simpleRx_pairTr pc b)
  | _, .union a b => .union (simpleRx_pairTr pc a) (simpleRx_pairTr pc b)
  | _, .star a => .star (simpleRx_pairTr pc a)

section RegexDenote

variable {tc : TyConstrInterp} {J : OpInterp tc} {rd : (vt : TyVarVal) → TyDenote tc vt regexTy → List Nat → Prop}
  {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal} {Δ : List LMonoTy} {bv : BVarVal tc vt Δ}

open LExpr in
/-- **A simple regex built by `rxToCore` denotes its language**, under `RegexOps`. -/
theorem rxToCore_denote (hR : RegexOps J rd) {m : ExprSourceLoc} :
    ∀ {r : Rx}, SimpleRx r → ∀ {e : Expr}, rxToCore m r = .ok e →
      ∀ h : HasTypeA (T := CoreLParams) Δ e regexTy,
        rd vt (LExpr.denote tc J fv vt bv e regexTy h) = Rx.den smtBound r
  | _, .none, e, he, h => by
    cases he
    revert h; rw [reNoneOp_eq]; intro h
    rw [denote_op0]; exact hR.none vt
  | _, .range lo hi, e, he, h => by
    simp only [rxToCore, bind_ok, pure_ok] at he
    obtain ⟨a, ha, b, hb, rfl⟩ := he
    obtain ⟨s, hs, rfl⟩ := smtLit_eq ha
    obtain ⟨t, ht, rfl⟩ := smtLit_eq hb
    revert h; dsimp only [app, mkApp, reRangeOp_eq]; intro h
    rw [denote_op2 (A := .string) (B := .string) (.const rfl) (.const rfl)]
    erw [denote_smtStr, denote_smtStr]
    exact hR.range vt s t lo hi hs ht
  | _, .cat ha hb, e, he, h => by
    simp only [rxToCore, bind_ok, pure_ok] at he
    obtain ⟨x, hx, y, hy, rfl⟩ := he
    revert h; dsimp only [app, mkApp, reConcatOp_eq]; intro h
    rw [denote_op2 (rxToCore_typed Δ _ hx) (rxToCore_typed Δ _ hy)]
    dsimp only
    rw [hR.cat vt, rxToCore_denote hR ha hx, rxToCore_denote hR hb hy]
    rfl
  | _, .union ha hb, e, he, h => by
    simp only [rxToCore, bind_ok, pure_ok] at he
    obtain ⟨x, hx, y, hy, rfl⟩ := he
    revert h; dsimp only [app, mkApp, reUnionOp_eq]; intro h
    rw [denote_op2 (rxToCore_typed Δ _ hx) (rxToCore_typed Δ _ hy)]
    dsimp only
    rw [hR.union vt, rxToCore_denote hR ha hx, rxToCore_denote hR hb hy]
    rfl
  | _, .star ha, e, he, h => by
    simp only [rxToCore, bind_ok, pure_ok] at he
    obtain ⟨x, hx, rfl⟩ := he
    revert h; dsimp only [app, mkApp, reStarOp_eq]; intro h
    rw [denote_op1 (rxToCore_typed Δ _ hx)]
    dsimp only
    rw [hR.star vt, rxToCore_denote hR ha hx]
    rfl

open LExpr in
/-- **A regex membership built by `inRx` denotes membership in the regex's language.** -/
theorem inRx_denote (hR : RegexOps J rd) {m : ExprSourceLoc} {x e : Expr} {r : Rx}
    (hr : SimpleRx r) (he : inRx m x r = .ok e) (hxT : HasTypeA (T := CoreLParams) Δ x .string)
    {s : StrOf .smt} (hx : ∀ h, LExpr.denote tc J fv vt bv x .string h = s)
    (h : HasTypeA (T := CoreLParams) Δ e .bool) :
    (LExpr.denote tc J fv vt bv e .bool h = true) ↔ Rx.den smtBound r s.val := by
  simp only [inRx, bind_ok, pure_ok] at he
  obtain ⟨y, hy, rfl⟩ := he
  revert h; dsimp only [app, mkApp, strInRegexOp_eq]; intro h
  rw [denote_op2 hxT (rxToCore_typed Δ _ hy), hx]
  dsimp only
  rw [hR.inRe vt, rxToCore_denote hR hr hy]

end RegexDenote

/-! ### The operations on encoded values

Each lemma states one operation of `trOp?` on values: the SMT-LIB operation the phase emits,
applied to encodings, is the encoding of (or equal to) the carrier's operation applied to the
strings they encode. They rest on `Strata.DL.Str.PairEncodingProps`. The identity encodings are
those with `encList c = id`, the pair encodings those with `encList c = pc.enc`. -/

section Values

open StrOf

/-- The list of an encoding, at an identity encoding. -/
theorem val_enc_id {c : Carrier} (hc : encList c = id) (x : StrOf c) :
    x.toSmtEnc.val = x.val := by rw [val_toSmtEnc, hc]; rfl

/-- The list of an encoding, at a pair encoding. -/
theorem val_enc_pair {c : Carrier} {pc : PairCarrier} (hc : encList c = pc.enc) (x : StrOf c) :
    x.toSmtEnc.val = pc.enc x.val := by rw [val_toSmtEnc, hc]

/-- The carrier of a pair encoding's strings is well formed for the pair carrier. -/
theorem wf_pair {c : Carrier} {pc : PairCarrier} (hpc : pc.carrier = c) (x : StrOf c) :
    pc.carrier.wf x.val = true := hpc ▸ x.property

/-! #### Shared by both encodings -/

/-- `str.++` on encodings. -/
theorem enc_concat_val {c : Carrier} (henc : encList c = id ∨ ∃ pc : PairCarrier, encList c = pc.enc)
    (x y : StrOf c) : x.toSmtEnc.concat y.toSmtEnc = (x.concat y).toSmtEnc := by
  apply StrOf.ext
  rcases henc with hc | ⟨pc, hc⟩
  · simp only [val_concat, val_enc_id hc]
  · simp only [val_concat, val_enc_pair hc, PairCarrier.enc_concat]

/-- `str.prefixof` on encodings. -/
theorem prefixOf_enc_val {c : Carrier} (henc : encList c = id ∨ ∃ pc : PairCarrier, encList c = pc.enc)
    (x y : StrOf c) : x.toSmtEnc.prefixOf y.toSmtEnc = x.prefixOf y := by
  rcases henc with hc | ⟨pc, hc⟩
  · simp only [prefixOf_eq, val_enc_id hc]
  · simp only [prefixOf_eq, val_enc_pair hc, PairCarrier.prefixOf_enc]

/-- `str.suffixof` on encodings. -/
theorem suffixOf_enc_val {c : Carrier} (henc : encList c = id ∨ ∃ pc : PairCarrier, encList c = pc.enc)
    (x y : StrOf c) : x.toSmtEnc.suffixOf y.toSmtEnc = x.suffixOf y := by
  rcases henc with hc | ⟨pc, hc⟩
  · simp only [suffixOf_eq, val_enc_id hc]
  · simp only [suffixOf_eq, val_enc_pair hc, PairCarrier.suffixOf_enc]

/-- `str.<` on encodings. -/
theorem lt_enc_val {c : Carrier} (henc : encList c = id ∨ ∃ pc : PairCarrier, encList c = pc.enc)
    (x y : StrOf c) : x.toSmtEnc.lt y.toSmtEnc = x.lt y := by
  rcases henc with hc | ⟨pc, hc⟩
  · simp only [lt_eq, val_enc_id hc]
  · simp only [lt_eq, val_enc_pair hc, PairCarrier.lt_enc]

/-- `str.<=` on encodings. -/
theorem le_enc_val {c : Carrier} (henc : encList c = id ∨ ∃ pc : PairCarrier, encList c = pc.enc)
    (x y : StrOf c) : x.toSmtEnc.le y.toSmtEnc = x.le y := by
  rcases henc with hc | ⟨pc, hc⟩
  · simp only [le_eq, val_enc_id hc]
  · simp only [le_eq, val_enc_pair hc, PairCarrier.le_enc]

/-- `str.contains` on encodings. -/
theorem contains_enc_val {c : Carrier}
    (henc : encList c = id ∨ ∃ pc : PairCarrier, pc.carrier = c ∧ encList c = pc.enc)
    (x y : StrOf c) : x.toSmtEnc.contains y.toSmtEnc = x.contains y := by
  rcases henc with hc | ⟨pc, hpc, hc⟩
  · simp only [contains_eq, val_enc_id hc]
  · simp only [contains_eq, val_enc_pair hc, pc.contains_enc (wf_pair hpc y)]

/-- `str.replace` on encodings. -/
theorem replace_enc_val {c : Carrier}
    (henc : encList c = id ∨ ∃ pc : PairCarrier, pc.carrier = c ∧ encList c = pc.enc)
    (x y z : StrOf c) :
    x.toSmtEnc.replace y.toSmtEnc z.toSmtEnc = (x.replace y z).toSmtEnc := by
  apply StrOf.ext
  rcases henc with hc | ⟨pc, hpc, hc⟩
  · simp only [val_replace, val_enc_id hc]
  · simp only [val_replace, val_enc_pair hc, pc.enc_replace (wf_pair hpc y)]

/-! #### The identity encodings -/

/-- `str.len` at an identity encoding. -/
theorem len_enc_id {c : Carrier} (hc : encList c = id) (x : StrOf c) :
    x.toSmtEnc.len = x.len := by simp only [len_eq, val_enc_id hc]

/-- `str.to_code` at an identity encoding. -/
theorem toCode_enc_id {c : Carrier} (hc : encList c = id) (x : StrOf c) :
    x.toSmtEnc.toCode = x.toCode := by simp only [toCode_eq, val_enc_id hc]

/-- `str.to_int` at an identity encoding. -/
theorem toInt_enc_id {c : Carrier} (hc : encList c = id) (x : StrOf c) :
    x.toSmtEnc.toInt = x.toInt := by simp only [toInt_eq, val_enc_id hc]

/-- `str.from_int` at an identity encoding. -/
theorem fromInt_enc_id {c : Carrier} (hc : encList c = id) (n : Int) :
    StrOf.fromInt .smt n = (StrOf.fromInt c n).toSmtEnc := by
  apply StrOf.ext; simp only [val_fromInt, val_enc_id hc]

/-- `str.at` at an identity encoding. -/
theorem charAt_enc_id {c : Carrier} (hc : encList c = id) (x : StrOf c) (i : Int) :
    x.toSmtEnc.charAt i = (x.charAt i).toSmtEnc := by
  apply StrOf.ext; simp only [val_charAt, val_enc_id hc]

/-- `str.substr` at an identity encoding. -/
theorem substr_enc_id {c : Carrier} (hc : encList c = id) (x : StrOf c) (i n : Int) :
    x.toSmtEnc.substr i n = (x.substr i n).toSmtEnc := by
  apply StrOf.ext; simp only [val_substr, val_enc_id hc]

/-- `str.indexof` at an identity encoding. -/
theorem indexOf_enc_id {c : Carrier} (hc : encList c = id) (x y : StrOf c) (i : Int) :
    x.toSmtEnc.indexOf y.toSmtEnc i = x.indexOf y i := by
  simp only [indexOf_eq, val_enc_id hc]

/-- `str.from_code` at an identity encoding: SMT-LIB's restricted to the carrier's elements. -/
theorem fromCode_enc_id {rc : RangeCarrier} {c : Carrier} (hrc : rc.carrier = c)
    (hc : encList c = id) (e : StrOf .smt) (he : e.val = []) (n : Int) :
    (bif (decide (0 ≤ n) && decide (n < (rc.bound : Int))) then StrOf.fromCode .smt n else e) =
      (StrOf.fromCode c n).toSmtEnc := by
  apply StrOf.ext
  rw [val_enc_id hc, val_fromCode, ← hrc, RangeCarrier.fromCode_eq, RangeCarrier.fromCodeE]
  by_cases h : 0 ≤ n ∧ n < (rc.bound : Int)
  · simp [h, val_fromCode]
  · have : (decide (0 ≤ n) && decide (n < (rc.bound : Int))) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    simp [this, h, he]

/-! #### The pair encodings -/

/-- `str.len` at a pair encoding: half the length of the encoding. -/
theorem len_enc_pair {c : Carrier} {pc : PairCarrier} (hc : encList c = pc.enc) (x : StrOf c) :
    x.toSmtEnc.len / 2 = x.len := by
  simp only [len_eq, val_enc_pair hc, PairCarrier.len_enc pc x.val, PairCarrier.lenE]

/-- `str.substr` at a pair encoding. -/
theorem substr_enc_pair {c : Carrier} {pc : PairCarrier} (hc : encList c = pc.enc) (x : StrOf c)
    (i n : Int) : x.toSmtEnc.substr (2 * i) (2 * n) = (x.substr i n).toSmtEnc := by
  apply StrOf.ext
  simp only [val_substr, val_enc_pair hc, PairCarrier.enc_substr, PairCarrier.substrE]

/-- `str.at` at a pair encoding: the pair at `2 * i`. -/
theorem charAt_enc_pair {c : Carrier} {pc : PairCarrier} (hc : encList c = pc.enc) (x : StrOf c)
    (i : Int) : x.toSmtEnc.substr (2 * i) 2 = (x.charAt i).toSmtEnc := by
  apply StrOf.ext
  simp only [val_substr, val_charAt, val_enc_pair hc, PairCarrier.enc_charAt, PairCarrier.charAtE]

/-- `str.indexof` at a pair encoding. -/
theorem indexOf_enc_pair {c : Carrier} {pc : PairCarrier} (hpc : pc.carrier = c)
    (hc : encList c = pc.enc) (x y : StrOf c) (i : Int) :
    (bif decide (x.toSmtEnc.indexOf y.toSmtEnc (2 * i) < 0) then (-1 : Int)
      else x.toSmtEnc.indexOf y.toSmtEnc (2 * i) / 2) = x.indexOf y i := by
  simp only [indexOf_eq, val_enc_pair hc, pc.indexOf_enc (wf_pair hpc y), PairCarrier.indexOfE]
  by_cases h : Strata.Str.indexOf (pc.enc x.val) (pc.enc y.val) (2 * i) < 0 <;> simp [h]

/-- `str.to_code` at a pair encoding. -/
theorem toCode_enc_pair {c : Carrier} {pc : PairCarrier} (hc : encList c = pc.enc) (x : StrOf c) :
    (bif decide (x.toSmtEnc.len = 2) then
      (x.toSmtEnc.charAt 0).toCode * (pc.base : Int) + (x.toSmtEnc.charAt 1).toCode - (loStart : Int)
      else -1) = x.toCode := by
  simp only [len_eq, toCode_eq, val_charAt, val_enc_pair hc, PairCarrier.toCode_enc pc x.val,
    PairCarrier.toCodeE]
  by_cases h : Strata.Str.len (pc.enc x.val) = 2 <;> simp [h]

/-- `str.from_code` at a pair encoding. -/
theorem fromCode_enc_pair {c : Carrier} {pc : PairCarrier} (hpc : pc.carrier = c)
    (hc : encList c = pc.enc) (e : StrOf .smt) (he : e.val = []) (n : Int) :
    (bif (decide (0 ≤ n) && decide (n < (pc.bound : Int))) then
      (StrOf.fromCode .smt (n / (pc.base : Int))).concat
        (StrOf.fromCode .smt ((loStart : Int) + n % (pc.base : Int)))
      else e) = (StrOf.fromCode c n).toSmtEnc := by
  apply StrOf.ext
  rw [val_enc_pair hc, val_fromCode, ← hpc, PairCarrier.enc_fromCode, PairCarrier.fromCodeE]
  by_cases h : 0 ≤ n ∧ n < (pc.bound : Int)
  · simp [h, val_fromCode, val_concat]
  · have : (decide (0 ≤ n) && decide (n < (pc.bound : Int))) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    simp [this, h, he]

/-! #### Validity predicates and conversions -/

/-- Every element of a string is below `0x100000000`. -/
theorem lt_u32 {c : Carrier} (x : StrOf c) : ∀ u ∈ x.val, u < 0x100000000 := by
  intro u hu
  have := (Carrier.wf_iff c x.val).1 x.property u hu
  cases c <;> simp only [Carrier.bound] at this <;> omega

/-- A validity predicate the phase translates is a test of each element against its ranges. -/
theorem pred_eq {p : String} {rs : List (Nat × Nat)} {f : List Nat → Bool}
    (hr : predRanges? p = some rs) (hf : predFn? p = some f) {s : List Nat}
    (hs : ∀ u ∈ s, u < 0x100000000) : f s = s.all (inRanges rs) := by
  unfold predRanges? at hr
  split at hr <;> cases hr <;> simp only [predFn?, Option.some.injEq] at hf <;> subst hf
  · exact ascii_eq s
  · exact latin1_eq s
  · exact inSmt_eq s
  · exact scalar_eq s
  · exact escOnly_eq s
  · exact noAstralHigh_eq hs
  · exact fitsUnits_eq s
  · exact fitsCodePoints_eq s

/-- A validity predicate with ranges has a function. -/
theorem predFn_of_predRanges {p : String} {rs : List (Nat × Nat)} (hr : predRanges? p = some rs) :
    ∃ f, predFn? p = some f := by
  unfold predRanges? at hr
  split at hr <;> cases hr <;> exact ⟨_, rfl⟩

/-- All of a string's elements are in the ranges exactly when each is in them and below the
    carrier's bound. -/
theorem all_inRanges_iff {c : Carrier} (x : StrOf c) (rs : List (Nat × Nat)) :
    (∀ u ∈ x.val, inRanges rs u = true ∧ u < c.bound) ↔ x.val.all (inRanges rs) = true := by
  have hb := (Carrier.wf_iff c x.val).1 x.property
  simp only [List.all_eq_true]
  exact ⟨fun h u hu => (h u hu).1, fun h u hu => ⟨h u hu, hb u hu⟩⟩

/-- A validity predicate at an identity encoding: membership in the translated regex. -/
theorem pred_enc_id {rc : RangeCarrier} {c : Carrier} (hrc : rc.carrier = c) (hc : encList c = id)
    {p : String} {rs : List (Nat × Nat)} {f : List Nat → Bool} (hr : predRanges? p = some rs)
    (hf : predFn? p = some f) (x : StrOf c) (b : Bool)
    (hb : b = true ↔ Rx.den smtBound (rc.tr (.star (Rx.ofRanges rs))) x.toSmtEnc.val) :
    b = f x.val := by
  rw [val_enc_id hc, ← rc.den_tr _ _ (hrc ▸ x.property), Rx.den_star_ofRanges] at hb
  rw [pred_eq hr hf (lt_u32 x), Bool.eq_iff_iff, hb]
  subst hrc
  exact all_inRanges_iff x rs

/-- A validity predicate at a pair encoding: membership in the translated regex. -/
theorem pred_enc_pair {pc : PairCarrier} {c : Carrier} (hpc : pc.carrier = c)
    (hc : encList c = pc.enc) {p : String} {rs : List (Nat × Nat)} {f : List Nat → Bool}
    (hr : predRanges? p = some rs) (hf : predFn? p = some f) (x : StrOf c) (b : Bool)
    (hb : b = true ↔ Rx.den smtBound (pc.tr (.star (Rx.ofRanges rs))) x.toSmtEnc.val) :
    b = f x.val := by
  rw [val_enc_pair hc, ← pc.den_tr _ _ (hpc ▸ x.property), Rx.den_star_ofRanges] at hb
  rw [pred_eq hr hf (lt_u32 x), Bool.eq_iff_iff, hb]
  subst hpc
  exact all_inRanges_iff x rs

/-- The widening of bytes to UTF-16 units is the identity on the encodings. -/
theorem widenU16_enc (x : StrOf .bytes) :
    StrOf.toSmtEnc x = StrOf.toSmtEnc (StrOf.bytesToUnits x) := by
  apply StrOf.ext
  rw [val_enc_id rfl, val_enc_id rfl, StrOf.val_bytesToUnits]

/-- A restriction outside its precondition gives the empty string. -/
theorem val_castD_of_not {c d : Carrier} {x : StrOf d} (h : c.wf x.val = false) :
    (StrOf.castD c x).val = [] := by
  have h' : x.val.all c.ok = false := h
  simp only [StrOf.castD, StrOf.cast?, StrOf.all_eq, h', Bool.false_eq_true, ↓reduceDIte,
    Option.getD_none, StrOf.val_empty]

/-- The checked restriction of UTF-16 units to bytes, `v`: the string when it is in the bytes'
    range (where `v` is its restriction), and otherwise `o`, read through
    `StringsToSmt.CastU8Off`, when it is in the bytes' range (it is, `v`'s encoding). -/
theorem castU8_enc (x : StrOf .units) (v : StrOf .bytes)
    (hv : Strata.Str.latin1 x.val = true → v = StrOf.unitsToBytes x)
    (o : StrOf .smt) (ho : Strata.Str.latin1 x.val = false → o = StrOf.toSmtEnc v)
    (e : StrOf .smt) (b b' : Bool)
    (hb : b = true ↔ Rx.den smtBound (.star RangeCarrier.bytes.anyElem) x.toSmtEnc.val)
    (hb' : b' = true ↔ Rx.den smtBound (.star RangeCarrier.bytes.anyElem) o.val) :
    (bif b then StrOf.toSmtEnc x else bif b' then o else e) = StrOf.toSmtEnc v := by
  rw [val_enc_id (by rfl), RangeCarrier.den_star_anyElem] at hb
  have key : RangeCarrier.bytes.inRange x.val = Carrier.bytes.wf x.val := rfl
  rw [key] at hb
  cases hbv : b
  · have hn : Carrier.bytes.wf x.val = false := by
      cases h : Carrier.bytes.wf x.val
      · rfl
      · exact absurd (hb.2 h) (by simp [hbv])
    have ho' := ho hn
    subst ho'
    rw [val_enc_id (by rfl), RangeCarrier.den_star_anyElem] at hb'
    have hv' : RangeCarrier.bytes.inRange v.val = true := v.property
    rw [Bool.cond_false, hb'.2 hv', Bool.cond_true]
  · have hl : Carrier.bytes.wf x.val = true := hb.1 hbv
    rw [hv hl]
    apply StrOf.ext
    rw [Bool.cond_true, val_enc_id (by rfl), val_enc_id (by rfl), StrOf.unitsToBytes,
      StrOf.val_castD hl]

end Values


section OpSound

variable {tc : TyConstrInterp} {I J : OpInterp tc}
  {rd : (vt : TyVarVal) → TyDenote tc vt regexTy → List Nat → Prop}

-- One case analysis over every rule of `trOp?` and every carrier, each closed by rewriting.
open LExpr in
/-- **A unary operation of a non-SMT carrier, translated by `trOp?`, means what the operation
    means**, on an argument related to its encoding: the result of the translation is related to
    the result of the operation. -/
theorem trOp1_sound (hI : StrOps I) (hJs : StrOps J) (hJ : IntBoolOps J) (hR : RegexOps J rd)
    (hO : OffOps P I J) {fv' : FreeVarVal CoreLParams tc} {vt : TyVarVal} {Δ' : List LMonoTy}
    {bv' : BVarVal tc vt Δ'} {mt : ExprSourceLoc} {c : Carrier} {op : String} {A R : LMonoTy}
    {x' e' : Expr}
    (hty : opTy c op = some (.arrow A R)) (hop : trOp? P mt c op [x'] = .ok (some e'))
    (vx : TyDenote tc vt A) (vx' : TyDenote tc vt (trMono A))
    (hxT : HasTypeA (T := CoreLParams) Δ' x' (trMono A))
    (hx : ∀ h, LExpr.denote tc J fv' vt bv' x' (trMono A) h = vx') (hrel : EncRel vt A vx vx')
    (h' : HasTypeA (T := CoreLParams) Δ' e' (trMono R)) :
    EncRel vt R ((I (opName c op) ((LMonoTy.arrow A R).substTyVars vt) :
      TyDenote tc vt A → TyDenote tc vt R) vx) (LExpr.denote tc J fv' vt bv' e' (trMono R) h') := by
  unfold trOp? at hop
  split at hop
  all_goals try (simp [pure_ok] at hop; done)
  all_goals try (simp_all only [List.cons.injEq, reduceCtorEq, and_false]; done)
  case' h_23 =>
    split at hop
    all_goals try (have hpa := predAt_of_opTy (by assumption) hty
                   rw [opTy_of_pred (by assumption) hpa] at hty)
    all_goals try (split at hop <;> try (simp [pure_ok] at hop; done))
  case' h_24 =>
    split at hop
    all_goals try (have hpa := predAt_of_opTy (by assumption) hty
                   rw [opTy_of_pred (by assumption) hpa] at hty)
    all_goals try (simp [pure_ok] at hop; done)
  all_goals ((try cases c) <;> simp only [encOf, reduceCtorEq, List.cons.injEq, and_true,
    Enc.pair.injEq, Enc.range.injEq] at * <;> try (subst_vars))
  all_goals (
    simp only [opTy, Option.some.injEq, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq,
      and_true, true_and] at hty
    obtain ⟨rfl, rfl⟩ := hty
    simp only [pure_ok, bind_ok, Option.some.injEq] at hop
    repeat (obtain ⟨_, _, hop⟩ := hop)
    try subst hop
    try (obtain ⟨_, _, rfl⟩ := smtLit_eq ‹smtLit _ _ = _›)
    first
      | rw [encRel_cp] at hrel | rw [encRel_u16] at hrel | rw [encRel_u8] at hrel
      | rw [encRel_u32] at hrel | rw [encRel_int] at hrel
    subst hrel
    first
      | rw [encRel_cp] | rw [encRel_u16] | rw [encRel_u8] | rw [encRel_u32] | rw [encRel_int]
      | rw [encRel_bool]
    revert h'
    dsimp only [trMono_strTy_cp, trMono_strTy_u16, trMono_strTy_u8, trMono_strTy_u32, trMono_int,
      trMono_bool, trMono_string, app, mkApp, strConcatOp_eq, strContainsOp_eq, strPrefixOfOp_eq,
      strSuffixOfOp_eq, strReplaceOp_eq, strLtOp_eq, strLeOp_eq, strLengthOp_eq, strSubstrOp_eq,
      strAtOp_eq, strIndexOfOp_eq, strToCodeOp_eq, strFromCodeOp_eq, strToIntOp_eq,
      strFromIntOp_eq, intDivOp_eq, intMulOp_eq, intAddOp_eq, intSubOp_eq, intModOp_eq,
      intLtOp_eq, intLeOp_eq, boolAndOp_eq, intLit, twice, inBounds]
    intro h'
    dsimp only [trMono_strTy_cp, trMono_strTy_u16, trMono_strTy_u8, trMono_strTy_u32, trMono_int,
      trMono_bool, trMono_string] at hx hxT
    repeat (first
      | rw [denote_op3] | rw [denote_op2] | rw [denote_op1] | rw [denote_op0]
      | rw [denote_int] | rw [denote_smtStr] | rw [denote_eqInt] | rw [denote_ite] | rw [hx])
    all_goals try type_tac
    try dsimp only)
  case h_9.bytes | h_9.units =>
    rw [hJs.smtLen, hI.len]; exact len_enc_id (by rfl) _
  case h_13.bytes | h_13.units =>
    rw [hJs.smtToCode, hI.toCode]; exact toCode_enc_id (by rfl) _
  case h_15.bytes | h_15.units =>
    rw [hJs.smtToInt, hI.toInt]; exact toInt_enc_id (by rfl) _
  case h_16.bytes | h_16.units =>
    rw [hJs.smtFromInt vt vx', hI.fromInt vt _ vx']; exact fromInt_enc_id (by rfl) _
  case h_14.bytes =>
    rw [hJ.and, hJ.le, hJ.lt, hJs.smtFromCode vt vx', hI.fromCode vt _ vx']
    exact fromCode_enc_id (rc := .bytes) (by rfl) (by rfl) _ ‹_› _
  case h_14.units =>
    rw [hJ.and, hJ.le, hJ.lt, hJs.smtFromCode vt vx', hI.fromCode vt _ vx']
    exact fromCode_enc_id (rc := .units) (by rfl) (by rfl) _ ‹_› _
  case h_17.codePoints | h_17.units32 =>
    rw [hJs.smtLen, hJ.div _ _ _ (by decide), hI.len]; exact len_enc_pair (by rfl) _
  case h_21.codePoints =>
    rw [hJs.smtLen, hJs.smtAt, hJs.smtAt, hJs.smtToCode, hJs.smtToCode, hJ.mul, hJ.add, hJ.sub,
      hI.toCode]
    exact toCode_enc_pair (pc := .codePoints) (by rfl) _
  case h_21.units32 =>
    rw [hJs.smtLen, hJs.smtAt, hJs.smtAt, hJs.smtToCode, hJs.smtToCode, hJ.mul, hJ.add, hJ.sub,
      hI.toCode]
    exact toCode_enc_pair (pc := .units32) (by rfl) _
  case h_22.codePoints =>
    rw [hJ.and, hJ.le, hJ.lt, hJ.div vt vx' _ (by decide), hJ.mod vt vx' _ (by decide), hJ.add,
      hJs.smtFromCode vt, hJs.smtFromCode vt, hJs.smtConcat, hI.fromCode vt _ vx']
    exact fromCode_enc_pair (pc := .codePoints) (by rfl) (by rfl) _ ‹_› _
  case h_22.units32 =>
    rw [hJ.and, hJ.le, hJ.lt, hJ.div vt vx' _ (by decide), hJ.mod vt vx' _ (by decide), hJ.add,
      hJs.smtFromCode vt, hJs.smtFromCode vt, hJs.smtConcat, hI.fromCode vt _ vx']
    exact fromCode_enc_pair (pc := .units32) (by rfl) (by rfl) _ ‹_› _
  all_goals try (first
    | exact inRx_typed _ hxT (by assumption)
    | exact inRx_castU8Off_typed hxT (by assumption))
  all_goals first
    | (obtain ⟨f, hf⟩ := predFn_of_predRanges ‹predRanges? _ = some _›
       rw [hI.pred vt _ _ _ f ‹predRanges? _ = some _› hf ‹predAt _ _ = true›]
       first
         | exact pred_enc_id (rc := .bytes) (by rfl) (by rfl) ‹_› hf vx _ (inRx_denote hR
             (simpleRx_rangeTr _ (.star (simpleRx_ofRanges _))) ‹inRx _ _ _ = _› hxT hx h')
         | exact pred_enc_id (rc := .units) (by rfl) (by rfl) ‹_› hf vx _ (inRx_denote hR
             (simpleRx_rangeTr _ (.star (simpleRx_ofRanges _))) ‹inRx _ _ _ = _› hxT hx h')
         | exact pred_enc_pair (pc := .codePoints) (by rfl) (by rfl) ‹_› hf vx _ (inRx_denote hR
             (simpleRx_pairTr _ (.star (simpleRx_ofRanges _))) ‹inRx _ _ _ = _› hxT hx h')
         | exact pred_enc_pair (pc := .units32) (by rfl) (by rfl) ‹_› hf vx _ (inRx_denote hR
             (simpleRx_pairTr _ (.star (simpleRx_ofRanges _))) ‹inRx _ _ _ = _› hxT hx h'))
    | (rw [hI.widenU16 vt vx]; exact widenU16_enc vx)
    | (exact castU8_enc vx _ (hI.castU8 vt vx) _ (hO.castU8Off vt vx) _ _ _
         (inRx_denote hR (.star (.range _ _)) (by assumption) hxT hx _)
         (inRx_denote hR (.star (.range _ _)) (by assumption) (castU8Off_typed hxT)
           (denote_castU8Off hxT hx) _))


-- One case analysis over every rule of `trOp?` and every carrier, each closed by rewriting.
open LExpr in
/-- **A binary operation of a non-SMT carrier, translated by `trOp?`, means what the operation
    means**, on arguments related to their encodings. -/
theorem trOp2_sound (hI : StrOps I) (hJs : StrOps J) (hJ : IntBoolOps J)
    {fv' : FreeVarVal CoreLParams tc} {vt : TyVarVal} {Δ' : List LMonoTy}
    {bv' : BVarVal tc vt Δ'} {mt : ExprSourceLoc} {c : Carrier} {op : String} {A B R : LMonoTy}
    {x' y' e' : Expr}
    (hty : opTy c op = some (.arrow A (.arrow B R))) (hop : trOp? P mt c op [x', y'] = .ok (some e'))
    (vx : TyDenote tc vt A) (vx' : TyDenote tc vt (trMono A))
    (hxT : HasTypeA (T := CoreLParams) Δ' x' (trMono A))
    (hx : ∀ h, LExpr.denote tc J fv' vt bv' x' (trMono A) h = vx') (hrelx : EncRel vt A vx vx')
    (vy : TyDenote tc vt B) (vy' : TyDenote tc vt (trMono B))
    (hyT : HasTypeA (T := CoreLParams) Δ' y' (trMono B))
    (hy : ∀ h, LExpr.denote tc J fv' vt bv' y' (trMono B) h = vy') (hrely : EncRel vt B vy vy')
    (h' : HasTypeA (T := CoreLParams) Δ' e' (trMono R)) :
    EncRel vt R ((I (opName c op) ((LMonoTy.arrow A (.arrow B R)).substTyVars vt) :
      TyDenote tc vt A → TyDenote tc vt B → TyDenote tc vt R) vx vy)
      (LExpr.denote tc J fv' vt bv' e' (trMono R) h') := by
  unfold trOp? at hop
  split at hop
  all_goals try (simp [pure_ok] at hop; done)
  all_goals try (simp_all only [List.cons.injEq, reduceCtorEq, and_false]; done)
  all_goals ((try cases c) <;> simp only [encOf, reduceCtorEq, List.cons.injEq, and_true,
    Enc.pair.injEq, Enc.range.injEq] at * <;> try (subst_vars))
  all_goals try (exact absurd trivial ‹True → False›)
  all_goals try (obtain ⟨rfl, rfl, rfl⟩ := ‹_ = _ ∧ _ = _ ∧ _ = _›)
  all_goals try (obtain ⟨rfl, rfl⟩ := ‹_ = _ ∧ _ = _›)
  all_goals (
    simp only [opTy, Option.some.injEq, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq,
      and_true, true_and] at hty
    obtain ⟨rfl, rfl, rfl⟩ := hty
    simp only [pure_ok, Option.some.injEq] at hop
    repeat (obtain ⟨_, _, hop⟩ := hop)
    try subst hop
    try (obtain ⟨_, _, rfl⟩ := smtLit_eq ‹smtLit _ _ = _›)
    first
      | rw [encRel_cp] at hrelx | rw [encRel_u16] at hrelx | rw [encRel_u8] at hrelx
      | rw [encRel_u32] at hrelx | rw [encRel_int] at hrelx
    subst hrelx
    first
      | rw [encRel_cp] at hrely | rw [encRel_u16] at hrely | rw [encRel_u8] at hrely
      | rw [encRel_u32] at hrely | rw [encRel_int] at hrely
    subst hrely
    first
      | rw [encRel_cp] | rw [encRel_u16] | rw [encRel_u8] | rw [encRel_u32] | rw [encRel_int]
      | rw [encRel_bool]
    revert h'
    dsimp only [trMono_strTy_cp, trMono_strTy_u16, trMono_strTy_u8, trMono_strTy_u32, trMono_int,
      trMono_bool, trMono_string, app, mkApp, strConcatOp_eq, strContainsOp_eq, strPrefixOfOp_eq,
      strSuffixOfOp_eq, strReplaceOp_eq, strLtOp_eq, strLeOp_eq, strLengthOp_eq, strSubstrOp_eq,
      strAtOp_eq, strIndexOfOp_eq, strToCodeOp_eq, strFromCodeOp_eq, strToIntOp_eq,
      strFromIntOp_eq, intDivOp_eq, intMulOp_eq, intAddOp_eq, intSubOp_eq, intModOp_eq,
      intLtOp_eq, intLeOp_eq, boolAndOp_eq, intLit, twice, inBounds]
    intro h'
    dsimp only [trMono_strTy_cp, trMono_strTy_u16, trMono_strTy_u8, trMono_strTy_u32, trMono_int,
      trMono_bool, trMono_string] at hx hy hxT hyT
    repeat (first
      | rw [denote_op3] | rw [denote_op2] | rw [denote_op1] | rw [denote_op0]
      | rw [denote_int] | rw [denote_smtStr] | rw [denote_eqInt] | rw [denote_ite] | rw [hx] | rw [hy])
    all_goals try type_tac
    try dsimp only)
  case h_2.bytes | h_2.units =>
    rw [hJs.smtConcat, hI.concat]; exact enc_concat_val (.inl (by rfl)) _ _
  case h_2.codePoints =>
    rw [hJs.smtConcat, hI.concat]; exact enc_concat_val (.inr ⟨.codePoints, by rfl⟩) _ _
  case h_2.units32 =>
    rw [hJs.smtConcat, hI.concat]; exact enc_concat_val (.inr ⟨.units32, by rfl⟩) _ _
  case h_3.bytes | h_3.units =>
    rw [hJs.smtContains, hI.contains]; exact contains_enc_val (.inl (by rfl)) _ _
  case h_3.codePoints =>
    rw [hJs.smtContains, hI.contains]
    exact contains_enc_val (.inr ⟨.codePoints, by rfl, by rfl⟩) _ _
  case h_3.units32 =>
    rw [hJs.smtContains, hI.contains]
    exact contains_enc_val (.inr ⟨.units32, by rfl, by rfl⟩) _ _
  case h_4.bytes | h_4.units =>
    rw [hJs.smtPrefixOf, hI.prefixOf]; exact prefixOf_enc_val (.inl (by rfl)) _ _
  case h_4.codePoints =>
    rw [hJs.smtPrefixOf, hI.prefixOf]; exact prefixOf_enc_val (.inr ⟨.codePoints, by rfl⟩) _ _
  case h_4.units32 =>
    rw [hJs.smtPrefixOf, hI.prefixOf]; exact prefixOf_enc_val (.inr ⟨.units32, by rfl⟩) _ _
  case h_5.bytes | h_5.units =>
    rw [hJs.smtSuffixOf, hI.suffixOf]; exact suffixOf_enc_val (.inl (by rfl)) _ _
  case h_5.codePoints =>
    rw [hJs.smtSuffixOf, hI.suffixOf]; exact suffixOf_enc_val (.inr ⟨.codePoints, by rfl⟩) _ _
  case h_5.units32 =>
    rw [hJs.smtSuffixOf, hI.suffixOf]; exact suffixOf_enc_val (.inr ⟨.units32, by rfl⟩) _ _
  case h_7.bytes | h_7.units =>
    rw [hJs.smtLt, hI.lt]; exact lt_enc_val (.inl (by rfl)) _ _
  case h_7.codePoints =>
    rw [hJs.smtLt, hI.lt]; exact lt_enc_val (.inr ⟨.codePoints, by rfl⟩) _ _
  case h_7.units32 =>
    rw [hJs.smtLt, hI.lt]; exact lt_enc_val (.inr ⟨.units32, by rfl⟩) _ _
  case h_8.bytes | h_8.units =>
    rw [hJs.smtLe, hI.le]; exact le_enc_val (.inl (by rfl)) _ _
  case h_8.codePoints =>
    rw [hJs.smtLe, hI.le]; exact le_enc_val (.inr ⟨.codePoints, by rfl⟩) _ _
  case h_8.units32 =>
    rw [hJs.smtLe, hI.le]; exact le_enc_val (.inr ⟨.units32, by rfl⟩) _ _
  case h_11.bytes | h_11.units =>
    rw [hJs.smtAt vt _ vy', hI.charAt vt _ vx vy']; exact charAt_enc_id (by rfl) _ _
  case h_19.codePoints | h_19.units32 =>
    rw [hJ.mul, hJs.smtSubstr, hI.charAt vt _ vx vy']; exact charAt_enc_pair (by rfl) _ _

-- One case analysis over every rule of `trOp?` and every carrier, each closed by rewriting.
open LExpr in
/-- **A ternary operation of a non-SMT carrier, translated by `trOp?`, means what the operation
    means**, on arguments related to their encodings. -/
theorem trOp3_sound (hI : StrOps I) (hJs : StrOps J) (hJ : IntBoolOps J)
    {fv' : FreeVarVal CoreLParams tc} {vt : TyVarVal} {Δ' : List LMonoTy}
    {bv' : BVarVal tc vt Δ'} {mt : ExprSourceLoc} {c : Carrier} {op : String} {A B C R : LMonoTy}
    {x' y' z' e' : Expr}
    (hty : opTy c op = some (.arrow A (.arrow B (.arrow C R))))
    (hop : trOp? P mt c op [x', y', z'] = .ok (some e'))
    (vx : TyDenote tc vt A) (vx' : TyDenote tc vt (trMono A))
    (hxT : HasTypeA (T := CoreLParams) Δ' x' (trMono A))
    (hx : ∀ h, LExpr.denote tc J fv' vt bv' x' (trMono A) h = vx') (hrelx : EncRel vt A vx vx')
    (vy : TyDenote tc vt B) (vy' : TyDenote tc vt (trMono B))
    (hyT : HasTypeA (T := CoreLParams) Δ' y' (trMono B))
    (hy : ∀ h, LExpr.denote tc J fv' vt bv' y' (trMono B) h = vy') (hrely : EncRel vt B vy vy')
    (vz : TyDenote tc vt C) (vz' : TyDenote tc vt (trMono C))
    (hzT : HasTypeA (T := CoreLParams) Δ' z' (trMono C))
    (hz : ∀ h, LExpr.denote tc J fv' vt bv' z' (trMono C) h = vz') (hrelz : EncRel vt C vz vz')
    (h' : HasTypeA (T := CoreLParams) Δ' e' (trMono R)) :
    EncRel vt R ((I (opName c op) ((LMonoTy.arrow A (.arrow B (.arrow C R))).substTyVars vt) :
      TyDenote tc vt A → TyDenote tc vt B → TyDenote tc vt C → TyDenote tc vt R) vx vy vz)
      (LExpr.denote tc J fv' vt bv' e' (trMono R) h') := by
  unfold trOp? at hop
  split at hop
  all_goals try (simp [pure_ok] at hop; done)
  all_goals try (simp_all only [List.cons.injEq, reduceCtorEq, and_false]; done)
  all_goals ((try cases c) <;> simp only [encOf, reduceCtorEq, List.cons.injEq, and_true,
    Enc.pair.injEq, Enc.range.injEq] at * <;> try (subst_vars))
  all_goals try (exact absurd trivial ‹True → False›)
  all_goals try (obtain ⟨rfl, rfl, rfl⟩ := ‹_ = _ ∧ _ = _ ∧ _ = _›)
  all_goals try (obtain ⟨rfl, rfl⟩ := ‹_ = _ ∧ _ = _›)
  all_goals (
    simp only [opTy, Option.some.injEq, LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq,
      and_true, true_and] at hty
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hty
    simp only [pure_ok, Option.some.injEq] at hop
    repeat (obtain ⟨_, _, hop⟩ := hop)
    try subst hop
    try (obtain ⟨_, _, rfl⟩ := smtLit_eq ‹smtLit _ _ = _›)
    first
      | rw [encRel_cp] at hrelx | rw [encRel_u16] at hrelx | rw [encRel_u8] at hrelx
      | rw [encRel_u32] at hrelx | rw [encRel_int] at hrelx
    subst hrelx
    first
      | rw [encRel_cp] at hrely | rw [encRel_u16] at hrely | rw [encRel_u8] at hrely
      | rw [encRel_u32] at hrely | rw [encRel_int] at hrely
    subst hrely
    first
      | rw [encRel_cp] at hrelz | rw [encRel_u16] at hrelz | rw [encRel_u8] at hrelz
      | rw [encRel_u32] at hrelz | rw [encRel_int] at hrelz
    subst hrelz
    first
      | rw [encRel_cp] | rw [encRel_u16] | rw [encRel_u8] | rw [encRel_u32] | rw [encRel_int]
      | rw [encRel_bool]
    revert h'
    dsimp only [trMono_strTy_cp, trMono_strTy_u16, trMono_strTy_u8, trMono_strTy_u32, trMono_int,
      trMono_bool, trMono_string, app, mkApp, strConcatOp_eq, strContainsOp_eq, strPrefixOfOp_eq,
      strSuffixOfOp_eq, strReplaceOp_eq, strLtOp_eq, strLeOp_eq, strLengthOp_eq, strSubstrOp_eq,
      strAtOp_eq, strIndexOfOp_eq, strToCodeOp_eq, strFromCodeOp_eq, strToIntOp_eq,
      strFromIntOp_eq, intDivOp_eq, intMulOp_eq, intAddOp_eq, intSubOp_eq, intModOp_eq,
      intLtOp_eq, intLeOp_eq, boolAndOp_eq, intLit, twice, inBounds]
    intro h'
    dsimp only [trMono_strTy_cp, trMono_strTy_u16, trMono_strTy_u8, trMono_strTy_u32, trMono_int,
      trMono_bool, trMono_string] at hx hy hz hxT hyT hzT
    repeat (first
      | rw [denote_op3] | rw [denote_op2] | rw [denote_op1] | rw [denote_op0]
      | rw [denote_int] | rw [denote_smtStr] | rw [denote_eqInt] | rw [denote_ite] | rw [hx] | rw [hy] | rw [hz])
    all_goals try type_tac
    try dsimp only)
  case h_6.bytes | h_6.units =>
    rw [hJs.smtReplace, hI.replace]; exact replace_enc_val (.inl (by rfl)) _ _ _
  case h_6.codePoints =>
    rw [hJs.smtReplace, hI.replace]
    exact replace_enc_val (.inr ⟨.codePoints, by rfl, by rfl⟩) _ _ _
  case h_6.units32 =>
    rw [hJs.smtReplace, hI.replace]
    exact replace_enc_val (.inr ⟨.units32, by rfl, by rfl⟩) _ _ _
  case h_10.bytes | h_10.units =>
    rw [hJs.smtSubstr vt _ vy' vz', hI.substr vt _ vx vy' vz']; exact substr_enc_id (by rfl) _ _ _
  case h_12.bytes | h_12.units =>
    rw [hJs.smtIndexOf vt _ _ vz', hI.indexOf vt _ vx vy vz']; exact indexOf_enc_id (by rfl) _ _ _
  case h_18.codePoints | h_18.units32 =>
    rw [hJ.mul, hJs.smtSubstr, hI.substr vt _ vx vy' vz']
    exact substr_enc_pair (by rfl) _ _ _
  case h_20.codePoints =>
    rw [hJ.mul, hJs.smtIndexOf, hJ.lt, hJ.div _ _ _ (by decide), hI.indexOf vt _ vx vy vz']
    exact indexOf_enc_pair (pc := .codePoints) (by rfl) (by rfl) _ _ _
  case h_20.units32 =>
    rw [hJ.mul, hJs.smtIndexOf, hJ.lt, hJ.div _ _ _ (by decide), hI.indexOf vt _ vx vy vz']
    exact indexOf_enc_pair (pc := .units32) (by rfl) (by rfl) _ _ _

end OpSound

/-! ### Range constraints and quantifiers -/

section Constraint

variable {tc : TyConstrInterp} {J : OpInterp tc}
  {rd : (vt : TyVarVal) → TyDenote tc vt regexTy → List Nat → Prop}
  {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal} {Δ : List LMonoTy} {bv : BVarVal tc vt Δ}

/-- An identity encoding's carrier. -/
theorem encOf_range {c : Carrier} {rc : RangeCarrier} (h : encOf c = .range rc) :
    rc.carrier = c ∧ encList c = id := by
  cases c <;> simp only [encOf, reduceCtorEq, Enc.range.injEq] at h <;> subst h <;>
    exact ⟨rfl, rfl⟩

/-- A pair encoding's carrier. -/
theorem encOf_pair {c : Carrier} {pc : PairCarrier} (h : encOf c = .pair pc) :
    pc.carrier = c ∧ encList c = pc.enc := by
  cases c <;> simp only [encOf, reduceCtorEq, Enc.pair.injEq] at h <;> subst h <;>
    exact ⟨rfl, rfl⟩

/-- The SMT-LIB strings in an identity encoding's range are the encodings. -/
theorem image_range {c : Carrier} {rc : RangeCarrier} (hrc : rc.carrier = c)
    (hc : encList c = id) (s : StrOf .smt) :
    rc.inRange s.val = true ↔ ∃ v : StrOf c, s = v.toSmtEnc := by
  rw [rc.inRange_iff]
  constructor
  · rintro ⟨l, hl, he⟩
    refine ⟨StrOf.mk l (hrc ▸ hl), StrOf.ext ?_⟩
    rw [val_enc_id hc, StrOf.val_mk, he]
  · rintro ⟨v, rfl⟩
    exact ⟨v.val, hrc ▸ v.property, val_enc_id hc v⟩

/-- The SMT-LIB strings that are sequences of pairs are the encodings. -/
theorem image_pair {c : Carrier} {pc : PairCarrier} (hpc : pc.carrier = c)
    (hc : encList c = pc.enc) (s : StrOf .smt) :
    pc.pairs s.val = true ↔ ∃ v : StrOf c, s = v.toSmtEnc := by
  rw [pc.pairs_iff]
  constructor
  · rintro ⟨l, hl, he⟩
    refine ⟨StrOf.mk l (hpc ▸ hl), StrOf.ext ?_⟩
    rw [val_enc_pair hc, StrOf.val_mk, he]
  · rintro ⟨v, rfl⟩
    exact ⟨v.val, hpc ▸ v.property, val_enc_pair hc v⟩

open LExpr in
/-- **The range constraint holds exactly on the encodings**: the constraint `constraint?` builds
    for a carrier, on an SMT-LIB string, denotes `true` exactly when the string is the encoding
    of a string of the carrier (`RangeCarrier.inRange_iff`, `PairCarrier.pairs_iff`). -/
theorem constraint_denote (hJs : StrOps J) (hJ : IntBoolOps J) (hR : RegexOps J rd)
    {m : ExprSourceLoc} {c : Carrier} {x cst : Expr} (hcst : constraint? m c x = .ok (some cst))
    (hxT : HasTypeA (T := CoreLParams) Δ x .string) {s : StrOf .smt}
    (hx : ∀ h, LExpr.denote tc J fv vt bv x .string h = s)
    (h : HasTypeA (T := CoreLParams) Δ cst .bool) :
    LExpr.denote tc J fv vt bv cst .bool h = true ↔ ∃ v : StrOf c, s = v.toSmtEnc := by
  unfold constraint? at hcst
  split at hcst
  · cases hcst
  · rename_i rc henc
    obtain ⟨hrc, hc⟩ := encOf_range henc
    simp only [bind_ok, pure_ok, Option.some.injEq] at hcst
    obtain ⟨a, ha, rfl⟩ := hcst
    rw [inRx_denote hR (show SimpleRx (.star rc.anyElem) from .star (.range _ _)) ha hxT hx h,
      rc.den_star_anyElem]
    exact image_range hrc hc s
  · rename_i pc henc
    obtain ⟨hpc, hc⟩ := encOf_pair henc
    simp only [bind_ok, pure_ok, Option.some.injEq] at hcst
    obtain ⟨a, ha, rfl⟩ := hcst
    have haT := inRx_typed Δ hxT ha
    revert h
    dsimp only [app, mkApp, boolAndOp_eq, intModOp_eq, strLengthOp_eq, intLit]
    intro h
    repeat (first
      | rw [denote_op2] | rw [denote_op1] | rw [denote_int] | rw [denote_eqInt] | rw [hx])
    all_goals try type_tac
    dsimp only
    rw [hJ.and, hJs.smtLen, hJ.mod _ _ _ (by decide)]
    have hin := inRx_denote hR (show SimpleRx (.star pc.pairRx) from .star (.cat (.range _ _)
      (.range _ _))) ha hxT hx haT
    obtain ⟨b, hbe⟩ : ∃ b : Bool, LExpr.denote tc J fv vt bv a .bool haT = b := ⟨_, rfl⟩
    rw [hbe] at hin
    rw [hbe]
    change (b && decide (StrOf.len s % 2 = 0)) = true ↔ _
    have hin' : b = true ↔ Rx.den smtBound (.star pc.pairRx) s.val := hin
    rw [Bool.and_eq_true, hin', decide_eq_true_iff, pc.den_star_pairRx, ← image_pair hpc hc s]
    constructor
    · exact fun h => h.1
    · intro hp
      refine ⟨hp, ?_⟩
      rw [StrOf.len_eq, Strata.Str.len]
      have := pc.pairs_even hp
      omega

end Constraint


/-! ## The expression translation preserves meaning -/

section Main

variable {tc : TyConstrInterp}

/-- **Related bound-variable valuations**: each source value is related to the encoded one. -/
@[expose] def BRel (vt : TyVarVal) :
    (Δ : List LMonoTy) → BVarVal tc vt Δ → BVarVal tc vt (Δ.map trMono) → Prop
  | [], _, _ => True
  | t :: Δ, .cons x xs, .cons y ys => EncRel vt t x y ∧ BRel vt Δ xs ys

/-- Related valuations give related values to each bound variable. -/
theorem brel_get (vt : TyVarVal) : ∀ {Δ : List LMonoTy} {bv : BVarVal tc vt Δ}
    {bv' : BVarVal tc vt (Δ.map trMono)}, BRel vt Δ bv bv' → ∀ {i : Nat} {τ : LMonoTy}
    (h1 : Δ[i]? = some τ) (h2 : (Δ.map trMono)[i]? = some (trMono τ)),
    EncRel vt τ (bv.get i h1) (bv'.get i h2)
  | [], _, _, _, _, _, h1, _ => by simp at h1
  | t :: Δ, .cons x xs, .cons y ys, hb, 0, τ, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
    subst h1
    exact hb.1
  | t :: Δ, .cons x xs, .cons y ys, hb, i + 1, τ, h1, h2 => by
    exact brel_get vt hb.2 (i := i) h1 h2

variable {opI : OpInterp tc} {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal} {Δ : List LMonoTy}
  {bv : BVarVal tc vt Δ}

/-- A free variable denotes its value. -/
theorem denote_fvar0 {m : ExprSourceLoc} {x : CoreIdent} {A : LMonoTy}
    (h : LExpr.HasTypeA (T := CoreLParams) Δ (.read m x (some A) : Expr) A) :
    LExpr.denote tc opI fv vt bv (.read m x (some A) : Expr) A h = fv x (A.substTyVars vt) := by
  rw [denote_fvar]

/-- A constant denotes its value, up to the type of its denotation. -/
theorem denote_const_heq {m : ExprSourceLoc} {c : LConst} {τ : LMonoTy}
    (h : LExpr.HasTypeA (T := CoreLParams) Δ (.const m c : Expr) τ) :
    HEq (LExpr.denote tc opI fv vt bv (.const m c : Expr) τ h) (denoteConst tc opI vt c) := by
  rw [denote_const]; exact eqRec_heq _ _

/-- A universal quantifier denotes `true` exactly when its body does for every value. -/
theorem denote_all_iff {m : ExprSourceLoc} {n : String} {qty : LMonoTy}
    {tr body : Expr} (hb : LExpr.HasTypeA (T := CoreLParams) (qty :: Δ) body .bool)
    (h : LExpr.HasTypeA (T := CoreLParams) Δ (.quant m .all n (some qty) tr body : Expr) .bool) :
    (LExpr.denote tc opI fv vt bv (.quant m .all n (some qty) tr body : Expr) .bool h = true) ↔
      ∀ x, LExpr.denote tc opI fv vt (.cons x bv) body .bool hb = true := by
  constructor
  · intro ht x
    cases hv : (LExpr.denote tc opI fv vt (.cons x bv) body .bool hb : Bool) with
    | true => rfl
    | false => rw [denote_quant_all_false bv hb h x hv] at ht; exact absurd ht Bool.false_ne_true
  · intro hall; exact denote_quant_all_true bv hb h hall

/-- An existential quantifier denotes `true` exactly when its body does for some value. -/
theorem denote_exist_iff {m : ExprSourceLoc} {n : String} {qty : LMonoTy}
    {tr body : Expr} (hb : LExpr.HasTypeA (T := CoreLParams) (qty :: Δ) body .bool)
    (h : LExpr.HasTypeA (T := CoreLParams) Δ (.quant m .exist n (some qty) tr body : Expr) .bool) :
    (LExpr.denote tc opI fv vt bv (.quant m .exist n (some qty) tr body : Expr) .bool h = true) ↔
      ∃ x, LExpr.denote tc opI fv vt (.cons x bv) body .bool hb = true := by
  constructor
  · intro ht
    refine Classical.byContradiction fun hx => ?_
    rw [denote_quant_exist_false bv hb h (fun x => Bool.eq_false_iff.mpr fun e => hx ⟨x, e⟩)]
      at ht
    exact Bool.false_ne_true ht
  · rintro ⟨x, hx⟩; exact denote_quant_exist_true bv hb h x hx

/-- **A quantifier over a carrier, encoded**: with the range constraint `C` holding exactly on
    the encodings, a premise under `forall` and a conjunct under `exists` make the encoded
    quantifier range over the encodings of the source values. -/
theorem quant_enc_core {α β : Type} (enc : α → β) (C : β → Bool)
    (hC : ∀ y, C y = true ↔ ∃ v, y = enc v) (P : α → Bool) (Q : β → Bool)
    (hPQ : ∀ x, Q (enc x) = P x) :
    ((∀ x, P x = true) ↔ (∀ y, (!C y || Q y) = true)) ∧
      ((∃ x, P x = true) ↔ ∃ y, (C y && Q y) = true) := by
  constructor
  · constructor
    · intro hP y
      cases hc : C y
      · rfl
      · obtain ⟨v, rfl⟩ := (hC y).1 hc
        simp [hPQ, hP v]
    · intro hQ x
      have := hQ (enc x)
      have hc : C (enc x) = true := (hC _).2 ⟨x, rfl⟩
      simpa [hc, hPQ] using this
  · constructor
    · rintro ⟨x, hx⟩
      exact ⟨enc x, by simp [(hC _).2 ⟨x, rfl⟩, hPQ, hx]⟩
    · rintro ⟨y, hy⟩
      rw [Bool.and_eq_true] at hy
      obtain ⟨v, rfl⟩ := (hC y).1 hy.1
      exact ⟨v, by rw [← hPQ]; exact hy.2⟩

/-- **A quantifier over a type without non-SMT strings** is unchanged: related values are the
    same value. -/
theorem quant_free_core {α β : Type} (hT : α = β) (R : α → β → Prop)
    (hR : ∀ x y, R x y ↔ HEq x y) (P : α → Bool) (Q : β → Bool)
    (hPQ : ∀ x y, R x y → P x = Q y) :
    ((∀ x, P x = true) ↔ (∀ y, Q y = true)) ∧ ((∃ x, P x = true) ↔ ∃ y, Q y = true) := by
  subst hT
  have e : P = Q := funext fun x => hPQ x x ((hR x x).2 HEq.rfl)
  subst e
  exact ⟨Iff.rfl, Iff.rfl⟩

end Main


section Theorem

variable {tc : TyConstrInterp} {I J : OpInterp tc}
  {rd : (vt : TyVarVal) → TyDenote tc vt regexTy → List Nat → Prop}

/-- **The operators the phase keeps are interpreted on the encodings**: every operator that is
    not an operation of a non-SMT carrier (nor a comparison the phase abstracts, `cmpUnsafe`) means, under the target interpretation `J` at the translated type, the
    encoding of what it means under the source interpretation `I`, at every annotation `trTy`
    accepts that is an instance of its factory signature (`FactoryInst`).
    For an operator whose type holds no non-SMT string this says that `I` and `J` agree on it
    (`encRel_iff_heq`); for a function over non-SMT strings it is the encoded interpretation
    (`enc ∘ f ∘ dec` on the image). -/
@[expose] def OpsEncoded (F : Lambda.Factory CoreLParams)
    (I J : OpInterp tc) (vt : TyVarVal) : Prop :=
  ∀ (name : String) (ty : LMonoTy), isNonSmtStrOpName name = false →
    cmpUnsafe name (some ty) = false →
    seqSite? name (some ty) = none → triggerOpNames.contains name = false →
    (∃ t', trTy ty = .ok t') → FactoryInst F name ty →
    EncRel vt ty (I name (ty.substTyVars vt))
      (J (canonOp ⟨name, ()⟩ (some ty)).name ((trMono ty).substTyVars vt))

/-- The bound of a partial `Sequence` operation's index or count `i` against a length `n`. -/
@[expose] def seqBoundOk : SeqBound → Int → Int → Prop
  | .index, i, n => i < n
  | .count, i, n => i ≤ n

/-- **The parts of the guard of a partial `Sequence` operation at a carrier site are interpreted
    on the encodings**: in range, the operation itself (the range read through `J`'s length at the translated type,
    `seqLengthName`), and out of range its fallback (`seqOffName`), which means the encoding of the
    operation at every argument. -/
structure SeqSiteParts (P : String) (F : Lambda.Factory CoreLParams) (I J : OpInterp tc)
    (vt : TyVarVal) : Prop where
  inRange : ∀ (name : String) (a r : LMonoTy) base b,
    seqSite? name (some (.arrow (.tcons "Sequence" [a]) (.arrow .int r))) = some (base, b, a) →
    FactoryInst F name (.arrow (.tcons "Sequence" [a]) (.arrow .int r)) →
    (∃ t', trTy (.arrow (.tcons "Sequence" [a]) (.arrow .int r)) = .ok t') →
    ∀ (s : TyDenote tc vt (.tcons "Sequence" [a]))
      (s' : TyDenote tc vt (.tcons "Sequence" [trMono a])),
      EncRel vt (.tcons "Sequence" [a]) s s' → ∀ i : Int, 0 ≤ i →
      seqBoundOk b i ((J (seqLengthName name (trMono a))
        ((LMonoTy.arrow (.tcons "Sequence" [trMono a]) .int).substTyVars vt) :
          TyDenote tc vt (.tcons "Sequence" [trMono a]) → Int) s') →
      EncRel vt r
        ((I name ((LMonoTy.arrow (.tcons "Sequence" [a]) (.arrow .int r)).substTyVars vt) :
          TyDenote tc vt (.tcons "Sequence" [a]) → Int → TyDenote tc vt r) s i)
        ((J (canonOp ⟨name, ()⟩ (some (.arrow (.tcons "Sequence" [a]) (.arrow .int r)))).name
          ((trMono (.arrow (.tcons "Sequence" [a]) (.arrow .int r))).substTyVars vt) :
          TyDenote tc vt (.tcons "Sequence" [trMono a]) → Int → TyDenote tc vt (trMono r)) s' i)
  off : ∀ (name : String) (a r : LMonoTy) base b,
    seqSite? name (some (.arrow (.tcons "Sequence" [a]) (.arrow .int r))) = some (base, b, a) →
    FactoryInst F name (.arrow (.tcons "Sequence" [a]) (.arrow .int r)) →
    (∃ t', trTy (.arrow (.tcons "Sequence" [a]) (.arrow .int r)) = .ok t') →
    encShaped (.arrow (.tcons "Sequence" [a]) (.arrow .int r)) = true →
    EncRel vt (.arrow (.tcons "Sequence" [a]) (.arrow .int r))
      (I name ((LMonoTy.arrow (.tcons "Sequence" [a]) (.arrow .int r)).substTyVars vt))
      (J (seqOffName P name a)
        ((trMono (.arrow (.tcons "Sequence" [a]) (.arrow .int r))).substTyVars vt))

/-- The names `SeqSiteParts` reads the target interpretation at: the partial `Sequence` operations
    at carrier sites, the lengths their range conditions read, and their fallbacks. -/
@[expose] def SeqSiteName (P : String) (n : String) : Prop :=
  (∃ name ty, (seqSite? name ty).isSome ∧
    (n = (canonOp ⟨name, ()⟩ ty).name ∨ ∃ a, n = seqLengthName name a)) ∨
    ∃ name a, n = seqOffName P name a

/-- `SeqSiteParts` holds of a target interpretation agreeing at the names it reads
    (`SeqSiteName`). -/
theorem SeqSiteParts.congr {F : Lambda.Factory CoreLParams} {I K K' : OpInterp tc} {vt : TyVarVal}
    (h : SeqSiteParts P F I K vt) (hag : ∀ n, SeqSiteName P n → K' n = K n) :
    SeqSiteParts P F I K' vt where
  inRange name a r base b hs hinst hT s s' hss i h0 hb := by
    have hsite : (seqSite? name (some (.arrow (.tcons "Sequence" [a]) (.arrow .int r)))).isSome :=
      by rw [hs]; rfl
    rw [hag _ (.inl ⟨_, _, hsite, .inl rfl⟩)]
    rw [hag (seqLengthName name (trMono a)) (.inl ⟨_, _, hsite, .inr ⟨_, rfl⟩⟩)] at hb
    exact h.inRange name a r base b hs hinst hT s s' hss i h0 hb
  off name a r base b hs hinst hT := by
    rw [hag (seqOffName P name a) (.inr ⟨_, _, rfl⟩)]
    exact h.off name a r base b hs hinst hT

/-- **The partial `Sequence` operations at carrier sites are interpreted on the encodings**: the
    guard the phase writes each site through (`seqGuardName`) means, under `J` at the translated
    type, the encoding of what the operation means under `I`, as a function of all its arguments.
    `SeqSiteOps.of_parts` gives it from the guard's body (`seqGuardFunc`). -/
@[expose] def SeqSiteOps (P : String) (F : Lambda.Factory CoreLParams) (I J : OpInterp tc)
    (vt : TyVarVal) : Prop :=
  ∀ (name : String) (a r : LMonoTy) base b,
    seqSite? name (some (.arrow (.tcons "Sequence" [a]) (.arrow .int r))) = some (base, b, a) →
    FactoryInst F name (.arrow (.tcons "Sequence" [a]) (.arrow .int r)) →
    (∃ t', trTy (.arrow (.tcons "Sequence" [a]) (.arrow .int r)) = .ok t') →
    encShaped (.arrow (.tcons "Sequence" [a]) (.arrow .int r)) = true →
    EncRel vt (.arrow (.tcons "Sequence" [a]) (.arrow .int r))
      (I name ((LMonoTy.arrow (.tcons "Sequence" [a]) (.arrow .int r)).substTyVars vt))
      (J (seqGuardName P name a)
        ((trMono (.arrow (.tcons "Sequence" [a]) (.arrow .int r))).substTyVars vt))

/-- `SeqSiteOps` holds of a target interpretation agreeing at the guards. -/
theorem SeqSiteOps.congr {F : Lambda.Factory CoreLParams} {I K K' : OpInterp tc} {vt : TyVarVal}
    (h : SeqSiteOps P F I K vt) (hag : ∀ name a, K' (seqGuardName P name a) = K (seqGuardName P name a)) :
    SeqSiteOps P F I K' vt := by
  intro name a r base b hs hinst hT hsh
  rw [hag]
  exact h name a r base b hs hinst hT hsh

open Classical in
/-- **The guard read through its body**: at the guard of a site, `J` is `if inRange then op'
    else d`, the operation named for the target in range and its fallback off it, as the guard's
    body says (`seqGuardFunc`). -/
@[expose] def GuardsByBody (P : String) (F : Lambda.Factory CoreLParams) (J : OpInterp tc)
    (vt : TyVarVal) : Prop :=
  ∀ (name : String) (a r : LMonoTy) base b,
    seqSite? name (some (.arrow (.tcons "Sequence" [a]) (.arrow .int r))) = some (base, b, a) →
    FactoryInst F name (.arrow (.tcons "Sequence" [a]) (.arrow .int r)) →
    ∀ (s' : TyDenote tc vt (.tcons "Sequence" [trMono a])) (i : Int),
      ((J (seqGuardName P name a)
        ((trMono (.arrow (.tcons "Sequence" [a]) (.arrow .int r))).substTyVars vt) :
          TyDenote tc vt (.tcons "Sequence" [trMono a]) → Int → TyDenote tc vt (trMono r)) s' i) =
      if 0 ≤ i ∧ seqBoundOk b i ((J (seqLengthName name (trMono a))
          ((LMonoTy.arrow (.tcons "Sequence" [trMono a]) .int).substTyVars vt) :
            TyDenote tc vt (.tcons "Sequence" [trMono a]) → Int) s')
      then (J (canonOp ⟨name, ()⟩ (some (.arrow (.tcons "Sequence" [a]) (.arrow .int r)))).name
          ((trMono (.arrow (.tcons "Sequence" [a]) (.arrow .int r))).substTyVars vt) :
          TyDenote tc vt (.tcons "Sequence" [trMono a]) → Int → TyDenote tc vt (trMono r)) s' i
      else (J (seqOffName P name a)
          ((trMono (.arrow (.tcons "Sequence" [a]) (.arrow .int r))).substTyVars vt) :
          TyDenote tc vt (.tcons "Sequence" [trMono a]) → Int → TyDenote tc vt (trMono r)) s' i

open Classical in
/-- **`SeqSiteOps` from the guard's body and its parts**: in range the guard is the operation, off
    it the fallback, each related to the source operation by `SeqSiteParts`. -/
theorem SeqSiteOps.of_parts {F : Lambda.Factory CoreLParams} {I J : OpInterp tc} {vt : TyVarVal}
    (hp : SeqSiteParts P F I J vt) (hg : GuardsByBody P F J vt) : SeqSiteOps P F I J vt := by
  intro name a r base b hs hinst hT hsh
  show ∀ s s', EncRel vt (.tcons "Sequence" [a]) s s' → ∀ i i', EncRel vt .int i i' → _
  intro s s' hss i i' hii
  have hi : i' = i := (eq_of_heq ((encRel_iff_heq vt .int rfl _ _).1 hii)).symm
  subst hi
  rw [hg name a r base b hs hinst s' i']
  split
  · rename_i h
    exact hp.inRange name a r base b hs hinst hT s s' hss i' h.1 h.2
  · exact hp.off name a r base b hs hinst hT hsh s s' hss i' i' hii

open LExpr in
/-- **The range condition of a partial `Sequence` operation** holds when the index or count is
    nonnegative and within the bound of the length `J` gives the sequence. -/
theorem denote_seqInRange (hJ : IntBoolOps J) {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal}
    {Δ : List LMonoTy} {bv : BVarVal tc vt Δ} (m : ExprSourceLoc) (name : String) (b : SeqBound)
    (a : LMonoTy) {s i : Expr} (hs : HasTypeA (T := CoreLParams) Δ s (.tcons "Sequence" [a]))
    (hi : HasTypeA (T := CoreLParams) Δ i .int)
    (h : HasTypeA (T := CoreLParams) Δ (seqInRange m name b a s i) .bool) :
    (LExpr.denote tc J fv vt bv (seqInRange m name b a s i) .bool h : Bool) = true ↔
      (0 : Int) ≤ (LExpr.denote tc J fv vt bv i .int hi : Int) ∧
      seqBoundOk b (LExpr.denote tc J fv vt bv i .int hi : Int)
        ((J (seqLengthName name a)
          ((LMonoTy.arrow (.tcons "Sequence" [a]) .int).substTyVars vt) :
          TyDenote tc vt (.tcons "Sequence" [a]) → Int) (LExpr.denote tc J fv vt bv s _ hs)) := by
  have hlen : HasTypeA (T := CoreLParams) Δ (.app m (.op m ⟨seqLengthName name a, ()⟩
      (some (LMonoTy.arrow (.tcons "Sequence" [a]) .int))) s) .int := .app .op hs
  have h0 : HasTypeA (T := CoreLParams) Δ (.const m (.intConst 0) : Expr) .int := .const rfl
  cases b <;>
  · simp only [seqInRange, app, LExpr.mkApp, boolAndOp_eq, intLeOp_eq, intLtOp_eq, intLit] at h ⊢
    rw [denote_op2 (.app (.app .op h0) hi) (.app (.app .op hi) hlen) h,
      denote_op2 h0 hi (.app (.app .op h0) hi), denote_op2 hi hlen (.app (.app .op hi) hlen),
      denote_op1 hs hlen, denote_int, hJ.and, hJ.le]
    try rw [hJ.lt]
    first
    | exact (fun (iv n : Int) => (by simp : (decide (0 ≤ iv) && decide (iv < n)) = true ↔
        0 ≤ iv ∧ iv < n)) _ _
    | exact (fun (iv n : Int) => (by simp : (decide (0 ≤ iv) && decide (iv ≤ n)) = true ↔
        0 ≤ iv ∧ iv ≤ n)) _ _

/-- **The free variables are encoded**: each free variable's value under the target valuation, at
    the translated type, is related to its value under the source valuation, at every type `trTy`
    accepts. -/
@[expose] def FreeVarsEncoded (fv fv' : FreeVarVal CoreLParams tc) (vt : TyVarVal) : Prop :=
  ∀ (x : CoreIdent) (ty : LMonoTy), (∃ t', trTy ty = .ok t') →
    EncRel vt ty (fv x (ty.substTyVars vt)) (fv' x ((trMono ty).substTyVars vt))

/-- The valuations are related by the encoding at each free variable of `e`, at its annotation:
    `FreeVarsEncoded` restricted to the free variables of `e`. -/
@[expose] def FreeVarsEncodedIn (e : Expr) (fv fv' : FreeVarVal CoreLParams tc) (vt : TyVarVal) :
    Prop :=
  ∀ (x : CoreIdent) (ty : LMonoTy), (x, some ty) ∈ LExpr.freeVars e → (∃ t', trTy ty = .ok t') →
    EncRel vt ty (fv x (ty.substTyVars vt)) (fv' x ((trMono ty).substTyVars vt))

/-- **The functions of the terms with no exact translation are interpreted on the encodings**: at
    every site of the `n`-th function of the table `T` (`abstractAt`, the term and signature `T`
    records at `n`), under valuations related at the term's variables, the application of the
    function to the translated variables means under `J` the encoding of what the term means under
    `I`. The target model gives each such function that meaning (`J` at `absName P n` reads the
    term through the decodings of its arguments). -/
@[expose] def AbsEncoded (P : String) (T : Array AbsKey) (I J : OpInterp tc) (vt : TyVarVal) :
    Prop :=
  ∀ (n : Nat) (Δ : List LMonoTy) (m : ExprSourceLoc) (ty sig : LMonoTy) (e : Expr)
    (atoms' : List Expr), T[n]? = some ⟨e, sig⟩ →
    abstractAt P (some Δ) m ty e =
      .ok (LExpr.mkApp m (.op m ⟨absMark P, ()⟩ (some (.arrow ty sig))) (e :: atoms')) →
    ∀ (fv fv' : FreeVarVal CoreLParams tc), FreeVarsEncodedIn e fv fv' vt →
    ∀ (bv : BVarVal tc vt Δ) (bv' : BVarVal tc vt (Δ.map trMono)), BRel vt Δ bv bv' →
    ∀ (h : LExpr.HasTypeA (T := CoreLParams) Δ e ty)
      (h' : LExpr.HasTypeA (T := CoreLParams) (Δ.map trMono)
        (LExpr.mkApp m (.op m ⟨absName P n, ()⟩ (some sig)) atoms') (trMono ty)),
      EncRel vt ty (LExpr.denote tc I fv vt bv e ty h)
        (LExpr.denote tc J fv' vt bv' (LExpr.mkApp m (.op m ⟨absName P n, ()⟩ (some sig)) atoms')
          (trMono ty) h')

/-- An application to variables has its function's operators and constants. -/
private theorem opAnnots_mkApp_vars (m : ExprSourceLoc) :
    ∀ (f : Expr) (as : List Expr), (∀ a ∈ as, LExpr.opAnnots a = [] ∧ LExpr.getConsts a = []) →
      LExpr.opAnnots (LExpr.mkApp m f as) = LExpr.opAnnots f ∧
        LExpr.getConsts (LExpr.mkApp m f as) = LExpr.getConsts f
  | f, [], _ => ⟨rfl, rfl⟩
  | f, a :: as, h => by
    simp only [LExpr.mkApp]
    obtain ⟨h1, h2⟩ := opAnnots_mkApp_vars m (.app m f a) as
      (fun b hb => h b (List.mem_cons_of_mem _ hb))
    obtain ⟨ha1, ha2⟩ := h a List.mem_cons_self
    rw [h1, h2]
    simp [ha1, ha2]

/-- `AbsEncoded` holds of a target interpretation agreeing at the table's functions. -/
theorem AbsEncoded.congr {I K K' : OpInterp tc} {vt : TyVarVal} (h : AbsEncoded P T I K vt)
    (hag : ∀ n, K' (absName P n) = K (absName P n)) : AbsEncoded P T I K' vt := by
  intro n Δ m ty sig e atoms' hT hab fv fv' hfv bv bv' hbv hty h'
  obtain ⟨args, rfl, -, hatoms⟩ := abstractAt_spec hab
  have hv : ∀ a ∈ args.map (·.1), LExpr.opAnnots a = [] ∧ LExpr.getConsts a = [] := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    rcases hatoms p hp with ⟨_, _, _, he, _⟩ | ⟨_, _, _, he, _⟩ <;> rw [he] <;>
      simp
  obtain ⟨hops, hcs⟩ := opAnnots_mkApp_vars m (.op m ⟨absName P n, ()⟩ (some sig)) _ hv
  rw [LExpr.denote_congr_ops (op := K) bv' h' (fun p hp => by
      rw [hops] at hp
      simp only [LExpr.opAnnots, Option.toList_some, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rw [hp]; exact hag n)
    (fun c hc => by rw [hcs] at hc; simp at hc)]
  exact h n Δ m ty sig e _ hT hab fv fv' hfv bv bv' hbv hty h'

/-- Related at the free variables of `e₂`, the valuations are at those of `e₁` when `e₁`'s are
    among `e₂`'s. -/
theorem FreeVarsEncodedIn.mono {fv fv' : FreeVarVal CoreLParams tc} {vt : TyVarVal} {e₁ e₂ : Expr}
    (h : FreeVarsEncodedIn e₂ fv fv' vt)
    (hs : ∀ p, p ∈ LExpr.freeVars e₁ → p ∈ LExpr.freeVars e₂ := by
      intro _ hp; simp [LExpr.freeVars, hp]) :
    FreeVarsEncodedIn e₁ fv fv' vt :=
  fun x ty hm => h x ty (hs _ hm)

/-! #### Translated literals -/

/-- Lists heterogeneously equal at equal element types are elementwise heterogeneously equal. -/
theorem rel₂_heq_of_heq {A B : Type} (h : A = B) {l : List A} {l' : List B} (he : HEq l l') :
    List.Rel₂ (fun a b => HEq a b) l l' := by
  subst h; cases he
  induction l with
  | nil => exact .nil
  | cons a l ih => exact .cons HEq.rfl ih

/-- A function heterogeneously equal to another, applied to heterogeneously equal arguments. -/
theorem heq_app_of_heq {A A' B B' : Type} (hA : A = A') (hB : B = B') {f : A → B} {g : A' → B'}
    (hf : HEq f g) {x : A} {x' : A'} (hx : HEq x x') : HEq (f x) (g x') := by
  subst hA hB; cases hf; cases hx; rfl

/-- Pointwise related lists, each element of the left one remembered as a member of it. -/
theorem rel₂_mem_left {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Rel₂ R l l' → List.Rel₂ (fun a b => a ∈ l ∧ R a b) l l'
  | _, _, .nil => .nil
  | _, _, .cons hab hr =>
    .cons ⟨List.mem_cons_self, hab⟩
      ((rel₂_mem_left hr).imp fun _ _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩)

/-- The values of a sequence literal's elements, element by element. -/
theorem constValElems_rel {op : OpInterp tc} {a : LSort} :
    ∀ {es : List LConst} {xs : List (SortDenote tc a)}, constValElems tc op a es = some xs →
      List.Rel₂ (fun e x => constVal tc op a e = some x) es xs
  | [], xs, h => by simp only [constValElems, Option.some.injEq] at h; subst h; exact .nil
  | e :: r, xs, h => by
    simp only [constValElems] at h
    split at h
    · rename_i x xs' hx hxs
      simp only [Option.some.injEq] at h; subst h
      exact .cons hx (constValElems_rel hxs)
    · cases h

/-- The values of a map literal's entries, entry by entry. -/
theorem constValEntries_rel {op : OpInterp tc} {k v : LSort} :
    ∀ {es : List (LConst × LConst)} {kvs : List (SortDenote tc k × SortDenote tc v)},
      constValEntries tc op k v es = some kvs →
      List.Rel₂ (fun e p => constVal tc op k e.1 = some p.1 ∧ constVal tc op v e.2 = some p.2) es kvs
  | [], kvs, h => by simp only [constValEntries, Option.some.injEq] at h; subst h; exact .nil
  | (a, b) :: r, kvs, h => by
    simp only [constValEntries] at h
    split at h
    · rename_i x y kvs' hx hy hr
      simp only [Option.some.injEq] at h; subst h
      exact .cons ⟨hx, hy⟩ (constValEntries_rel hr)
    · cases h

/-- **A map literal's value at a key**, for two literals with the same keys whose values and
    defaults are related by `R`: the values there are related. -/
theorem mapOf_rel {k v v' : LSort} {R : SortDenote tc v → SortDenote tc v' → Prop}
    {dv : SortDenote tc v} {dv' : SortDenote tc v'} (hd : R dv dv') :
    ∀ {kvs : List (SortDenote tc k × SortDenote tc v)}
      {kvs' : List (SortDenote tc k × SortDenote tc v')},
      List.Rel₂ (fun p q => p.1 = q.1 ∧ R p.2 q.2) kvs kvs' →
      ∀ x, R (SortDenote.mapOf dv kvs x) (SortDenote.mapOf dv' kvs' x)
  | _, _, .nil, _ => hd
  | p :: _, q :: _, .cons ⟨hk, hv⟩ hr, x => by
    have ih := mapOf_rel hd hr x
    simp only [SortDenote.mapOf, List.find?_cons] at ih ⊢
    rw [hk]
    by_cases hx : q.1 = x <;> simp only [hx, decide_true, decide_false] <;> first | exact hv | exact ih

/-- Values of one constant at equal sorts, in interpretations agreeing at its datatype values'
    operators, are heterogeneously equal. -/
theorem constVal_heq_congr {c : LConst} (hdo : c.dataOps = []) (hw : c.wt = true) {vt : TyVarVal}
    {s s' : LSort} {x : SortDenote tc s} {y : SortDenote tc s'}
    (hx : constVal tc I s c = some x) (hy : constVal tc J s' c = some y) : HEq x y := by
  have hs := constVal_sort hx
  have hs' := constVal_sort hy
  subst hs; subst hs'
  have h1 := constVal_denoteConst (tcInterp := tc) (opInterp := I) vt hw
  have h2 := constVal_denoteConst (tcInterp := tc) (opInterp := J) vt hw
  have heq : c.ty.substTyVars vt = c.sort := by rw [LConst.ty_of_wt hw, LSort.toMonoTy_substTyVars]
  rw [denoteConst_congr_opInterp tc vt (op₁ := I) (op₂ := J) (by simp [hdo])] at h1
  have key : ∀ (t : LSort) (_ : t = c.sort) {u w : SortDenote tc t},
      constVal tc I t c = some u → constVal tc J t c = some w → HEq x u ∧ HEq y w := by
    intro t ht u w hu hw'; subst ht
    exact ⟨heq_of_eq (Option.some.inj (hx.symm.trans hu)), heq_of_eq (Option.some.inj (hy.symm.trans hw'))⟩
  obtain ⟨e1, e2⟩ := key _ heq h1 h2
  exact e1.trans e2.symm

/-- The datatype operators of a sequence literal's elements are among the literal's. -/
theorem dataOps_elems_nil : ∀ {es : List LConst}, LConst.dataOpsElems es = [] →
    ∀ e ∈ es, e.dataOps = []
  | [], _, _, he => by simp at he
  | a :: r, h, e, he => by
    simp only [LConst.dataOpsElems, List.append_eq_nil_iff] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact h.1
    · exact dataOps_elems_nil h.2 e he

/-- The datatype operators of a map literal's keys and values are among the literal's. -/
theorem dataOps_entries_nil : ∀ {es : List (LConst × LConst)}, LConst.dataOpsEntries es = [] →
    ∀ e ∈ es, e.1.dataOps = [] ∧ e.2.dataOps = []
  | [], _, _, he => by simp at he
  | (a, b) :: r, h, e, he => by
    simp only [LConst.dataOpsEntries, List.append_eq_nil_iff] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨h.1.1, h.1.2⟩
    · exact dataOps_entries_nil h.2 e he

/-- The well-typedness of a sequence literal's elements. -/
theorem wt_of_wtElems' {a : LSort} : ∀ {es : List LConst}, LConst.wtElems a es = true →
    ∀ e ∈ es, e.wt = true
  | [], _, _, he => by simp at he
  | x :: r, h, e, he => by
    simp only [LConst.wtElems, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact h.1.1
    · exact wt_of_wtElems' h.2 e he

/-- The well-typedness of a map literal's values. -/
theorem wt_of_wtEntries' {k v : LSort} : ∀ {es : List (LConst × LConst)},
    LConst.wtEntries k v es = true → ∀ e ∈ es, e.1.wt = true ∧ e.2.wt = true
  | [], _, _, he => by simp at he
  | x :: r, h, e, he => by
    simp only [LConst.wtEntries, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨h.1.1.1.1, h.1.1.2⟩
    · exact wt_of_wtEntries' h.2 e he

/-- `constVal_enc` at a constant with no non-SMT string, which `trConst?` keeps. -/
theorem constVal_enc_free {vt : TyVarVal} {c : LConst} (hf : constHasNonSmtStr c = false)
    (hw : c.wt = true) (hdo : c.dataOps = []) {τ : LMonoTy} (x : TyDenote tc vt τ)
    (y : TyDenote tc vt (trMono τ)) {s s' : LSort} {xs : SortDenote tc s} {ys : SortDenote tc s'}
    (hxs : constVal tc I s c = some xs) (hys : constVal tc J s' c = some ys) (hτ : τ = s.toMonoTy)
    (hx : HEq x xs) (hy : HEq y ys) : EncRel vt τ x y := by
  have hcs := constVal_sort hxs
  have hfree : tyHasNonSmtStr τ = false := by
    rw [hτ, ← hcs, ← LConst.ty_of_wt hw]; exact constTy_free hf
  exact (encRel_iff_heq vt _ hfree x y).2
    (hx.trans ((constVal_heq_congr hdo hw (vt := vt) hxs hys).trans hy.symm))

/-- **A translated literal's value is the encoding of the literal's value**: the value at its
    sort of a constant `trConst?` translates, under `J`, is related by the encoding to the value
    of the constant under `I`, read at its type `τ` (the monotype of its sort). The constant holds
    no datatype value, so the interpretations agree on its operators. By well-founded recursion on
    the constant: a sequence literal is related element by element, and a map literal, whose keys
    hold no non-SMT string and are kept, value by value at every key and at its default. -/
theorem constVal_enc {vt : TyVarVal} (c : LConst) {c' : LConst} (hc : trConst? c = some c')
    (hw : c.wt = true) (hdo : c.dataOps = []) :
    ∀ {τ : LMonoTy} (x : TyDenote tc vt τ) (y : TyDenote tc vt (trMono τ)) {s s' : LSort}
      {xs : SortDenote tc s} {ys : SortDenote tc s'},
      constVal tc I s c = some xs → constVal tc J s' c' = some ys → τ = s.toMonoTy →
      HEq x xs → HEq y ys → EncRel vt τ x y := by
  unfold trConst? at hc
  generalize hcc : c = cc at hc
  split at hc <;> subst hcc
  · cases hc
    intro τ x y s s' xs ys hxs hys hτ hx hy
    exact constVal_enc_free (by simp [constHasNonSmtStr]) hw hdo x y hxs hys hτ hx hy
  · cases hc
    rename_i d s0 hd
    intro τ x y s s' xs ys hxs hys hτ hx hy
    have hcs := constVal_sort hxs
    subst hcs hτ
    have hys' := constVal_sort hys
    subst hys'
    have e1 := Option.some.inj (hxs.symm.trans (constVal_strConst (opInterp := I) d s0))
    have e2 := Option.some.inj (hys.symm.trans
      (constVal_strConst (opInterp := J) .smt s0.toSmtEnc))
    subst e1 e2
    cases d with
    | smt => exact (hd s0 rfl HEq.rfl).elim
    | codePoints | units | bytes | units32 => exact (eq_of_heq hy).trans (by rw [eq_of_heq hx]; rfl)
  · rename_i srt es
    split at hc
    · cases hc; rename_i hf
      intro τ x y s s' xs ys hxs hys hτ hx hy
      exact constVal_enc_free (by simpa using hf) hw hdo x y hxs hys hτ hx hy
    · simp only [Option.bind_eq_some_iff, pure, Option.some.injEq, bind] at hc
      obtain ⟨srt', hsrt, es', hes, rfl⟩ := hc
      intro τ x y s s' xs ys hxs hys hτ hx hy
      have hcs := constVal_sort hxs
      subst hcs hτ
      have hrel := attach_mapM_rel (f := trConst?) hes
      have hys' := constVal_sort hys
      subst hys'
      change constVal tc I (.seq srt) (.sequenceConst srt ⟨es.toList⟩) = some xs at hxs
      change constVal tc J (.seq srt') (.sequenceConst srt' ⟨es'.toList⟩) = some ys at hys
      rw [constVal_sequenceConst] at hxs hys
      obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hxs
      obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp hys
      rw [LConst_wt_seq] at hw
      have hdo' : LConst.dataOpsElems es.toList = [] := hdo
      -- x ~ l ~ esl ~ esl' ~ l' ~ y
      have r1 := (rel₂_heq_of_heq (congrArg (SortDenote tc) (LSort.toMonoTy_substTyVars vt srt))
        (l := x) (l' := l) hx).comp (constValElems_rel hl).flip
      have r2 := r1.comp (rel₂_mem_left hrel)
      have r3 := (constValElems_rel hl').comp
        (rel₂_heq_of_heq (congrArg (SortDenote tc) (by
          rw [← trSort?_toMonoTy hsrt, LSort.toMonoTy_substTyVars])) (l := y) (l' := l') hy).flip
      show List.Rel₂ (EncRel vt srt.toMonoTy) x y
      refine (r2.comp r3).imp fun xi yi h => ?_
      obtain ⟨e', ⟨e, ⟨li, hxi, hli⟩, he, hee⟩, ⟨li', hli', hyi⟩⟩ := h
      have hmem : e ∈ es := Array.mem_def.mpr he
      exact constVal_enc e hee (wt_of_wtElems' hw e he) (dataOps_elems_nil hdo' e he)
        xi yi hli hli' rfl hxi hyi
  · rename_i ks vs d es
    split at hc
    · cases hc; rename_i hf
      intro τ x y s s' xs ys hxs hys hτ hx hy
      exact constVal_enc_free (by simpa using hf) hw hdo x y hxs hys hτ hx hy
    · split at hc
      · cases hc
      · rename_i _ hks
        simp only [Option.bind_eq_some_iff, pure, Option.some.injEq, bind] at hc
        obtain ⟨vs', hvs, d', hd, es', hes, rfl⟩ := hc
        intro τ x y s s' xs ys hxs hys hτ hx hy
        have hcs := constVal_sort hxs
        subst hcs hτ
        have hrel0 := attach_mapM_rel
          (f := fun (kv : LConst × LConst) => (trConst? kv.2).bind fun v' => some (kv.1, v')) hes
        have hrel : List.Rel₂ (fun a b => b.1 = a.1 ∧ trConst? a.2 = some b.2)
            es.toList es'.toList :=
          hrel0.imp fun {a b} h => by
            simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
            obtain ⟨v', hv, rfl⟩ := h
            exact ⟨rfl, hv⟩
        have hys' := constVal_sort hys
        subst hys'
        have hw0 := hw
        rw [LConst_wt_map] at hw0
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw0
        obtain ⟨⟨hwd, hsd⟩, hwe⟩ := hw0
        have hdo0 : d.dataOps ++ LConst.dataOpsEntries es.toList = [] := hdo
        simp only [List.append_eq_nil_iff] at hdo0
        change constVal tc I (.map ks vs) (.mapConst ks vs d ⟨es.toList⟩) = some xs at hxs
        change constVal tc J (.map ks vs') (.mapConst ks vs' d' ⟨es'.toList⟩) = some ys at hys
        rw [constVal_mapConst] at hxs hys
        split at hxs
        · rename_i dv kvs hdv hkvs
          split at hys
          · rename_i dv' kvs' hdv' hkvs'
            cases hxs; cases hys
            have hfk : tyHasNonSmtStr ks.toMonoTy = false := Bool.eq_false_iff.mpr hks
            have hkT : trMono ks.toMonoTy = ks.toMonoTy := trMono_of_free _ hfk
            -- The relation at the value sort, read through casts to the values' types.
            let R : SortDenote tc vs → SortDenote tc vs' → Prop := fun a b =>
              ∀ (p : TyDenote tc vt vs.toMonoTy) (q : TyDenote tc vt (trMono vs.toMonoTy)),
                HEq p a → HEq q b → EncRel vt vs.toMonoTy p q
            have hR : R dv dv' := fun p q hp hq =>
              constVal_enc d hd hwd hdo0.1 p q hdv hdv' rfl hp hq
            have hkv : List.Rel₂ (fun p q => p.1 = q.1 ∧ R p.2 q.2) kvs kvs' := by
              have r1 := (constValEntries_rel hkvs).flip.comp (rel₂_mem_left hrel)
              refine (r1.comp (constValEntries_rel hkvs')).imp fun p q h => ?_
              obtain ⟨e', ⟨e, ⟨hk1, hv1⟩, he, hk, hv⟩, hk2, hv2⟩ := h
              obtain ⟨e1, e2⟩ := e
              obtain ⟨e1', e2'⟩ := e'
              simp only at hk hv hk1 hv1 hk2 hv2
              subst e1'
              have hmem : (e1, e2) ∈ es := Array.mem_def.mpr he
              obtain ⟨hdk, hdv⟩ := dataOps_entries_nil hdo0.2 _ he
              obtain ⟨hwk, hwv⟩ := wt_of_wtEntries' hwe _ he
              refine ⟨eq_of_heq (constVal_heq_congr hdk hwk (vt := vt) hk1 hk2), ?_⟩
              exact fun p q hp hq => constVal_enc e2 hv hwv hdv p q hv1 hv2 rfl hp hq
            show ∀ x0 y0, EncRel vt ks.toMonoTy x0 y0 →
              EncRel vt vs.toMonoTy (x x0) (y y0)
            intro x0 y0 hxy
            have hxy' : HEq x0 y0 := (encRel_iff_heq vt _ hfk x0 y0).1 hxy
            have eK : SortDenote tc (ks.toMonoTy.substTyVars vt) = SortDenote tc ks :=
              congrArg (SortDenote tc) (LSort.toMonoTy_substTyVars vt ks)
            let k0 : SortDenote tc ks := cast eK x0
            have hk0 : HEq x0 k0 := (cast_heq eK x0).symm
            have hyk : HEq y0 k0 := hxy'.symm.trans hk0
            refine mapOf_rel hR hkv k0 (x x0) (y y0) ?_ ?_
            · exact heq_app_of_heq eK
                (congrArg (SortDenote tc) (LSort.toMonoTy_substTyVars vt vs)) hx hk0
            · refine heq_app_of_heq (by rw [hkT]; exact eK)
                (congrArg (SortDenote tc) (by
                  rw [← trSort?_toMonoTy hvs, LSort.toMonoTy_substTyVars])) hy hyk
          · cases hys
        · cases hxs
  · split at hc
    · cases hc
    · cases hc; rename_i hf
      intro τ x y s s' xs ys hxs hys hτ hx hy
      exact constVal_enc_free (Bool.eq_false_iff.mpr hf) hw hdo x y hxs hys hτ hx hy
termination_by sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals subst_vars
  all_goals
    first
    | (have := Array.sizeOf_lt_of_mem hmem
       simp only [LConst.sequenceConst.sizeOf_spec, LConst.mapConst.sizeOf_spec,
         Prod.mk.sizeOf_spec] at *
       omega)
    | (simp only [LConst.mapConst.sizeOf_spec]; omega)

open LExpr in
/-- A translated constant denotes the encoding of the constant's value. -/
theorem trConst_sound {fv fv' : FreeVarVal CoreLParams tc} {vt : TyVarVal} {Δ : List LMonoTy}
    {bv : BVarVal tc vt Δ} {bv' : BVarVal tc vt (Δ.map trMono)} {m m' : ExprSourceLoc}
    {c c' : LConst} {τ : LMonoTy} (hc : trConst? c = some c') (hdo : c.dataOps = [])
    (h : HasTypeA (T := CoreLParams) Δ (LExpr.const m c : Expr) τ)
    (h' : HasTypeA (T := CoreLParams) (Δ.map trMono) (LExpr.const m' c' : Expr) (trMono τ)) :
    EncRel vt τ (LExpr.denote tc I fv vt bv (.const m c : Expr) τ h)
      (LExpr.denote tc J fv' vt bv' (.const m' c' : Expr) (trMono τ) h') := by
  have e1 := denote_const_heq (opI := I) (fv := fv) (bv := bv) h
  have e2 := denote_const_heq (opI := J) (fv := fv') (bv := bv') h'
  cases h with
  | const hw =>
  obtain ⟨hw', _⟩ := trConst_wt c hc hw
  obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.mp (constVal_isSome tc I c hw)
  obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.mp (constVal_isSome tc J c' hw')
  -- A well-typed constant's denotation is its value at its sort.
  have hval : ∀ {op : OpInterp tc} {d : LConst} (hwd : d.wt = true) {v : SortDenote tc d.sort},
      constVal tc op d.sort d = some v → HEq (denoteConst tc op vt d) v := by
    intro op d hwd v hv
    have hd := constVal_denoteConst (tcInterp := tc) (opInterp := op) vt hwd
    have key : ∀ (t : LSort) (_ : t = d.sort) {u : SortDenote tc t},
        constVal tc op t d = some u → HEq u v := by
      intro t ht u hu; subst ht; exact heq_of_eq (Option.some.inj (hu.symm.trans hv))
    exact key _ (by rw [LConst.ty_of_wt hwd, LSort.toMonoTy_substTyVars]) hd
  exact constVal_enc c hc hw hdo _ _ hxs hys (LConst.ty_of_wt hw) (e1.trans (hval hw hxs))
    (e2.trans (hval hw' hys))

/-
Theorem (`tr_sound`): if `Tr P T F Δ e e'`, `e : τ` in `Δ`, the valuations are related (`BRel`, and
`FreeVarsEncodedIn e` at the free variables of `e`) and the interpretations give the operations their meaning, then
`EncRel τ ⟦e⟧ ⟦e'⟧`.

Proof: by induction on `Tr P T F Δ e e'`, for every `τ` and related valuations; the free variables of
  each subexpression are among those of `e` (`FreeVarsEncodedIn.mono`).
  case const: `trConst?` keeps a constant without non-SMT strings (its type has none, so
    `EncRel` is `HEq`, `encRel_iff_heq`) and writes a string of a carrier as its encoding
    (`EncRel` at the carrier is `y = toSmtEnc x`)                              (`trConst_sound`)
  case op: by `OpsEncoded`.        case fvar: by `FreeVarsEncodedIn`.   case bvar: by `brel_get`.
  case abs: `EncRel` at `a → b` is "related arguments to related results": by the IH on the body
    with the valuation extended by the two related arguments.
  case app: the types of the argument agree (`tr_typed`, `HasTypeA_unique`); by the IH on the
    function, applied to the IH on the argument.
  case ite: the conditions are equal Booleans (IH); each branch by its IH.
  case eq: at an `eqSafe` type, two values are equal exactly when their encodings are
    (`encRel_eq_iff`), so both equalities have the same truth value.
  case quant (no non-SMT string in the binder type): `EncRel` is `HEq` there, the binder ranges
    over the same type (`quant_free_core`).
  case quantStr (binder over a carrier `c`):
    1. the constraint denotes `true` at `y` exactly when `y` is an encoding (`constraint_denote`)
    2. the body's encoding at `enc x` denotes what the body denotes at `x` (IH, `EncRel` at `c`)
    3. `forall y. C y ==> Q y` holds exactly when `forall x. P x`, and `exists y. C y && Q y`
       exactly when `exists x. P x`                                         (`quant_enc_core`)
    4. done: by 1-3 and `denote_all_iff`/`denote_exist_iff`.
  case op1/op2/op3: the source denotes `I`'s operation applied to the arguments' values
    (`denote_op1`...), each argument related to its encoding (IH); by `trOp1_sound`... .
-/
open LExpr in
/-- **The expression translation of `stringsToSmt` preserves meaning.**

    Let `e` translate to `e'` (`Tr P T F Δ e e'`, the phase's rules, placeholders resolved), at
    a type `τ` in a context `Δ`. Let the source interpretation `I` give the string operations of
    every carrier their meaning (`StrOps`), and the target interpretation `J` give SMT-LIB's
    string, integer, Boolean and regex operations theirs (`StrOps`, `IntBoolOps`, `RegexOps`) and
    interpret every operator the phase keeps on the encodings (`OpsEncoded`). Then, for every
    free-variable and bound-variable valuation of the target related to the source's by the
    encoding at the free variables of `e` (`FreeVarsEncodedIn`, `BRel`: a `cpString`/`u32String` value `v` is related to the pair
    encoding of `v`, a `u8String`/`u16String` value to itself as an SMT-LIB string, a value of any
    other type to itself, pointwise through functions, maps and sequences), the denotation of `e'`
    is related to the denotation of `e` by `EncRel` at `τ`: for a string-typed `e` it is the
    encoding of `e`'s value, for an `int` or `bool` `e` (a length, `contains`, `<`, `indexof`,
    `to_code`, a quantifier, an equality) it is equal to it. -/
theorem trB_sound (hI : StrOps I) (hJs : StrOps J) (hJ : IntBoolOps J) (hR : RegexOps J rd)
    (hO : OffOps P I J) {vt : TyVarVal} (hops : OpsEncoded F I J vt) (hseq : SeqSiteOps P F I J vt)
    (habs : AbsEncoded P T I J vt) {fv fv' : FreeVarVal CoreLParams tc}
    {inTrigger : Bool} {Δ : List LMonoTy} {e e' : Expr} (ht : TrB P T F inTrigger Δ e e') :
    inTrigger = false → FreeVarsEncodedIn e fv fv' vt →
    ∀ {τ : LMonoTy} (h : HasTypeA (T := CoreLParams) Δ e τ)
      (h' : HasTypeA (T := CoreLParams) (Δ.map trMono) e' (trMono τ))
      (bv : BVarVal tc vt Δ) (bv' : BVarVal tc vt (Δ.map trMono)), BRel vt Δ bv bv' →
      EncRel vt τ (LExpr.denote tc I fv vt bv e τ h) (LExpr.denote tc J fv' vt bv' e' (trMono τ) h') := by
  induction ht with
  | const hc hdo =>
    intro htg hfv τ h h' bv bv' _
    exact trConst_sound hc hdo h h'
  | op hn htrg hc hseq hty hinst =>
    intro htg hfv τ h h' bv bv' _
    cases h
    rw [denote_op0, denote_op0]
    exact hops _ _ hn hc hseq (htrg htg) hty hinst
  | @abstr _ Δ₀ m₀ ty₀ e₁ e₀ n₀ sig₀ atoms₀ hty hmeta hab hT =>
    intro htg hfv τ h h' bv bv' hbv
    obtain rfl := HasTypeA_unique h hty
    have h₀ := hasTypeA_of_eraseMetadata hmeta h
    rw [denote_of_eraseMetadata I fv vt bv hmeta h h₀]
    refine habs n₀ Δ₀ m₀ _ sig₀ e₀ atoms₀ hT hab fv fv' ?_ bv bv' hbv h₀ h'
    intro x ty hm
    rw [freeVars_of_eraseMetadata hmeta] at hm
    exact hfv x ty hm
  | read hty =>
    intro htg hfv τ h h' bv bv' _
    cases h
    rw [denote_fvar0, denote_fvar0]
    exact hfv _ _ (by simp) hty
  | bvar =>
    intro htg hfv τ h h' bv bv' hb
    rw [denote_bvar, denote_bvar]
    exact brel_get vt hb _ _
  | @abs _ Δ₀ _ _ _ ty _ _ htb ih =>
    intro htg hfv τ h h' bv bv' hb
    obtain ⟨_, rty, hsome, hτ, hbody⟩ := HasTypeA.abs_inv_opt h
    cases hsome
    subst hτ
    have hbody' := tr_typed htb hbody
    have h'' : HasTypeA (T := CoreLParams) (Δ₀.map trMono) _ (.arrow (trMono ty) (trMono rty)) := h'
    show EncRel vt (.arrow ty rty) _
      (LExpr.denote tc J fv' vt bv' _ (.arrow (trMono ty) (trMono rty)) h'')
    rw [denote_abs bv hbody, denote_abs bv' hbody' h'']
    intro x y hxy
    exact ih htg hfv.mono hbody hbody' (.cons x bv) (.cons y bv') ⟨hxy, hb⟩
  | app htf hta ihf iha =>
    intro htg hfv τ h h' bv bv' hb
    cases h with
    | app hf ha =>
    cases h' with
    | app hf' ha' =>
    have ha'' := tr_typed hta ha
    have e := HasTypeA_unique ha' ha''
    subst e
    rw [denote_app bv hf ha, denote_app bv' hf' ha']
    exact ihf htg hfv.mono hf hf' bv bv' hb _ _ (iha htg hfv.mono ha ha' bv bv'
      hb)
  | ite _ _ _ ihc iht ihf =>
    intro htg hfv τ h h' bv bv' hb
    cases h with
    | ite hc ht hf =>
    cases h' with
    | ite hc' ht' hf' =>
    have ec : (LExpr.denote tc J fv' vt bv' _ .bool hc' : Bool) =
        LExpr.denote tc I fv vt bv _ .bool hc :=
      (encRel_bool vt _ _).1 (ihc htg hfv.mono hc hc' bv bv' hb)
    rw [denote_ite bv hc ht hf, denote_ite bv' hc' ht' hf', ec]
    cases (LExpr.denote tc I fv vt bv _ .bool hc : Bool)
    · exact ihf htg hfv.mono hf hf' bv bv' hb
    · exact iht htg hfv.mono ht ht' bv bv' hb
  | @eq _ Δ₀ _ m₀' _ a₀' _ b₀' hta htb hsafe iha ihb =>
    intro htg hfv τ h h' bv bv' hbv
    cases h with
    | eq ha hb =>
    cases h' with
    | eq ha' hb' =>
    have e1 := HasTypeA_unique ha' (tr_typed hta ha)
    subst e1
    have key := encRel_eq_iff vt _ (hsafe _ ha hb) _ _ _ _ (iha htg hfv.mono ha ha' bv
      bv' hbv)
      (ihb htg hfv.mono hb hb' bv bv' hbv)
    rw [encRel_bool]
    have hE' : HasTypeA (T := CoreLParams) (Δ₀.map trMono) (.eq m₀' a₀' b₀' : Expr) .bool :=
      .eq ha' hb'
    change LExpr.denote tc J fv' vt bv' _ .bool hE' = _
    by_cases hab : LExpr.denote tc I fv vt bv _ _ ha = LExpr.denote tc I fv vt bv _ _ hb
    · rw [denote_eq_true bv ha hb _ hab, denote_eq_true bv' ha' hb' hE' (key.1 hab)]
    · rw [denote_eq_false bv ha hb _ hab,
        denote_eq_false bv' ha' hb' hE' (fun e => hab (key.2 e))]
  | @quant _ Δ₀ m₀ m₀' k n₀ ty tr₀ tr₀' b₀ b₀' hfree _ htb _ ihb =>
    intro htg hfv τ h h' bv bv' hbv
    obtain ⟨_, _, hsome, hτ, _, hbody⟩ := HasTypeA.quant_inv_opt h
    cases hsome
    subst hτ
    have hbody' := tr_typed htb hbody
    have core := quant_free_core (tyDenote_trMono_of_free (tc := tc) vt hfree).symm
      (EncRel vt ty) (encRel_iff_heq vt ty hfree)
      (fun x => LExpr.denote tc I fv vt (.cons x bv) _ .bool hbody)
      (fun y => LExpr.denote tc J fv' vt (.cons y bv') _ .bool hbody')
      (fun x y hxy => ((encRel_bool vt _ _).1
        (ihb htg hfv.mono hbody hbody' (.cons x bv) (.cons y bv') ⟨hxy, hbv⟩)).symm)
    rw [encRel_bool]
    have hQ' : HasTypeA (T := CoreLParams) (Δ₀.map trMono)
        (.quant m₀' k n₀ (some (trMono ty)) tr₀' b₀' : Expr) .bool := h'
    change @Eq Bool (LExpr.denote tc J fv' vt bv' _ .bool hQ') (LExpr.denote tc I fv vt bv _ .bool h)
    cases k
    · exact Bool.eq_iff_iff.mpr ((denote_all_iff hbody' hQ').trans
        (core.1.symm.trans (denote_all_iff hbody h).symm))
    · exact Bool.eq_iff_iff.mpr ((denote_exist_iff hbody' hQ').trans
        (core.2.symm.trans (denote_exist_iff hbody h).symm))
  | @quantStr _ Δ₀ m₀ m₀' mc k n₀ c ty tr₀ tr₀' b₀ b₀' cst hc hcst _ htb _ ihb =>
    intro htg hfv τ h h' bv bv' hbv
    obtain ⟨_, _, hsome, hτ, _, hbody⟩ := HasTypeA.quant_inv_opt h
    cases hsome
    subst hτ
    have hbody' := tr_typed htb hbody
    obtain rfl := carrierOfTy_some hc
    have hne := ne_smt_of_constraint hcst
    have hcstT := constraint_typed (trMono (strTy c) :: Δ₀.map trMono)
      (.bvar (by simp [trMono_strTy hne])) hcst
    rw [encRel_bool]
    revert h'
    cases k <;> dsimp only [joinOp, app, mkApp, boolImpliesOp_eq, boolAndOp_eq] <;> intro h'
    · have hB : HasTypeA (T := CoreLParams) (trMono (strTy c) :: Δ₀.map trMono)
          (.app mc (.app mc (.op default ⟨"Bool.Implies", ()⟩
            (some (.arrow .bool (.arrow .bool .bool)))) cst) b₀' : Expr) .bool :=
        .app (.app .op hcstT) hbody'
      have hQ' : HasTypeA (T := CoreLParams) (Δ₀.map trMono)
          (.quant m₀' .all n₀ (some (trMono (strTy c))) tr₀'
            (.app mc (.app mc (.op default ⟨"Bool.Implies", ()⟩
              (some (.arrow .bool (.arrow .bool .bool)))) cst) b₀') : Expr) .bool := h'
      change @Eq Bool (LExpr.denote tc J fv' vt bv' _ .bool hQ')
        (LExpr.denote tc I fv vt bv _ .bool h)
      have hj : ∀ y, LExpr.denote tc J fv' vt (.cons y bv') _ .bool hB =
          (!(LExpr.denote tc J fv' vt (.cons y bv') cst .bool hcstT) ||
            LExpr.denote tc J fv' vt (.cons y bv') b₀' .bool hbody') := by
        intro y
        rw [denote_op2 (B := .bool) hcstT hbody']
        dsimp only
        rw [hJ.implies]
      cases c with
      | smt => exact absurd rfl hne
      | codePoints =>
        have hC := fun (y : StrOf .smt) => constraint_denote hJs hJ hR hcst (.bvar rfl) (s := y)
          (fun _ => by rw [denote_bvar]; rfl) (fv := fv')
          (bv := (show BVarVal tc vt (trMono (strTy .codePoints) :: Δ₀.map trMono) from .cons y bv'))
          hcstT
        have core := quant_enc_core (α := TyDenote tc vt (strTy .codePoints)) (β := StrOf .smt)
          StrOf.toSmtEnc _ hC
          (fun x => LExpr.denote tc I fv vt (.cons x bv) b₀ .bool hbody)
          (fun y => LExpr.denote tc J fv' vt
            (show BVarVal tc vt (trMono (strTy .codePoints) :: Δ₀.map trMono) from .cons y bv') b₀' .bool
            hbody')
          (fun x => ((encRel_bool vt _ _).1
            (ihb htg hfv.mono hbody hbody' (.cons x bv) (.cons (StrOf.toSmtEnc x) bv')
              ⟨rfl, hbv⟩)))
        refine Bool.eq_iff_iff.mpr ((denote_all_iff hB hQ').trans ?_)
        refine Iff.trans ?_ (core.1.symm.trans (denote_all_iff hbody h).symm)
        exact ⟨fun H y => (hj y) ▸ H y, fun H y => (hj y).symm ▸ H y⟩
      | units =>
        have hC := fun (y : StrOf .smt) => constraint_denote hJs hJ hR hcst (.bvar rfl) (s := y)
          (fun _ => by rw [denote_bvar]; rfl) (fv := fv')
          (bv := (show BVarVal tc vt (trMono (strTy .units) :: Δ₀.map trMono) from .cons y bv'))
          hcstT
        have core := quant_enc_core (α := TyDenote tc vt (strTy .units)) (β := StrOf .smt)
          StrOf.toSmtEnc _ hC
          (fun x => LExpr.denote tc I fv vt (.cons x bv) b₀ .bool hbody)
          (fun y => LExpr.denote tc J fv' vt
            (show BVarVal tc vt (trMono (strTy .units) :: Δ₀.map trMono) from .cons y bv') b₀' .bool
            hbody')
          (fun x => ((encRel_bool vt _ _).1
            (ihb htg hfv.mono hbody hbody' (.cons x bv) (.cons (StrOf.toSmtEnc x) bv')
              ⟨rfl, hbv⟩)))
        refine Bool.eq_iff_iff.mpr ((denote_all_iff hB hQ').trans ?_)
        refine Iff.trans ?_ (core.1.symm.trans (denote_all_iff hbody h).symm)
        exact ⟨fun H y => (hj y) ▸ H y, fun H y => (hj y).symm ▸ H y⟩
      | bytes =>
        have hC := fun (y : StrOf .smt) => constraint_denote hJs hJ hR hcst (.bvar rfl) (s := y)
          (fun _ => by rw [denote_bvar]; rfl) (fv := fv')
          (bv := (show BVarVal tc vt (trMono (strTy .bytes) :: Δ₀.map trMono) from .cons y bv'))
          hcstT
        have core := quant_enc_core (α := TyDenote tc vt (strTy .bytes)) (β := StrOf .smt)
          StrOf.toSmtEnc _ hC
          (fun x => LExpr.denote tc I fv vt (.cons x bv) b₀ .bool hbody)
          (fun y => LExpr.denote tc J fv' vt
            (show BVarVal tc vt (trMono (strTy .bytes) :: Δ₀.map trMono) from .cons y bv') b₀' .bool
            hbody')
          (fun x => ((encRel_bool vt _ _).1
            (ihb htg hfv.mono hbody hbody' (.cons x bv) (.cons (StrOf.toSmtEnc x) bv')
              ⟨rfl, hbv⟩)))
        refine Bool.eq_iff_iff.mpr ((denote_all_iff hB hQ').trans ?_)
        refine Iff.trans ?_ (core.1.symm.trans (denote_all_iff hbody h).symm)
        exact ⟨fun H y => (hj y) ▸ H y, fun H y => (hj y).symm ▸ H y⟩
      | units32 =>
        have hC := fun (y : StrOf .smt) => constraint_denote hJs hJ hR hcst (.bvar rfl) (s := y)
          (fun _ => by rw [denote_bvar]; rfl) (fv := fv')
          (bv := (show BVarVal tc vt (trMono (strTy .units32) :: Δ₀.map trMono) from .cons y bv'))
          hcstT
        have core := quant_enc_core (α := TyDenote tc vt (strTy .units32)) (β := StrOf .smt)
          StrOf.toSmtEnc _ hC
          (fun x => LExpr.denote tc I fv vt (.cons x bv) b₀ .bool hbody)
          (fun y => LExpr.denote tc J fv' vt
            (show BVarVal tc vt (trMono (strTy .units32) :: Δ₀.map trMono) from .cons y bv') b₀' .bool
            hbody')
          (fun x => ((encRel_bool vt _ _).1
            (ihb htg hfv.mono hbody hbody' (.cons x bv) (.cons (StrOf.toSmtEnc x) bv')
              ⟨rfl, hbv⟩)))
        refine Bool.eq_iff_iff.mpr ((denote_all_iff hB hQ').trans ?_)
        refine Iff.trans ?_ (core.1.symm.trans (denote_all_iff hbody h).symm)
        exact ⟨fun H y => (hj y) ▸ H y, fun H y => (hj y).symm ▸ H y⟩
    · have hB : HasTypeA (T := CoreLParams) (trMono (strTy c) :: Δ₀.map trMono)
          (.app mc (.app mc (.op default ⟨"Bool.And", ()⟩
            (some (.arrow .bool (.arrow .bool .bool)))) cst) b₀' : Expr) .bool :=
        .app (.app .op hcstT) hbody'
      have hQ' : HasTypeA (T := CoreLParams) (Δ₀.map trMono)
          (.quant m₀' .exist n₀ (some (trMono (strTy c))) tr₀'
            (.app mc (.app mc (.op default ⟨"Bool.And", ()⟩
              (some (.arrow .bool (.arrow .bool .bool)))) cst) b₀') : Expr) .bool := h'
      change @Eq Bool (LExpr.denote tc J fv' vt bv' _ .bool hQ')
        (LExpr.denote tc I fv vt bv _ .bool h)
      have hj : ∀ y, LExpr.denote tc J fv' vt (.cons y bv') _ .bool hB =
          (LExpr.denote tc J fv' vt (.cons y bv') cst .bool hcstT &&
            LExpr.denote tc J fv' vt (.cons y bv') b₀' .bool hbody') := by
        intro y
        rw [denote_op2 (B := .bool) hcstT hbody']
        dsimp only
        rw [hJ.and]
      cases c with
      | smt => exact absurd rfl hne
      | codePoints =>
        have hC := fun (y : StrOf .smt) => constraint_denote hJs hJ hR hcst (.bvar rfl) (s := y)
          (fun _ => by rw [denote_bvar]; rfl) (fv := fv')
          (bv := (show BVarVal tc vt (trMono (strTy .codePoints) :: Δ₀.map trMono) from .cons y bv'))
          hcstT
        have core := quant_enc_core (α := TyDenote tc vt (strTy .codePoints)) (β := StrOf .smt)
          StrOf.toSmtEnc _ hC
          (fun x => LExpr.denote tc I fv vt (.cons x bv) b₀ .bool hbody)
          (fun y => LExpr.denote tc J fv' vt
            (show BVarVal tc vt (trMono (strTy .codePoints) :: Δ₀.map trMono) from .cons y bv') b₀' .bool
            hbody')
          (fun x => ((encRel_bool vt _ _).1
            (ihb htg hfv.mono hbody hbody' (.cons x bv) (.cons (StrOf.toSmtEnc x) bv')
              ⟨rfl, hbv⟩)))
        refine Bool.eq_iff_iff.mpr ((denote_exist_iff hB hQ').trans ?_)
        refine Iff.trans ?_ (core.2.symm.trans (denote_exist_iff hbody h).symm)
        exact ⟨fun ⟨y, H⟩ => ⟨y, (hj y) ▸ H⟩, fun ⟨y, H⟩ => ⟨y, (hj y).symm ▸ H⟩⟩
      | units =>
        have hC := fun (y : StrOf .smt) => constraint_denote hJs hJ hR hcst (.bvar rfl) (s := y)
          (fun _ => by rw [denote_bvar]; rfl) (fv := fv')
          (bv := (show BVarVal tc vt (trMono (strTy .units) :: Δ₀.map trMono) from .cons y bv'))
          hcstT
        have core := quant_enc_core (α := TyDenote tc vt (strTy .units)) (β := StrOf .smt)
          StrOf.toSmtEnc _ hC
          (fun x => LExpr.denote tc I fv vt (.cons x bv) b₀ .bool hbody)
          (fun y => LExpr.denote tc J fv' vt
            (show BVarVal tc vt (trMono (strTy .units) :: Δ₀.map trMono) from .cons y bv') b₀' .bool
            hbody')
          (fun x => ((encRel_bool vt _ _).1
            (ihb htg hfv.mono hbody hbody' (.cons x bv) (.cons (StrOf.toSmtEnc x) bv')
              ⟨rfl, hbv⟩)))
        refine Bool.eq_iff_iff.mpr ((denote_exist_iff hB hQ').trans ?_)
        refine Iff.trans ?_ (core.2.symm.trans (denote_exist_iff hbody h).symm)
        exact ⟨fun ⟨y, H⟩ => ⟨y, (hj y) ▸ H⟩, fun ⟨y, H⟩ => ⟨y, (hj y).symm ▸ H⟩⟩
      | bytes =>
        have hC := fun (y : StrOf .smt) => constraint_denote hJs hJ hR hcst (.bvar rfl) (s := y)
          (fun _ => by rw [denote_bvar]; rfl) (fv := fv')
          (bv := (show BVarVal tc vt (trMono (strTy .bytes) :: Δ₀.map trMono) from .cons y bv'))
          hcstT
        have core := quant_enc_core (α := TyDenote tc vt (strTy .bytes)) (β := StrOf .smt)
          StrOf.toSmtEnc _ hC
          (fun x => LExpr.denote tc I fv vt (.cons x bv) b₀ .bool hbody)
          (fun y => LExpr.denote tc J fv' vt
            (show BVarVal tc vt (trMono (strTy .bytes) :: Δ₀.map trMono) from .cons y bv') b₀' .bool
            hbody')
          (fun x => ((encRel_bool vt _ _).1
            (ihb htg hfv.mono hbody hbody' (.cons x bv) (.cons (StrOf.toSmtEnc x) bv')
              ⟨rfl, hbv⟩)))
        refine Bool.eq_iff_iff.mpr ((denote_exist_iff hB hQ').trans ?_)
        refine Iff.trans ?_ (core.2.symm.trans (denote_exist_iff hbody h).symm)
        exact ⟨fun ⟨y, H⟩ => ⟨y, (hj y) ▸ H⟩, fun ⟨y, H⟩ => ⟨y, (hj y).symm ▸ H⟩⟩
      | units32 =>
        have hC := fun (y : StrOf .smt) => constraint_denote hJs hJ hR hcst (.bvar rfl) (s := y)
          (fun _ => by rw [denote_bvar]; rfl) (fv := fv')
          (bv := (show BVarVal tc vt (trMono (strTy .units32) :: Δ₀.map trMono) from .cons y bv'))
          hcstT
        have core := quant_enc_core (α := TyDenote tc vt (strTy .units32)) (β := StrOf .smt)
          StrOf.toSmtEnc _ hC
          (fun x => LExpr.denote tc I fv vt (.cons x bv) b₀ .bool hbody)
          (fun y => LExpr.denote tc J fv' vt
            (show BVarVal tc vt (trMono (strTy .units32) :: Δ₀.map trMono) from .cons y bv') b₀' .bool
            hbody')
          (fun x => ((encRel_bool vt _ _).1
            (ihb htg hfv.mono hbody hbody' (.cons x bv) (.cons (StrOf.toSmtEnc x) bv')
              ⟨rfl, hbv⟩)))
        refine Bool.eq_iff_iff.mpr ((denote_exist_iff hB hQ').trans ?_)
        refine Iff.trans ?_ (core.2.symm.trans (denote_exist_iff hbody h).symm)
        exact ⟨fun ⟨y, H⟩ => ⟨y, (hj y) ▸ H⟩, fun ⟨y, H⟩ => ⟨y, (hj y).symm ▸ H⟩⟩
  | @quantNoTr _ Δ₀ m₀ m₀' mt k n₀ ty tr₀ b₀ b₀' hfree htb ihb =>
    intro htg hfv τ h h' bv bv' hbv
    obtain ⟨_, _, hsome, hτ, _, hbody⟩ := HasTypeA.quant_inv_opt h
    cases hsome
    subst hτ
    have hbody' := tr_typed htb hbody
    have core := quant_free_core (tyDenote_trMono_of_free (tc := tc) vt hfree).symm
      (EncRel vt ty) (encRel_iff_heq vt ty hfree)
      (fun x => LExpr.denote tc I fv vt (.cons x bv) _ .bool hbody)
      (fun y => LExpr.denote tc J fv' vt (.cons y bv') _ .bool hbody')
      (fun x y hxy => ((encRel_bool vt _ _).1
        (ihb htg hfv.mono hbody hbody' (.cons x bv) (.cons y bv') ⟨hxy, hbv⟩)).symm)
    rw [encRel_bool]
    have hQ' : HasTypeA (T := CoreLParams) (Δ₀.map trMono)
        (.quant m₀' k n₀ (some (trMono ty)) (LExpr.noTrigger mt) b₀' : Expr) .bool := h'
    change @Eq Bool (LExpr.denote tc J fv' vt bv' _ .bool hQ') (LExpr.denote tc I fv vt bv _ .bool h)
    cases k
    · exact Bool.eq_iff_iff.mpr ((denote_all_iff hbody' hQ').trans
        (core.1.symm.trans (denote_all_iff hbody h).symm))
    · exact Bool.eq_iff_iff.mpr ((denote_exist_iff hbody' hQ').trans
        (core.2.symm.trans (denote_exist_iff hbody h).symm))
  | @quantStrNoTr _ Δ₀ m₀ m₀' mc mt k n₀ c ty tr₀ b₀ b₀' cst hc hcst htb ihb =>
    intro htg hfv τ h h' bv bv' hbv
    obtain ⟨_, _, hsome, hτ, _, hbody⟩ := HasTypeA.quant_inv_opt h
    cases hsome
    subst hτ
    have hbody' := tr_typed htb hbody
    obtain rfl := carrierOfTy_some hc
    have hne := ne_smt_of_constraint hcst
    have hcstT := constraint_typed (trMono (strTy c) :: Δ₀.map trMono)
      (.bvar (by simp [trMono_strTy hne])) hcst
    rw [encRel_bool]
    revert h'
    cases k <;> dsimp only [joinOp, app, mkApp, boolImpliesOp_eq, boolAndOp_eq] <;> intro h'
    · have hB : HasTypeA (T := CoreLParams) (trMono (strTy c) :: Δ₀.map trMono)
          (.app mc (.app mc (.op default ⟨"Bool.Implies", ()⟩
            (some (.arrow .bool (.arrow .bool .bool)))) cst) b₀' : Expr) .bool :=
        .app (.app .op hcstT) hbody'
      have hQ' : HasTypeA (T := CoreLParams) (Δ₀.map trMono)
          (.quant m₀' .all n₀ (some (trMono (strTy c))) (LExpr.noTrigger mt)
            (.app mc (.app mc (.op default ⟨"Bool.Implies", ()⟩
              (some (.arrow .bool (.arrow .bool .bool)))) cst) b₀') : Expr) .bool := h'
      change @Eq Bool (LExpr.denote tc J fv' vt bv' _ .bool hQ')
        (LExpr.denote tc I fv vt bv _ .bool h)
      have hj : ∀ y, LExpr.denote tc J fv' vt (.cons y bv') _ .bool hB =
          (!(LExpr.denote tc J fv' vt (.cons y bv') cst .bool hcstT) ||
            LExpr.denote tc J fv' vt (.cons y bv') b₀' .bool hbody') := by
        intro y
        rw [denote_op2 (B := .bool) hcstT hbody']
        dsimp only
        rw [hJ.implies]
      cases c with
      | smt => exact absurd rfl hne
      | codePoints =>
        have hC := fun (y : StrOf .smt) => constraint_denote hJs hJ hR hcst (.bvar rfl) (s := y)
          (fun _ => by rw [denote_bvar]; rfl) (fv := fv')
          (bv := (show BVarVal tc vt (trMono (strTy .codePoints) :: Δ₀.map trMono) from .cons y bv'))
          hcstT
        have core := quant_enc_core (α := TyDenote tc vt (strTy .codePoints)) (β := StrOf .smt)
          StrOf.toSmtEnc _ hC
          (fun x => LExpr.denote tc I fv vt (.cons x bv) b₀ .bool hbody)
          (fun y => LExpr.denote tc J fv' vt
            (show BVarVal tc vt (trMono (strTy .codePoints) :: Δ₀.map trMono) from .cons y bv') b₀' .bool
            hbody')
          (fun x => ((encRel_bool vt _ _).1
            (ihb htg hfv.mono hbody hbody' (.cons x bv) (.cons (StrOf.toSmtEnc x) bv')
              ⟨rfl, hbv⟩)))
        refine Bool.eq_iff_iff.mpr ((denote_all_iff hB hQ').trans ?_)
        refine Iff.trans ?_ (core.1.symm.trans (denote_all_iff hbody h).symm)
        exact ⟨fun H y => (hj y) ▸ H y, fun H y => (hj y).symm ▸ H y⟩
      | units =>
        have hC := fun (y : StrOf .smt) => constraint_denote hJs hJ hR hcst (.bvar rfl) (s := y)
          (fun _ => by rw [denote_bvar]; rfl) (fv := fv')
          (bv := (show BVarVal tc vt (trMono (strTy .units) :: Δ₀.map trMono) from .cons y bv'))
          hcstT
        have core := quant_enc_core (α := TyDenote tc vt (strTy .units)) (β := StrOf .smt)
          StrOf.toSmtEnc _ hC
          (fun x => LExpr.denote tc I fv vt (.cons x bv) b₀ .bool hbody)
          (fun y => LExpr.denote tc J fv' vt
            (show BVarVal tc vt (trMono (strTy .units) :: Δ₀.map trMono) from .cons y bv') b₀' .bool
            hbody')
          (fun x => ((encRel_bool vt _ _).1
            (ihb htg hfv.mono hbody hbody' (.cons x bv) (.cons (StrOf.toSmtEnc x) bv')
              ⟨rfl, hbv⟩)))
        refine Bool.eq_iff_iff.mpr ((denote_all_iff hB hQ').trans ?_)
        refine Iff.trans ?_ (core.1.symm.trans (denote_all_iff hbody h).symm)
        exact ⟨fun H y => (hj y) ▸ H y, fun H y => (hj y).symm ▸ H y⟩
      | bytes =>
        have hC := fun (y : StrOf .smt) => constraint_denote hJs hJ hR hcst (.bvar rfl) (s := y)
          (fun _ => by rw [denote_bvar]; rfl) (fv := fv')
          (bv := (show BVarVal tc vt (trMono (strTy .bytes) :: Δ₀.map trMono) from .cons y bv'))
          hcstT
        have core := quant_enc_core (α := TyDenote tc vt (strTy .bytes)) (β := StrOf .smt)
          StrOf.toSmtEnc _ hC
          (fun x => LExpr.denote tc I fv vt (.cons x bv) b₀ .bool hbody)
          (fun y => LExpr.denote tc J fv' vt
            (show BVarVal tc vt (trMono (strTy .bytes) :: Δ₀.map trMono) from .cons y bv') b₀' .bool
            hbody')
          (fun x => ((encRel_bool vt _ _).1
            (ihb htg hfv.mono hbody hbody' (.cons x bv) (.cons (StrOf.toSmtEnc x) bv')
              ⟨rfl, hbv⟩)))
        refine Bool.eq_iff_iff.mpr ((denote_all_iff hB hQ').trans ?_)
        refine Iff.trans ?_ (core.1.symm.trans (denote_all_iff hbody h).symm)
        exact ⟨fun H y => (hj y) ▸ H y, fun H y => (hj y).symm ▸ H y⟩
      | units32 =>
        have hC := fun (y : StrOf .smt) => constraint_denote hJs hJ hR hcst (.bvar rfl) (s := y)
          (fun _ => by rw [denote_bvar]; rfl) (fv := fv')
          (bv := (show BVarVal tc vt (trMono (strTy .units32) :: Δ₀.map trMono) from .cons y bv'))
          hcstT
        have core := quant_enc_core (α := TyDenote tc vt (strTy .units32)) (β := StrOf .smt)
          StrOf.toSmtEnc _ hC
          (fun x => LExpr.denote tc I fv vt (.cons x bv) b₀ .bool hbody)
          (fun y => LExpr.denote tc J fv' vt
            (show BVarVal tc vt (trMono (strTy .units32) :: Δ₀.map trMono) from .cons y bv') b₀' .bool
            hbody')
          (fun x => ((encRel_bool vt _ _).1
            (ihb htg hfv.mono hbody hbody' (.cons x bv) (.cons (StrOf.toSmtEnc x) bv')
              ⟨rfl, hbv⟩)))
        refine Bool.eq_iff_iff.mpr ((denote_all_iff hB hQ').trans ?_)
        refine Iff.trans ?_ (core.1.symm.trans (denote_all_iff hbody h).symm)
        exact ⟨fun H y => (hj y) ▸ H y, fun H y => (hj y).symm ▸ H y⟩
    · have hB : HasTypeA (T := CoreLParams) (trMono (strTy c) :: Δ₀.map trMono)
          (.app mc (.app mc (.op default ⟨"Bool.And", ()⟩
            (some (.arrow .bool (.arrow .bool .bool)))) cst) b₀' : Expr) .bool :=
        .app (.app .op hcstT) hbody'
      have hQ' : HasTypeA (T := CoreLParams) (Δ₀.map trMono)
          (.quant m₀' .exist n₀ (some (trMono (strTy c))) (LExpr.noTrigger mt)
            (.app mc (.app mc (.op default ⟨"Bool.And", ()⟩
              (some (.arrow .bool (.arrow .bool .bool)))) cst) b₀') : Expr) .bool := h'
      change @Eq Bool (LExpr.denote tc J fv' vt bv' _ .bool hQ')
        (LExpr.denote tc I fv vt bv _ .bool h)
      have hj : ∀ y, LExpr.denote tc J fv' vt (.cons y bv') _ .bool hB =
          (LExpr.denote tc J fv' vt (.cons y bv') cst .bool hcstT &&
            LExpr.denote tc J fv' vt (.cons y bv') b₀' .bool hbody') := by
        intro y
        rw [denote_op2 (B := .bool) hcstT hbody']
        dsimp only
        rw [hJ.and]
      cases c with
      | smt => exact absurd rfl hne
      | codePoints =>
        have hC := fun (y : StrOf .smt) => constraint_denote hJs hJ hR hcst (.bvar rfl) (s := y)
          (fun _ => by rw [denote_bvar]; rfl) (fv := fv')
          (bv := (show BVarVal tc vt (trMono (strTy .codePoints) :: Δ₀.map trMono) from .cons y bv'))
          hcstT
        have core := quant_enc_core (α := TyDenote tc vt (strTy .codePoints)) (β := StrOf .smt)
          StrOf.toSmtEnc _ hC
          (fun x => LExpr.denote tc I fv vt (.cons x bv) b₀ .bool hbody)
          (fun y => LExpr.denote tc J fv' vt
            (show BVarVal tc vt (trMono (strTy .codePoints) :: Δ₀.map trMono) from .cons y bv') b₀' .bool
            hbody')
          (fun x => ((encRel_bool vt _ _).1
            (ihb htg hfv.mono hbody hbody' (.cons x bv) (.cons (StrOf.toSmtEnc x) bv')
              ⟨rfl, hbv⟩)))
        refine Bool.eq_iff_iff.mpr ((denote_exist_iff hB hQ').trans ?_)
        refine Iff.trans ?_ (core.2.symm.trans (denote_exist_iff hbody h).symm)
        exact ⟨fun ⟨y, H⟩ => ⟨y, (hj y) ▸ H⟩, fun ⟨y, H⟩ => ⟨y, (hj y).symm ▸ H⟩⟩
      | units =>
        have hC := fun (y : StrOf .smt) => constraint_denote hJs hJ hR hcst (.bvar rfl) (s := y)
          (fun _ => by rw [denote_bvar]; rfl) (fv := fv')
          (bv := (show BVarVal tc vt (trMono (strTy .units) :: Δ₀.map trMono) from .cons y bv'))
          hcstT
        have core := quant_enc_core (α := TyDenote tc vt (strTy .units)) (β := StrOf .smt)
          StrOf.toSmtEnc _ hC
          (fun x => LExpr.denote tc I fv vt (.cons x bv) b₀ .bool hbody)
          (fun y => LExpr.denote tc J fv' vt
            (show BVarVal tc vt (trMono (strTy .units) :: Δ₀.map trMono) from .cons y bv') b₀' .bool
            hbody')
          (fun x => ((encRel_bool vt _ _).1
            (ihb htg hfv.mono hbody hbody' (.cons x bv) (.cons (StrOf.toSmtEnc x) bv')
              ⟨rfl, hbv⟩)))
        refine Bool.eq_iff_iff.mpr ((denote_exist_iff hB hQ').trans ?_)
        refine Iff.trans ?_ (core.2.symm.trans (denote_exist_iff hbody h).symm)
        exact ⟨fun ⟨y, H⟩ => ⟨y, (hj y) ▸ H⟩, fun ⟨y, H⟩ => ⟨y, (hj y).symm ▸ H⟩⟩
      | bytes =>
        have hC := fun (y : StrOf .smt) => constraint_denote hJs hJ hR hcst (.bvar rfl) (s := y)
          (fun _ => by rw [denote_bvar]; rfl) (fv := fv')
          (bv := (show BVarVal tc vt (trMono (strTy .bytes) :: Δ₀.map trMono) from .cons y bv'))
          hcstT
        have core := quant_enc_core (α := TyDenote tc vt (strTy .bytes)) (β := StrOf .smt)
          StrOf.toSmtEnc _ hC
          (fun x => LExpr.denote tc I fv vt (.cons x bv) b₀ .bool hbody)
          (fun y => LExpr.denote tc J fv' vt
            (show BVarVal tc vt (trMono (strTy .bytes) :: Δ₀.map trMono) from .cons y bv') b₀' .bool
            hbody')
          (fun x => ((encRel_bool vt _ _).1
            (ihb htg hfv.mono hbody hbody' (.cons x bv) (.cons (StrOf.toSmtEnc x) bv')
              ⟨rfl, hbv⟩)))
        refine Bool.eq_iff_iff.mpr ((denote_exist_iff hB hQ').trans ?_)
        refine Iff.trans ?_ (core.2.symm.trans (denote_exist_iff hbody h).symm)
        exact ⟨fun ⟨y, H⟩ => ⟨y, (hj y) ▸ H⟩, fun ⟨y, H⟩ => ⟨y, (hj y).symm ▸ H⟩⟩
      | units32 =>
        have hC := fun (y : StrOf .smt) => constraint_denote hJs hJ hR hcst (.bvar rfl) (s := y)
          (fun _ => by rw [denote_bvar]; rfl) (fv := fv')
          (bv := (show BVarVal tc vt (trMono (strTy .units32) :: Δ₀.map trMono) from .cons y bv'))
          hcstT
        have core := quant_enc_core (α := TyDenote tc vt (strTy .units32)) (β := StrOf .smt)
          StrOf.toSmtEnc _ hC
          (fun x => LExpr.denote tc I fv vt (.cons x bv) b₀ .bool hbody)
          (fun y => LExpr.denote tc J fv' vt
            (show BVarVal tc vt (trMono (strTy .units32) :: Δ₀.map trMono) from .cons y bv') b₀' .bool
            hbody')
          (fun x => ((encRel_bool vt _ _).1
            (ihb htg hfv.mono hbody hbody' (.cons x bv) (.cons (StrOf.toSmtEnc x) bv')
              ⟨rfl, hbv⟩)))
        refine Bool.eq_iff_iff.mpr ((denote_exist_iff hB hQ').trans ?_)
        refine Iff.trans ?_ (core.2.symm.trans (denote_exist_iff hbody h).symm)
        exact ⟨fun ⟨y, H⟩ => ⟨y, (hj y) ▸ H⟩, fun ⟨y, H⟩ => ⟨y, (hj y).symm ▸ H⟩⟩
  | op1 hname hty htx hop ihx =>
    intro htg hfv τ h h' bv bv' hb
    cases h with
    | app hf hx =>
    cases hf
    have hxT := tr_typed htx hx
    rw [denote_op1 hx, hname]
    exact trOp1_sound hI hJs hJ hR hO hty hop _ _ hxT (fun _ => rfl)
      (ihx htg hfv.mono hx hxT bv bv' hb) h'
  | op2 hname hty htx hty' hop ihx ihy =>
    intro htg hfv τ h h' bv bv' hb
    cases h with
    | app hf hy =>
    cases hf with
    | app hg hx =>
    cases hg
    have hxT := tr_typed htx hx
    have hyT := tr_typed hty' hy
    rw [denote_op2 hx hy, hname]
    exact trOp2_sound hI hJs hJ hty hop _ _ hxT (fun _ => rfl) (ihx htg hfv.mono hx hxT
      bv bv' hb)
      _ _ hyT (fun _ => rfl) (ihy htg hfv.mono hy hyT bv bv' hb) h'
  | op3 hname hty htx hty' htz hop ihx ihy ihz =>
    intro htg hfv τ h h' bv bv' hb
    cases h with
    | app hf hz =>
    cases hf with
    | app hg hy =>
    cases hg with
    | app hk hx =>
    cases hk
    have hxT := tr_typed htx hx
    have hyT := tr_typed hty' hy
    have hzT := tr_typed htz hz
    rw [denote_op3 hx hy hz, hname]
    exact trOp3_sound hI hJs hJ hty hop _ _ hxT (fun _ => rfl) (ihx htg hfv.mono hx hxT
      bv bv' hb)
      _ _ hyT (fun _ => rfl) (ihy htg hfv.mono hy hyT bv bv' hb) _ _ hzT (fun _ => rfl)
      (ihz htg hfv.mono hz hzT bv bv' hb) h'
  | seq2 hsite _ hsh hT hes hinst hts hti ihs ihi =>
    intro htg hfv τ h h' bv bv' hb
    obtain ⟨r, rfl⟩ := hsh
    cases h with
    | app hf hi =>
    cases hf with
    | app hg hs =>
    cases hg
    have hsT := tr_typed hts hs
    have hiT := tr_typed hti hi
    have es := ihs htg hfv.mono hs hsT bv bv' hb
    have ei := ihi htg hfv.mono hi hiT bv bv' hb
    rw [denote_op2 hs hi]
    erw [denote_op2 (C := trMono _) hsT hiT h']
    exact hseq _ _ _ _ _ hsite hinst hT hes _ _ es _ _ ei
  | seq3 hsite _ hsh hT hes hinst hts hti htx ihs ihi ihx =>
    intro htg hfv τ h h' bv bv' hb
    obtain ⟨r, rfl⟩ := hsh
    cases h with
    | app hf hx =>
    cases hf with
    | app hg hi =>
    cases hg with
    | app hk hs =>
    cases hk
    have hsT := tr_typed hts hs
    have hiT := tr_typed hti hi
    have hxT := tr_typed htx hx
    have es := ihs htg hfv.mono hs hsT bv bv' hb
    have ei := ihi htg hfv.mono hi hiT bv bv' hb
    have ex := ihx htg hfv.mono hx hxT bv bv' hb
    rw [denote_op3 hs hi hx]
    erw [denote_op3 (D := trMono _) hsT hiT hxT h']
    exact hseq _ _ _ _ _ hsite hinst hT hes _ _ es _ _ ei _ _ ex

open LExpr in
/-- **The expression translation of `stringsToSmt` preserves meaning** outside triggers
    (`trB_sound` at `Tr`). -/
theorem tr_sound (hI : StrOps I) (hJs : StrOps J) (hJ : IntBoolOps J) (hR : RegexOps J rd)
    (hO : OffOps P I J) {vt : TyVarVal} (hops : OpsEncoded F I J vt) (hseq : SeqSiteOps P F I J vt)
    (habs : AbsEncoded P T I J vt)
    {fv fv' : FreeVarVal CoreLParams tc} {Δ : List LMonoTy} {e e' : Expr} (ht : Tr P T F Δ e e') :
    FreeVarsEncodedIn e fv fv' vt → ∀ {τ : LMonoTy} (h : HasTypeA (T := CoreLParams) Δ e τ)
      (h' : HasTypeA (T := CoreLParams) (Δ.map trMono) e' (trMono τ))
      (bv : BVarVal tc vt Δ) (bv' : BVarVal tc vt (Δ.map trMono)), BRel vt Δ bv bv' →
      EncRel vt τ (LExpr.denote tc I fv vt bv e τ h)
        (LExpr.denote tc J fv' vt bv' e' (trMono τ) h') :=
  trB_sound hI hJs hJ hR hO hops hseq habs ht rfl

end Theorem

/-! ## The phase's expression translation follows the rules of `Tr`

`trExpr_tr`: when `trExprIn P (some Δ) e = .ok e'` (the phase's translation in the context `Δ` of
the bound variables' types) and its resolution `absRes P idx e'` is clean,
`Tr P T F Δ e (absRes P idx e')`, for a well-typed
`e` that satisfies `Cov`: its binders are annotated, each operation of a non-SMT carrier is
annotated with its factory type, and the phase's literal folding does not fire. That the
equalities are at `eqSafe` types is not a condition: it is the phase's own check. -/

section Coverage

/-! ### Resolving the placeholders

The phase writes each term with no exact translation as a placeholder (`abstractAt`) and then
names its function after the term and the signature (`absResolve`). `absRes` is that renaming as
a function of the numbering `idx` the phase ends with. -/

/-- The placeholders of `e` replaced by the functions `idx` numbers: what `absResolve` writes, for
    the table it ends with. -/
@[expose] def absRes (P : String) (idx : AbsKey → Option Nat) : Expr → Expr
  | .app m f a =>
    match absSite? P (.app m f a) with
    | some (src, sig, args) =>
      match idx ⟨src, sig⟩ with
      | some n => LExpr.mkApp m (.op m ⟨absName P n, ()⟩ (some sig)) args
      | none => .app m (absRes P idx f) (absRes P idx a)
    | none => .app m (absRes P idx f) (absRes P idx a)
  | .abs m n ty b => .abs m n ty (absRes P idx b)
  | .quant m k n ty tr b => .quant m k n ty (absRes P idx tr) (absRes P idx b)
  | .ite m c t f => .ite m (absRes P idx c) (absRes P idx t) (absRes P idx f)
  | .eq m a b => .eq m (absRes P idx a) (absRes P idx b)
  | e => e

/-- `absRes` keeps a constant. -/
@[simp] theorem absRes_const (idx : AbsKey → Option Nat) (m : ExprSourceLoc) (c : LConst) :
    absRes P idx (.const m c) = .const m c := rfl
/-- `absRes` goes through a conditional. -/
@[simp] theorem absRes_ite (idx : AbsKey → Option Nat) (m : ExprSourceLoc) (c t f : Expr) :
    absRes P idx (.ite m c t f) = .ite m (absRes P idx c) (absRes P idx t) (absRes P idx f) := rfl
/-- `absRes` goes through an equality. -/
@[simp] theorem absRes_eq (idx : AbsKey → Option Nat) (m : ExprSourceLoc) (a b : Expr) :
    absRes P idx (.eq m a b) = .eq m (absRes P idx a) (absRes P idx b) := rfl

/-- An expression none of whose operators is the placeholder. -/
@[expose] def markFree (P : String) (e : Expr) : Bool :=
  (LExpr.getOps e).all (·.name != absMark P)

/-- The spine reader of `absSite?` on an application, at its head. -/
private theorem absSite_go_app (m : ExprSourceLoc) (f a : Expr) (args : List Expr) :
    absSite?.go P (.app m f a) args = absSite?.go P f (a :: args) := rfl

/-- **An operator other than the placeholder heads no site.** -/
private theorem absSite_go_none {mo : ExprSourceLoc} {o : CoreIdent} {ty : Option LMonoTy}
    (h : o.name ≠ absMark P) (args : List Expr) : absSite?.go P (.op mo o ty) args = none := by
  unfold absSite?.go
  split <;> (try split) <;> simp_all

/-- The head of an application built by `mkApp`. -/
private theorem absSite_go_mkApp (m : ExprSourceLoc) :
    ∀ (f : Expr) (as args : List Expr),
      absSite?.go P (LExpr.mkApp m f as) args = absSite?.go P f (as ++ args)
  | f, [], args => rfl
  | f, a :: as, args => by
    simp only [LExpr.mkApp]
    rw [absSite_go_mkApp m _ as args, absSite_go_app]
    rfl

/-- `absRes` passes through an application whose spine is no site, at every length. -/
private theorem absRes_mkApp_of_go (idx : AbsKey → Option Nat) (m : ExprSourceLoc) :
    ∀ (as : List Expr) (g : Expr), (∀ a args, absSite?.go P g (a :: args) = none) →
      absRes P idx (LExpr.mkApp m g as) = LExpr.mkApp m (absRes P idx g) (as.map (absRes P idx))
  | [], g, _ => rfl
  | a :: as, g, hg => by
    simp only [LExpr.mkApp, List.map_cons]
    rw [absRes_mkApp_of_go idx m as (.app m g a)
      (fun a' args => by rw [absSite_go_app]; exact hg _ _)]
    have hs : absSite? P (.app m g a) = none := by
      unfold absSite?; rw [absSite_go_app]; exact hg _ _
    simp only [absRes, hs]

/-- `absRes` passes through an application whose head operator is not the placeholder. -/
theorem absRes_mkApp_op {m mo : ExprSourceLoc} {o : CoreIdent} {t : Option LMonoTy}
    (ho : o.name ≠ absMark P) (idx : AbsKey → Option Nat) (as : List Expr) :
    absRes P idx (LExpr.mkApp m (.op mo o t) as) =
      LExpr.mkApp m (.op mo o t) (as.map (absRes P idx)) := by
  rw [absRes_mkApp_of_go idx m as _ (fun a args => absSite_go_none ho (a :: args))]
  rfl


/-! ### The phase's check of equalities -/

open LExpr in
/-- **The type the annotations give an expression is its type** (`annotTy?`), for a well-typed
    expression. -/
theorem annotTy_sound {Δ : List LMonoTy} {e : Expr} {τ : LMonoTy}
    (h : HasTypeA (T := CoreLParams) Δ e τ) : ∀ {τ' : LMonoTy}, annotTy? Δ e = some τ' → τ' = τ := by
  induction h with
  | const _ => intro τ' h; simp only [annotTy?, Option.some.injEq] at h; exact h.symm
  | op => intro τ' h; simp only [annotTy?, Option.some.injEq] at h; exact h.symm
  | read => intro τ' h; simp only [annotTy?, Option.some.injEq] at h; exact h.symm
  | bvar hl => intro τ' h; simp only [annotTy?] at h; rw [hl] at h; cases h; rfl
  | abs _ ih =>
    intro τ' h
    simp only [annotTy?, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    rw [ih hr]
  | quant => intro τ' h; simp only [annotTy?, Option.some.injEq] at h; exact h.symm
  | app _ _ ihf _ =>
    intro τ' h
    simp only [annotTy?] at h
    split at h
    · rename_i a b hfa
      cases h
      have e := ihf hfa
      simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq] at e
      exact e.2.2.1
    · cases h
  | ite _ _ _ _ iht _ => intro τ' h; exact iht h
  | eq => intro τ' h; simp only [annotTy?, Option.some.injEq] at h; exact h.symm

open LExpr in
/-- **An equality the phase translates is at an `eqSafe` type** (`eqDecided`): the type the
    annotations give either operand is the type of both. -/
theorem eqSafe_of_eqDecided {Δ : List LMonoTy} {a b : Expr} {τ : LMonoTy}
    (hd : eqDecided (some Δ) a b = true) (ha : HasTypeA (T := CoreLParams) Δ a τ)
    (hb : HasTypeA (T := CoreLParams) Δ b τ) : eqSafe τ = true := by
  simp only [eqDecided] at hd
  split at hd
  · rename_i t ht
    cases hA : annotTy? Δ a with
    | some ta =>
      rw [hA] at ht
      cases ht
      rw [← annotTy_sound ha hA]; exact hd
    | none =>
      rw [hA] at ht
      rw [← annotTy_sound hb ht]; exact hd
  · cases hd

/-- `trTyOpt` is `trMono` on an annotation. -/
theorem trTyOpt_ok {t : LMonoTy} {o : Option LMonoTy} (h : trTyOpt (some t) = .ok o) :
    o = some (trMono t) := by
  simp only [trTyOpt, bind_ok, pure_ok] at h
  obtain ⟨t', ht, rfl⟩ := h
  rw [trTy_ok _ ht]

/-- Where `trTyOpt` succeeds on an annotation, `trTy` does. -/
theorem trTy_ok_of_trTyOpt {t : LMonoTy} {o : Option LMonoTy} (h : trTyOpt (some t) = .ok o) :
    ∃ t', trTy t = .ok t' := by
  simp only [trTyOpt, bind_ok, pure_ok] at h
  obtain ⟨t', ht, _⟩ := h
  exact ⟨t', ht⟩

/-- `src` is the function `f` applied to `args`, in order, with any metadata. -/
inductive Spine : Expr → Expr → List Expr → Prop where
  /-- No argument. -/
  | nil {f : Expr} : Spine f f []
  /-- One more argument, applied last. -/
  | snoc {s f a : Expr} {args : List Expr} {m : ExprSourceLoc} :
      Spine s f args → Spine (.app m s a) f (args ++ [a])

/-- A spine of an application is a spine of its function with one more argument first. -/
theorem Spine.app_head {g b : Expr} {m : ExprSourceLoc} :
    ∀ {src : Expr} {args : List Expr}, Spine src (.app m g b) args → Spine src g (b :: args)
  | _, _, .nil => by simpa using Spine.snoc (a := b) (m := m) (Spine.nil (f := g))
  | _, _, .snoc (args := args) (a := a) (m := m') hs => by
    have := Spine.snoc (a := a) (m := m') (Spine.app_head hs)
    simpa using this

/-- No operator that builds triggers occurs outside a trigger in a spine's function and arguments
    when none does in the spine. -/
theorem Spine.trig : ∀ {src f : Expr} {args : List Expr}, Spine src f args →
    triggerOpOutside src = false →
      triggerOpOutside f = false ∧ ∀ a ∈ args, triggerOpOutside a = false
  | _, _, _, .nil, h => ⟨h, by simp⟩
  | _, _, _, .snoc hs, h => by
    simp only [triggerOpOutside, Bool.or_eq_false_iff] at h
    obtain ⟨h1, h2⟩ := Spine.trig hs h.1
    refine ⟨h1, fun a ha => ?_⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ha | rfl
    · exact h2 a ha
    · exact h.2

/-- The trigger condition of `trExpr_tr`, at a subexpression. -/
theorem trig_sub {inTrigger : Bool} {e₁ e₂ : Expr}
    (h : inTrigger = false → triggerOpOutside e₂ = false)
    (hs : triggerOpOutside e₂ = false → triggerOpOutside e₁ = false := by
      intro h; simp only [triggerOpOutside, Bool.or_eq_false_iff] at h; simp [h]) :
    inTrigger = false → triggerOpOutside e₁ = false :=
  fun hb => hs (h hb)

/-- A spine of translated arguments over a translated function is a translation. -/
theorem tr_spine {inTrigger : Bool} {Δ : List LMonoTy} {f f' : Expr}
    (hf : TrB P T F inTrigger Δ f f') (m : ExprSourceLoc) :
    ∀ {src : Expr} {args args' : List Expr}, Spine src f args →
      List.Rel₂ (TrB P T F inTrigger Δ) args args' → TrB P T F inTrigger Δ src (LExpr.mkApp m f' args')
  | _, _, _, .nil, .nil => hf
  | _, _, args', .snoc (args := args) (a := a) hs, hr => by
    obtain ⟨as', a', rfl, has, ha⟩ := rel₂_append_single hr
    rw [LExpr.mkApp_append]
    exact .app (tr_spine hf m hs has) ha
where
  /-- A pointwise relation on `args ++ [a]`. -/
  rel₂_append_single {R : Expr → Expr → Prop} :
      ∀ {args : List Expr} {a : Expr} {ys : List Expr}, List.Rel₂ R (args ++ [a]) ys →
        ∃ ys' y, ys = ys' ++ [y] ∧ List.Rel₂ R args ys' ∧ R a y
    | [], _, _, .cons h .nil => ⟨[], _, rfl, .nil, h⟩
    | _ :: _, _, _, .cons h hs => by
      obtain ⟨ys', y, rfl, h1, h2⟩ := rel₂_append_single hs
      exact ⟨_ :: ys', y, rfl, .cons h h1, h2⟩

/-- A spine of a well-typed expression has a well-typed function and well-typed arguments. -/
theorem Spine.typed {Δ : List LMonoTy} :
    ∀ {src f : Expr} {args : List Expr}, Spine src f args →
      ∀ {τ : LMonoTy}, LExpr.HasTypeA (T := CoreLParams) Δ src τ →
        (∃ ty, LExpr.HasTypeA (T := CoreLParams) Δ f ty) ∧
          ∀ a ∈ args, ∃ ty, LExpr.HasTypeA (T := CoreLParams) Δ a ty
  | _, _, _, .nil, _, h => ⟨⟨_, h⟩, by simp⟩
  | _, _, _, .snoc hs, _, h => by
    cases h with
    | app hf ha =>
      obtain ⟨h1, h2⟩ := Spine.typed hs hf
      refine ⟨h1, fun a hm => ?_⟩
      rcases List.mem_append.1 hm with hm | hm
      · exact h2 a hm
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm; exact ⟨_, ha⟩

/-- An expression with no placeholder is its own resolution. -/
theorem absRes_of_markFree (idx : AbsKey → Option Nat) :
    ∀ {e : Expr}, markFree P e = true → absRes P idx e = e
  | .app m f a, h => by
    simp only [markFree, LExpr.getOps, List.all_append, Bool.and_eq_true] at h
    have hs : absSite? P (.app m f a) = none := by
      cases hs : absSite? P (.app m f a) with
      | none => rfl
      | some r =>
        exfalso
        obtain ⟨src, sig, args⟩ := r
        unfold absSite? at hs
        have key : ∀ (g : Expr) (as : List Expr), (LExpr.getOps g).all (·.name != absMark P) = true →
            absSite?.go P g as = none := by
          intro g as hg
          induction g generalizing as with
          | app m' g' b ihg _ =>
            simp only [LExpr.getOps, List.all_append, Bool.and_eq_true] at hg
            rw [absSite_go_app]; exact ihg _ hg.1
          | op mo o ty =>
            simp only [LExpr.getOps, List.all_cons, List.all_nil, Bool.and_true, bne_iff_ne,
              ne_eq] at hg
            exact absSite_go_none hg as
          | _ => unfold absSite?.go; rfl
        rw [absSite_go_app, key f _ h.1] at hs; cases hs
    simp only [absRes, hs, absRes_of_markFree idx (e := f) (by simpa [markFree] using h.1),
      absRes_of_markFree idx (e := a) (by simpa [markFree] using h.2)]
  | .abs m n ty b, h => by
    simp only [markFree, LExpr.getOps] at h
    simp only [absRes, absRes_of_markFree idx (e := b) (by simpa [markFree] using h)]
  | .quant m k n ty tr b, h => by
    simp only [markFree, LExpr.getOps, List.all_append, Bool.and_eq_true] at h
    simp only [absRes, absRes_of_markFree idx (e := tr) (by simpa [markFree] using h.1),
      absRes_of_markFree idx (e := b) (by simpa [markFree] using h.2)]
  | .ite m c t f, h => by
    simp only [markFree, LExpr.getOps, List.all_append, Bool.and_eq_true] at h
    simp only [absRes, absRes_of_markFree idx (e := c) (by simpa [markFree] using h.1.1),
      absRes_of_markFree idx (e := t) (by simpa [markFree] using h.1.2),
      absRes_of_markFree idx (e := f) (by simpa [markFree] using h.2)]
  | .eq m a b, h => by
    simp only [markFree, LExpr.getOps, List.all_append, Bool.and_eq_true] at h
    simp only [absRes, absRes_of_markFree idx (e := a) (by simpa [markFree] using h.1),
      absRes_of_markFree idx (e := b) (by simpa [markFree] using h.2)]
  | .const .., _ | .op .., _ | .bvar .., _ | .read .., _ => by simp [absRes]

/-- **A name not ending in `.Abs` is no placeholder's**, whatever the root. -/
theorem absMark_ne {n : String} (h : (".Abs".toList.isSuffixOf n.toList) = false) :
    n ≠ absMark P := by
  intro he
  subst he
  simp only [absMark, String.toList_append] at h
  have : ".Abs".toList.isSuffixOf (P.toList ++ ".Abs".toList) = true :=
    List.isSuffixOf_iff_suffix.2 (List.suffix_append _ _)
  rw [this] at h; cases h

/-- `absRes` through an application of an operator built with `app`. -/
theorem absRes_app_op {m mo : ExprSourceLoc} {n : String} {t : Option LMonoTy}
    (ho : (".Abs".toList.isSuffixOf n.toList) = false) (idx : AbsKey → Option Nat)
    (as : List Expr) :
    absRes P idx (app m (.op mo ⟨n, ()⟩ t) as) = app m (.op mo ⟨n, ()⟩ t) (as.map (absRes P idx)) :=
  absRes_mkApp_op (o := ⟨n, ()⟩) (absMark_ne ho) idx as

/-- **A regex `rxToCore` builds has no placeholder**: `absRes` keeps it. -/
theorem absRes_rxToCore (idx : AbsKey → Option Nat) {m : ExprSourceLoc} :
    ∀ (r : Rx) {e : Expr}, rxToCore m r = .ok e → absRes P idx e = e
  | .none, e, h | .all, e, h | .allChar, e, h => by
    cases h <;> simp only [reNoneOp_eq, reAllOp_eq, reAllCharOp_eq] <;> rfl
  | .str t, e, h => by
    simp only [rxToCore, bind_ok, pure_ok] at h
    obtain ⟨a, ha, rfl⟩ := h
    obtain ⟨_, _, rfl⟩ := smtLit_eq ha
    rw [strToRegexOp_eq, absRes_app_op (by decide)]; rfl
  | .range lo hi, e, h => by
    simp only [rxToCore, bind_ok, pure_ok] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨_, _, rfl⟩ := smtLit_eq ha
    obtain ⟨_, _, rfl⟩ := smtLit_eq hb
    rw [reRangeOp_eq, absRes_app_op (by decide)]; rfl
  | .cat a b, e, h => by
    simp only [rxToCore, bind_ok, pure_ok] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    rw [reConcatOp_eq, absRes_app_op (by decide)]
    simp only [List.map_cons, List.map_nil, absRes_rxToCore idx a hx, absRes_rxToCore idx b hy]
  | .union a b, e, h => by
    simp only [rxToCore, bind_ok, pure_ok] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    rw [reUnionOp_eq, absRes_app_op (by decide)]
    simp only [List.map_cons, List.map_nil, absRes_rxToCore idx a hx, absRes_rxToCore idx b hy]
  | .inter a b, e, h => by
    simp only [rxToCore, bind_ok, pure_ok] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    rw [reInterOp_eq, absRes_app_op (by decide)]
    simp only [List.map_cons, List.map_nil, absRes_rxToCore idx a hx, absRes_rxToCore idx b hy]
  | .star a, e, h => by
    simp only [rxToCore, bind_ok, pure_ok] at h
    obtain ⟨x, hx, rfl⟩ := h
    rw [reStarOp_eq, absRes_app_op (by decide)]
    simp only [List.map_cons, List.map_nil, absRes_rxToCore idx a hx]
  | .plus a, e, h => by
    simp only [rxToCore, bind_ok, pure_ok] at h
    obtain ⟨x, hx, rfl⟩ := h
    rw [rePlusOp_eq, absRes_app_op (by decide)]
    simp only [List.map_cons, List.map_nil, absRes_rxToCore idx a hx]
  | .comp a, e, h => by
    simp only [rxToCore, bind_ok, pure_ok] at h
    obtain ⟨x, hx, rfl⟩ := h
    rw [reCompOp_eq, absRes_app_op (by decide)]
    simp only [List.map_cons, List.map_nil, absRes_rxToCore idx a hx]
  | .opt a, e, h => by
    simp only [rxToCore, bind_ok, pure_ok] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    obtain ⟨_, _, rfl⟩ := smtLit_eq hx
    rw [reUnionOp_eq, absRes_app_op (by decide)]
    simp only [List.map_cons, List.map_nil, absRes_rxToCore idx a hy]
    rw [strToRegexOp_eq, absRes_app_op (by decide)]; rfl
  | .diff a b, e, h => by
    simp only [rxToCore, bind_ok, pure_ok] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    rw [reInterOp_eq, absRes_app_op (by decide)]
    simp only [List.map_cons, List.map_nil, absRes_rxToCore idx a hx]
    rw [reCompOp_eq, absRes_app_op (by decide)]
    simp only [List.map_cons, List.map_nil, absRes_rxToCore idx b hy]
  | .loop a lo hi, e, h => by
    simp only [rxToCore, bind_ok, pure_ok] at h
    obtain ⟨x, hx, rfl⟩ := h
    rw [reLoopOp_eq, absRes_app_op (by decide)]
    simp only [List.map_cons, List.map_nil, absRes_rxToCore idx a hx, intLit, absRes_const]

/-- **`inRx` commutes with resolving the placeholders.** -/
theorem absRes_inRx (idx : AbsKey → Option Nat) {m : ExprSourceLoc} {x e : Expr} {r : Rx}
    (h : inRx m x r = .ok e) : inRx m (absRes P idx x) r = .ok (absRes P idx e) := by
  simp only [inRx, bind_ok, pure_ok] at h ⊢
  obtain ⟨y, hy, rfl⟩ := h
  refine ⟨y, hy, ?_⟩
  rw [strInRegexOp_eq, absRes_app_op (by decide)]
  simp only [List.map_cons, List.map_nil, absRes_rxToCore idx r hy]

/-- The fallback of `CastU8` is no placeholder. -/
theorem castU8Off_ne_absMark : castU8OffName P ≠ absMark P := by
  intro h
  simp only [castU8OffName, absMark] at h
  have := congrArg String.toList h
  simp only [String.toList_append, List.append_cancel_left_eq] at this
  exact absurd this (by decide)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 400000 in -- fails at 200000, builds at 400000
/-- **`trOp?` commutes with resolving the placeholders**: it builds its translation from its
    arguments with operators of `Core.Factory` and literals, which `absRes` keeps. -/
theorem absRes_trOp (idx : AbsKey → Option Nat) {m : ExprSourceLoc} {c : Carrier} {op : String}
    {args : List Expr} {e : Expr} (h : trOp? P m c op args = .ok (some e)) :
    trOp? P m c op (args.map (absRes P idx)) = .ok (some (absRes P idx e)) := by
  have hR : ∀ {n : String} {mo : ExprSourceLoc} {t : Option LMonoTy} (as : List Expr),
      (".Abs".toList.isSuffixOf n.toList) = false →
      absRes P idx (app m (.op mo ⟨n, ()⟩ t) as) =
        app m (.op mo ⟨n, ()⟩ t) (as.map (absRes P idx)) :=
    fun as hn => absRes_app_op hn idx as
  unfold trOp? at h ⊢
  rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, rest⟩⟩⟩⟩
  all_goals (
    simp only [List.map_cons, List.map_nil] at h ⊢
    cases hc : encOf c <;> simp only [hc] at h ⊢)
  all_goals (try (simp only [pure_ok, reduceCtorEq] at h; done))
  all_goals (
    split at h
    all_goals (try (simp only [pure_ok, reduceCtorEq] at h; done))
    all_goals (try (simp only [pure_ok, Option.some.injEq] at h; subst h)))
  all_goals (try (simp only [List.cons.injEq, and_true, List.cons_ne_nil, List.nil_eq,
    reduceCtorEq, and_false, false_and] at *; done))
  all_goals (try (simp only [List.cons.injEq, and_true] at *))
  all_goals (try (simp only [Enc.pair.injEq, Enc.range.injEq] at *))
  all_goals (try (obtain ⟨rfl, rfl, rfl⟩ := ‹_ = _ ∧ _ = _ ∧ _ = _›))
  all_goals (try (obtain ⟨rfl, rfl⟩ := ‹_ = _ ∧ _ = _›))
  all_goals (try subst_vars)
  all_goals (first
    | (simp only [pure_ok, reduceCtorEq] at h; done)
    | (simp only [reduceCtorEq, and_false] at *; done)
    | rfl
    | (simp only [strLengthOp_eq, strConcatOp_eq, strSubstrOp_eq, strAtOp_eq, strIndexOfOp_eq, strContainsOp_eq, strPrefixOfOp_eq, strSuffixOfOp_eq, strReplaceOp_eq, strLtOp_eq, strLeOp_eq, strToCodeOp_eq, strFromCodeOp_eq, strToIntOp_eq, strFromIntOp_eq, intAddOp_eq, intSubOp_eq, intMulOp_eq, intDivOp_eq, intModOp_eq, intLtOp_eq, intLeOp_eq, boolAndOp_eq, twice, intLit, inBounds]
       simp (config := {decide := true}) only [hR, absRes_const, absRes_ite, absRes_eq, List.map_cons,
         List.map_nil]
       rfl)
    | (cases hw : smtLit m [] with
       | error => simp only [hw, bind_ok, reduceCtorEq, false_and, exists_false] at h
       | ok w =>
         obtain ⟨sw, _, rfl⟩ := smtLit_eq hw
         simp only [hw, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
           Option.some.injEq] at h ⊢
         subst h
         simp only [strLengthOp_eq, strConcatOp_eq, strSubstrOp_eq, strAtOp_eq, strIndexOfOp_eq, strContainsOp_eq, strPrefixOfOp_eq, strSuffixOfOp_eq, strReplaceOp_eq, strLtOp_eq, strLeOp_eq, strToCodeOp_eq, strFromCodeOp_eq, strToIntOp_eq, strFromIntOp_eq, intAddOp_eq, intSubOp_eq, intMulOp_eq, intDivOp_eq, intModOp_eq, intLtOp_eq, intLeOp_eq, boolAndOp_eq, twice, intLit, inBounds]
         simp (config := {decide := true}) only [hR, absRes_const, absRes_ite, absRes_eq,
           List.map_cons, List.map_nil]
         done)
    | (split at h
       · rename_i rs hrs
         try rw [hrs]
         simp only [bind_ok, pure_ok, Option.some.injEq] at h
         obtain ⟨w, hw, rfl⟩ := h
         simp only [absRes_inRx idx hw, bind, Except.bind, pure, Except.pure]
       · rename_i hnone
         try rw [hnone]
         first
         | (simp only [pure_ok, reduceCtorEq] at h; done)
         | (split at h
            · simp only [pure_ok, Option.some.injEq] at h; subst h; rfl
            · simp only [bind_ok, pure_ok, Option.some.injEq] at h
              obtain ⟨w1, hw1, w2, hw2, w3, hw3, rfl⟩ := h
              obtain ⟨_, _, rfl⟩ := smtLit_eq hw3
              have hw2' := absRes_inRx (P := P) idx hw2
              simp only [app, absRes_mkApp_op (o := ⟨castU8OffName P, ()⟩) castU8Off_ne_absMark,
                List.map_cons, List.map_nil] at hw2'
              simp only [app, absRes_inRx (P := P) idx hw1, hw2', hw3, bind, Except.bind, pure, Except.pure,
                absRes_ite, absRes_const, absRes_mkApp_op (o := ⟨castU8OffName P, ()⟩)
                castU8Off_ne_absMark, List.map_cons, List.map_nil]
            · simp only [pure_ok, reduceCtorEq] at h)))

mutual
/-- **The conditions under which `trExpr` follows `Tr`**: every binder is annotated, every
    equality is at an `eqSafe` type, and every application spine satisfies `CovApp`. -/
inductive Cov (F : Lambda.Factory CoreLParams) : List LMonoTy → Expr → Prop where
  /-- A constant holding no datatype value. -/
  | const {Δ m c} : c.dataOps = [] → Cov F Δ (.const m c)
  /-- An operator, whose annotation is an instance of its factory type. -/
  | op {Δ m o ty} : (∀ t, ty = some t → FactoryInst F o.name t) → Cov F Δ (.op m o ty)
  /-- A bound variable. -/
  | bvar {Δ m i} : Cov F Δ (.bvar m i)
  /-- A free variable. -/
  | read {Δ m x ty} : Cov F Δ (.read m x ty)
  /-- An annotated lambda. -/
  | abs {Δ m n t b} : Cov F (t :: Δ) b → Cov F Δ (.abs m n (some t) b)
  /-- An annotated quantifier. -/
  | quant {Δ m k n t tr b} : Cov F (t :: Δ) tr → Cov F (t :: Δ) b →
      Cov F Δ (.quant m k n (some t) tr b)
  /-- An application: its argument, and its spine. -/
  | app {Δ m f a} : Cov F Δ a → CovApp F Δ m f [a] → Cov F Δ (.app m f a)
  /-- A conditional. -/
  | ite {Δ m c t f} : Cov F Δ c → Cov F Δ t → Cov F Δ f → Cov F Δ (.ite m c t f)
  /-- An equality. That it is at an `eqSafe` type is the phase's own check (`eqDecided`). -/
  | eq {Δ m a b} : Cov F Δ a → Cov F Δ b → Cov F Δ (.eq m a b)
/-- `Cov` of an application spine, as `trApp` walks it: every argument satisfies `Cov`, an
    operation of a non-SMT carrier at its head is named and annotated as in the factory and is
    not folded (`foldLit?`, `evalLit?`), and a partial `Sequence` operation at a carrier site
    (`seqSite?`), which the phase guards by its range condition and reads out of range through a
    fallback it declares (`seqGuarded`), takes a sequence then an integer and two or three
    arguments (`Tr.seq2`, `Tr.seq3`). -/
inductive CovApp (F : Lambda.Factory CoreLParams)
    : List LMonoTy → ExprSourceLoc → Expr → List Expr → Prop where
  /-- One more argument of the spine. -/
  | app {Δ m m' g b args} : Cov F Δ b → CovApp F Δ m' g (b :: args) →
      CovApp F Δ m (.app m' g b) args
  /-- An operator at the head. -/
  | op {Δ m mo o ty args} : (isNonSmtStrOpName o.name = true →
      (∀ pfx op c, o.name.splitOn "." = [pfx, op] → carrierOfPrefix? pfx = some c →
        o.name = opName c op ∧ ∃ t, ty = some t ∧ opTy c op = some t) ∧
      foldLit? (LExpr.mkApp m (.op mo o ty) args) = none ∧
      (∀ a, args = [a] → (foldLit? a).bind (evalLit? o.name) = none)) →
      (∀ s t, seqSite? o.name ty = some s → ty = some t →
        SeqShape s.2.2 t ∧ (arity t = 2 ∨ arity t = 3) ∧ encShaped t = true) →
      (∀ t, ty = some t → FactoryInst F o.name t) →
      CovApp F Δ m (.op mo o ty) args
  /-- Any other head. -/
  | other {Δ m f args} : (∀ m' g b, f ≠ .app m' g b) → (∀ mo o ty, f ≠ .op mo o ty) →
      Cov F Δ f → CovApp F Δ m f args
end

/-- The operations the phase translates take one, two or three arguments. -/
theorem arity_opTy {c : Carrier} {op : String} {t : LMonoTy} (h : opTy c op = some t) :
    arity t = 1 ∨ arity t = 2 ∨ arity t = 3 := by
  unfold opTy at h
  split at h <;> (try split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;> simp [arity, LMonoTy.arrow, LMonoTy.int, LMonoTy.bool, strTy]

/-- A spine of no argument is its function. -/
theorem Spine.nil_inv {s f : Expr} (h : Spine s f []) : s = f := by
  generalize hl : ([] : List Expr) = l at h
  cases h with
  | nil => rfl
  | snoc _ => simp at hl

/-- A spine with a last argument is an application of a spine. -/
theorem Spine.snoc_inv {s f a : Expr} {args : List Expr} (h : Spine s f (args ++ [a])) :
    ∃ m s', s = .app m s' a ∧ Spine s' f args := by
  generalize hl : args ++ [a] = l at h
  cases h with
  | nil => simp at hl
  | snoc hs =>
    obtain ⟨rfl, hb⟩ := List.append_inj' hl rfl
    simp only [List.cons.injEq, and_true] at hb
    subst hb
    exact ⟨_, _, rfl, hs⟩

/-- A spine of one argument. -/
theorem Spine.one {src f x : Expr} (h : Spine src f [x]) : ∃ m, src = .app m f x := by
  obtain ⟨m, s', rfl, hs⟩ := Spine.snoc_inv (args := []) h
  exact ⟨m, by rw [Spine.nil_inv hs]⟩

/-- A spine of two arguments. -/
theorem Spine.two {src f x y : Expr} (h : Spine src f [x, y]) :
    ∃ m m₁, src = .app m (.app m₁ f x) y := by
  obtain ⟨m, s', rfl, hs⟩ := Spine.snoc_inv (args := [x]) h
  obtain ⟨m₁, rfl⟩ := Spine.one hs
  exact ⟨m, m₁, rfl⟩

/-- A spine of three arguments. -/
theorem Spine.three {src f x y z : Expr} (h : Spine src f [x, y, z]) :
    ∃ m m₁ m₂, src = .app m (.app m₁ (.app m₂ f x) y) z := by
  obtain ⟨m, s', rfl, hs⟩ := Spine.snoc_inv (args := [x, y]) h
  obtain ⟨m₁, m₂, rfl⟩ := Spine.two hs
  exact ⟨m, m₁, m₂, rfl⟩

/-- A carrier without a range constraint is SMT-LIB's. -/
theorem constraint_none {m : ExprSourceLoc} {c : Carrier} {x : Expr}
    (h : constraint? m c x = .ok none) : c = .smt := by
  unfold constraint? at h
  split at h
  · rename_i henc; cases c <;> simp_all [encOf]
  · simp only [bind_ok, pure_ok, reduceCtorEq, and_false, exists_false] at h
  · simp only [bind_ok, pure_ok, reduceCtorEq, and_false, exists_false] at h

/-! ### Clean translations -/

/-- What `trExpr_tr` asks of a resolved translation: no non-SMT string and no placeholder. -/
@[expose] def Clean (P : String) (e : Expr) : Prop :=
  exprHasNonSmtStr e = false ∧ markFree P e = true

/-- An application is clean when its function and argument are. -/
theorem clean_app {m : ExprSourceLoc} {f a : Expr} :
    Clean P (.app m f a) ↔ Clean P f ∧ Clean P a := by
  simp only [Clean, exprHasNonSmtStr, markFree, LExpr.getOps, List.all_append,
    Bool.or_eq_false_iff, Bool.and_eq_true]
  constructor <;> intro h <;> simp_all

/-- A conditional is clean when its three parts are. -/
theorem clean_ite {m : ExprSourceLoc} {c t f : Expr} :
    Clean P (.ite m c t f) ↔ Clean P c ∧ Clean P t ∧ Clean P f := by
  simp only [Clean, exprHasNonSmtStr, markFree, LExpr.getOps, List.all_append,
    Bool.or_eq_false_iff, Bool.and_eq_true]
  constructor <;> intro h <;> simp_all

/-- An equality is clean when its two sides are. -/
theorem clean_eq {m : ExprSourceLoc} {a b : Expr} :
    Clean P (.eq m a b) ↔ Clean P a ∧ Clean P b := by
  simp only [Clean, exprHasNonSmtStr, markFree, LExpr.getOps, List.all_append,
    Bool.or_eq_false_iff, Bool.and_eq_true]
  constructor <;> intro h <;> simp_all

/-- An application spine is clean when its function and arguments are. -/
theorem clean_mkApp {m : ExprSourceLoc} :
    ∀ {f : Expr} {as : List Expr}, Clean P (LExpr.mkApp m f as) ↔ Clean P f ∧ ∀ a ∈ as, Clean P a
  | f, [] => by simp [LExpr.mkApp]
  | f, a :: as => by
    simp only [LExpr.mkApp, List.mem_cons, forall_eq_or_imp]
    rw [clean_mkApp, clean_app]
    constructor <;> intro h <;> simp_all

/-- A lambda is clean when its binder holds no non-SMT string and its body is clean. -/
theorem clean_abs {m : ExprSourceLoc} {n : String} {ty : Option LMonoTy} {b : Expr} :
    Clean P (.abs m n ty b) ↔ exprHasNonSmtStr (.abs m n ty b) = false ∧ Clean P b := by
  simp only [Clean, exprHasNonSmtStr, markFree, LExpr.getOps, Bool.or_eq_false_iff]
  constructor <;> intro h <;> simp_all

/-- The trigger and body of a clean quantifier are clean. -/
theorem clean_quant {m : ExprSourceLoc} {k : QuantifierKind} {n : String} {ty : Option LMonoTy}
    {tr b : Expr} : Clean P (.quant m k n ty tr b) → Clean P tr ∧ Clean P b := by
  simp only [Clean, exprHasNonSmtStr, markFree, LExpr.getOps, List.all_append,
    Bool.or_eq_false_iff, Bool.and_eq_true]
  intro h; simp_all

/-- Translated arguments whose resolutions are clean are related pointwise. -/
theorem rel₂_of_args {inTrigger : Bool} {Δ : List LMonoTy} (idx : AbsKey → Option Nat) :
    ∀ {args : List (Expr × Expr)},
      (∀ p ∈ args, Clean P (absRes P idx p.2) → TrB P T F inTrigger Δ p.1 (absRes P idx p.2)) →
      (∀ p ∈ args, Clean P (absRes P idx p.2)) →
      List.Rel₂ (TrB P T F inTrigger Δ) (args.map (·.1)) ((args.map (·.2)).map (absRes P idx))
  | [], _, _ => .nil
  | p :: _, hP, hc =>
    .cons (hP p List.mem_cons_self (hc p List.mem_cons_self))
      (rel₂_of_args idx (fun q hq => hP q (List.mem_cons_of_mem _ hq))
        (fun q hq => hc q (List.mem_cons_of_mem _ hq)))

/-- The argument of a regex membership is clean when the membership is. -/
theorem clean_inRx {m : ExprSourceLoc} {x e : Expr} {r : Rx} (h : inRx m x r = .ok e)
    (hc : Clean P e) : Clean P x := by
  simp only [inRx, bind_ok, pure_ok] at h
  obtain ⟨y, _, rfl⟩ := h
  simp only [app, clean_mkApp] at hc
  exact hc.2 x (by simp)

/-- **The arguments of a clean `trOp?` translation are clean.** -/
theorem clean_trOp_args {m : ExprSourceLoc} {c : Carrier} {op : String} {args : List Expr}
    {e' : Expr} (h : trOp? P m c op args = .ok (some e')) (hm : Clean P e') :
    ∀ a ∈ args, Clean P a := by
  unfold trOp? at h
  split at h
  all_goals try (simp [pure_ok] at h; done)
  all_goals (try split at h)
  all_goals (try split at h)
  all_goals try (simp [pure_ok] at h; done)
  all_goals (
    simp only [pure_ok, bind_ok, Option.some.injEq] at h
    repeat (obtain ⟨_, _, h⟩ := h)
    try subst h
    try (obtain ⟨_, _, rfl⟩ := smtLit_eq ‹smtLit _ _ = _›)
    try simp only [app, clean_mkApp, clean_ite, clean_eq, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, intLit, twice, inBounds] at hm
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    first
    | (rcases ha with rfl | rfl | rfl <;> simp_all [clean_mkApp] <;> done)
    | (rcases ha with rfl | rfl | rfl <;> exact clean_inRx ‹inRx _ _ _ = _› hm)
    | (rcases ha with rfl | rfl | rfl <;> exact clean_inRx ‹inRx _ _ _ = _› (by simp_all)))

/-! ### The placeholders `abstractAt` writes, resolved -/

/-- Past `n + 1` arrows is one arrow past `n` arrows. -/
theorem arrowResult_succ' : ∀ (n : Nat) (t : LMonoTy),
    LMonoTy.arrowResult (n + 1) t = LMonoTy.arrowResult 1 (LMonoTy.arrowResult n t)
  | 0, t => by simp [LMonoTy.arrowResult]
  | n + 1, t => by
    by_cases h : ∃ a t', t = .tcons "arrow" [a, t']
    · obtain ⟨a, t', rfl⟩ := h
      simp only [LMonoTy.arrowResult]
      exact arrowResult_succ' n t'
    · have h1 : ∀ k, LMonoTy.arrowResult (k + 1) t = t := by
        intro k; unfold LMonoTy.arrowResult; split <;> simp_all
      rw [h1, h1, (h1 0).symm.trans (h1 0)]; exact (h1 0).symm

/-- **The type of a spine** is its function's, past as many arrows as it has arguments. -/
theorem Spine.typed_result {Δ : List LMonoTy} {f : Expr} {t : LMonoTy}
    (hf : LExpr.HasTypeA (T := CoreLParams) Δ f t) :
    ∀ {src : Expr} {args : List Expr}, Spine src f args →
      ∀ {τ : LMonoTy}, LExpr.HasTypeA (T := CoreLParams) Δ src τ →
        τ = LMonoTy.arrowResult args.length t
  | _, _, .nil, _, h => by simpa [LMonoTy.arrowResult] using HasTypeA_unique h hf
  | _, _, .snoc hs, _, h => by
    cases h with
    | app hg _ =>
      have := Spine.typed_result hf hs hg
      rw [List.length_append, List.length_singleton, arrowResult_succ', ← this]
      rfl

/-- The length of a list `mapM` builds in `Except`. -/
theorem except_mapM_length {ε α β : Type} {f : α → Except ε β} :
    ∀ {as : List α} {bs : List β}, as.mapM f = .ok bs → bs.length = as.length
  | [], bs, h => by
    simp only [List.mapM_nil, pure_ok] at h; subst h; rfl
  | a :: as, bs, h => by
    simp only [List.mapM_cons, bind_ok, pure_ok] at h
    obtain ⟨b, _, bs', hbs, rfl⟩ := h
    simp [except_mapM_length hbs]

/-- **What `abstractAt` writes**: the term itself when it holds a non-SMT string and has a value
    or a variable of function type, or the placeholder applied to the term and to one translated
    variable per variable it reads. -/
theorem abstractAt_cases {Δ? : Option (List LMonoTy)} {m : ExprSourceLoc} {ty : LMonoTy}
    {e o : Expr} (h : abstractAt P Δ? m ty e = .ok o) :
    (o = e ∧ exprHasNonSmtStr e = true) ∨
      ∃ sig atoms', o = LExpr.mkApp m (.op m ⟨absMark P, ()⟩ (some (LMonoTy.arrow ty sig))) (e :: atoms') ∧
        atoms'.length = (absAtoms e).length := by
  unfold abstractAt at h
  simp only [bind_ok] at h
  obtain ⟨tgt, _, args, hargs, h⟩ := h
  split at h
  · split at h
    · simp only [pure_ok] at h; exact .inl ⟨h.symm, ‹_›⟩
    · cases h
  · simp only [pure_ok] at h
    refine .inr ⟨_, args.map (·.1), h.symm, ?_⟩
    rw [List.length_map, except_mapM_length hargs]

/-- An application has no placeholder when its function and argument have none. -/
theorem markFree_app {m : ExprSourceLoc} {f a : Expr} :
    markFree P (.app m f a) = (markFree P f && markFree P a) := by
  simp [markFree, List.all_append]

/-- The spine reader of `absSite?` at the placeholder. -/
private theorem absSite_go_mark {m : ExprSourceLoc} {ty sig : LMonoTy} (src : Expr)
    (args : List Expr) :
    absSite?.go P (.op m ⟨absMark P, ()⟩ (some (LMonoTy.arrow ty sig))) (src :: args) =
      if args.length = (absAtoms src).length then some (src, sig, args) else none := by
  unfold absSite?.go
  simp [LMonoTy.arrow]

/-- **A placeholder applied to too few arguments stays a placeholder** under `absRes`. -/
private theorem absRes_mark_prefix (idx : AbsKey → Option Nat) {m : ExprSourceLoc}
    {ty sig : LMonoTy} :
    ∀ (R : List Expr), (∀ e rest, R.reverse = e :: rest → rest.length < (absAtoms e).length) →
      markFree P (absRes P idx
        (LExpr.mkApp m (.op m ⟨absMark P, ()⟩ (some (LMonoTy.arrow ty sig))) R.reverse)) = false
  | [], _ => by simp [LExpr.mkApp, absRes, markFree]
  | b :: R, hR => by
    simp only [List.reverse_cons]
    rw [LExpr.mkApp_append]
    simp only [LExpr.mkApp]
    have hs : absSite? P (.app m (LExpr.mkApp m (.op m ⟨absMark P, ()⟩
        (some (LMonoTy.arrow ty sig))) R.reverse) b) = none := by
      unfold absSite?
      rw [absSite_go_app, absSite_go_mkApp]
      cases hr : R.reverse with
      | nil =>
        have := hR b [] (by simp [hr])
        rw [List.nil_append, absSite_go_mark]
        split
        · simp at *; omega
        · rfl
      | cons e rest =>
        have := hR e (rest ++ [b]) (by simp [hr])
        rw [List.cons_append, absSite_go_mark]
        split
        · simp at *; omega
        · rfl
    rw [absRes, hs]
    simp only
    rw [markFree_app, absRes_mark_prefix idx R (fun e rest he => by
      have := hR e (rest ++ [b]) (by simp [he])
      simp only [List.length_append, List.length_singleton] at this; omega)]
    rfl

/-- **How `absRes` resolves a placeholder**: to its function when `idx` numbers its key, and to
    an expression still holding the placeholder otherwise. -/
theorem absRes_placeholder (idx : AbsKey → Option Nat) {m : ExprSourceLoc} {ty sig : LMonoTy}
    {e : Expr} {atoms' : List Expr} (hlen : atoms'.length = (absAtoms e).length) :
    (∀ n, idx ⟨e, sig⟩ = some n →
      absRes P idx (LExpr.mkApp m (.op m ⟨absMark P, ()⟩ (some (LMonoTy.arrow ty sig))) (e :: atoms')) =
        LExpr.mkApp m (.op m ⟨absName P n, ()⟩ (some sig)) atoms') ∧
    (idx ⟨e, sig⟩ = none → markFree P (absRes P idx
      (LExpr.mkApp m (.op m ⟨absMark P, ()⟩ (some (LMonoTy.arrow ty sig))) (e :: atoms'))) = false) := by
  obtain ⟨R, b, hRb⟩ : ∃ R b, e :: atoms' = (b :: R).reverse := by
    refine ⟨((e :: atoms').reverse.tail), (e :: atoms').reverse.head (by simp), ?_⟩
    rw [List.cons_head_tail, List.reverse_reverse]
  have hsite : absSite? P (LExpr.mkApp m (.op m ⟨absMark P, ()⟩ (some (LMonoTy.arrow ty sig)))
      (e :: atoms')) = some (e, sig, atoms') := by
    unfold absSite?
    rw [absSite_go_mkApp, List.append_nil, absSite_go_mark]; simp [hlen]
  rw [hRb] at hsite ⊢
  simp only [List.reverse_cons] at hsite ⊢
  rw [LExpr.mkApp_append] at hsite ⊢
  simp only [LExpr.mkApp] at hsite ⊢
  refine ⟨fun n hn => ?_, fun hn => ?_⟩
  · rw [absRes, hsite]; simp only [hn]
  · rw [absRes, hsite]
    simp only [hn]
    rw [markFree_app, absRes_mark_prefix idx R (fun e' rest he => by
      have h2 : e :: atoms' = e' :: (rest ++ [b]) := by rw [hRb]; simp [he]
      simp only [List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      simp only [List.length_append, List.length_singleton] at hlen; omega)]
    rfl

/-- **A term `abstractAt` writes, resolved, is a translation** (`TrB.abstr`) of any term equal
    to the abstracted one up to metadata, when the resolution is clean and `idx` numbers only keys
    of `T`. -/
theorem abstractAt_tr {inTrigger : Bool} {Δ : List LMonoTy} {m : ExprSourceLoc} {ty : LMonoTy}
    {e e₀ o : Expr} (idx : AbsKey → Option Nat) (hidx : ∀ k n, idx k = some n → T[n]? = some k)
    (hty : LExpr.HasTypeA (T := CoreLParams) Δ e ty) (hmeta : e.eraseMetadata = e₀.eraseMetadata)
    (hmf : markFree P e₀ = true)
    (h : abstractAt P (some Δ) m ty e₀ = .ok o) (hc : Clean P (absRes P idx o)) :
    TrB P T F inTrigger Δ e (absRes P idx o) := by
  rcases abstractAt_cases h with ⟨rfl, hns⟩ | ⟨sig, atoms', rfl, hlen⟩
  · rw [absRes_of_markFree idx hmf] at hc; rw [hc.1] at hns; cases hns
  · obtain ⟨hsome, hnone⟩ := absRes_placeholder (P := P) idx (m := m) (ty := ty) (sig := sig) hlen
    cases hn : idx ⟨e₀, sig⟩ with
    | some n => rw [hsome n hn]; exact .abstr hty hmeta h (hidx _ _ hn)
    | none => have h2 := hc.2; rw [hnone hn] at h2; cases h2

/-- A lambda has no placeholder when its body has none. -/
theorem markFree_abs {m : ExprSourceLoc} {n : String} {ty : Option LMonoTy} {b : Expr} :
    markFree P (.abs m n ty b) = markFree P b := by simp [markFree]
/-- A quantifier has no placeholder when its trigger and body have none. -/
theorem markFree_quant {m : ExprSourceLoc} {k : QuantifierKind} {n : String}
    {ty : Option LMonoTy} {tr b : Expr} :
    markFree P (.quant m k n ty tr b) = (markFree P tr && markFree P b) := by
  simp [markFree, List.all_append]
/-- A conditional has no placeholder when its three parts have none. -/
theorem markFree_ite {m : ExprSourceLoc} {c t f : Expr} :
    markFree P (.ite m c t f) = (markFree P c && markFree P t && markFree P f) := by
  simp [markFree, List.all_append, Bool.and_assoc]
/-- An equality has no placeholder when its two sides have none. -/
theorem markFree_eq {m : ExprSourceLoc} {a b : Expr} :
    markFree P (.eq m a b) = (markFree P a && markFree P b) := by
  simp [markFree, List.all_append]
/-- An operator is no placeholder when its name is not the placeholder's. -/
theorem markFree_op {m : ExprSourceLoc} {o : CoreIdent} {ty : Option LMonoTy} :
    markFree P (.op m o ty) = (o.name != absMark P) := by simp [markFree]

/-- The function and the arguments of a spine with no placeholder have none. -/
theorem Spine.markFree : ∀ {src f : Expr} {args : List Expr}, Spine src f args →
    markFree P src = true → markFree P f = true ∧ ∀ a ∈ args, markFree P a = true
  | _, _, _, .nil, h => ⟨h, by simp⟩
  | _, _, _, .snoc hs, h => by
    rw [markFree_app, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := Spine.markFree hs h.1
    refine ⟨h1, fun a ha => ?_⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ha | rfl
    · exact h2 a ha
    · exact h.2

/-- `absRes` goes through a lambda. -/
@[simp] theorem absRes_abs (idx : AbsKey → Option Nat) {m : ExprSourceLoc} {n : String}
    {ty : Option LMonoTy} {b : Expr} : absRes P idx (.abs m n ty b) = .abs m n ty (absRes P idx b) :=
  rfl
/-- `absRes` goes through a quantifier. -/
@[simp] theorem absRes_quant (idx : AbsKey → Option Nat) {m : ExprSourceLoc} {k : QuantifierKind}
    {n : String} {ty : Option LMonoTy} {tr b : Expr} :
    absRes P idx (.quant m k n ty tr b) = .quant m k n ty (absRes P idx tr) (absRes P idx b) := rfl
/-- `absRes` keeps a bound variable. -/
@[simp] theorem absRes_bvar (idx : AbsKey → Option Nat) {m : ExprSourceLoc} {i : Nat} :
    absRes P idx (.bvar m i) = .bvar m i := rfl
/-- `absRes` keeps a free variable. -/
@[simp] theorem absRes_fvar (idx : AbsKey → Option Nat) {m : ExprSourceLoc} {x : CoreIdent}
    {ty : Option LMonoTy} : absRes P idx (.read m x ty) = .read m x ty := rfl
/-- `absRes` keeps an operator. -/
@[simp] theorem absRes_op (idx : AbsKey → Option Nat) {m : ExprSourceLoc} {o : CoreIdent}
    {ty : Option LMonoTy} : absRes P idx (.op m o ty) = .op m o ty := rfl

/-- **The range constraint of a variable has no placeholder.** -/
theorem absRes_constraint (idx : AbsKey → Option Nat) {m : ExprSourceLoc} {c : Carrier}
    {x cst : Expr} (h : constraint? m c x = .ok (some cst)) (hx : absRes P idx x = x) :
    absRes P idx cst = cst := by
  unfold constraint? at h
  split at h
  · cases h
  · simp only [bind_ok, pure_ok, Option.some.injEq] at h
    obtain ⟨w, hw, rfl⟩ := h
    have := absRes_inRx (P := P) idx hw
    rw [hx, hw] at this
    exact (Except.ok.inj this).symm
  · simp only [bind_ok, pure_ok, Option.some.injEq] at h
    obtain ⟨w, hw, rfl⟩ := h
    have := absRes_inRx (P := P) idx hw
    rw [hx, hw] at this
    have hw' := (Except.ok.inj this).symm
    have hR : ∀ {n : String} {mo : ExprSourceLoc} {t : Option LMonoTy} (as : List Expr),
        (".Abs".toList.isSuffixOf n.toList) = false →
        absRes P idx (app m (.op mo ⟨n, ()⟩ t) as) = app m (.op mo ⟨n, ()⟩ t) (as.map (absRes P idx)) :=
      fun as h => absRes_app_op h idx as
    simp only [boolAndOp_eq, intModOp_eq, strLengthOp_eq, intLit]
    repeat (first
      | rw [hR _ (by decide)]
      | simp only [List.map_cons, List.map_nil, hw', absRes_eq, absRes_const, hx])

/-- **A placeholder applied to more arguments than its term reads is no site**, nor a term
    `abstractAt` keeps that heads no site. -/
private theorem absSite_go_abstractAt {Δ? : Option (List LMonoTy)} {m : ExprSourceLoc} {ty : LMonoTy}
    {e o : Expr} (h : abstractAt P Δ? m ty e = .ok o)
    (he : ∀ a args, absSite?.go P e (a :: args) = none) :
    ∀ a args, absSite?.go P o (a :: args) = none := by
  rcases abstractAt_cases h with ⟨rfl, _⟩ | ⟨sig, atoms', rfl, hlen⟩
  · exact he
  · intro a args
    rw [absSite_go_mkApp, List.cons_append, absSite_go_mark]
    split
    · rename_i hl; simp at hl; omega
    · rfl

/-- **The translation of a head that is neither an application nor an operator is no site**
    under more arguments. -/
private theorem absSite_go_trExprIn {Δ? : Option (List LMonoTy)} {f f' : Expr}
    (hnapp : ∀ m g b, f ≠ .app m g b) (hnop : ∀ mo o ty, f ≠ .op mo o ty)
    (h : trExprIn P Δ? f = .ok f') : ∀ a args, absSite?.go P f' (a :: args) = none := by
  have hf : ∀ a args, absSite?.go P f (a :: args) = none := by
    intro a args
    cases f <;> first | rfl | exact absurd rfl (hnapp _ _ _) | exact absurd rfl (hnop _ _ _)
  revert h
  cases f with
  | app => exact absurd rfl (hnapp _ _ _)
  | op => exact absurd rfl (hnop _ _ _)
  | const m c =>
    intro h
    rw [trExprIn.eq_def] at h
    dsimp only at h
    split at h
    · cases h; intro _ _; rfl
    · exact absSite_go_abstractAt h hf
  | bvar m i =>
    intro h; rw [trExprIn.eq_def] at h; cases h; intro _ _; rfl
  | read m x ty =>
    intro h; rw [trExprIn.eq_def] at h; dsimp only at h
    simp only [bind_ok, pure_ok] at h; obtain ⟨_, _, rfl⟩ := h; intro _ _; rfl
  | abs m n ty b =>
    intro h; rw [trExprIn.eq_def] at h; dsimp only at h
    simp only [bind_ok, pure_ok] at h; obtain ⟨_, _, _, _, rfl⟩ := h; intro _ _; rfl
  | ite m c t e =>
    intro h; rw [trExprIn.eq_def] at h; dsimp only at h
    simp only [bind_ok, pure_ok] at h; obtain ⟨_, _, _, _, _, _, rfl⟩ := h; intro _ _; rfl
  | eq m a b =>
    intro h; rw [trExprIn.eq_def] at h; dsimp only at h
    simp only [bind_ok] at h; obtain ⟨_, _, _, _, h⟩ := h
    split at h
    · simp only [pure_ok] at h; subst h; intro _ _; rfl
    · exact absSite_go_abstractAt h hf
  | quant m k n ty tr b =>
    intro h; rw [trExprIn.eq_def] at h; dsimp only at h
    simp only [bind_ok] at h; obtain ⟨_, _, _, _, h⟩ := h
    split at h
    · split at h
      · simp only [bind_ok] at h; obtain ⟨_, _, h⟩ := h
        split at h <;> (simp only [pure_ok] at h; subst h; intro _ _; rfl)
      · split at h
        · exact absSite_go_abstractAt h hf
        · simp only [pure_ok] at h; subst h; intro _ _; rfl
    · cases h

/-- A guard of a partial `Sequence` operation is not the placeholder. -/
theorem seqGuardName_ne_absMark (n : String) (a : LMonoTy) : seqGuardName P n a ≠ absMark P := by
  intro h
  have := congrArg String.length h
  simp only [seqGuardName, seqGuardPrefix, seqOffPrefix, absMark, String.length_append] at this
  have h1 : ".SeqOff.".length = 8 := rfl
  have h2 : "in.".length = 3 := rfl
  have h3 : ".Abs".length = 4 := rfl
  omega

/-- A spine is, up to metadata, its function applied to its arguments by `mkApp`. -/
theorem Spine.eraseMetadata {m : ExprSourceLoc} :
    ∀ {src f : Expr} {args : List Expr}, Spine src f args →
      src.eraseMetadata = (LExpr.mkApp m f args).eraseMetadata
  | _, _, _, .nil => rfl
  | _, _, _, .snoc (args := args) (a := a) hs => by
    rw [LExpr.mkApp_append]
    simp only [LExpr.mkApp, LExpr.eraseMetadata, LExpr.replaceMetadata]
    have := Spine.eraseMetadata (m := m) hs
    simp only [LExpr.eraseMetadata] at this
    rw [this]

/-- Terms equal up to metadata hold the same operators. -/
theorem markFree_of_eraseMetadata {e e₀ : Expr} (he : e.eraseMetadata = e₀.eraseMetadata)
    (h : markFree P e = true) : markFree P e₀ = true := by
  unfold LExpr.eraseMetadata at he
  simp only [markFree] at h ⊢
  rw [← Lambda.LExpr.Proofs.getOps_replaceMetadata e₀ (fun _ => ()), ← he, Lambda.LExpr.Proofs.getOps_replaceMetadata]
  exact h

open LExpr in
/-- The tail of `trApp` at an operation of a non-SMT carrier, once its arity is checked and its
    folding has not fired: `trOp?`'s translation, related by `Tr.op1`, `Tr.op2` or `Tr.op3`, or
    a term with no exact translation (`abstractAt_tr`). -/
theorem trApp_op_tail {inTrigger : Bool} {Δ : List LMonoTy} {m mo : ExprSourceLoc} {o : CoreIdent}
    {t : LMonoTy} {args : List (Expr × Expr)} {src e' : Expr}
    (idx : AbsKey → Option Nat) (hidx : ∀ k n, idx k = some n → T[n]? = some k)
    (hnames : ∀ pfx op c, o.name.splitOn "." = [pfx, op] → carrierOfPrefix? pfx = some c →
      o.name = opName c op ∧ ∃ t', some t = some t' ∧ opTy c op = some t')
    (hlen : ¬(args.length != arity t) = true)
    (hsp : Spine src (.op mo o (some t)) (args.map (·.1)))
    (hty : HasTypeA (T := CoreLParams) Δ src (LMonoTy.arrowResult args.length t))
    (hmf : markFree P src = true)
    (hP : ∀ p ∈ args, Clean P (absRes P idx p.2) → TrB P T F inTrigger Δ p.1 (absRes P idx p.2))
    (htr : (match o.name.splitOn "." with
      | [pfx, opn] =>
        match carrierOfPrefix? pfx with
        | some c => do
          match ← trOp? P m c opn (args.map (·.2)) with
          | some e' => return e'
          | none => (abstractAt P (some Δ) m (LMonoTy.arrowResult args.length t)
              (LExpr.mkApp m (.op mo o (some t)) (args.map (·.1))))
        | none => abstractAt P (some Δ) m (LMonoTy.arrowResult args.length t)
            (LExpr.mkApp m (.op mo o (some t)) (args.map (·.1)))
      | _ => abstractAt P (some Δ) m (LMonoTy.arrowResult args.length t)
          (LExpr.mkApp m (.op mo o (some t)) (args.map (·.1)))) = Except.ok e')
    (hc : Clean P (absRes P idx e')) : TrB P T F inTrigger Δ src (absRes P idx e') := by
  have hmeta := Spine.eraseMetadata (m := m) hsp
  have habs := fun {o'} (h : abstractAt P (some Δ) m (LMonoTy.arrowResult args.length t)
      (LExpr.mkApp m (.op mo o (some t)) (args.map (·.1))) = .ok o')
      (hc : Clean P (absRes P idx o')) =>
    abstractAt_tr (F := F) (inTrigger := inTrigger) idx hidx hty hmeta
      (markFree_of_eraseMetadata hmeta hmf)
      h hc
  split at htr
  · rename_i pfx op hsplit
    split at htr
    · rename_i c hc'
      simp only [bind_ok] at htr
      obtain ⟨r, hr, htr⟩ := htr
      split at htr
      · simp only [pure_ok] at htr
        subst htr
        rename_i e''
        obtain ⟨hname, t', hsome, hopTy⟩ := hnames pfx op c hsplit hc'
        cases hsome
        have hr' := absRes_trOp idx hr
        have harg := clean_trOp_args hr' hc
        have hlen' : args.length = arity t := by simpa using hlen
        rcases arity_opTy hopTy with h1 | h1 | h1 <;> rw [h1] at hlen'
        · match args, hlen' with
          | [(x, x')], _ =>
            obtain ⟨m₁, rfl⟩ := Spine.one hsp
            simp only [List.map_cons, List.map_nil] at hr' harg
            exact .op1 hname hopTy (hP _ List.mem_cons_self (harg _ List.mem_cons_self)) hr'
        · match args, hlen' with
          | [(x, x'), (y, y')], _ =>
            obtain ⟨m₁, m₂, rfl⟩ := Spine.two hsp
            simp only [List.map_cons, List.map_nil] at hr' harg
            exact .op2 hname hopTy (hP _ (by simp) (harg _ (by simp)))
              (hP _ (by simp) (harg _ (by simp))) hr'
        · match args, hlen' with
          | [(x, x'), (y, y'), (z, z')], _ =>
            obtain ⟨m₁, m₂, m₃, rfl⟩ := Spine.three hsp
            simp only [List.map_cons, List.map_nil] at hr' harg
            exact .op3 hname hopTy (hP _ (by simp) (harg _ (by simp)))
              (hP _ (by simp) (harg _ (by simp))) (hP _ (by simp) (harg _ (by simp))) hr'
      · exact habs htr hc
    · exact habs htr hc
  · exact habs htr hc

/-
Theorem (`trExpr_tr`, with `trApp_tr` for application spines): if `Cov F Δ e`, `e : τ` in `Δ`,
`e` holds no placeholder, `trExprIn P (some Δ) e = .ok e'` and the resolution `absRes P idx e'`
of its placeholders is clean (`Clean`), then `Tr P T F Δ e (absRes P idx e')`, for a numbering
`idx` of keys of `T` and a root `P` that does not start as a copy's name does.

Proof: by mutual recursion on the `Cov` and `CovApp` derivations, unfolding `trExprIn` and
`trAppIn`; under a binder of annotation `t` the phase's context is `t :: Δ` (`pushCtx`), as in
`Cov`. A branch that abstracts its term (`abstractAt`: an operation of a non-SMT carrier used as
a value, a `cmpUnsafe` operator, an undecided equality, a quantifier over a type holding a
non-SMT string, a constant with no translation) gives `Tr.abstr` (`abstractAt_tr`): the
resolved placeholder is the table's function, since an unresolved one is not clean.
  case const, op, fvar, bvar, abs, ite: the equation of `trExprIn`, `trTy` agreeing with
    `trMono` (`trTy_ok`); `absRes` goes through the node.
  case eq: the phase's check `eqDecided` passed; the type it read off an operand's annotations
    is the operands' type (`annotTy_sound`), so it is `eqSafe` (`eqSafe_of_eqDecided`).
  case quant: by the carrier of the binder type: a carrier with a constraint gives `quantStr`
    (the constraint holds no placeholder, `absRes_constraint`), SMT-LIB's (`constraint_none`)
    and a type without a non-SMT string give `quant`.
  case app: `trApp` collects the spine `f a₁ … aₙ` (`Spine`, `Spine.app_head`):
    1. an operation of a non-SMT carrier at the head: the arity check and `Cov`'s no-folding
       conditions leave `trOp?`, whose translation is `Tr.op1`/`op2`/`op3` (`trApp_op_tail`;
       `trOp?` commutes with `absRes`, `absRes_trOp`), each argument clean
       (`clean_trOp_args`);
    2. a partial `Sequence` operation at a carrier site: its guard (`Tr.seq2`, `Tr.seq3`);
    3. another operator, or another head: the spine of `Tr.app`s over `Tr.op` or the head's own
       translation (`tr_spine`); `absRes` goes through the spine, whose head is no placeholder
       (`canonOp_ne_absMark`) or no site under more arguments (`absSite_go_trExprIn`).
-/
/-- The trigger `triggerOf` gives: the translation of the source trigger, or no trigger. -/
theorem triggerOf_cases {m : ExprSourceLoc} {tr t : Expr} {r : Except String Expr}
    (h : triggerOf m tr r = t) : (∃ t', r = .ok t' ∧ t = t') ∨ t = LExpr.noTrigger m := by
  cases r with
  | error => exact .inr h.symm
  | ok t' =>
    unfold triggerOf at h
    dsimp only at h
    split at h
    · exact .inl ⟨_, rfl, h.symm⟩
    · exact .inr h.symm

/-- An operator whose name is not of a copy's shape is named for the target as it is. -/
theorem canonOp_of_not_copy {o : CoreIdent} (ty : Option LMonoTy)
    (h : Core.NameMangling.copyPrefixOf? o.name = none) : canonOp o ty = o := by
  unfold canonOp
  split
  · split
    · simp [canonCopyName?, Core.NameMangling.demangleFuncNameAnyPrefix, h]
    · rfl
  · rfl

/-- `mapM` in `Option` keeps lengths. -/
theorem mapM_option_length {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {out : List β}, l.mapM f = some out → out.length = l.length
  | [], out, h => by simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; rfl
  | x :: xs, out, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨b, _, bs, hbs, rfl⟩ := h
    simp [mapM_option_length hbs]

/-- The prefix `copyPrefixOf?` reads starts with `$`. -/
theorem copyPrefixOf_head {name pfx : String}
    (h : Core.NameMangling.copyPrefixOf? name = some pfx) : pfx.toList.head? = some '$' := by
  unfold Core.NameMangling.copyPrefixOf? at h
  dsimp only at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true] at hc
    obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 hc.1
    rw [String.toList_ofList, ← ht]
    rfl
  · cases h

/-- **A name `canonCopyName?` gives is a copy's**: it starts with `$`. -/
theorem canonCopyName_head {o n : String} {ty : LMonoTy} (h : canonCopyName? o ty = some n) :
    n.toList.head? = some '$' := by
  unfold canonCopyName? at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨base, _⟩, _, pfx, hpfx, f, _, h⟩ := h
  split at h
  · cases h
  · rename_i hne
    simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨_, _, tys', htys, rfl⟩ := h
    have hlen : tys'.length = f.typeArgs.length := by
      simpa using mapM_option_length htys
    have hne' : tys'.isEmpty = false := by
      cases tys' with
      | nil => simp at hlen; exact absurd (List.isEmpty_iff.2 (List.length_eq_zero_iff.1 hlen.symm)) hne
      | cons _ _ => rfl
    simp only [Core.NameMangling.copyName, hne', Bool.false_eq_true, ↓reduceIte,
      String.toList_append, List.append_assoc]
    have hp := copyPrefixOf_head hpfx
    cases hl : pfx.toList with
    | nil => rw [hl] at hp; cases hp
    | cons c cs => rw [hl] at hp; simp only [List.head?_cons] at hp ⊢; exact hp

/-- A prefix ending at the first `#` holds no `#`. -/
theorem copyPrefixOf_noHash {n pfx : String} (h : Core.NameMangling.copyPrefixOf? n = some pfx) :
    '#' ∉ pfx.toList := by
  unfold Core.NameMangling.copyPrefixOf? at h
  dsimp only at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    rw [String.toList_ofList]
    intro hm
    have := (List.all_eq_true.1 (List.all_takeWhile (p := (· != '#')) (l := n.toList))) _ hm
    simp at this
  · cases h

/-- The prefix `copyPrefixOf?` reads off a name, read off a copy's name under it. -/
theorem copyPrefixOf_copyName {n pfx f : String} {ts : List LMonoTy}
    (h : Core.NameMangling.copyPrefixOf? n = some pfx) (hts : ts ≠ []) :
    Core.NameMangling.copyPrefixOf? (Core.NameMangling.copyName pfx f ts) = some pfx := by
  have hnh := copyPrefixOf_noHash h
  have hne : ts.isEmpty = false := by cases ts <;> simp_all
  have htw : (Core.NameMangling.copyName pfx f ts).toList.takeWhile (· != '#') = pfx.toList := by
    simp only [Core.NameMangling.copyName, hne, Bool.false_eq_true, ↓reduceIte,
      String.toList_append, Core.NameMangling.monoDelim, List.append_assoc]
    have : ∀ (l r : List Char), '#' ∉ l → (l ++ '#' :: r).takeWhile (· != '#') = l := by
      intro l r hl
      induction l with
      | nil => simp
      | cons c l ih =>
        simp only [List.mem_cons, not_or] at hl
        simp [Ne.symm hl.1, ih hl.2]
    exact this _ _ hnh
  unfold Core.NameMangling.copyPrefixOf? at h ⊢
  dsimp only at h ⊢
  rw [htw]
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    rename_i hc
    simp only [String.toList_ofList, hc, ↓reduceIte]
  · cases h

/-- **The base of a renamed copy**: a name of a copy of a polymorphic function of
    `Core.Factory`, read back as that function. -/
@[expose] def canonBase? (n : String) : Option String := do
  let (b, _) ← Core.NameMangling.demangleFuncNameAnyPrefix n
  let f ← Core.Factory[b]?
  if f.typeArgs.isEmpty then none
  return b

/-- **What `canonCopyName?` renames, and what it renames to**: a copy `o` of a polymorphic
    function `b` of `Core.Factory` at an instance `ty` of `b`'s signature, renamed to a name that
    is again a copy of `b`. -/
theorem canonCopyName_spec {o c : String} {ty : LMonoTy} (h : canonCopyName? o ty = some c) :
    ∃ b f σ, Core.Factory[b]? = some f ∧ f.typeArgs.isEmpty = false ∧
      canonBase? o = some b ∧ canonBase? c = some b ∧
      (f.inputs.foldr (fun (_, t) acc => LMonoTy.arrow t acc) f.output).subst σ = ty := by
  unfold canonCopyName? at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨b, rest⟩, hdm, pfx, hpfx, f, hf, h⟩ := h
  split at h
  · cases h
  · rename_i hne
    simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨σ, hσ, tys', htys, rfl⟩ := h
    have hlen : tys'.length = f.typeArgs.length := by simpa using mapM_option_length htys
    have htsne : tys' ≠ [] := by
      intro he; subst he
      exact hne (List.isEmpty_iff.2 (List.length_eq_zero_iff.1 hlen.symm))
    refine ⟨b, f, σ, hf, Bool.eq_false_iff.mpr hne, ?_, ?_, LMonoTy.matchSubst_sound hσ⟩
    · have hne' : ¬ f.typeArgs = [] := fun he => hne (by simp [he])
      simp [canonBase?, hdm, hf, hne']
    · have hne' : ¬ f.typeArgs = [] := fun he => hne (by simp [he])
      have hd : Core.NameMangling.demangleFuncNameAnyPrefix
          (Core.NameMangling.copyName pfx b tys') =
          some (b, Core.NameMangling.mangleTyArgs tys') := by
        simp only [Core.NameMangling.demangleFuncNameAnyPrefix,
          copyPrefixOf_copyName hpfx htsne, Option.bind_some]
        exact Core.NameMangling.demangleFuncName_copyName pfx b htsne
      simp [canonBase?, hd, hf, hne']

/-- **The name the translation gives an operator** is the operator's own, or a copy's. -/
theorem canonOp_cases (o : CoreIdent) (ty : Option LMonoTy) :
    canonOp o ty = o ∨ (canonOp o ty).name.toList.head? = some '$' := by
  unfold canonOp
  split
  · split
    · cases hc : canonCopyName? o.name _ with
      | none => exact .inl rfl
      | some n => exact .inr (canonCopyName_head hc)
    · exact .inl rfl
  · exact .inl rfl

/-- An operator that is no renamed copy's (`canonBase?`) is named for the target as it is. -/
theorem canonOp_of_canonBase_none {o : CoreIdent} (ty : Option LMonoTy)
    (h : canonBase? o.name = none) : canonOp o ty = o := by
  unfold canonOp
  split
  · split
    · cases hc : canonCopyName? o.name _ with
      | none => rfl
      | some c =>
        obtain ⟨b, -, -, -, -, hb, -⟩ := canonCopyName_spec hc
        rw [h] at hb; cases hb
    · rfl
  · rfl

/-- The target name of a copy is a copy of the same base. -/
theorem canonBase_canonOp {o : CoreIdent} (ty : Option LMonoTy) {b : String}
    (h : canonBase? o.name = some b) : canonBase? (canonOp o ty).name = some b := by
  unfold canonOp
  split
  · split
    · cases hc : canonCopyName? o.name _ with
      | none => exact h
      | some c =>
        obtain ⟨b', -, -, -, -, hb, hc', -⟩ := canonCopyName_spec hc
        rw [h] at hb; cases hb
        exact hc'
    · exact h
  · exact h

/-- **The name the translation gives an operator is not the placeholder**, for an operator that
    is not and a root that does not start as a copy does. -/
theorem canonOp_ne_absMark (hP0 : P.toList.head? ≠ some '$') {o : CoreIdent}
    {ty : Option LMonoTy} (ho : o.name ≠ absMark P) : (canonOp o ty).name ≠ absMark P := by
  rcases canonOp_cases o ty with h | h
  · rw [h]; exact ho
  · intro he
    rw [he] at h
    simp only [absMark, String.toList_append] at h
    cases hp : P.toList with
    | nil => rw [hp] at h; simp at h
    | cons c cs =>
      rw [hp] at h hP0
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h hP0
      exact hP0 (congrArg some h)

/-- `absRes` through the conjunct or premise a quantifier over a carrier adds. -/
theorem absRes_join (idx : AbsKey → Option Nat) {mc : ExprSourceLoc} {k : QuantifierKind}
    {cst b : Expr} (hcst : absRes P idx cst = cst) :
    absRes P idx (app mc (joinOp k) [cst, b]) = app mc (joinOp k) [cst, absRes P idx b] := by
  cases k <;> simp only [joinOp, boolImpliesOp_eq, boolAndOp_eq] <;>
    rw [absRes_app_op (by decide)] <;> simp [hcst]

/-- The body under a quantifier's range constraint is clean when the conjunction or implication is. -/
theorem clean_join {mc : ExprSourceLoc} {j cst b : Expr} (h : Clean P (app mc j [cst, b])) :
    Clean P b := by
  simp only [app, clean_mkApp] at h
  exact h.2 b (by simp)

open LExpr in
mutual
/-- **`trExprIn` follows the rules of `Tr`**: when it translates a well-typed expression with no
    placeholder that satisfies `Cov`, and the resolution of its translation by `idx` is clean,
    the expression and that resolution are related by `Tr`. -/
theorem trExpr_tr (hP0 : P.toList.head? ≠ some '$') (idx : AbsKey → Option Nat)
    (hidx : ∀ k n, idx k = some n → T[n]? = some k) :
    ∀ {inTrigger : Bool} {Δ : List LMonoTy} {e : Expr},
    Cov F Δ e → (inTrigger = false → triggerOpOutside e = false) →
    ∀ {τ : LMonoTy} {e' : Expr}, HasTypeA (T := CoreLParams) Δ e τ →
      trExprIn P (some Δ) e = .ok e' → markFree P e = true → Clean P (absRes P idx e') →
      TrB P T F inTrigger Δ e (absRes P idx e')
  | _, _, _, .const hdo, _, _, _, h, htr, hmf, hc => by
    rw [trExprIn.eq_def] at htr
    dsimp only at htr
    split at htr
    · cases htr; exact .const ‹_› hdo
    · have hτ : _ = _ := HasTypeA_unique h (.const (by cases h; assumption))
      subst hτ
      exact abstractAt_tr (F := F) idx hidx h rfl hmf htr hc
  | _, _, _, .op hinst, htg, _, _, h, htr, hmf, hc => by
    cases h
    rw [trExprIn.eq_def] at htr
    dsimp only at htr
    split at htr
    · exact abstractAt_tr (F := F) idx hidx .op rfl hmf htr hc
    · rename_i hn
      split at htr
      · exact abstractAt_tr (F := F) idx hidx .op rfl hmf htr hc
      · rename_i hcmp
        split at htr
        · exact abstractAt_tr (F := F) idx hidx .op rfl hmf htr hc
        rename_i hsq
        simp only [bind_ok, pure_ok] at htr
        obtain ⟨ty', hty', rfl⟩ := htr
        have hT := trTy_ok_of_trTyOpt hty'
        obtain rfl := trTyOpt_ok hty'
        rw [absRes_op]
        exact .op (Bool.eq_false_iff.mpr hn) (by simpa [triggerOpOutside] using htg)
          (Bool.eq_false_iff.mpr hcmp) (Option.not_isSome_iff_eq_none.1 hsq) hT (hinst _ rfl)
  | _, _, _, .bvar, _, _, _, _, htr, _, _ => by
    rw [trExprIn.eq_def] at htr
    dsimp only at htr
    cases htr; exact .bvar
  | _, _, _, .read, _, _, _, h, htr, _, _ => by
    rw [trExprIn.eq_def] at htr
    dsimp only at htr
    simp only [bind_ok, pure_ok] at htr
    obtain ⟨ty', hty', rfl⟩ := htr
    cases h
    have hT := trTy_ok_of_trTyOpt hty'
    obtain rfl := trTyOpt_ok hty'
    exact .read hT
  | _, _, _, .abs hb, htg, _, _, h, htr, hmf, hc => by
    rw [trExprIn.eq_def] at htr
    dsimp only at htr
    simp only [bind_ok, pure_ok] at htr
    obtain ⟨b', hb', ty', hty', rfl⟩ := htr
    obtain rfl := trTyOpt_ok hty'
    rw [absRes_abs] at hc ⊢
    cases h with
    | abs hbody =>
      exact .abs (trExpr_tr hP0 idx hidx hb (trig_sub htg) hbody (by simpa [pushCtx] using hb')
        (by simpa [markFree_abs] using hmf) (clean_abs.1 hc).2)
  | _, _, _, @Cov.quant _ Δ₀ m₀ k₀ n₀ t₀ tr₀ b₀ htrc hbc, htg, _, _, h, htr, hmf, hc => by
    rw [markFree_quant, Bool.and_eq_true] at hmf
    rw [trExprIn.eq_def] at htr
    dsimp only at htr
    simp only [bind_ok] at htr
    obtain ⟨body', hbody', ty', hty', rest⟩ := htr
    simp only [pushCtx] at hbody' rest
    obtain rfl := trTyOpt_ok hty'
    cases h with
    | quant htrT hbT =>
    -- The trigger: kept as its translation, or dropped.
    have htrig : ∀ trg, triggerOf m₀ tr₀ (trExprIn P (some (t₀ :: Δ₀)) tr₀) = trg →
        Clean P (absRes P idx trg) →
        (∃ tr', trExprIn P (some (t₀ :: Δ₀)) tr₀ = .ok tr' ∧ trg = tr' ∧
          TrB P T F true (t₀ :: Δ₀) tr₀ (absRes P idx tr')) ∨ trg = LExpr.noTrigger m₀ := by
      intro trg htt hct
      rcases triggerOf_cases htt with ⟨tr', htr', htrg⟩ | hn
      · rw [htrg] at hct
        exact .inl ⟨tr', htr', htrg,
          trExpr_tr hP0 idx hidx htrc (by intro h; cases h) htrT htr' hmf.1 hct⟩
      · exact .inr hn
    generalize htt : triggerOf m₀ tr₀ (trExprIn P (some (t₀ :: Δ₀)) tr₀) = trg at rest
    split at rest
    · rename_i c hc'
      simp only [bind_ok] at rest
      obtain ⟨x, hx, rest⟩ := rest
      split at rest
      · rename_i cst
        simp only [pure_ok] at rest
        subst rest
        have hcst : absRes P idx cst = cst := absRes_constraint idx hx rfl
        suffices H : ∀ k, Clean P (absRes P idx (quant m₀ k n₀ (some (trMono t₀)) trg
            (app m₀ (joinOp k) [cst, body']))) →
            TrB P T F _ Δ₀ (quant m₀ k n₀ (some t₀) tr₀ b₀) (absRes P idx
              (quant m₀ k n₀ (some (trMono t₀)) trg (app m₀ (joinOp k) [cst, body']))) by
          cases k₀ <;> exact H _ hc
        intro k hc
        rw [absRes_quant, absRes_join idx hcst] at hc ⊢
        obtain ⟨hct, hcb⟩ := clean_quant hc
        have hb := trExpr_tr hP0 idx hidx hbc (trig_sub htg) hbT hbody' hmf.2 (clean_join hcb)
        rcases htrig trg htt hct with ⟨tr', _, rfl, htr'⟩ | rfl
        · exact .quantStr hc' hx htr' hb
        · exact .quantStrNoTr hc' hx hb
      · simp only [pure_ok] at rest
        subst rest
        rw [absRes_quant] at hc ⊢
        obtain ⟨hct, hcb⟩ := clean_quant hc
        have hfree : tyHasNonSmtStr t₀ = false := by
          rw [carrierOfTy_some hc', constraint_none hx]; rfl
        have hb := trExpr_tr hP0 idx hidx hbc (trig_sub htg) hbT hbody' hmf.2 hcb
        rcases htrig trg htt hct with ⟨tr', _, rfl, htr'⟩ | rfl
        · exact .quant hfree htr' hb
        · exact .quantNoTr hfree hb
    · split at rest
      · exact abstractAt_tr (F := F) idx hidx (.quant htrT hbT) rfl
          (by rw [markFree_quant, hmf.1, hmf.2]; rfl) rest hc
      · simp only [pure_ok] at rest
        subst rest
        rw [absRes_quant] at hc ⊢
        obtain ⟨hct, hcb⟩ := clean_quant hc
        have hb := trExpr_tr hP0 idx hidx hbc (trig_sub htg) hbT hbody' hmf.2 hcb
        rcases htrig trg htt hct with ⟨tr', _, rfl, htr'⟩ | rfl
        · exact .quant (Bool.eq_false_iff.mpr ‹_›) htr' hb
        · exact .quantNoTr (Bool.eq_false_iff.mpr ‹_›) hb
  | _, _, _, @Cov.app _ _ m₀ f₀ a₀ hac hcov, htg, _, _, h, htr, hmf, hc => by
    rw [trExprIn.eq_def] at htr
    dsimp only at htr
    simp only [bind_ok] at htr
    obtain ⟨a', ha', htr'⟩ := htr
    have hma : markFree P a₀ = true := by
      rw [markFree_app, Bool.and_eq_true] at hmf; exact hmf.2
    cases h with
    | app hf ha =>
      have hsp : Spine (.app m₀ f₀ a₀) f₀ [a₀] := by
        simpa using Spine.snoc (args := []) (a := a₀) (m := m₀) (Spine.nil (f := f₀))
      exact trApp_tr hP0 idx hidx hcov [(_, a')] rfl hsp (.app hf ha) hmf
        (fun p hp hcp => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          subst hp
          exact trExpr_tr hP0 idx hidx hac (trig_sub htg) ha ha' hma hcp) htg htr' hc
  | _, _, _, .ite hc₁ ht hf, htg, _, _, h, htr, hmf, hc => by
    rw [trExprIn.eq_def] at htr
    dsimp only at htr
    simp only [bind_ok, pure_ok] at htr
    obtain ⟨c', hc', t', ht', f', hf', rfl⟩ := htr
    simp only [markFree_ite, Bool.and_eq_true] at hmf
    rw [absRes_ite, clean_ite] at hc
    rw [absRes_ite]
    cases h with
    | ite hcT htT hfT =>
      exact .ite (trExpr_tr hP0 idx hidx hc₁ (trig_sub htg) hcT hc' hmf.1.1 hc.1)
        (trExpr_tr hP0 idx hidx ht (trig_sub htg) htT ht' hmf.1.2 hc.2.1)
        (trExpr_tr hP0 idx hidx hf (trig_sub htg) hfT hf' hmf.2 hc.2.2)
  | _, _, _, .eq ha hb, htg, _, _, h, htr, hmf, hc => by
    rw [trExprIn.eq_def] at htr
    dsimp only at htr
    simp only [bind_ok] at htr
    obtain ⟨a', ha', b', hb', rest⟩ := htr
    split at rest
    · rename_i hd
      simp only [pure_ok] at rest
      subst rest
      simp only [markFree_eq, Bool.and_eq_true] at hmf
      rw [absRes_eq, clean_eq] at hc
      rw [absRes_eq]
      cases h with
      | eq haT hbT =>
        exact .eq (trExpr_tr hP0 idx hidx ha (trig_sub htg) haT ha' hmf.1 hc.1)
          (trExpr_tr hP0 idx hidx hb (trig_sub htg) hbT hb' hmf.2 hc.2)
          (fun _ ha₁ hb₁ => eqSafe_of_eqDecided hd ha₁ hb₁)
    · have hτ : _ = _ := HasTypeA_unique h (by cases h; exact .eq ‹_› ‹_›)
      subst hτ
      exact abstractAt_tr (F := F) idx hidx h rfl hmf rest hc
/-- **`trAppIn` follows the rules of `Tr`** on an application spine. -/
theorem trApp_tr (hP0 : P.toList.head? ≠ some '$') (idx : AbsKey → Option Nat)
    (hidx : ∀ k n, idx k = some n → T[n]? = some k) :
    ∀ {inTrigger : Bool} {Δ : List LMonoTy} {m : ExprSourceLoc} {f : Expr}
    {argsSrc : List Expr},
    CovApp F Δ m f argsSrc → ∀ (args : List (Expr × Expr)), args.map (·.1) = argsSrc →
      ∀ {src : Expr} {τ : LMonoTy} {e' : Expr}, Spine src f argsSrc →
        HasTypeA (T := CoreLParams) Δ src τ → markFree P src = true →
        (∀ p ∈ args, Clean P (absRes P idx p.2) → TrB P T F inTrigger Δ p.1 (absRes P idx p.2)) →
        (inTrigger = false → triggerOpOutside src = false) →
        trAppIn P (some Δ) m f args = .ok e' → Clean P (absRes P idx e') →
        TrB P T F inTrigger Δ src (absRes P idx e')
  | _, _, _, _, _, .app hb hcov, args, hargs, _, _, _, hsp, h, hmf, hP, htg, htr, hc => by
    rw [trAppIn] at htr
    simp only [bind_ok] at htr
    obtain ⟨b', hb', htr'⟩ := htr
    have hsp' := Spine.app_head hsp
    obtain ⟨_, hargT⟩ := Spine.typed hsp' h
    obtain ⟨tb, hbT⟩ := hargT _ List.mem_cons_self
    have hmb := (Spine.markFree hsp' hmf).2 _ List.mem_cons_self
    refine trApp_tr hP0 idx hidx hcov (_ :: args) (by simp [hargs]) hsp' h hmf ?_ htg htr' hc
    intro p hp hcp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact trExpr_tr hP0 idx hidx hb (fun hb => (Spine.trig hsp' (htg hb)).2 _ List.mem_cons_self)
        hbT hb' hmb hcp
    · exact hP p hp hcp
  | _, _, _, _, _, @CovApp.op _ Δ₀ m₀ mo o ty argsSrc hcond hseq hinst, args, hargs, src, τ, e',
      hsp, h, hmf, hP, htg, htr, hc => by
    subst hargs
    have hmeta := Spine.eraseMetadata (m := m₀) hsp
    have hmf₀ := markFree_of_eraseMetadata hmeta hmf
    have hho : o.name ≠ absMark P := by
      have := (Spine.markFree hsp hmf).1
      rw [markFree_op] at this
      simpa using this
    rw [trAppIn.eq_def] at htr
    dsimp only at htr
    split at htr
    · rename_i hn
      obtain ⟨hnames, hfold, hfold1⟩ := hcond hn
      split at htr
      · cases htr
      · rename_i t
        have hty := Spine.typed_result (Δ := Δ₀) .op hsp h
        subst hty
        rw [List.length_map] at h
        split at htr
        · exact abstractAt_tr (F := F) idx hidx h hmeta hmf₀ htr hc
        · rename_i hlen
          rw [hfold] at htr
          dsimp only at htr
          split at htr
          · rename_i c' hlit
            exfalso
            split at hlit
            · rename_i a a'
              rw [hfold1 a rfl] at hlit; cases hlit
            · cases hlit
          · exact trApp_op_tail idx hidx hnames hlen hsp h hmf hP htr hc
    · rename_i hn
      split at htr
      · split at htr
        · have hty := Spine.typed_result (Δ := Δ₀) .op hsp h
          subst hty
          rw [List.length_map] at h
          exact abstractAt_tr (F := F) idx hidx h hmeta hmf₀ htr hc
        · cases htr
      · rename_i hcmp
        split at htr
        · -- A partial `Sequence` operation at a carrier site: guarded (`Tr.seq2`, `Tr.seq3`).
          rename_i base b a t _ _ hsite
          have hty := Spine.typed_result (Δ := Δ₀) .op hsp h
          subst hty
          rw [List.length_map] at h
          split at htr
          · exact abstractAt_tr (F := F) idx hidx h hmeta hmf₀ htr hc
          rename_i hlen
          have hlen' : (List.map (fun x => x.1) args).length = arity t := by simpa using hlen
          obtain ⟨hsh, har, hes⟩ := hseq _ _ hsite rfl
          simp only [bind_ok] at htr
          obtain ⟨t', ht', htr⟩ := htr
          obtain rfl := trTy_ok t ht'
          have hT : ∃ t', trTy t = .ok t' := ⟨_, ht'⟩
          rcases har with h2 | h3
          · rw [h2, List.length_map] at hlen'
            match args, hlen' with
            | [(x, x'), (y, y')], _ =>
              obtain ⟨m₁, m₂, rfl⟩ := Spine.two hsp
              simp only [seqGuarded, List.map_cons, List.map_nil] at htr
              cases htr
              rw [absRes_mkApp_op (seqGuardName_ne_absMark _ _)] at hc ⊢
              simp only [List.map_cons, List.map_nil, clean_mkApp, List.mem_cons,
                List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc
              exact .seq2 hsite h2 hsh hT hes (hinst _ rfl) (hP _ (by simp) hc.2.1)
                (hP _ (by simp) hc.2.2)
          · rw [h3, List.length_map] at hlen'
            match args, hlen' with
            | [(x, x'), (y, y'), (z, z')], _ =>
              obtain ⟨m₁, m₂, m₃, rfl⟩ := Spine.three hsp
              simp only [seqGuarded, List.map_cons, List.map_nil] at htr
              cases htr
              rw [absRes_mkApp_op (seqGuardName_ne_absMark _ _)] at hc ⊢
              simp only [List.map_cons, List.map_nil, clean_mkApp, List.mem_cons,
                List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc
              exact .seq3 hsite h3 hsh hT hes (hinst _ rfl) (hP _ (by simp) hc.2.1)
                (hP _ (by simp) hc.2.2.1) (hP _ (by simp) hc.2.2.2)
        rename_i hns
        simp only [bind_ok, pure_ok] at htr
        obtain ⟨ty', hty', rfl⟩ := htr
        obtain ⟨⟨tyF, hfT⟩, _⟩ := Spine.typed hsp h
        obtain rfl := HasTypeA.op_inv_opt hfT
        have hT := trTy_ok_of_trTyOpt hty'
        obtain rfl := trTyOpt_ok hty'
        rw [absRes_mkApp_op (canonOp_ne_absMark hP0 hho)] at hc ⊢
        rw [clean_mkApp] at hc
        have hnone : seqSite? o.name (some tyF) = none := by
          cases hs : seqSite? o.name (some tyF) with
          | none => rfl
          | some p =>
            obtain ⟨base, b, a⟩ := p
            exact (hns base b a tyF rfl hs rfl HEq.rfl).elim
        rw [List.map_map] at hc
        exact tr_spine (.op (Bool.eq_false_iff.mpr hn)
          (fun hb => by simpa [triggerOpOutside] using (Spine.trig hsp (htg hb)).1)
          (Bool.eq_false_iff.mpr hcmp) hnone hT
          (hinst _ rfl)) _ hsp (by
            exact rel₂_of_args idx hP (fun p hp => hc.2 _ (List.mem_map_of_mem hp)))
  | _, _, _, _, _, .other hnapp hnop hcf, args, hargs, _, _, _, hsp, h, hmf, hP, htg, htr, hc => by
    rw [trAppIn.eq_def] at htr
    split at htr
    · exact absurd rfl (hnapp _ _ _)
    · exact absurd rfl (hnop _ _ _)
    simp only [bind_ok, pure_ok] at htr
    obtain ⟨f', hf', rfl⟩ := htr
    rw [absRes_mkApp_of_go idx _ _ _ (absSite_go_trExprIn hnapp hnop hf')] at hc ⊢
    rw [clean_mkApp] at hc
    obtain ⟨⟨_, hfT⟩, _⟩ := Spine.typed hsp h
    subst hargs
    rw [List.map_map] at hc
    exact tr_spine (trExpr_tr hP0 idx hidx hcf (fun hb => (Spine.trig hsp (htg hb)).1) hfT hf'
      (Spine.markFree hsp hmf).1 hc.1) _ hsp (by
        exact rel₂_of_args idx hP (fun p hp => hc.2 _ (List.mem_map_of_mem hp)))
end

end Coverage

section Final

variable {tc : TyConstrInterp} {I J : OpInterp tc}
  {rd : (vt : TyVarVal) → TyDenote tc vt regexTy → List Nat → Prop}

open LExpr in
/-- **`stringsToSmt`'s expression translation preserves meaning** (`trExprIn`, then the
    resolution of its placeholders, `absRes`).

    Let `trExprIn P (some Δ)` translate a well-typed expression `e` (type `τ`, bound-variable
    context `Δ`) with no placeholder that satisfies `Cov` to `e'`, and let the resolution of
    `e'` by a numbering `idx` of the table `T` be clean (`Clean`: no non-SMT string, no
    placeholder left). Let the source interpretation `I` give the string operations of every
    carrier their meaning (`StrOps`), and the target interpretation `J` give SMT-LIB's string,
    integer, Boolean and regex operations theirs (`StrOps`, `IntBoolOps`, `RegexOps`), read
    `U16Str.CastU8` off its precondition through `StringsToSmt.CastU8Off` (`OffOps`), interpret
    the operators the phase keeps on the encodings (`OpsEncoded`, `SeqSiteOps`), and the
    functions of the table at the encodings of their terms (`AbsEncoded`). Then the resolution
    is well typed at `trMono τ` in the translated context and, for all free- and bound-variable
    valuations related by the encoding (at the free variables of `e`, `FreeVarsEncodedIn`, and
    `BRel`), it denotes under `J` the encoding of what `e` denotes under `I` (`EncRel τ`; for
    `int`, `bool` and every other type without a non-SMT string, the same value). -/
theorem trExpr_sound (hI : StrOps I) (hJs : StrOps J) (hJ : IntBoolOps J) (hR : RegexOps J rd)
    (hO : OffOps P I J) {vt : TyVarVal} (hops : OpsEncoded F I J vt) (hseq : SeqSiteOps P F I J vt)
    (habs : AbsEncoded P T I J vt) (hP0 : P.toList.head? ≠ some '$') (idx : AbsKey → Option Nat)
    (hidx : ∀ k n, idx k = some n → T[n]? = some k)
    {fv fv' : FreeVarVal CoreLParams tc}
    {Δ : List LMonoTy} {e e' : Expr} (hfv : FreeVarsEncodedIn e fv fv' vt)
    (htrig : triggerOpOutside e = false) {τ : LMonoTy}
    (hc : Cov F Δ e) (h : HasTypeA (T := CoreLParams) Δ e τ) (htr : trExprIn P (some Δ) e = .ok e')
    (hmf : markFree P e = true) (hcl : Clean P (absRes P idx e')) :
    ∃ h' : HasTypeA (T := CoreLParams) (Δ.map trMono) (absRes P idx e') (trMono τ),
      ∀ (bv : BVarVal tc vt Δ) (bv' : BVarVal tc vt (Δ.map trMono)), BRel vt Δ bv bv' →
        EncRel vt τ (LExpr.denote tc I fv vt bv e τ h)
          (LExpr.denote tc J fv' vt bv' (absRes P idx e') (trMono τ) h') :=
  have ht := trExpr_tr (F := F) (T := T) hP0 idx hidx hc (fun _ => htrig) h htr hmf hcl
  ⟨tr_typed ht h, fun bv bv' hb =>
    tr_sound hI hJs hJ hR hO hops hseq habs ht hfv h _ bv bv' hb⟩

open LExpr in
/-- **A closed formula and the resolution of its translation have the same truth value**: the
    case of `trExpr_sound` of a Boolean expression with no bound variable. -/
theorem trExpr_sound_bool (hI : StrOps I) (hJs : StrOps J) (hJ : IntBoolOps J)
    (hR : RegexOps J rd) (hO : OffOps P I J) {vt : TyVarVal} (hops : OpsEncoded F I J vt)
    (hseq : SeqSiteOps P F I J vt) (habs : AbsEncoded P T I J vt)
    (hP0 : P.toList.head? ≠ some '$') (idx : AbsKey → Option Nat)
    (hidx : ∀ k n, idx k = some n → T[n]? = some k)
    {fv fv' : FreeVarVal CoreLParams tc} {e e' : Expr} (hfv : FreeVarsEncodedIn e fv fv' vt)
    (htrig : triggerOpOutside e = false) (hc : Cov F [] e)
    (h : HasTypeA (T := CoreLParams) [] e .bool) (htr : trExpr P e = .ok e')
    (hmf : markFree P e = true) (hcl : Clean P (absRes P idx e')) :
    ∃ h' : HasTypeA (T := CoreLParams) [] (absRes P idx e') .bool,
      (LExpr.denote tc J fv' vt .nil (absRes P idx e') .bool h' : Bool) =
        LExpr.denote tc I fv vt .nil e .bool h := by
  obtain ⟨h', hrel⟩ :=
    trExpr_sound hI hJs hJ hR hO hops hseq habs hP0 idx hidx hfv htrig hc h htr hmf hcl
  exact ⟨h', (encRel_bool vt _ _).1 (hrel .nil .nil trivial)⟩

end Final

section MapSep

variable {tc : TyConstrInterp}

local notation "mapT" k:max v:max => LMonoTy.tcons "Map" [k, v]

open Classical in
/-- **The intended meaning of `Map.split`** under an interpretation, at every sort: the split of a
    heap into two disjoint heaps, cell by cell, the default value meaning unallocated (its factory
    axiom). -/
@[expose] def SplitLaw (op : OpInterp tc) : Prop :=
  ∀ (k v : LSort) (h h₁ h₂ : SortDenote tc k → SortDenote tc v) (d : SortDenote tc v),
    (op "Map.split" (LSort.mkArrow .bool [.tcons "Map" [k, v], .tcons "Map" [k, v],
      .tcons "Map" [k, v], v]) : (SortDenote tc k → SortDenote tc v) →
        (SortDenote tc k → SortDenote tc v) → (SortDenote tc k → SortDenote tc v) →
        SortDenote tc v → Bool) h h₁ h₂ d =
      decide (∀ x : SortDenote tc k,
        if h₁ x = d then h x = h₂ x else if h₂ x = d then h x = h₁ x else False)

open Classical in
/-- **The intended meaning of `Map.sepConj`** under an interpretation, at every sort: a split of
    the heap into two heaps satisfying the two predicates (its factory axiom). -/
@[expose] def SepConjLaw (op : OpInterp tc) : Prop :=
  ∀ (k v : LSort) (h : SortDenote tc k → SortDenote tc v)
    (P₁ P₂ : (SortDenote tc k → SortDenote tc v) → Bool) (d : SortDenote tc v),
    (op "Map.sepConj" (LSort.mkArrow .bool [.tcons "Map" [k, v],
      .tcons "arrow" [.tcons "Map" [k, v], .bool], .tcons "arrow" [.tcons "Map" [k, v], .bool], v]) :
        (SortDenote tc k → SortDenote tc v) → ((SortDenote tc k → SortDenote tc v) → Bool) →
        ((SortDenote tc k → SortDenote tc v) → Bool) → SortDenote tc v → Bool) h P₁ P₂ d =
      decide (∃ h₁ h₂ : SortDenote tc k → SortDenote tc v,
        (∀ x : SortDenote tc k,
          if h₁ x = d then h x = h₂ x else if h₂ x = d then h x = h₁ x else False) ∧
        P₁ h₁ = true ∧ P₂ h₂ = true)

/-! #### The separation-logic operators on map heaps -/

/-- Quantifying over the values of a type with no non-SMT string is quantifying over its
    translation's: they are one type, and `HEq` relates each value to itself. -/
theorem forall_free_iff (vt : TyVarVal) {K : LMonoTy} (hK : tyHasNonSmtStr K = false)
    {P : TyDenote tc vt K → Prop} {Q : TyDenote tc vt (trMono K) → Prop}
    (hPQ : ∀ x y, HEq x y → (P x ↔ Q y)) : (∀ x, P x) ↔ (∀ y, Q y) := by
  have e := tyDenote_trMono_of_free (tc := tc) vt hK
  constructor
  · intro h y
    exact (hPQ (cast e y) y (cast_heq e y)).1 (h _)
  · intro h x
    exact (hPQ x (cast e.symm x) (cast_heq e.symm x).symm).2 (h _)

open Classical in
/-- **A cell of a split, read on encodings**: at a type where equality is decided on the
    encodings (`eqSafe`), the cell condition of `Map.split` holds of encoded cells exactly when it
    holds of the cells. -/
theorem splitCell_iff (vt : TyVarVal) {V : LMonoTy} (hV : eqSafe V = true)
    {a a₁ a₂ d : TyDenote tc vt V} {b b₁ b₂ e : TyDenote tc vt (trMono V)}
    (h : EncRel vt V a b) (h₁ : EncRel vt V a₁ b₁) (h₂ : EncRel vt V a₂ b₂)
    (hd : EncRel vt V d e) :
    (if a₁ = d then a = a₂ else if a₂ = d then a = a₁ else False) ↔
      (if b₁ = e then b = b₂ else if b₂ = e then b = b₁ else False) := by
  have e1 := encRel_eq_iff vt V hV _ _ _ _ h₁ hd
  have e2 := encRel_eq_iff vt V hV _ _ _ _ h₂ hd
  have e3 := encRel_eq_iff vt V hV _ _ _ _ h h₂
  have e4 := encRel_eq_iff vt V hV _ _ _ _ h h₁
  by_cases c1 : a₁ = d
  · simp only [c1, e1.1 c1, ↓reduceIte]; rw [← e3]
  · have c1' : ¬b₁ = e := fun h' => c1 (e1.2 h')
    simp only [c1, c1', ↓reduceIte]
    by_cases c2 : a₂ = d
    · simp only [c2, e2.1 c2, ↓reduceIte]; exact e4
    · have c2' : ¬b₂ = e := fun h' => c2 (e2.2 h')
      simp only [c2, c2', ↓reduceIte]

open Classical in
/-- `Map.split`, at a heap type where equality is decided on the encodings: its keys hold no
    non-SMT string and its values are `eqSafe`. -/
theorem enc_mapSplit_of (vt : TyVarVal) {I J : OpInterp tc} (hI : SplitLaw I) (hJ : SplitLaw J)
    (K V : LMonoTy) (hK : tyHasNonSmtStr K = false) (hV : eqSafe V = true) :
    let ty : LMonoTy := .arrow (mapT K V) (.arrow (mapT K V) (.arrow (mapT K V) (.arrow V .bool)))
    EncRel (tc := tc) vt ty (I "Map.split" (ty.substTyVars vt))
      (J "Map.split" ((trMono ty).substTyVars vt)) := by
  intro ty h h' hh h₁ h₁' hh₁ h₂ h₂' hh₂ d d' hd
  rw [encRel_bool]
  erw [hI, hJ]
  refine decide_eq_decide.mpr (forall_free_iff vt hK fun x y hxy => ?_).symm
  have hk : EncRel vt K x y := (encRel_iff_heq vt K hK x y).2 hxy
  exact splitCell_iff vt hV (hh x y hk) (hh₁ x y hk) (hh₂ x y hk) hd

open Classical in
/-- `Map.sepConj`, at a heap type where equality is decided on the encodings. A split of a heap
    has each cell either the heap's or the default, so a split of the encoded heap is the
    encoding of a split of the heap, cell by cell, and conversely: the two existentials agree. -/
theorem enc_mapSepConj_of (vt : TyVarVal) {I J : OpInterp tc} (hI : SepConjLaw I)
    (hJ : SepConjLaw J) (K V : LMonoTy) (hK : tyHasNonSmtStr K = false) (hV : eqSafe V = true) :
    let ty : LMonoTy := .arrow (mapT K V) (.arrow (.arrow (mapT K V) .bool)
      (.arrow (.arrow (mapT K V) .bool) (.arrow V .bool)))
    EncRel (tc := tc) vt ty (I "Map.sepConj" (ty.substTyVars vt))
      (J "Map.sepConj" ((trMono ty).substTyVars vt)) := by
  intro ty h h' hh P₁ P₁' hP₁ P₂ P₂' hP₂ d d' hd
  rw [encRel_bool]
  erw [hI, hJ]
  have eK := tyDenote_trMono_of_free (tc := tc) vt hK
  -- The key of the target at a source key, and back.
  let up : TyDenote tc vt K → TyDenote tc vt (trMono K) := cast eK.symm
  let dn : TyDenote tc vt (trMono K) → TyDenote tc vt K := cast eK
  have hup : ∀ x, EncRel vt K x (up x) := fun x =>
    (encRel_iff_heq vt K hK _ _).2 (cast_heq eK.symm x).symm
  have hdn : ∀ y, EncRel vt K (dn y) y := fun y =>
    (encRel_iff_heq vt K hK _ _).2 (cast_heq eK y)
  have hdu : ∀ x, dn (up x) = x := fun x => by simp [up, dn]
  have hud : ∀ y, up (dn y) = y := fun y => by simp [up, dn]
  refine decide_eq_decide.mpr ⟨?_, ?_⟩
  · -- A split of the encoded heap gives a split of the heap.
    rintro ⟨g₁, g₂, hs, hq₁, hq₂⟩
    let f₁ : TyDenote tc vt (mapT K V) := fun x => if g₁ (up x) = d' then d else h x
    let f₂ : TyDenote tc vt (mapT K V) := fun x => if g₁ (up x) = d' then h x else d
    have hc : ∀ y, (g₁ y = d' ∧ g₂ y = h' y) ∨ (g₁ y ≠ d' ∧ g₂ y = d' ∧ h' y = g₁ y) := by
      intro y
      have := hs y
      by_cases c1 : g₁ y = d'
      · simp only [c1, ↓reduceIte] at this; exact .inl ⟨c1, this.symm⟩
      · simp only [c1, ↓reduceIte] at this
        by_cases c2 : g₂ y = d'
        · simp only [c2, ↓reduceIte] at this; exact .inr ⟨c1, c2, this⟩
        · simp only [c2, ↓reduceIte] at this
    have r₁ : EncRel vt (mapT K V) f₁ g₁ := by
      intro x y hxy
      have hy : y = up x := by
        have := (encRel_iff_heq vt K hK _ _).1 hxy
        exact eq_of_heq (this.symm.trans (cast_heq eK.symm x).symm)
      subst hy
      show EncRel vt V (if g₁ (up x) = d' then d else h x) (g₁ (up x))
      rcases hc (up x) with ⟨c1, _⟩ | ⟨c1, _, c3⟩
      · simp only [c1, ↓reduceIte]; exact hd
      · simp only [c1, ↓reduceIte]; rw [← c3]; exact hh x _ (hup x)
    have r₂ : EncRel vt (mapT K V) f₂ g₂ := by
      intro x y hxy
      have hy : y = up x := by
        have := (encRel_iff_heq vt K hK _ _).1 hxy
        exact eq_of_heq (this.symm.trans (cast_heq eK.symm x).symm)
      subst hy
      show EncRel vt V (if g₁ (up x) = d' then h x else d) (g₂ (up x))
      rcases hc (up x) with ⟨c1, c2⟩ | ⟨c1, c2, _⟩
      · simp only [c1, ↓reduceIte]; rw [c2]; exact hh x _ (hup x)
      · simp only [c1, ↓reduceIte]; rw [c2]; exact hd
    refine ⟨f₁, f₂, fun x => ?_, ?_, ?_⟩
    · exact (splitCell_iff vt hV (hh x _ (hup x)) (r₁ x _ (hup x)) (r₂ x _ (hup x)) hd).2 (hs _)
    · rw [← (encRel_bool vt _ _).1 (hP₁ f₁ g₁ r₁)]; exact hq₁
    · rw [← (encRel_bool vt _ _).1 (hP₂ f₂ g₂ r₂)]; exact hq₂
  · -- A split of the heap gives a split of the encoded heap.
    rintro ⟨f₁, f₂, hs, hq₁, hq₂⟩
    let g₁ : TyDenote tc vt (trMono (mapT K V)) := fun y =>
      if f₁ (dn y) = d then d' else h' y
    let g₂ : TyDenote tc vt (trMono (mapT K V)) := fun y =>
      if f₁ (dn y) = d then h' y else d'
    have hc : ∀ x, (f₁ x = d ∧ f₂ x = h x) ∨ (f₁ x ≠ d ∧ f₂ x = d ∧ h x = f₁ x) := by
      intro x
      have := hs x
      by_cases c1 : f₁ x = d
      · simp only [c1, ↓reduceIte] at this; exact .inl ⟨c1, this.symm⟩
      · simp only [c1, ↓reduceIte] at this
        by_cases c2 : f₂ x = d
        · simp only [c2, ↓reduceIte] at this; exact .inr ⟨c1, c2, this⟩
        · simp only [c2, ↓reduceIte] at this
    have r₁ : EncRel vt (mapT K V) f₁ g₁ := by
      intro x y hxy
      have hx : x = dn y := by
        have := (encRel_iff_heq vt K hK _ _).1 hxy
        exact eq_of_heq (this.trans (cast_heq eK y).symm)
      subst hx
      show EncRel vt V (f₁ (dn y)) (if f₁ (dn y) = d then d' else h' y)
      rcases hc (dn y) with ⟨c1, _⟩ | ⟨c1, _, c3⟩
      · simp only [c1, ↓reduceIte]; exact hd
      · simp only [c1, ↓reduceIte]; rw [← c3]; exact hh _ y (hdn y)
    have r₂ : EncRel vt (mapT K V) f₂ g₂ := by
      intro x y hxy
      have hx : x = dn y := by
        have := (encRel_iff_heq vt K hK _ _).1 hxy
        exact eq_of_heq (this.trans (cast_heq eK y).symm)
      subst hx
      show EncRel vt V (f₂ (dn y)) (if f₁ (dn y) = d then h' y else d')
      rcases hc (dn y) with ⟨c1, c2⟩ | ⟨c1, c2, _⟩
      · simp only [c1, ↓reduceIte]; rw [c2]; exact hh _ y (hdn y)
      · simp only [c1, ↓reduceIte]; rw [c2]; exact hd
    refine ⟨g₁, g₂, fun y => ?_, ?_, ?_⟩
    · exact (splitCell_iff vt hV (hh _ y (hdn y)) (r₁ _ y (hdn y)) (r₂ _ y (hdn y)) hd).1 (hs _)
    · rw [(encRel_bool vt _ _).1 (hP₁ f₁ g₁ r₁)]; exact hq₁
    · rw [(encRel_bool vt _ _).1 (hP₂ f₂ g₂ r₂)]; exact hq₂

end MapSep

end Core.StringsToSmt.TermProps

end
