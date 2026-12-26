/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.PrefixesRecorded
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.InternalNamesSubset
public import Strata.Transform.CoreTransform
import all Strata.Languages.Core.NameSetsProps
import Strata.Util.NameProofs
import all Strata.Transform.CoreTransform
import all Strata.Languages.Core.NameSets

/-! # Phases that claim prefixes keep the prefixes recorded

A phase that claims prefixes (`Transform.withClaimedPrefixes`) gives its output the known
prefixes of its input together with the prefixes it records. When the input has its prefixes
recorded (`PrefixesRecorded`), each of its internal names starts with a known prefix that is the
prefix recorded for it or contains no `@` (`RecordedBy`): the recorded prefixes give one when the
state trusts them, and the collected ones give the prefix recorded for the name otherwise
(`claimedPrefixesCheck_recorded`). So the output has its prefixes recorded when each of its
internal names is one of the input's or is recorded by the prefixes the phase records
(`NamesRecorded`, `withClaimedPrefixes_recorded`).

A traversal collecting from the empty set at most the names another collects and names of a
property `W` (`Program.InternalNames.LeW`) composes as `Program.InternalNames.Le` does; rewriting
bodies so gives a program whose internal names are the input's or have the property
(`Program.InternalNames.internalNames_of_relW`).

Key definitions: `RecordedBy`, `NamesRecorded`, `Program.InternalNames.LeW`.
Key theorems: `claimedPrefixesCheck_recorded`, `withClaimedPrefixes_recorded`,
`Program.InternalNames.internalNames_of_relW`, `LeW.of_le`, `LeW.congr`, `LeW.comp`,
`decl_leW_of_bodyRel`, `isInternal_eq_decide`, `recordedBy_of_startsWith`. -/

public section

namespace Core.Program.InternalNames

/-- **`g` collects every name `f` collects from the empty set, except names with property `W`.** -/
@[expose] def LeW (W : String → Prop) (f g : Acc → Acc) : Prop :=
  ∀ x, x ∈ f {} → x ∈ g {} ∨ W x

/-- **`LeW` follows from `Le`**: when `g` collects every name `f` collects, it does so except
    names with property `W`. -/
theorem LeW.of_le {W : String → Prop} {f g : Acc → Acc} (h : Le f g) : LeW W f g :=
  fun x hx => .inl (h x hx)

/-- **`LeW` respects pointwise-equal collectors**: if `g` collects every name `f` collects from the
    empty set except names with property `W`, the same holds for collectors `f'` and `g'` that
    agree with `f` and `g` on every accumulator. -/
theorem LeW.congr {W : String → Prop} {f f' g g' : Acc → Acc} (hf : ∀ acc, f acc = f' acc)
    (hg : ∀ acc, g acc = g' acc) (h : LeW W f' g') : LeW W f g := fun x hx =>
  hg {} ▸ h x (hf {} ▸ hx)

/-- **`LeW` composes**: running `f₁` then the union-like `f₂` collects, except names with
    property `W`, only names that running `g₁` then the union-like `g₂` collects, when `LeW`
    relates `f₁` to `g₁` and `f₂` to `g₂`. -/
theorem LeW.comp {W : String → Prop} {f₁ f₂ g₁ g₂ : Acc → Acc} (hf : UnionLike f₂)
    (hg : UnionLike g₂) (h₁ : LeW W f₁ g₁) (h₂ : LeW W f₂ g₂) :
    LeW W (fun acc => f₂ (f₁ acc)) (fun acc => g₂ (g₁ acc)) := fun x hx =>
  ((hf (f₁ {}) x).1 hx).elim (fun hx => (h₁ x hx).imp_left fun h => (hg (g₁ {}) x).2 (.inl h))
    fun hx => (h₂ x hx).imp_left fun h => (hg (g₁ {}) x).2 (.inr h)

/-- **Rewriting a structured procedure body adds only names with property `W`** when the body
    rewrite `R` adds only such names. -/
theorem decl_leW_of_bodyRel {W : String → Prop} {R : List Statement → List Statement → Prop}
    (hR : ∀ ss ss', R ss ss' → LeW W (block · ss') (block · ss)) :
    ∀ {d d' : Decl}, Decl.BodyRel R d d' → LeW W (decl · d') (decl · d)
  | .proc ⟨h, sp, .structured ss o⟩ md, _, ⟨ss', hr, rfl⟩ =>
    LeW.comp (body_unionLike (.structured ss' o)) (body_unionLike (.structured ss o))
      (.of_le (Le.refl _))
      (hR ss ss' hr : LeW W (body · (.structured ss' o)) (body · (.structured ss o)))
  | .proc ⟨_, _, .cfg _ _⟩ _, _, rfl | .proc ⟨_, _, .abstract⟩ _, _, rfl => .of_le (Le.refl _)
  | .type .., _, rfl | .ax .., _, rfl | .lemma .., _, rfl | .distinct .., _, rfl | .func .., _, rfl
  | .recFuncBlock .., _, rfl => .of_le (Le.refl _)

/-- **A program whose declarations add to those of `p` only names with property `W` has as
    internal names those of `p` and names with property `W`.** -/
theorem internalNames_of_relW {W : String → Prop} {p q : Program} {R : Decl → Decl → Prop}
    (h : List.Rel₂ R p.decls q.decls)
    (hR : ∀ d ∈ p.decls, ∀ d', R d d' → LeW W (decl · d') (decl · d)) :
    ∀ x, x ∈ q.internalNames → x ∈ p.internalNames ∨ W x := fun x hx => by
  obtain ⟨hi, d', hd', hx⟩ := (Program.mem_internalNames q x).1 hx
  obtain ⟨d, hd, hr⟩ := h.mem_right hd'
  exact (hR d hd d' hr x hx).imp_left fun h => (Program.mem_internalNames p x).2 ⟨hi, d, hd, h⟩

end Core.Program.InternalNames

namespace Core.Specification.Analysis.WPPipeline

/-- **A name is recorded by the prefixes `L`**: it starts with a prefix of `L` that is the prefix
    recorded for it or contains no `@`. -/
@[expose] def RecordedBy (L : List String) (x : String) : Prop :=
  ∃ l ∈ L, x.startsWith l = Bool.true ∧ (l = Strata.Name.internalPrefixOf x ∨ '@' ∉ l.toList)

/-- **The internal names of `q` are those of `p` or are recorded by the prefixes `L`.** -/
@[expose] def NamesRecorded (p : Program) (L : List String) (q : Program) : Prop :=
  ∀ x ∈ q.internalNames, x ∈ p.internalNames ∨ RecordedBy L x

/-- Whether a name is internal, as a decision on its characters, which `decide` evaluates on a
    literal. -/
theorem isInternal_eq_decide (s : String) :
    Strata.Name.isInternal s = decide (Strata.Name.internalMarker.toList <+: s.toList) :=
  Bool.eq_iff_iff.2 (by simp [Strata.Name.isInternal, String.startsWith_string_iff])

/-- Recording by more prefixes. -/
private theorem RecordedBy.mono {L L' : List String} {x : String} (h : RecordedBy L x)
    (hL : ∀ l ∈ L, l ∈ L') : RecordedBy L' x :=
  let ⟨l, hl, h⟩ := h; ⟨l, hL l hl, h⟩

/-- A name starting with a prefix without `@` is recorded by every list holding the prefix. -/
theorem recordedBy_of_startsWith {L : List String} {l x : String} (hl : l ∈ L)
    (hs : x.startsWith l = Bool.true) (h : '@' ∉ l.toList) : RecordedBy L x :=
  ⟨l, hl, hs, .inr h⟩

/-- **A program whose internal names are recorded by prefixes `K` has its prefixes recorded once
    it records `K`.** -/
private theorem prefixesRecorded_addIdentPrefixes {q : Program} {K : List String}
    (h : ∀ x ∈ q.internalNames, RecordedBy K x) : PrefixesRecorded (q.addIdentPrefixes K) :=
  fun x hx => (h x hx).mono fun _ hl => mem_knownIdentPrefixes_addIdentPrefixes (.inr hl)

/-- **The prefixes the claimed-prefix check reads record the program's internal names** when its
    prefixes are recorded: they are the known ones when the state trusts them, and the collected
    ones, among which the prefix recorded for each name, otherwise. -/
theorem claimedPrefixesCheck_recorded {trusted : Bool} {p : Program} {pfxs : List String}
    (hp : PrefixesRecorded p) :
    ∀ x ∈ p.internalNames, RecordedBy (Transform.claimedPrefixesCheck trusted p pfxs).1 x :=
  match trusted with
  | false => fun _ hx => ⟨_, Program.internalPrefixOf_mem_collect hx,
      Strata.Name.startsWith_internalPrefixOf (List.mem_filter.1 hx).2, .inl rfl⟩
  | true => hp

/-- **A program whose names are those of `p` or recorded by `L` has its prefixes recorded once it
    records prefixes `K` recording those of `p`, and `L`.** -/
private theorem prefixesRecorded_of_namesRecorded {p q : Program} {K L : List String}
    (hK : ∀ x ∈ p.internalNames, RecordedBy K x) (h : NamesRecorded p L q) :
    PrefixesRecorded (q.addIdentPrefixes (K ++ L)) :=
  prefixesRecorded_addIdentPrefixes fun x hx => (h x hx).elim
    (fun h => (hK x h).mono fun _ => List.mem_append_left _)
    (·.mono fun _ => List.mem_append_right _)

/-- **A run of `withClaimedPrefixes` from a program with its prefixes recorded has its prefixes
    recorded when the names of the wrapped run's output are its input's or recorded by the
    prefixes it records.** The wrapped run starts from the state with at most one more
    warning. -/
theorem withClaimedPrefixes_recorded {pass : String} {pfxs : List String} {p : Program}
    {t : Bool → Transform.CoreTransformM (Bool × Program)}
    {recorded : Bool → Program → List String} {s s' : Transform.CoreTransformState}
    {changed : Bool} {out : Program}
    (h : (Transform.withClaimedPrefixes pass pfxs p t recorded).run s = (.ok (changed, out), s'))
    (hp : PrefixesRecorded p) :
    ∃ free w out₀, (t free).run { s with warnings := w } = (.ok (changed, out₀), s') ∧
      (NamesRecorded p (recorded changed out₀) out₀ → PrefixesRecorded out) := by
  have hK := claimedPrefixesCheck_recorded (trusted := s.identPrefixesTrusted) (pfxs := pfxs) hp
  unfold Transform.withClaimedPrefixes at h
  simp only [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, pure, StateT.bind, ExceptT.bindCont, get,
    getThe, MonadStateOf.get, StateT.get, ExceptT.lift, liftM, monadLift, modify, modifyGet,
    MonadStateOf.modifyGet, MonadLift.monadLift, Functor.map, StateT.map] at h
  generalize Transform.claimedPrefixesCheck s.identPrefixesTrusted p pfxs = kf at h hK
  obtain ⟨known, free⟩ := kf
  refine ⟨free, ?_⟩
  cases free <;>
    simp only [↓reduceIte, Bool.false_eq_true, StateT.bind,
      StateT.map, StateT.modifyGet, ExceptT.bindCont, pure_bind] at h
  all_goals
    generalize hr : t _ _ = r at h
    obtain ⟨_ | ⟨c, o⟩, σ⟩ := r
    · cases h
    · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨_, o, hr, prefixesRecorded_of_namesRecorded hK⟩

end Core.Specification.Analysis.WPPipeline

end -- public section
