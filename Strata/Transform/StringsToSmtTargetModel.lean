/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.Transform.StringsToSmtSeqOffs
import all Strata.Transform.StringsToSmtTermProps
import Strata.Transform.StringsToSmtNames
import all Strata.Transform.StringsToSmtFactoryModel
import all Strata.Languages.Core.FactoryInterp
import all Strata.Languages.Core.Factory
public import Strata.Languages.Core.FactoryAxiomOps
import Strata.Languages.Core.FactoryEvalSoundWF
import Strata.DL.Lambda.DatatypeFactoryParametric
public import Strata.Languages.Core.RuntimeFactoryProps
public import Strata.Languages.Core.Analysis.DeductiveVerification
import all Strata.Languages.Core.RuntimeFactoryProps

/-! # The operators of the target model

The target model interprets the operators of the translated program in layers over the source
interpretation `I` (`targetOps`):

1. the operators the source factory lacks, each at its one type, and the functions the phase
   adds (`StringsToSmt.CastU8Off`), lifted from the source (`liftAll`), with the fallbacks of
   the partial `Sequence` operations read as their operations (`liftSeqOffs`): `liftedOps`;
2. the copies of Core's polymorphic functions read as their bases (`copyView`);
3. a layer interpreting the guards of the partial `Sequence` operations and the functions of
   the table of terms with no exact translation, a parameter here;
4. the program's functions defined by a body, read by their bodies (`bodyOps`).

Key results: `targetOps_encoded` (the target model meets the term theorem's hypotheses on the
operators, `OpsEncoded`, `SeqSiteOps` and `AbsEncoded`, given the third layer's reading of the
guards and the table's functions), `opsEncoded_copyView` (reading copies as their bases keeps an
interpretation encoded), `liftedOps_seqSiteOps` (the lifted operators read the partial
`Sequence` sites as the term theorem needs). -/

public section

namespace Core.StringsToSmt.Model

open Lambda TermProps Core.FactoryInterpModel

variable {tc : TyConstrInterp} (vt : TyVarVal) (P : String)

/-- `OpsEncodedNC` reads the target interpretation only at the names of the factory. -/
theorem OpsEncodedNC.congr {F : Lambda.Factory CoreLParams} {I K K' : OpInterp tc}
    (h : OpsEncodedNC vt F I K) (hag : ∀ n, (F.get? n).isSome → K' n = K n) :
    OpsEncodedNC vt F I K' := by
  intro name ty hb hn hc hs htg hT hinst
  obtain ⟨f, hf, -⟩ := id hinst
  rw [hag name (by rw [hf]; rfl)]
  exact h name ty hb hn hc hs htg hT hinst

/-! ## Copies read as their bases -/

/-- **Copies read as their bases**: at the name of a copy of a polymorphic function of
    `Core.Factory` (`canonBase?`), the base's interpretation; `J₀` elsewhere. The translation
    names a copy at its translated instance (`canonOp`), a name the source need not have. -/
noncomputable def copyView (J₀ : OpInterp tc) : OpInterp tc := fun n =>
  match canonBase? n with
  | some b => J₀ b
  | none => J₀ n

/-- `copyView` keeps a name that is no copy. -/
theorem copyView_of_none {J₀ : OpInterp tc} {n : String} (h : canonBase? n = none) :
    copyView J₀ n = J₀ n := by
  unfold copyView; rw [h]

/-- `copyView` reads a copy as its base. -/
theorem copyView_of_some {J₀ : OpInterp tc} {n b : String} (h : canonBase? n = some b) :
    copyView J₀ n = J₀ b := by
  unfold copyView; rw [h]

/-- A name that does not start as a copy's does is no copy. -/
theorem canonBase_none_of_head {n : String} (h : n.toList.head? ≠ some '$') :
    canonBase? n = none := by
  have hd : Core.NameMangling.demangleFuncNameAnyPrefix n = none := by
    unfold Core.NameMangling.demangleFuncNameAnyPrefix
    rw [copyPrefixOf_none_of_head h]; rfl
  unfold canonBase?
  rw [hd]; rfl

set_option maxRecDepth 1000 in -- fails at 512, builds at 1000
/-- `Sequence.length` is a polymorphic function of `Core.Factory`. -/
theorem canonBase_seqLength_poly : ∃ f, Core.Factory["Sequence.length"]? = some f ∧
    f.typeArgs.isEmpty = false :=
  ⟨_, get?_wf (wf := seqLengthFunc) (by wf_mem), by decide⟩

/-- `$__mono` is a copy prefix. -/
theorem copyPrefixOf_monoPrefix :
    Core.NameMangling.copyPrefixOf? Core.NameMangling.monoPrefix =
      some Core.NameMangling.monoPrefix := by decide +kernel

/-- A copy of `Sequence.length` is read as `Sequence.length`. -/
theorem canonBase_copyName_seqLength {n pfx : String}
    (hn : Core.NameMangling.copyPrefixOf? n = some pfx) (a' : LMonoTy) :
    canonBase? (Core.NameMangling.copyName pfx "Sequence.length" [a']) = some "Sequence.length" := by
  have hd : Core.NameMangling.demangleFuncNameAnyPrefix
      (Core.NameMangling.copyName pfx "Sequence.length" [a']) =
      some ("Sequence.length", Core.NameMangling.mangleTyArgs [a']) := by
    unfold Core.NameMangling.demangleFuncNameAnyPrefix
    rw [copyPrefixOf_copyName hn (List.cons_ne_nil a' [])]
    exact Core.NameMangling.demangleFuncName_copyName _ _ (List.cons_ne_nil a' [])
  obtain ⟨f, hf, hta⟩ := canonBase_seqLength_poly
  unfold canonBase?
  rw [hd]
  dsimp only [bind, Option.bind]
  rw [hf]
  dsimp only
  rw [hta]
  rfl

/-- **The copy of `Sequence.length` a range condition reads is read as `Sequence.length`.** -/
theorem canonBase_seqLengthName (name : String) (a' : LMonoTy) :
    canonBase? (seqLengthName name a') = some "Sequence.length" := by
  unfold seqLengthName
  split
  · rename_i pfx hp
    split
    · exact canonBase_copyName_seqLength hp a'
    · exact canonBase_copyName_seqLength copyPrefixOf_monoPrefix a'
  · exact canonBase_copyName_seqLength copyPrefixOf_monoPrefix a'

/-- A name that is no copy's shape is no copy. -/
theorem canonBase_none_of_copyPrefix {n : String}
    (h : Core.NameMangling.copyPrefixOf? n = none) : canonBase? n = none := by
  have hd : Core.NameMangling.demangleFuncNameAnyPrefix n = none := by
    unfold Core.NameMangling.demangleFuncNameAnyPrefix
    rw [h]; rfl
  unfold canonBase?
  rw [hd]; rfl

/-- A name under the root `P` starts as `P` does, or with `.`. -/
theorem head_root_append (hP0 : P.toList.head? ≠ some '$') (r : String)
    (hr : r.toList.head? ≠ some '$') : (P ++ r).toList.head? ≠ some '$' := by
  rw [String.toList_append]
  cases hp : P.toList with
  | nil => simpa using hr
  | cons c cs => rw [hp] at hP0; simpa using hP0

/-- A fallback's name starts as the root does. -/
theorem seqOffName_head (hP0 : P.toList.head? ≠ some '$') (name : String) (a : LMonoTy) :
    (seqOffName P name a).toList.head? ≠ some '$' := by
  have : seqOffName P name a = P ++ (".SeqOff." ++ toString name.length ++ "#" ++ name ++ "#" ++
      tyTag a) := by
    simp only [seqOffName, seqOffPrefix, String.append_assoc]
  rw [this]
  exact head_root_append P hP0 _ (by simp [String.toList_append])

/-- **Reading copies as their bases keeps an interpretation encoded** (`OpsEncoded`), when it is
    at the names that are no copies (`OpsEncodedNC`), and each copy's source interpretation is
    encoded by the base's target one (`hcopy`: a copy is its base at its instance). -/
theorem opsEncoded_copyView {F : Lambda.Factory CoreLParams} {I J₀ : OpInterp tc}
    (hnc : OpsEncodedNC vt F I J₀)
    (hcopy : ∀ name b ty, canonBase? name = some b → isNonSmtStrOpName name = false →
      cmpUnsafe name (some ty) = false → seqSite? name (some ty) = none →
      (∃ t', trTy ty = .ok t') → FactoryInst F name ty →
      EncRel vt ty (I name (ty.substTyVars vt)) (J₀ b ((trMono ty).substTyVars vt))) :
    OpsEncoded F I (copyView J₀) vt := by
  intro name ty hn hc hs htg hT hinst
  cases hb : canonBase? name with
  | none =>
    rw [canonOp_of_canonBase_none (o := ⟨name, ()⟩) (some ty) hb, copyView_of_none hb]
    exact hnc name ty hb hn hc hs htg hT hinst
  | some b =>
    rw [copyView_of_some (canonBase_canonOp (o := ⟨name, ()⟩) (some ty) hb)]
    exact hcopy name b ty hb hn hc hs hT hinst

/-- `liftAll` at a name reads its base only at that name. -/
theorem liftAll_congr_base (hinh : ∀ s, Nonempty (SortDenote tc s)) (I J₀ J₀' : OpInterp tc)
    {n : String} (h : J₀ n = J₀' n) :
    ∀ (ls : List LiftSpec), liftAll vt hinh I J₀ ls n = liftAll vt hinh I J₀' ls n
  | [] => h
  | l :: ls => by
    funext s
    simp only [liftAll, liftOp]
    split
    · rfl
    · exact congrFun (liftAll_congr_base hinh I J₀ J₀' h ls) s

/-! ## The first two layers -/

/-- **The lifted operators of the target model**: the fallbacks of the partial `Sequence`
    operations read as their operations (`liftSeqOffs`), over the operators the factory `D`
    lacks lifted at their one type (`newSpecs`), over the functions the phase adds lifted from
    their sources (`extra`), over `I`. -/
noncomputable def liftedOps (hinh : ∀ s, Nonempty (SortDenote tc s)) (I : OpInterp tc)
    (D : Lambda.Factory CoreLParams) (occs : List (String × LMonoTy))
    (hsh : ∀ q ∈ newOccs D occs, encShaped q.2 = true) (extra : List LiftSpec) :
    OpInterp tc :=
  liftSeqOffs vt P (addMono D occs) hinh I
    (liftAll vt hinh I (liftAll vt hinh I I extra) (newSpecs D occs hsh))

/-- At a name of the extended factory, `liftedOps` is the lift of the operators `D` lacks, when
    the functions the phase adds and the fallbacks are named outside the factory. -/
theorem liftedOps_at (hinh : ∀ s, Nonempty (SortDenote tc s)) (I : OpInterp tc)
    {D : Lambda.Factory CoreLParams} {occs : List (String × LMonoTy)}
    (hsh : ∀ q ∈ newOccs D occs, encShaped q.2 = true) {extra : List LiftSpec}
    (hext : ∀ l ∈ extra, (addMono D occs).get? l.name = none)
    (hseqF : ∀ name a, (addMono D occs).get? (seqOffName P name a) = none)
    {n : String} (hn : ((addMono D occs).get? n).isSome) :
    liftedOps vt P hinh I D occs hsh extra n = liftAll vt hinh I I (newSpecs D occs hsh) n := by
  funext s
  unfold liftedOps
  rw [liftSeqOffs_other vt P _ hinh I _ (fun name a he => by
    rw [he, hseqF] at hn; cases hn)]
  refine congrFun (liftAll_congr_base vt hinh I _ _ ?_ _) s
  funext s'
  refine liftAll_other vt hinh I I (fun hm => ?_) s'
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hm
  rw [hext l hl] at hn
  cases hn

/-- **The lifted operators are encoded at the names that are no copies** (`OpsEncodedNC`) of the
    extended factory, under the hypotheses of `opsEncoded_addMono`. -/
theorem liftedOps_encoded {arity : String → Option Nat} (har : arity "arrow" = some 2)
    (hinh : ∀ s, Nonempty (SortDenote tc s)) (I : OpInterp tc) {D : Lambda.Factory CoreLParams}
    {occs : List (String × LMonoTy)}
    (hone : ∀ o ty ty', D.get? o = none → (o, ty) ∈ occs → (o, ty') ∈ occs → ty' = ty)
    (hwk : ∀ q ∈ occs, LMonoTy.WellKinded arity q.2)
    (hg : ∀ q ∈ occs, LMonoTy.freeVars q.2 = [])
    (hsh : ∀ q ∈ newOccs D occs, encShaped q.2 = true)
    (hD : ∀ name, (D.get? name).isSome → isNonSmtStrOpName name = false →
      SelfEncodedAt vt D I name)
    (hcastD : D.get? (castU8OffName P) = none) (hcastO : ∀ ty, (castU8OffName P, ty) ∉ occs)
    {extra : List LiftSpec} (hext : ∀ l ∈ extra, (addMono D occs).get? l.name = none)
    (hseqF : ∀ name a, (addMono D occs).get? (seqOffName P name a) = none) :
    OpsEncodedNC vt (addMono D occs) I (liftedOps vt P hinh I D occs hsh extra) :=
  OpsEncodedNC.congr vt (opsEncoded_addMono vt har hinh I hone hwk hg hsh hD hcastD hcastO)
    fun _ hn => liftedOps_at vt P hinh I hsh hext hseqF hn

/-! ## The partial `Sequence` sites -/

set_option maxRecDepth 1000 in -- fails at 512, builds at 1000
/-- The `Map` and `Sequence` operations `MapSeqStandard` reads are Core's. -/
theorem mapSeqOps_core : ∀ n ∈ mapSeqOpNames, IsCoreName n := by
  intro n hn
  simp only [mapSeqOpNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact ⟨_, get?_wf (wf := mapConstFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := mapSelectFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := mapUpdateFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := seqLengthFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := seqEmptyFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := seqAppendFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := seqBuildFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := seqContainsFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := seqSelectFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := seqSelectUnsafeFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := seqUpdateFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := seqUpdateUnsafeFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := seqTakeFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := seqTakeUnsafeFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := seqDropFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := seqDropUnsafeFunc) (by wf_mem)⟩

/-- **At a name of the factory `D`, the lifted operators are the source's.** -/
theorem liftedOps_of_D (hinh : ∀ s, Nonempty (SortDenote tc s)) (I : OpInterp tc)
    {D : Lambda.Factory CoreLParams} {occs : List (String × LMonoTy)}
    (hsh : ∀ q ∈ newOccs D occs, encShaped q.2 = true) {extra : List LiftSpec}
    (hext : ∀ l ∈ extra, (addMono D occs).get? l.name = none)
    (hseqF : ∀ name a, (addMono D occs).get? (seqOffName P name a) = none)
    {n : String} {f : LFunc CoreLParams} (hD : D.get? n = some f) :
    liftedOps vt P hinh I D occs hsh extra n = I n := by
  rw [liftedOps_at vt P hinh I hsh hext hseqF (by rw [addMono_get_of hD]; rfl)]
  funext s
  refine liftAll_other vt hinh I I (fun hm => ?_) s
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hm
  obtain ⟨q, hq, -, hname, -⟩ := mem_newSpecs.1 hl
  rw [hname, (mem_newOccs.1 hq).2] at hD
  cases hD

/-- At a name of Core, the lifted operators are the source's, when the factory keeps Core's
    functions. -/
theorem liftedOps_core (hinh : ∀ s, Nonempty (SortDenote tc s)) (I : OpInterp tc)
    {D : Lambda.Factory CoreLParams} {occs : List (String × LMonoTy)}
    (hsh : ∀ q ∈ newOccs D occs, encShaped q.2 = true) {extra : List LiftSpec}
    (hext : ∀ l ∈ extra, (addMono D occs).get? l.name = none)
    (hseqF : ∀ name a, (addMono D occs).get? (seqOffName P name a) = none)
    (hDc : ∀ n f, Core.Factory.get? n = some f → D.get? n = some f)
    {n : String} (hn : IsCoreName n) :
    liftedOps vt P hinh I D occs hsh extra n = I n := by
  obtain ⟨f, hf⟩ := hn
  exact liftedOps_of_D vt P hinh I hsh hext hseqF (hDc n f hf)

/-- A name `seqBound?` reads starts with `S`. -/
theorem seqBound_head {name : String} {b : SeqBound} (h : seqBound? name = some b) :
    name.toList.head? = some 'S' := by
  unfold seqBound? at h
  split at h <;> first | rfl | cases h

/-- **The lifted operators read the partial `Sequence` sites of a program's extended factory as
    the term theorem needs** (`SeqSiteOps`): Core's operations as Core does, the operators
    declared at their type by their lift, and every fallback as its operation. -/
theorem liftedOps_seqSiteOps {arity : String → Option Nat} (har : arity "arrow" = some 2)
    (hinh : ∀ s, Nonempty (SortDenote tc s)) {I : OpInterp tc} (hI : MapSeqStandard tc I)
    (hP0 : P.toList.head? ≠ some '$')
    {p : Program} {occs : List (String × LMonoTy)}
    (hdt : ∀ block md, Decl.type (.data block) md ∈ p.decls → ∀ dt ∈ block,
      Datatypes.DatatypeWF dt ∧ ∀ c ∈ dt.constrs,
        seqBound? (Core.NameMangling.demangledBaseNameAnyPrefix c.name.name) = none)
    (hone : ∀ o ty ty', p.datatypeFactory.get? o = none → (o, ty) ∈ occs → (o, ty') ∈ occs →
      ty' = ty)
    (hwk : ∀ q ∈ occs, LMonoTy.WellKinded arity q.2)
    (hg : ∀ q ∈ occs, LMonoTy.freeVars q.2 = [])
    (hsh : ∀ q ∈ newOccs p.datatypeFactory occs, encShaped q.2 = true)
    {extra : List LiftSpec}
    (hext : ∀ l ∈ extra, (addMono p.datatypeFactory occs).get? l.name = none)
    (hseqF : ∀ name a, (addMono p.datatypeFactory occs).get? (seqOffName P name a) = none)
    (hcopy : ∀ name b ty, canonBase? name = some b →
      FactoryInst (addMono p.datatypeFactory occs) name ty →
      EncRel vt ty (I name (ty.substTyVars vt))
        (liftedOps vt P hinh I p.datatypeFactory occs hsh extra b ((trMono ty).substTyVars vt))) :
    SeqSiteParts P (addMono p.datatypeFactory occs) I
      (copyView (liftedOps vt P hinh I p.datatypeFactory occs hsh extra)) vt := by
  have hcore := fun {n} (hn : IsCoreName n) => liftedOps_core vt P hinh I hsh hext hseqF
    (fun n f hf => datatypeFactory_core hf) hn
  have hcoreV : ∀ {n}, IsCoreName n →
      copyView (liftedOps vt P hinh I p.datatypeFactory occs hsh extra) n = I n := by
    intro n hn
    obtain ⟨f, hf⟩ := hn
    rw [copyView_of_none (canonBase_none_of_copyPrefix (core_copyPrefix_none hf))]
    exact hcore ⟨f, hf⟩
  have hJ : MapSeqStandard tc (copyView (liftedOps vt P hinh I p.datatypeFactory occs hsh extra)) :=
    hI.congr_op fun n hn => hcoreV (mapSeqOps_core n hn)
  refine seqSiteParts_of vt hI hJ ?_ ?_
  · intro name a r base b hsite hinst
    rcases ext_site_cases hdt hsite hinst with ⟨hb, hRF⟩ | ⟨-, -, ty, hq, hD, hm⟩
    · obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 hb
      refine .inl ⟨seqBound_head hb', hRF, ?_⟩
      rw [copyView_of_some (canonBase_seqLengthName name (trMono a)),
        copyView_of_none (canonBase_none_of_head (n := "Sequence.length") (by decide))]
    · right
      cases hcb : canonBase? name with
      | some b₀ =>
        rw [copyView_of_some (canonBase_canonOp (o := ⟨name, ()⟩) _ hcb)]
        exact hcopy name b₀ _ hcb hinst
      | none =>
      rw [canonOp_of_canonBase_none (o := ⟨name, ()⟩) _ hcb, copyView_of_none hcb]
      -- The operator is declared at its occurrence's type, its one instance.
      obtain ⟨f, hf, S, hS⟩ := hinst
      rw [hm] at hf
      cases hf
      rw [monoFunc_instTy_ground har name (hwk _ hq) (hg _ hq) S] at hS
      have hl : (⟨name, name, ty, hsh _ (mem_newOccs.2 ⟨hq, hD⟩)⟩ : LiftSpec) ∈
          newSpecs p.datatypeFactory occs hsh :=
        mem_newSpecs.2 ⟨(name, ty), mem_newOccs.2 ⟨hq, hD⟩, rfl, rfl, rfl⟩
      have henc := liftAll_encodes vt hinh I I (.of_nodup (newSpecs_nodup hone hsh)) _ hl
      rw [liftedOps_at vt P hinh I hsh hext hseqF (by rw [hm]; rfl)]
      subst hS
      exact henc
  · intro name a r base b hsite hinst _ hshp
    rw [copyView_of_none (canonBase_none_of_head (seqOffName_head P hP0 name a))]
    exact liftSeqOffs_off vt P _ hinh I _
      (seqOffsApart_ext hdt fun q hq _ _ S S' => by
        rw [monoFunc_instTy_ground har q.1 (hwk q hq) (hg q hq) S,
          monoFunc_instTy_ground har q.1 (hwk q hq) (hg q hq) S'])
      ⟨name, a, r, base, b, hsite, hinst, hshp⟩

/-- A fallback of a partial `Sequence` operation is not named `StringsToSmt.CastU8Off`. -/
theorem castU8Off_ne_seqOff (name : String) (a : LMonoTy) :
    castU8OffName P ≠ seqOffName P name a := by
  intro h
  have h' := congrArg String.toList h
  simp only [castU8OffName, seqOffName, seqOffPrefix, String.toList_append,
    List.append_assoc] at h'
  have h'' := congrArg (List.take 2) (List.append_cancel_left h')
  rw [List.take_append_of_le_length (by decide)] at h''
  exact absurd h'' (by decide)

/-- **The lifted operators read `StringsToSmt.CastU8Off` as `U16Str.CastU8` on the encodings**
    (`OffOps`), when the phase's added functions lift it (`castU8OffSpec P`). -/
theorem liftedOps_offOps (hinh : ∀ s, Nonempty (SortDenote tc s)) (I : OpInterp tc)
    {D : Lambda.Factory CoreLParams} {occs : List (String × LMonoTy)}
    (hsh : ∀ q ∈ newOccs D occs, encShaped q.2 = true) {extra : List LiftSpec}
    (hnd : SpecsAgree extra) (hc : castU8OffSpec P ∈ extra)
    (hcast : (addMono D occs).get? (castU8OffName P) = none) :
    OffOps P I (liftedOps vt P hinh I D occs hsh extra) := by
  have e : liftedOps vt P hinh I D occs hsh extra (castU8OffName P) =
      liftAll vt hinh I I extra (castU8OffName P) := by
    funext s
    unfold liftedOps
    rw [liftSeqOffs_other vt P _ hinh I _ (castU8Off_ne_seqOff P) s]
    refine liftAll_other vt hinh I _ (fun hm => ?_) s
    obtain ⟨l, hl, hn⟩ := List.mem_map.1 hm
    obtain ⟨q, hq, -, hname, -⟩ := mem_newSpecs.1 hl
    obtain ⟨hq1, hq2⟩ := mem_newOccs.1 hq
    rw [← hn, hname] at hcast
    rw [addMono_get_none hq2, List.find?_eq_none] at hcast
    exact hcast _ (List.mem_map.2 ⟨q, hq1, rfl⟩) (by simp [monoFunc, LFuncDefined.toLFunc])
  refine ⟨fun vt' x hx => ?_⟩
  rw [e]
  exact (offOps_liftAll vt hinh I I hnd hc).castU8Off vt' x hx

/-! ## The names under the root -/

/-- A name under the root `P`: the names the phase generates. -/
@[expose] def Rooted (P n : String) : Prop := P.toList <+: n.toList

/-- A name built by appending to the root is under the root. -/
theorem rooted_append (s : String) : Rooted P (P ++ s) := by
  simp only [Rooted, String.toList_append]; exact List.prefix_append _ _

/-- A name starting as a copy's does is not under a root that does not. -/
theorem not_rooted_of_head (hP0 : P.toList.head? ≠ some '$') (hPne : P ≠ "") {n : String}
    (h : n.toList.head? = some '$') : ¬ Rooted P n := by
  intro ⟨t, ht⟩
  cases hp : P.toList with
  | nil => exact hPne (String.toList_inj.1 (by simpa using hp))
  | cons c cs =>
    rw [hp] at hP0 ht
    rw [← ht] at h
    simp only [List.cons_append, List.head?_cons] at h hP0
    exact hP0 h

/-- A guard is named under the root. -/
theorem seqGuardName_rooted (name : String) (a : LMonoTy) : Rooted P (seqGuardName P name a) := by
  simpa only [seqGuardName, seqGuardPrefix, seqOffPrefix, String.append_assoc] using
    rooted_append P _

/-- A function of the table is named under the root. -/
theorem absName_rooted (k : Nat) : Rooted P (absName P k) := by
  simpa only [absName, String.append_assoc] using rooted_append P _

/-- The copy of `Sequence.length` a range condition reads starts as a copy's name. -/
theorem seqLengthName_head (name : String) (a' : LMonoTy) :
    (seqLengthName name a').toList.head? = some '$' := by
  have hpfx : ∀ pfx, pfx.toList.head? = some '$' →
      (Core.NameMangling.copyName pfx "Sequence.length" [a']).toList.head? = some '$' := by
    intro pfx hp
    simp only [Core.NameMangling.copyName, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      String.toList_append, List.append_assoc]
    cases hq : pfx.toList with
    | nil => rw [hq] at hp; cases hp
    | cons c cs => rw [hq] at hp; simpa using hp
  unfold seqLengthName
  split
  · rename_i pfx hp
    split
    · exact hpfx _ (copyPrefixOf_head hp)
    · exact hpfx _ (copyPrefixOf_head copyPrefixOf_monoPrefix)
  · exact hpfx _ (copyPrefixOf_head copyPrefixOf_monoPrefix)

/-- `StringsToSmt.CastU8Off` is not a guard. -/
theorem castU8Off_ne_seqGuard (name : String) (a : LMonoTy) :
    castU8OffName P ≠ seqGuardName P name a := by
  intro h
  have h' := congrArg String.toList h
  simp only [castU8OffName, seqGuardName, seqGuardPrefix, seqOffPrefix, String.toList_append,
    List.append_assoc] at h'
  have h'' := congrArg (List.take 2) (List.append_cancel_left h')
  rw [List.take_append_of_le_length (by decide)] at h''
  exact absurd h'' (by decide)

/-- `StringsToSmt.CastU8Off` is not a function of the table. -/
theorem castU8Off_ne_abs (k : Nat) : castU8OffName P ≠ absName P k := by
  intro h
  have h' := congrArg String.toList h
  simp only [castU8OffName, absName, String.toList_append, List.append_assoc] at h'
  have h'' := congrArg (List.take 2) (List.append_cancel_left h')
  rw [List.take_append_of_le_length (by decide)] at h''
  exact absurd h'' (by decide)

/-! ## The layers -/

/-- The names the guard and table layer may change: the guards and the table's functions. -/
@[expose] def GuardOrAbs (P n : String) : Prop :=
  (∃ name a, n = seqGuardName P name a) ∨ ∃ k, n = absName P k

/-- The guards and the table's functions are named under the root. -/
theorem rooted_of_guardOrAbs {n : String} (h : GuardOrAbs P n) : Rooted P n := by
  rcases h with ⟨name, a, rfl⟩ | ⟨k, rfl⟩
  · exact seqGuardName_rooted P name a
  · exact absName_rooted P k

/-- **The operators of the target model**: the program's functions defined by a body read by
    their translated bodies (`bodyOps`), over a layer `gl` interpreting the guards and the
    table's functions, over the lifted operators with copies read as their bases
    (`copyView`, `liftedOps`). -/
noncomputable def targetOps (inh : TyConstrInterp.AllInhabited tc)
    (fv₀ : FreeVarVal CoreLParams tc) (hinh : ∀ s, Nonempty (SortDenote tc s))
    (I : OpInterp tc) (D : Lambda.Factory CoreLParams) (occs : List (String × LMonoTy))
    (hsh : ∀ q ∈ newOccs D occs, encShaped q.2 = true) (extra : List LiftSpec)
    (gl : OpInterp tc → OpInterp tc) (bs : List (BodySpec CoreLParams)) : OpInterp tc :=
  bodyOps inh vt fv₀ (gl (copyView (liftedOps vt P hinh I D occs hsh extra))) bs

/-- **The operators of the target model are encoded where the term theorem reads them**
    (`OpsEncoded`, `SeqSiteOps`, `AbsEncoded`), over a program's extended factory, when the guard
    and table layer changes only the guards and the table's functions, reads the guards by their
    bodies (`GuardsByBody`) and the table's functions as the encodings of their terms
    (`AbsEncoded`), copies of Core's polymorphic functions are encoded by their bases at their
    instances (`hcopy`), the names of the factory and of the partial `Sequence` sites are outside
    the root, and the program's functions are related to their translations (`BodyEnc`). -/
theorem targetOps_encoded {arity : String → Option Nat} (har : arity "arrow" = some 2)
    (inh : TyConstrInterp.AllInhabited tc) (fv₀ : FreeVarVal CoreLParams tc)
    (hinh : ∀ s, Nonempty (SortDenote tc s)) {I : OpInterp tc} {T : Array AbsKey}
    {rd : (vt : TyVarVal) → TyDenote tc vt regexTy → List Nat → Prop}
    (hIs : StrOps I) (hIi : IntBoolOps I) (hIr : RegexOps I rd) (hI : MapSeqStandard tc I)
    (hP0 : P.toList.head? ≠ some '$') (hPne : P ≠ "")
    {p : Program} {occs : List (String × LMonoTy)}
    (hdt : ∀ block md, Decl.type (.data block) md ∈ p.decls → ∀ dt ∈ block,
      Datatypes.DatatypeWF dt ∧ ∀ c ∈ dt.constrs,
        seqBound? (Core.NameMangling.demangledBaseNameAnyPrefix c.name.name) = none)
    (hone : ∀ o ty ty', p.datatypeFactory.get? o = none → (o, ty) ∈ occs → (o, ty') ∈ occs →
      ty' = ty)
    (hwk : ∀ q ∈ occs, LMonoTy.WellKinded arity q.2)
    (hg : ∀ q ∈ occs, LMonoTy.freeVars q.2 = [])
    (hsh : ∀ q ∈ newOccs p.datatypeFactory occs, encShaped q.2 = true)
    (hD : ∀ name, (p.datatypeFactory.get? name).isSome → isNonSmtStrOpName name = false →
      SelfEncodedAt vt p.datatypeFactory I name)
    (hcastD : p.datatypeFactory.get? (castU8OffName P) = none)
    (hcastO : ∀ ty, (castU8OffName P, ty) ∉ occs)
    {extra : List LiftSpec} (hnd : SpecsAgree extra) (hc : castU8OffSpec P ∈ extra)
    (hext : ∀ l ∈ extra, (addMono p.datatypeFactory occs).get? l.name = none)
    (hseqF : ∀ name a, (addMono p.datatypeFactory occs).get? (seqOffName P name a) = none)
    (hFP : ∀ n, ((addMono p.datatypeFactory occs).get? n).isSome → ¬ Rooted P n)
    (hsiteR : ∀ name ty, (seqSite? name ty).isSome → ¬ Rooted P name)
    (hcopy : ∀ name b ty, canonBase? name = some b →
      FactoryInst (addMono p.datatypeFactory occs) name ty →
      EncRel vt ty (I name (ty.substTyVars vt))
        (liftedOps vt P hinh I p.datatypeFactory occs hsh extra b ((trMono ty).substTyVars vt)))
    {gl : OpInterp tc → OpInterp tc}
    (hgl : ∀ K n, ¬ GuardOrAbs P n → gl K n = K n)
    (hguards : GuardsByBody P (addMono p.datatypeFactory occs)
      (gl (copyView (liftedOps vt P hinh I p.datatypeFactory occs hsh extra))) vt)
    (habs : AbsEncoded P T I
      (gl (copyView (liftedOps vt P hinh I p.datatypeFactory occs hsh extra))) vt)
    {srcs : List (LFunc CoreLParams × Expr)} {bs : List (BodySpec CoreLParams)}
    (hbs : List.Rel₂ (BodyEnc P T (addMono p.datatypeFactory occs) I) srcs bs) :
    OpsEncoded (addMono p.datatypeFactory occs) I
        (targetOps vt P inh fv₀ hinh I p.datatypeFactory occs hsh extra gl bs) vt ∧
      SeqSiteOps P (addMono p.datatypeFactory occs) I
        (targetOps vt P inh fv₀ hinh I p.datatypeFactory occs hsh extra gl bs) vt ∧
      AbsEncoded P T I
        (targetOps vt P inh fv₀ hinh I p.datatypeFactory occs hsh extra gl bs) vt := by
  let base := copyView (liftedOps vt P hinh I p.datatypeFactory occs hsh extra)
  have hnr : ∀ n, ¬ Rooted P n → gl base n = base n :=
    fun n hn => hgl base n fun h => hn (rooted_of_guardOrAbs P h)
  have hcoreB : ∀ n, IsCoreName n → base n = I n := by
    intro n hn
    obtain ⟨f, hf⟩ := hn
    rw [show base n = _ from copyView_of_none (canonBase_none_of_copyPrefix (core_copyPrefix_none hf))]
    exact liftedOps_core vt P hinh I hsh hext hseqF (fun _ _ hf => datatypeFactory_core hf) ⟨f, hf⟩
  have hcoreR : ∀ n, IsCoreName n → ¬ Rooted P n := by
    intro n hn
    obtain ⟨f, hf⟩ := hn
    exact hFP n (by
      rw [addMono_get_of (datatypeFactory_core hf)]; rfl)
  -- The operators the phase keeps.
  have hops : OpsEncoded (addMono p.datatypeFactory occs) I (gl base) vt := by
    have h0 := opsEncoded_copyView vt
      (liftedOps_encoded vt P har hinh I hone hwk hg hsh hD hcastD hcastO hext hseqF)
      (fun name b ty hb _ _ _ _ hinst => hcopy name b ty hb hinst)
    intro name ty hn hc' hs htg hT hinst
    have hr : ¬ Rooted P (canonOp ⟨name, ()⟩ (some ty)).name := by
      rcases canonOp_cases ⟨name, ()⟩ (some ty) with h | h
      · rw [h]
        obtain ⟨f, hf, -⟩ := hinst
        exact hFP name (by rw [hf]; rfl)
      · exact not_rooted_of_head P hP0 hPne h
    rw [hnr _ hr]
    exact h0 name ty hn hc' hs htg hT hinst
  -- The partial `Sequence` sites.
  have hparts : SeqSiteParts P (addMono p.datatypeFactory occs) I (gl base) vt := by
    refine (liftedOps_seqSiteOps vt P har hinh hI hP0 hdt hone hwk hg hsh hext hseqF
      hcopy).congr fun n hn => hgl base n ?_
    rintro (⟨name', a', rfl⟩ | ⟨k, rfl⟩)
    · rcases hn with ⟨name, ty, hsite, hcn | ⟨a, hl⟩⟩ | ⟨name, a, ho⟩
      · rcases canonOp_cases ⟨name, ()⟩ ty with h | h
        · rw [h] at hcn
          exact hsiteR name ty hsite (by
            have := seqGuardName_rooted P name' a'; rw [hcn] at this; exact this)
        · exact not_rooted_of_head P hP0 hPne (hcn ▸ h) (seqGuardName_rooted P name' a')
      · exact not_rooted_of_head P hP0 hPne (hl ▸ seqLengthName_head name a)
          (seqGuardName_rooted P name' a')
      · exact seqGuardName_ne_seqOffName P name' name a' a ho
    · rcases hn with ⟨name, ty, hsite, hcn | ⟨a, hl⟩⟩ | ⟨name, a, ho⟩
      · rcases canonOp_cases ⟨name, ()⟩ ty with h | h
        · rw [h] at hcn
          exact hsiteR name ty hsite (by
            have := absName_rooted P k; rw [hcn] at this; exact this)
        · exact not_rooted_of_head P hP0 hPne (hcn ▸ h) (absName_rooted P k)
      · exact not_rooted_of_head P hP0 hPne (hl ▸ seqLengthName_head name a) (absName_rooted P k)
      · exact absName_ne_seqOffName P k name a ho
  have hseq : SeqSiteOps P (addMono p.datatypeFactory occs) I (gl base) vt :=
    SeqSiteOps.of_parts hparts hguards
  -- `StringsToSmt.CastU8Off`.
  have hO : OffOps P I (gl base) := by
    have h0 := liftedOps_offOps vt P hinh I hsh hnd hc (addMono_get_absent hcastD hcastO)
    refine ⟨fun vt' x hx => ?_⟩
    rw [hgl base _ (by
      rintro (⟨name, a, h⟩ | ⟨k, h⟩)
      · exact castU8Off_ne_seqGuard P name a h
      · exact castU8Off_ne_abs P k h)]
    rw [show base (castU8OffName P) = _ from
      copyView_of_none (canonBase_none_of_head (head_root_append P hP0 _ (by decide)))]
    exact h0.castU8Off vt' x hx
  exact bodyOps_encoded vt hIs hIi hIr inh fv₀ _ hbs hops hseq habs hO
    (fun n hn => by rw [hnr n (hcoreR n hn)]; exact hcoreB n hn)

/-- **At a name of the factory `D` that no body defines and outside the root, the target model is
    the source.** -/
theorem targetOps_of_D (inh : TyConstrInterp.AllInhabited tc) (fv₀ : FreeVarVal CoreLParams tc)
    (hinh : ∀ s, Nonempty (SortDenote tc s)) (I : OpInterp tc)
    {D : Lambda.Factory CoreLParams} {occs : List (String × LMonoTy)}
    (hsh : ∀ q ∈ newOccs D occs, encShaped q.2 = true) {extra : List LiftSpec}
    (hext : ∀ l ∈ extra, (addMono D occs).get? l.name = none)
    (hseqF : ∀ name a, (addMono D occs).get? (seqOffName P name a) = none)
    {gl : OpInterp tc → OpInterp tc} (hgl : ∀ K n, ¬ GuardOrAbs P n → gl K n = K n)
    {bs : List (BodySpec CoreLParams)} {n : String} {f : LFunc CoreLParams}
    (hD : D.get? n = some f) (hn : ¬ GuardOrAbs P n) (hnb : canonBase? n = none)
    (hb : n ∉ bs.map (·.f.name.name)) :
    targetOps vt P inh fv₀ hinh I D occs hsh extra gl bs n = I n := by
  unfold targetOps
  rw [bodyOps_other inh vt fv₀ _ bs hb, hgl _ n hn, copyView_of_none hnb]
  exact liftedOps_of_D vt P hinh I hsh hext hseqF hD

/-! ## Consistency with the evaluators -/

/-- **A runtime factory over Core's has parametric evaluators** in the names outside `S`, when
    `S` holds the names of the constructors its datatypes declare: its functions are Core's,
    program functions (which have no evaluator), or generated for a datatype. -/
theorem runtimeFactory_evalParametric {ds : List Decl} {S : String → Prop}
    (hS : ∀ block md fac, Decl.type (.data block) md ∈ ds →
      genBlockFactory (T := CoreLParams) block = .ok fac → ∀ dt ∈ block, ∀ c ∈ dt.constrs,
        S c.name.name)
    (hE : ∀ block md fac, Decl.type (.data block) md ∈ ds →
      genBlockFactory (T := CoreLParams) block = .ok fac → ∀ dt ∈ block,
        S (Lambda.elimFuncName dt).name) :
    (Core.Specification.Analysis.runtimeFactoryOf Core.Factory ds).EvalParametric S := by
  refine Core.programFactory_evalParametric _ S fun fn hfn => ?_
  rcases List.mem_append.1 (Core.mem_contributed_of_runtimeFactoryOf hfn) with h | h
  · exact .inl (Array.mem_toList_iff.1 h)
  · obtain ⟨d, hd, hf⟩ := List.mem_flatMap.1 h
    match d, hd, hf with
    | .func f md, _, hf =>
      simp only [Core.declFns, List.mem_singleton] at hf
      subst hf
      exact .inr (.inl rfl)
    | .recFuncBlock fs md, _, hf =>
      simp only [Core.declFns, List.mem_map] at hf
      obtain ⟨f, -, rfl⟩ := hf
      exact .inr (.inl rfl)
    | .type (.data block) md, hd, hf =>
      simp only [Core.declFns] at hf
      split at hf
      · rename_i fac hgen
        exact .inr (.inr (Lambda.genBlockFactory_evalParametric hgen (hS block md fac hd hgen)
          (hE block md fac hd hgen) fn (Array.mem_toList_iff.1 hf)))
      · cases hf
    | .type (.syn _) _, _, hf => simp [Core.declFns] at hf
    | .type (.con _) _, _, hf => simp [Core.declFns] at hf
    | .ax _ _, _, hf => simp [Core.declFns] at hf
    | .lemma _ _, _, hf => simp [Core.declFns] at hf
    | .distinct _ _ _, _, hf => simp [Core.declFns] at hf
    | .proc _ _, _, hf => simp [Core.declFns] at hf

set_option maxRecDepth 1000 in -- fails at 512, builds at 1000
/-- The operators the axioms of `Core.Factory` read are Core's. -/
theorem axiomOps_core : ∀ n ∈ Core.FactoryAxiomOps.coreAxiomOpNames, IsCoreName n := by
  intro n hn
  simp only [Core.FactoryAxiomOps.coreAxiomOpNames, List.mem_cons, List.not_mem_nil,
    or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, get?_wf (wf := mapSelectFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := mapConstFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := mapUpdateFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := setContainsFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := setEmptyFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := setInsertFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := boolOrFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := setRemoveFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := boolAndFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := boolNotFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := setUnionFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := setIntersectFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := setDifferenceFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := seqLengthFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := intGeFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := seqEmptyFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := seqAppendFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := intAddFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := seqSelectFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := intLtFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := intSubFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := seqSelectUnsafeFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := intLeFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := seqBuildFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := seqUpdateFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := seqUpdateUnsafeFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := seqContainsFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := seqTakeFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := seqTakeUnsafeFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := seqDropFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := seqDropUnsafeFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := setDiffFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := boolImpliesFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := mapSplitFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := mapSepConjFunc) (by wf_mem)⟩
  · exact ⟨_, get?_wf (wf := mapSepImpFunc) (by wf_mem)⟩

/-- **At a name the phase's added functions lift, the lifted operators encode its source**, when
    a lift of the same name among the operators the factory lacks has the same source and type,
    and no fallback of a `Sequence` site has the name. -/
theorem liftedOps_extra_encodes (hinh : ∀ s, Nonempty (SortDenote tc s)) (I : OpInterp tc)
    {D : Lambda.Factory CoreLParams} {occs : List (String × LMonoTy)}
    (hsh : ∀ q ∈ newOccs D occs, encShaped q.2 = true) {extra : List LiftSpec}
    (hnd : SpecsAgree extra) (hone : ∀ o ty ty', D.get? o = none → (o, ty) ∈ occs →
      (o, ty') ∈ occs → ty' = ty)
    {l : LiftSpec} (hl : l ∈ extra) (hseq : ∀ name a, l.name ≠ seqOffName P name a)
    (hcompat : ∀ l' ∈ newSpecs D occs hsh, l'.name = l.name → l'.src = l.src ∧ l'.ty = l.ty) :
    EncRel vt l.ty (I l.src (l.ty.substTyVars vt))
      (liftedOps vt P hinh I D occs hsh extra l.name ((trMono l.ty).substTyVars vt)) := by
  unfold liftedOps
  rw [liftSeqOffs_other vt P _ hinh I _ hseq]
  by_cases hm : l.name ∈ (newSpecs D occs hsh).map (·.name)
  · obtain ⟨l', hl', hn⟩ := List.mem_map.1 hm
    obtain ⟨hs, ht⟩ := hcompat l' hl' hn
    have := liftAll_encodes vt hinh I (liftAll vt hinh I I extra)
      (.of_nodup (newSpecs_nodup hone hsh)) l' hl'
    rw [hn, hs, ht] at this
    exact this
  · rw [liftAll_other vt hinh I _ hm]
    exact liftAll_encodes vt hinh I I hnd l hl

/-- **At a name the phase's added functions lift, the lifted operators are the encoding of its
    source** (`liftedOps_extra_encodes`, as a value). -/
theorem liftedOps_extra_eq (hinh : ∀ s, Nonempty (SortDenote tc s)) (I : OpInterp tc)
    {D : Lambda.Factory CoreLParams} {occs : List (String × LMonoTy)}
    (hsh : ∀ q ∈ newOccs D occs, encShaped q.2 = true) {extra : List LiftSpec}
    (hnd : SpecsAgree extra) (hone : ∀ o ty ty', D.get? o = none → (o, ty) ∈ occs →
      (o, ty') ∈ occs → ty' = ty)
    {l : LiftSpec} (hl : l ∈ extra) (hseq : ∀ name a, l.name ≠ seqOffName P name a)
    (hcompat : ∀ l' ∈ newSpecs D occs hsh, l'.name = l.name → l'.src = l.src ∧ l'.ty = l.ty) :
    liftedOps vt P hinh I D occs hsh extra l.name ((trMono l.ty).substTyVars vt) =
      TermProps.encOf vt hinh l.shaped (I l.src (l.ty.substTyVars vt)) := by
  unfold liftedOps
  rw [liftSeqOffs_other vt P _ hinh I _ hseq]
  by_cases hm : l.name ∈ (newSpecs D occs hsh).map (·.name)
  · obtain ⟨l', hl', hn⟩ := List.mem_map.1 hm
    obtain ⟨hs, ht⟩ := hcompat l' hl' hn
    have := liftAll_eq vt hinh I (liftAll vt hinh I I extra)
      (.of_nodup (newSpecs_nodup hone hsh)) l' hl'
    obtain ⟨src, name, ty, sh⟩ := l
    obtain ⟨src', name', ty', sh'⟩ := l'
    simp only at hn hs ht this ⊢
    subst hn hs ht
    exact this
  · rw [liftAll_other vt hinh I _ hm]
    exact liftAll_eq vt hinh I I hnd l hl

/-- A curried type the encoding reaches at its result and arguments is one it reaches. -/
theorem encShaped_mkArrow' (o : LMonoTy) (ho : encShaped o = true) :
    ∀ (is : List LMonoTy), (∀ i ∈ is, encShaped i = true) →
      encShaped (LMonoTy.mkArrow' o is) = true
  | [], _ => by simpa [LMonoTy.mkArrow'] using ho
  | i :: is, h => by
    simp only [LMonoTy.mkArrow', LMonoTy.arrow, encShaped, Bool.and_eq_true]
    exact ⟨h i List.mem_cons_self,
      encShaped_mkArrow' o ho is fun j hj => h j (List.mem_cons_of_mem _ hj)⟩

end Core.StringsToSmt.Model

end
