/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.StringsToSmtValues
import all Strata.Transform.StringsToSmtValues
import all Strata.Transform.StringsToSmtTermProps
import all Strata.DL.Lambda.LTy
import Strata.DL.Lambda.Denote.FixedDenote
import Strata.DL.Lambda.FactoryProps
import Strata.DL.Util.Nodup
import Strata.DL.Lambda.LTyUnifyProps
import all Strata.DL.Lambda.Denote.LExprDenoteTySubst
import Strata.DL.Lambda.Denote.LExprDenoteSubst
public import Strata.DL.Lambda.Denote.BodyInterp
import all Strata.DL.Lambda.Denote.BodyInterp
import all Strata.DL.Lambda.Denote.LExprDenoteProps
public import Strata.DL.Lambda.Denote.MapSeqModel

/-! # The encoded model of the translated program's functions

Step 3 of the proof of `StringsToSmtSound` (`Strata.Transform.StringsToSmtSound`): from a model of
the source program's functions, a model of the translated program's functions that interprets each
of the program's own functions as the encoding of its source interpretation.

The phase keeps each function's name and translates its signature, so the target interpretation
of a name at the translated sort is chosen as the encoding of the source interpretation at the
source sort (`encOf`, `liftOp`). The program's functions are monomorphic (the phase requires
`noPolymorphicFunctions`), so each name has one sort, whatever the type-variable valuation.

Key results: `encOf_spec`, `liftAll_encodes`, `liftAll_other`. -/

public section

namespace Core.StringsToSmt.TermProps

open Lambda

variable {tc : TyConstrInterp} (vt : TyVarVal) {P : String} {T : Array AbsKey}

/-- **The encoding of a value**, chosen among its encodings, at a type where `encShaped` holds. -/
noncomputable def encOf (hinh : ∀ s, Nonempty (SortDenote tc s)) {τ : LMonoTy}
    (hτ : encShaped τ = true) (x : TyDenote tc vt τ) : TyDenote tc vt (trMono τ) :=
  Classical.choose (encRel_total vt hinh hτ x)

/-- `encOf` is an encoding. -/
theorem encOf_spec (hinh : ∀ s, Nonempty (SortDenote tc s)) {τ : LMonoTy}
    (hτ : encShaped τ = true) (x : TyDenote tc vt τ) : EncRel vt τ x (encOf vt hinh hτ x) :=
  Classical.choose_spec (encRel_total vt hinh hτ x)

/-- **An operator interpretation with one name lifted**: `J` interprets `name`, at the sort of
    the translated type `trMono τ`, as the encoding of `I`'s interpretation of `src` at the sort
    of `τ`, and is `J₀` elsewhere. A function of the program is lifted from itself; a fallback the
    phase declares is lifted from the operation it stands for. -/
noncomputable def liftOp (hinh : ∀ s, Nonempty (SortDenote tc s)) (I J₀ : OpInterp tc)
    (src name : String) {τ : LMonoTy} (hτ : encShaped τ = true) : OpInterp tc :=
  fun n s =>
    open Classical in
    if h : n = name ∧ s = (trMono τ).substTyVars vt then
      cast (by rw [h.2]) (encOf vt hinh hτ (I src (τ.substTyVars vt)))
    else J₀ n s

/-- **The lifted name is encoded**: `liftOp` interprets `name` at the translated sort as an
    encoding of `I`'s interpretation of `src` at the source sort. -/
theorem liftOp_encodes (hinh : ∀ s, Nonempty (SortDenote tc s)) (I J₀ : OpInterp tc)
    (src name : String) {τ : LMonoTy} (hτ : encShaped τ = true) :
    EncRel vt τ (I src (τ.substTyVars vt))
      (liftOp vt hinh I J₀ src name hτ name ((trMono τ).substTyVars vt)) := by
  simp only [liftOp, and_self, ↓reduceDIte, cast_eq]
  exact encOf_spec vt hinh hτ _

/-- `liftOp` keeps every other name. -/
theorem liftOp_other (hinh : ∀ s, Nonempty (SortDenote tc s)) (I J₀ : OpInterp tc)
    {src name n : String} {τ : LMonoTy} (hτ : encShaped τ = true) (hn : n ≠ name) (s : LSort) :
    liftOp vt hinh I J₀ src name hτ n s = J₀ n s := by
  simp [liftOp, hn]

/-- A name to lift (`liftOp`): the operation `src` it reads, at the type `ty`. -/
structure LiftSpec where
  src : String
  name : String
  ty : LMonoTy
  shaped : encShaped ty = true

/-- **An operator interpretation with every name of `ls` lifted** (`liftOp`), `J₀` elsewhere. -/
noncomputable def liftAll (hinh : ∀ s, Nonempty (SortDenote tc s)) (I J₀ : OpInterp tc) :
    List LiftSpec → OpInterp tc
  | [] => J₀
  | l :: ls => liftOp vt hinh I (liftAll hinh I J₀ ls) l.src l.name l.shaped

/-- `liftAll` keeps every name it does not lift. -/
theorem liftAll_other (hinh : ∀ s, Nonempty (SortDenote tc s)) (I J₀ : OpInterp tc) {n : String} :
    ∀ {ls : List LiftSpec}, n ∉ ls.map (·.name) → ∀ s, liftAll vt hinh I J₀ ls n s = J₀ n s
  | [], _, _ => rfl
  | l :: ls, h, s => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [liftAll]
    rw [liftOp_other vt hinh I _ l.shaped h.1, liftAll_other hinh I J₀ h.2]

/-- **Specs of one name are the same spec**: a list may lift a name twice, the same way. -/
@[expose] def SpecsAgree (ls : List LiftSpec) : Prop :=
  ∀ l ∈ ls, ∀ l' ∈ ls, l.name = l'.name → l = l'

/-- Specs of distinct names agree. -/
theorem SpecsAgree.of_nodup : ∀ {ls : List LiftSpec}, (ls.map (·.name)).Nodup → SpecsAgree ls
  | [], _, _, h, _, _, _ => by cases h
  | l₀ :: ls, hnd, l, hl, l', hl', he => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hl with h1 | h1 <;> rcases List.mem_cons.1 hl' with h2 | h2
    · rw [h1, h2]
    · subst h1; exact absurd (he ▸ List.mem_map.2 ⟨l', h2, rfl⟩) hnd.1
    · subst h2; exact absurd (he.symm ▸ List.mem_map.2 ⟨l, h1, rfl⟩) hnd.1
    · exact SpecsAgree.of_nodup hnd.2 l h1 l' h2 he

/-- Specs agreeing in a list agree in its tail. -/
theorem SpecsAgree.tail {l₀ : LiftSpec} {ls : List LiftSpec} (h : SpecsAgree (l₀ :: ls)) :
    SpecsAgree ls :=
  fun l hl l' hl' => h l (.tail _ hl) l' (.tail _ hl')

/-- **Each lifted name is encoded** when the names lifted are distinct. -/
theorem liftAll_encodes (hinh : ∀ s, Nonempty (SortDenote tc s)) (I J₀ : OpInterp tc) :
    ∀ {ls : List LiftSpec}, SpecsAgree ls → ∀ l ∈ ls,
      EncRel vt l.ty (I l.src (l.ty.substTyVars vt))
        (liftAll vt hinh I J₀ ls l.name ((trMono l.ty).substTyVars vt))
  | [], _, _, h => by cases h
  | l₀ :: ls, hag, l, hl => by
    by_cases hne : l.name = l₀.name
    · obtain rfl := hag l hl l₀ List.mem_cons_self hne
      exact liftOp_encodes vt hinh I _ l.src l.name l.shaped
    · have hl : l ∈ ls := (List.mem_cons.1 hl).resolve_left fun h => hne (h ▸ rfl)
      simp only [liftAll]
      rw [liftOp_other vt hinh I _ l₀.shaped hne]
      exact liftAll_encodes hinh I J₀ hag.tail l hl

/-- **A lifted name reads the chosen encoding of its source**, when the names lifted are
    distinct. -/
theorem liftAll_eq (hinh : ∀ s, Nonempty (SortDenote tc s)) (I J₀ : OpInterp tc) :
    ∀ {ls : List LiftSpec}, SpecsAgree ls → ∀ l ∈ ls,
      liftAll vt hinh I J₀ ls l.name ((trMono l.ty).substTyVars vt) =
        encOf vt hinh l.shaped (I l.src (l.ty.substTyVars vt))
  | [], _, _, h => by cases h
  | l₀ :: ls, hag, l, hl => by
    by_cases hne : l.name = l₀.name
    · obtain rfl := hag l hl l₀ List.mem_cons_self hne
      simp only [liftAll, liftOp, and_self, ↓reduceDIte, cast_eq]
    · have hl : l ∈ ls := (List.mem_cons.1 hl).resolve_left fun h => hne (h ▸ rfl)
      simp only [liftAll]
      rw [liftOp_other vt hinh I _ l₀.shaped hne]
      exact liftAll_eq hinh I J₀ hag.tail l hl

/-- **Two names lifted from the same source at the same type read the same value.** -/
theorem liftAll_same_src (hinh : ∀ s, Nonempty (SortDenote tc s)) (I J₀ : OpInterp tc)
    {ls : List LiftSpec} (hnd : SpecsAgree ls) {l l' : LiftSpec} (hl : l ∈ ls)
    (hl' : l' ∈ ls) (hs : l.src = l'.src) (ht : l.ty = l'.ty) :
    HEq (liftAll vt hinh I J₀ ls l.name ((trMono l.ty).substTyVars vt))
      (liftAll vt hinh I J₀ ls l'.name ((trMono l'.ty).substTyVars vt)) := by
  rw [liftAll_eq vt hinh I J₀ hnd l hl, liftAll_eq vt hinh I J₀ hnd l' hl']
  obtain ⟨src, name, ty, sh⟩ := l
  obtain ⟨src', name', ty', sh'⟩ := l'
  simp only at hs ht
  subst hs ht
  rfl

/-- The lifting of `StringsToSmt.CastU8Off`: `U16Str.CastU8`'s interpretation, encoded. -/
@[expose] def castU8OffSpec (P : String) : LiftSpec where
  src := opName .units "CastU8"
  name := castU8OffName P
  ty := .arrow (strTy .units) (strTy .bytes)
  shaped := rfl

/-- **`StringsToSmt.CastU8Off` lifted reads `U16Str.CastU8` on the encodings** (`OffOps`), at every
    argument, its precondition's or not. -/
theorem offOps_liftAll (hinh : ∀ s, Nonempty (SortDenote tc s)) (I J₀ : OpInterp tc)
    {ls : List LiftSpec} (hnd : SpecsAgree ls) (hl : castU8OffSpec P ∈ ls) :
    OffOps P I (liftAll vt hinh I J₀ ls) where
  castU8Off _ x _ := liftAll_encodes vt hinh I J₀ hnd _ hl x _ rfl
/-- `I` is **encoded at `name`** in `F`: at every annotation the phase keeps that instantiates
    `name`'s signature in `F`, `I` at the translated type encodes `I` at the source type. `I` is
    read at the translation's name of the operator (`canonOp`): a copy of a polymorphic function
    of Core's factory is renamed at its translated instance. -/
@[expose] def SelfEncodedAt (F : Lambda.Factory CoreLParams) (I : OpInterp tc) (name : String) :
    Prop :=
  ∀ ty, cmpUnsafe name (some ty) = false → seqSite? name (some ty) = none →
    (∃ t', trTy ty = .ok t') → FactoryInst F name ty →
    EncRel vt ty (I name (ty.substTyVars vt))
      (I (canonOp ⟨name, ()⟩ (some ty)).name ((trMono ty).substTyVars vt))

/-- **`OpsEncoded` at the names that are no copies** (`canonBase?`), which the translation keeps
    as they are; the copies are read as their bases (`copyView`). -/
@[expose] def OpsEncodedNC (F : Lambda.Factory CoreLParams) (I J : OpInterp tc) : Prop :=
  ∀ (name : String) (ty : LMonoTy), canonBase? name = none → isNonSmtStrOpName name = false →
    cmpUnsafe name (some ty) = false →
    seqSite? name (some ty) = none → triggerOpNames.contains name = false →
    (∃ t', trTy ty = .ok t') → FactoryInst F name ty →
    EncRel vt ty (I name (ty.substTyVars vt)) (J name ((trMono ty).substTyVars vt))

/-- **The lifted interpretation is encoded at the names that are no copies** (`OpsEncodedNC`): at
    each lifted name, the function of `F` it lifts has the lifted type as its only instance; every
    other name the phase keeps is one `I` is encoded at. -/
theorem opsEncoded_liftAll (F : Lambda.Factory CoreLParams)
    (hinh : ∀ s, Nonempty (SortDenote tc s)) (I : OpInterp tc) {ls : List LiftSpec}
    (hnd : (ls.map (·.name)).Nodup)
    (hlift : ∀ l ∈ ls, l.name ≠ castU8OffName P → l.src = l.name ∧
      ∀ ty, FactoryInst F l.name ty → ty = l.ty)
    (hother : ∀ name, name ∉ ls.map (·.name) → isNonSmtStrOpName name = false →
      SelfEncodedAt vt F I name)
    (hcast : F.get? (castU8OffName P) = none) :
    OpsEncodedNC vt F I (liftAll vt hinh I I ls) := by
  intro name ty hnb hn hc hs _ hT hinst
  by_cases hmem : name ∈ ls.map (·.name)
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hmem
    by_cases hco : l.name = castU8OffName P
    · obtain ⟨f, hf, -⟩ := hinst
      rw [hco, hcast] at hf; cases hf
    · obtain ⟨hsrc, hty⟩ := hlift l hl hco
      obtain rfl := hty ty hinst
      have := liftAll_encodes vt hinh I I (.of_nodup hnd) l hl
      rwa [hsrc] at this
  · rw [liftAll_other vt hinh I I hmem]
    have henc := hother name hmem hn ty hc hs hT hinst
    rw [canonOp_of_canonBase_none (o := ⟨name, ()⟩) (some ty) hnb] at henc
    exact henc
/-! ### The functions to lift, from a factory -/

/-- **The names of a factory to lift**: for each function of `F` that has a spec meeting `Good`, one
    such spec, chosen. -/
noncomputable def liftSpecs (Good : LiftSpec → LFunc CoreLParams → Prop)
    (F : Lambda.Factory CoreLParams) : List LiftSpec :=
  F.toArray.toList.filterMap fun g =>
    open Classical in
    if h : ∃ l : LiftSpec, l.name = g.name.name ∧ Good l g then some (Classical.choose h) else none

/-- The names `liftSpecs` lifts are distinct. -/
theorem liftSpecs_nodup (Good : LiftSpec → LFunc CoreLParams → Prop)
    (F : Lambda.Factory CoreLParams) : ((liftSpecs Good F).map (·.name)).Nodup := by
  have key : ∀ (gs : List (LFunc CoreLParams)), (gs.map (·.name.name)).Nodup →
      ((gs.filterMap fun g =>
        open Classical in
        if h : ∃ l : LiftSpec, l.name = g.name.name ∧ Good l g then
          some (Classical.choose h) else none).map (·.name)).Nodup ∧
      ∀ l ∈ gs.filterMap (fun g =>
        open Classical in
        if h : ∃ l : LiftSpec, l.name = g.name.name ∧ Good l g then
          some (Classical.choose h) else none), l.name ∈ gs.map (·.name.name) := by
    intro gs
    induction gs with
    | nil => intro _; exact ⟨.nil, fun _ h => by cases h⟩
    | cons g gs ih =>
      intro hnd
      simp only [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨ih1, ih2⟩ := ih hnd.2
      by_cases h : ∃ l : LiftSpec, l.name = g.name.name ∧ Good l g
      · rw [List.filterMap_cons_some (b := Classical.choose h) (by simp only [h, ↓reduceDIte])]
        refine ⟨?_, fun l hl => ?_⟩
        · simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih1⟩
          obtain ⟨l, hl, he⟩ := List.mem_map.1 hm
          rw [(Classical.choose_spec h).1] at he
          exact hnd.1 (he ▸ ih2 l hl)
        · rcases List.mem_cons.1 hl with rfl | hl
          · exact List.mem_cons.2 (.inl (Classical.choose_spec h).1)
          · exact List.mem_cons_of_mem _ (ih2 l hl)
      · rw [List.filterMap_cons_none (by simp only [h, ↓reduceDIte])]
        exact ⟨ih1, fun l hl => List.mem_cons_of_mem _ (ih2 l hl)⟩
  exact (key _ (Lambda.FactoryG.name_nodup F)).1

/-- Every function of `F` with a spec meeting `Good` has one in `liftSpecs`. -/
theorem liftSpecs_mem {Good : LiftSpec → LFunc CoreLParams → Prop}
    {F : Lambda.Factory CoreLParams} {g : LFunc CoreLParams} (hg : g ∈ F.toArray)
    (h : ∃ l : LiftSpec, l.name = g.name.name ∧ Good l g) :
    ∃ l ∈ liftSpecs Good F, l.name = g.name.name ∧ Good l g := by
  refine ⟨Classical.choose h, ?_, Classical.choose_spec h⟩
  refine List.mem_filterMap.2 ⟨g, Array.mem_toList_iff.2 hg, ?_⟩
  simp only [h, ↓reduceDIte]

/-- Every spec of `liftSpecs` meets `Good` for a function of `F` of its name. -/
theorem liftSpecs_good {Good : LiftSpec → LFunc CoreLParams → Prop}
    {F : Lambda.Factory CoreLParams} {l : LiftSpec} (hl : l ∈ liftSpecs Good F) :
    ∃ g ∈ F.toArray, l.name = g.name.name ∧ Good l g := by
  obtain ⟨g, hg, he⟩ := List.mem_filterMap.1 hl
  split at he
  · rename_i h
    cases he
    exact ⟨g, Array.mem_toList_iff.1 hg, Classical.choose_spec h⟩
  · cases he

/-! ### Operators that resolve nowhere, declared at their one type -/

/-- **A monomorphic function of the type `ty`**, named `name`: its inputs the pieces of `ty`
    before the last (`destructArrow`), named `x0`, `x1`, …, its output the last. -/
@[expose] def monoFunc (name : String) (ty : LMonoTy) : LFunc CoreLParams :=
  let tys := ty.destructArrow
  LFuncDefined.toLFunc
    { name := ⟨name, ()⟩,
      inputs := ((List.range tys.dropLast.length).zip tys.dropLast).map
        fun (i, t) => (⟨s!"x{i}", ()⟩, t),
      output := tys.getLastD ty }

/-- `monoFunc`'s inputs are the pieces of its type but the last. -/
theorem monoFunc_inputs (name : String) (ty : LMonoTy) :
    (monoFunc name ty).inputs.map Prod.snd = ty.destructArrow.dropLast := by
  simp only [monoFunc, LFuncDefined.toLFunc]
  generalize ty.destructArrow.dropLast = l
  show (((List.range l.length).zip l).map fun (p : Nat × LMonoTy) =>
    ((⟨s!"x{p.1}", ()⟩ : CoreLParams.Identifier), p.2)).map Prod.snd = l
  rw [List.map_map]
  show ((List.range l.length).zip l).map Prod.snd = l
  rw [← List.unzip_snd, List.unzip_zip (by simp)]

/-- **`monoFunc name ty` has `ty` as its one instance**, when `ty`'s arrows take two arguments. -/
theorem monoFunc_instTy {arity : String → Option Nat} (har : arity "arrow" = some 2)
    (name : String) {ty : LMonoTy} (hwk : LMonoTy.WellKinded arity ty) :
    (monoFunc name ty).instTy [] = ty := by
  have e : (fun t => LMonoTy.subst [] t) = id := funext LMonoTy.subst_nil
  simp only [LFuncG.instTy, LMonoTy.subst_nil, e, List.map_id]
  rw [monoFunc_inputs]
  exact mkArrow'_destructArrow har ty hwk

/-- **A ground type is `monoFunc`'s only instance.** -/
theorem monoFunc_instTy_ground {arity : String → Option Nat} (har : arity "arrow" = some 2)
    (name : String) {ty : LMonoTy} (hwk : LMonoTy.WellKinded arity ty)
    (hg : LMonoTy.freeVars ty = []) (S : Subst) : (monoFunc name ty).instTy S = ty := by
  rw [LFuncG.instTy_eq]
  have h0 := monoFunc_instTy har name hwk
  rw [LFuncG.instTy_eq, LMonoTy.subst_nil] at h0
  rw [h0, LMonoTy.subst_ground S ty hg]

/-- **A factory with the operators `occs` declared**, each at its type (`monoFunc`), when its name
    is new: the first occurrence of a name declares it. -/
@[expose] def addMono (F : Lambda.Factory CoreLParams) (occs : List (String × LMonoTy)) :
    Lambda.Factory CoreLParams :=
  (occs.map fun (n, ty) => monoFunc n ty).foldl Lambda.FactoryG.pushIfNew F

/-- `addMono` keeps the functions of the factory. -/
theorem addMono_get_of {F : Lambda.Factory CoreLParams} {occs : List (String × LMonoTy)}
    {n : String} {f : LFunc CoreLParams} (h : F.get? n = some f) :
    (addMono F occs).get? n = some f :=
  Lambda.FactoryG.getElem?_foldl_pushIfNew_of _ h

/-- `addMono` finds a name the factory lacks among the occurrences' functions. -/
theorem addMono_get_none {F : Lambda.Factory CoreLParams} {occs : List (String × LMonoTy)}
    {n : String} (hF : F.get? n = none) :
    (addMono F occs).get? n = (occs.map fun (n, ty) => monoFunc n ty).find?
      (fun f => f.name.name == n) := by
  show (addMono F occs)[n]? = _
  rw [addMono, Lambda.FactoryG.getElem?_foldl_pushIfNew]
  show (F.get? n).or _ = _
  rw [hF]; rfl

/-- **At a name the factory lacks, `addMono` declares the operator at its type**, when every
    occurrence of the name has that type. -/
theorem addMono_get_new {F : Lambda.Factory CoreLParams} {occs : List (String × LMonoTy)}
    {n : String} {ty : LMonoTy} (hF : F.get? n = none) (hmem : (n, ty) ∈ occs)
    (hone : ∀ ty', (n, ty') ∈ occs → ty' = ty) :
    (addMono F occs).get? n = some (monoFunc n ty) := by
  rw [addMono_get_none hF]
  cases hf : (occs.map fun (n, ty) => monoFunc n ty).find? (fun f => f.name.name == n) with
  | none =>
    have := List.find?_eq_none.1 hf (monoFunc n ty) (List.mem_map.2 ⟨(n, ty), hmem, rfl⟩)
    simp [monoFunc, LFuncDefined.toLFunc] at this
  | some g =>
    have hgm := List.mem_of_find?_eq_some hf
    have hgn := List.find?_some hf
    obtain ⟨⟨n', ty'⟩, hm', rfl⟩ := List.mem_map.1 hgm
    have hn' : n' = n := by simpa [monoFunc, LFuncDefined.toLFunc] using hgn
    subst hn'
    rw [hone ty' hm']

/-- **At a name the factory lacks, the operator's type is an instance of its declaration in
    `addMono`** (`FactoryInst`), when every occurrence of the name has that type and it is well
    kinded. -/
theorem addMono_inst {arity : String → Option Nat} (har : arity "arrow" = some 2)
    {F : Lambda.Factory CoreLParams} {occs : List (String × LMonoTy)} {n : String}
    {ty : LMonoTy} (hF : F.get? n = none) (hmem : (n, ty) ∈ occs)
    (hone : ∀ ty', (n, ty') ∈ occs → ty' = ty) (hwk : LMonoTy.WellKinded arity ty) :
    FactoryInst (addMono F occs) n ty :=
  ⟨_, addMono_get_new hF hmem hone, [], (monoFunc_instTy har n hwk).symm⟩

/-- A name neither the factory nor the occurrences have is not in `addMono`'s factory. -/
theorem addMono_get_absent {F : Lambda.Factory CoreLParams} {occs : List (String × LMonoTy)}
    {n : String} (hF : F.get? n = none) (hn : ∀ ty, (n, ty) ∉ occs) :
    (addMono F occs).get? n = none := by
  rw [addMono_get_none hF]
  refine List.find?_eq_none.2 fun g hg hgn => ?_
  obtain ⟨⟨n', ty'⟩, hm', rfl⟩ := List.mem_map.1 hg
  have hn' : n' = n := by simpa [monoFunc, LFuncDefined.toLFunc] using hgn
  subst hn'
  exact hn ty' hm'

/-- **Every occurrence is an instance in the factory with the others declared**, when each
    occurrence is an instance in the factory or its name is new and used at one type. -/
theorem addMono_all {arity : String → Option Nat} (har : arity "arrow" = some 2)
    {D : Lambda.Factory CoreLParams} {occs : List (String × LMonoTy)}
    (hfact : ∀ o ty, (o, ty) ∈ occs → FactoryInst D o ty ∨
      (D.get? o = none ∧ ∀ ty', (o, ty') ∈ occs → ty' = ty))
    (hwk : ∀ o ty, (o, ty) ∈ occs → LMonoTy.WellKinded arity ty) :
    ∀ o ty, (o, ty) ∈ occs → FactoryInst (addMono D occs) o ty := by
  intro o ty hm
  rcases hfact o ty hm with ⟨f, hf, hS⟩ | ⟨hn, hone⟩
  · exact ⟨f, addMono_get_of hf, hS⟩
  · exact addMono_inst har hn hm hone (hwk o ty hm)

/-- The operators of `occs` a factory lacks, each once. -/
@[expose] def newOccs (D : Lambda.Factory CoreLParams) (occs : List (String × LMonoTy)) :
    List (String × LMonoTy) :=
  (occs.filter fun q => (D.get? q.1).isNone).eraseDups

/-- The new occurrences are the occurrences of operators the factory lacks. -/
theorem mem_newOccs {D : Lambda.Factory CoreLParams} {occs : List (String × LMonoTy)}
    {q : String × LMonoTy} : q ∈ newOccs D occs ↔ q ∈ occs ∧ D.get? q.1 = none := by
  simp [newOccs, List.mem_eraseDups, Option.isNone_iff_eq_none]

/-- **The specs lifting the operators a factory lacks**, each from itself at its type. -/
@[expose] def newSpecs (D : Lambda.Factory CoreLParams) (occs : List (String × LMonoTy))
    (hsh : ∀ q ∈ newOccs D occs, encShaped q.2 = true) : List LiftSpec :=
  (newOccs D occs).attach.map fun q => ⟨q.1.1, q.1.1, q.1.2, hsh q.1 q.2⟩

/-- The specs lifting the operators a factory lacks are those of its new occurrences, each from
    itself. -/
theorem mem_newSpecs {D : Lambda.Factory CoreLParams} {occs : List (String × LMonoTy)}
    {hsh : ∀ q ∈ newOccs D occs, encShaped q.2 = true} {l : LiftSpec} :
    l ∈ newSpecs D occs hsh ↔ ∃ q ∈ newOccs D occs, l.src = q.1 ∧ l.name = q.1 ∧ l.ty = q.2 := by
  constructor
  · intro hl
    obtain ⟨⟨q, hq⟩, -, rfl⟩ := List.mem_map.1 hl
    exact ⟨q, hq, rfl, rfl, rfl⟩
  · rintro ⟨q, hq, h1, h2, h3⟩
    refine List.mem_map.2 ⟨⟨q, hq⟩, List.mem_attach _ _, ?_⟩
    obtain ⟨src, name, ty, sh⟩ := l
    simp only at h1 h2 h3
    subst h1 h2 h3
    rfl

/-- The names `newSpecs` lifts are distinct, when each operator the factory lacks occurs at one
    type. -/
theorem newSpecs_nodup {D : Lambda.Factory CoreLParams} {occs : List (String × LMonoTy)}
    (hone : ∀ o ty ty', D.get? o = none → (o, ty) ∈ occs → (o, ty') ∈ occs → ty' = ty)
    (hsh : ∀ q ∈ newOccs D occs, encShaped q.2 = true) :
    ((newSpecs D occs hsh).map (·.name)).Nodup := by
  have hnd : (newOccs D occs).Nodup := eraseDups_Nodup _
  have key : (newSpecs D occs hsh).map (·.name) = (newOccs D occs).map (·.1) := by
    simp only [newSpecs, List.map_map]
    conv => rhs; rw [← List.attach_map_subtype_val (newOccs D occs), List.map_map]
    rfl
  rw [key, List.Nodup, List.pairwise_map]
  refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab heq => hab ?_) hnd
  obtain ⟨ha1, ha2⟩ := mem_newOccs.1 ha
  obtain ⟨hb1, -⟩ := mem_newOccs.1 hb
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only at heq ha2
  subst heq
  rw [hone _ _ _ ha2 ha1 hb1]

/-- **The lifted interpretation is encoded over the factory with the new operators declared**:
    at a new operator, its lifting; at a name of the factory, as the source is encoded there. -/
theorem opsEncoded_addMono {arity : String → Option Nat} (har : arity "arrow" = some 2)
    (hinh : ∀ s, Nonempty (SortDenote tc s)) (I : OpInterp tc) {D : Lambda.Factory CoreLParams}
    {occs : List (String × LMonoTy)}
    (hone : ∀ o ty ty', D.get? o = none → (o, ty) ∈ occs → (o, ty') ∈ occs → ty' = ty)
    (hwk : ∀ q ∈ occs, LMonoTy.WellKinded arity q.2)
    (hg : ∀ q ∈ occs, LMonoTy.freeVars q.2 = [])
    (hsh : ∀ q ∈ newOccs D occs, encShaped q.2 = true)
    (hD : ∀ name, (D.get? name).isSome → isNonSmtStrOpName name = false →
      SelfEncodedAt vt D I name)
    (hcastD : D.get? (castU8OffName P) = none) (hcastO : ∀ ty, (castU8OffName P, ty) ∉ occs) :
    OpsEncodedNC vt (addMono D occs) I (liftAll vt hinh I I (newSpecs D occs hsh)) := by
  refine opsEncoded_liftAll vt _ hinh I (newSpecs_nodup hone hsh) ?_ ?_
    (addMono_get_absent hcastD hcastO)
  · -- Each lifted name has its one type as its only instance.
    intro l hl _
    obtain ⟨q, hq, h1, h2, h3⟩ := mem_newSpecs.1 hl
    obtain ⟨hq1, hq2⟩ := mem_newOccs.1 hq
    refine ⟨h1.trans h2.symm, fun ty ⟨f, hf, S, hS⟩ => ?_⟩
    rw [h2, addMono_get_new hq2 hq1 (fun ty' h => hone _ _ _ hq2 hq1 h)] at hf
    cases hf
    rw [hS, monoFunc_instTy_ground har _ (hwk q hq1) (hg q hq1), h3]
  · -- Every other name is one of the factory's, encoded there, or none of `addMono`'s.
    intro name hnm hn ty hc hs hT ⟨f, hf, hinst⟩
    cases hDn : D.get? name with
    | some f₀ =>
      have hf' := addMono_get_of (occs := occs) hDn
      rw [hf'] at hf
      cases hf
      exact hD name (by simp [hDn]) hn ty hc hs hT ⟨_, hDn, hinst⟩
    | none =>
      exfalso
      by_cases hin : ∃ ty', (name, ty') ∈ occs
      · obtain ⟨ty', hty'⟩ := hin
        exact hnm (by
          rw [List.mem_map]
          exact ⟨⟨name, name, ty', hsh _ (mem_newOccs.2 ⟨hty', hDn⟩)⟩,
            mem_newSpecs.2 ⟨(name, ty'), mem_newOccs.2 ⟨hty', hDn⟩, rfl, rfl, rfl⟩, rfl⟩)
      · rw [addMono_get_absent hDn (fun ty' h => hin ⟨ty', h⟩)] at hf
        cases hf

/-! ### The `Map` operations of a standard model -/

/-- `Sequence.length` is encoded in a model where it is the length of the list. -/
theorem selfEnc_seqLength {I : OpInterp tc} (hI : MapSeqStandard tc I) (a : LMonoTy) :
    let ty : LMonoTy := .arrow (.tcons "Sequence" [a]) .int
    EncRel vt ty (I "Sequence.length" (ty.substTyVars vt))
      (I "Sequence.length" ((trMono ty).substTyVars vt)) := by
  intro ty s s' hs
  erw [hI.length, hI.length]
  exact heq_of_eq (congrArg _ (List.Rel₂.length_eq hs))

/-- `Sequence.empty` is encoded in a model where it is the empty list. -/
theorem selfEnc_seqEmpty {I : OpInterp tc} (hI : MapSeqStandard tc I) (a : LMonoTy) :
    let ty : LMonoTy := .tcons "Sequence" [a]
    EncRel vt ty (I "Sequence.empty" (ty.substTyVars vt))
      (I "Sequence.empty" ((trMono ty).substTyVars vt)) := by
  intro ty
  erw [hI.empty, hI.empty]
  exact List.Rel₂.nil

/-- `Sequence.append` is encoded in a model where it appends the lists. -/
theorem selfEnc_seqAppend {I : OpInterp tc} (hI : MapSeqStandard tc I) (a : LMonoTy) :
    let ty : LMonoTy := .arrow (.tcons "Sequence" [a])
      (.arrow (.tcons "Sequence" [a]) (.tcons "Sequence" [a]))
    EncRel vt ty (I "Sequence.append" (ty.substTyVars vt))
      (I "Sequence.append" ((trMono ty).substTyVars vt)) := by
  intro ty s s' hs t t' ht
  erw [hI.append, hI.append]
  exact List.Rel₂.append hs ht

/-- `Sequence.build` is encoded in a model where it appends an element. -/
theorem selfEnc_seqBuild {I : OpInterp tc} (hI : MapSeqStandard tc I) (a : LMonoTy) :
    let ty : LMonoTy := .arrow (.tcons "Sequence" [a]) (.arrow a (.tcons "Sequence" [a]))
    EncRel vt ty (I "Sequence.build" (ty.substTyVars vt))
      (I "Sequence.build" ((trMono ty).substTyVars vt)) := by
  intro ty s s' hs x x' hx
  erw [hI.build, hI.build]
  exact List.Rel₂.append hs (.cons hx .nil)

/-- Membership in pointwise encoded lists of an `eqSafe` type agrees. -/
theorem mem_iff_of_rel {a : LMonoTy} (hsafe : eqSafe a = true) {x : TyDenote tc vt a}
    {x' : TyDenote tc vt (trMono a)} (hx : EncRel vt a x x') :
    ∀ {s : List (TyDenote tc vt a)} {s' : List (TyDenote tc vt (trMono a))},
      List.Rel₂ (EncRel vt a) s s' → (x ∈ s ↔ x' ∈ s')
  | [], [], .nil => by simp
  | y :: _, y' :: _, .cons hy t => by
    simp only [List.mem_cons]
    rw [encRel_eq_iff vt a hsafe x y x' y' hx hy, mem_iff_of_rel hsafe hx t]

/-- `Sequence.contains` is encoded, at an `eqSafe` element type, in a model where it is
    membership. -/
theorem selfEnc_seqContains {I : OpInterp tc} (hI : MapSeqStandard tc I) (a : LMonoTy)
    (hsafe : eqSafe a = true) :
    let ty : LMonoTy := .arrow (.tcons "Sequence" [a]) (.arrow a .bool)
    EncRel vt ty (I "Sequence.contains" (ty.substTyVars vt))
      (I "Sequence.contains" ((trMono ty).substTyVars vt)) := by
  intro ty s s' hs x x' hx
  show HEq _ _
  apply heq_of_eq
  have h1 := hI.contains _ s x
  have h2 := hI.contains _ s' x'
  apply Bool.eq_iff_iff.2
  exact h1.trans ((mem_iff_of_rel vt hsafe hx hs).trans h2.symm)

/-- `mapConst` is encoded in a model where it means the constant map. -/
theorem selfEnc_mapConst {I : OpInterp tc} (hI : MapSeqStandard tc I) (K V : LMonoTy) :
    let ty : LMonoTy := .arrow V (.tcons "Map" [K, V])
    EncRel vt ty (I "mapConst" (ty.substTyVars vt))
      (I "mapConst" ((trMono ty).substTyVars vt)) := by
  intro ty d d' hd x x' _
  erw [hI.mapConst, hI.mapConst]
  exact hd

/-- `select` is encoded in a model where it applies the map. -/
theorem selfEnc_mapSelect {I : OpInterp tc} (hI : MapSeqStandard tc I) (K V : LMonoTy) :
    let ty : LMonoTy := .arrow (.tcons "Map" [K, V]) (.arrow K V)
    EncRel vt ty (I "select" (ty.substTyVars vt)) (I "select" ((trMono ty).substTyVars vt)) := by
  intro ty m m' hm x x' hx
  erw [hI.select, hI.select]
  exact hm x x' hx

/-- `update`, at keys holding no non-SMT string, is encoded in a model where it updates the map. -/
theorem selfEnc_mapUpdate {I : OpInterp tc} (hI : MapSeqStandard tc I) (K V : LMonoTy)
    (hK : tyHasNonSmtStr K = false) :
    let ty : LMonoTy := .arrow (.tcons "Map" [K, V]) (.arrow K (.arrow V (.tcons "Map" [K, V])))
    EncRel vt ty (I "update" (ty.substTyVars vt)) (I "update" ((trMono ty).substTyVars vt)) := by
  intro ty m m' hm x x' hx y y' hy z z' hz
  have hzx : z = x ↔ z' = x' :=
    heq_eq_iff ((encRel_iff_heq vt K hK _ _).1 hz) ((encRel_iff_heq vt K hK _ _).1 hx)
  by_cases h : z = x
  · subst h
    have h' : z' = x' := hzx.1 rfl
    subst h'
    erw [hI.update_same, hI.update_same]
    exact hy
  · have h' : ¬z' = x' := fun h' => h (hzx.2 h')
    erw [hI.update_other _ _ _ _ _ _ h, hI.update_other _ _ _ _ _ _ h']
    exact hm z z' hz

/-! ### The partial `Sequence` operations of a standard model, in range -/

section SeqInRange

variable {I J : OpInterp tc} (hI : MapSeqStandard tc I) (hJ : MapSeqStandard tc J)
include hI hJ

/-- `Sequence.select` in range, on encoded sequences, gives encoded elements. -/
theorem seqSelect_in (n : String) (hn : n = "Sequence.select" ∨ n = "Sequence.select!")
    (a : LMonoTy) (s : TyDenote tc vt (.tcons "Sequence" [a]))
    (s' : TyDenote tc vt (.tcons "Sequence" [trMono a]))
    (hs : EncRel vt (.tcons "Sequence" [a]) s s') (i : Int) (h0 : 0 ≤ i)
    (hb : i < (List.length (α := TyDenote tc vt (trMono a)) s' : Int)) :
    EncRel vt a
      ((I n ((LMonoTy.arrow (.tcons "Sequence" [a]) (.arrow .int a)).substTyVars vt) :
        TyDenote tc vt (.tcons "Sequence" [a]) → Int → TyDenote tc vt a) s i)
      ((J n ((trMono (.arrow (.tcons "Sequence" [a]) (.arrow .int a))).substTyVars vt) :
        TyDenote tc vt (.tcons "Sequence" [trMono a]) → Int → TyDenote tc vt (trMono a)) s' i) := by
  have hl : List.length (α := TyDenote tc vt a) s =
      List.length (α := TyDenote tc vt (trMono a)) s' := List.Rel₂.length_eq hs
  have h' : i.toNat < List.length (α := TyDenote tc vt (trMono a)) s' := by omega
  have h : i.toNat < List.length (α := TyDenote tc vt a) s := by omega
  erw [hI.select_in n hn _ s i ⟨h0, h⟩, hJ.select_in n hn _ s' i ⟨h0, h'⟩]
  exact List.Rel₂.getElem hs _ h h'

/-- `Sequence.update` in range, on encoded sequences and elements, gives encoded sequences. -/
theorem seqUpdate_in (n : String) (hn : n = "Sequence.update" ∨ n = "Sequence.update!")
    (a : LMonoTy) (s : TyDenote tc vt (.tcons "Sequence" [a]))
    (s' : TyDenote tc vt (.tcons "Sequence" [trMono a]))
    (hs : EncRel vt (.tcons "Sequence" [a]) s s') (i : Int) (h0 : 0 ≤ i)
    (hb : i < (List.length (α := TyDenote tc vt (trMono a)) s' : Int)) :
    let r : LMonoTy := .arrow a (.tcons "Sequence" [a])
    EncRel vt r
      ((I n ((LMonoTy.arrow (.tcons "Sequence" [a]) (.arrow .int r)).substTyVars vt) :
        TyDenote tc vt (.tcons "Sequence" [a]) → Int → TyDenote tc vt r) s i)
      ((J n ((trMono (.arrow (.tcons "Sequence" [a]) (.arrow .int r))).substTyVars vt) :
        TyDenote tc vt (.tcons "Sequence" [trMono a]) → Int → TyDenote tc vt (trMono r))
        s' i) := by
  intro r x x' hx
  have hl : List.length (α := TyDenote tc vt a) s =
      List.length (α := TyDenote tc vt (trMono a)) s' := List.Rel₂.length_eq hs
  have h' : i.toNat < List.length (α := TyDenote tc vt (trMono a)) s' := by omega
  have h : i.toNat < List.length (α := TyDenote tc vt a) s := by omega
  erw [hI.update_in n hn _ s i x h0 h, hJ.update_in n hn _ s' i x' h0 h']
  exact List.Rel₂.set hx hs _

/-- `Sequence.take` in range, on encoded sequences, gives encoded sequences. -/
theorem seqTake_in (n : String) (hn : n = "Sequence.take" ∨ n = "Sequence.take!")
    (a : LMonoTy) (s : TyDenote tc vt (.tcons "Sequence" [a]))
    (s' : TyDenote tc vt (.tcons "Sequence" [trMono a]))
    (hs : EncRel vt (.tcons "Sequence" [a]) s s') (i : Int) (h0 : 0 ≤ i)
    (hb : i ≤ (List.length (α := TyDenote tc vt (trMono a)) s' : Int)) :
    let r : LMonoTy := .tcons "Sequence" [a]
    EncRel vt r
      ((I n ((LMonoTy.arrow (.tcons "Sequence" [a]) (.arrow .int r)).substTyVars vt) :
        TyDenote tc vt (.tcons "Sequence" [a]) → Int → TyDenote tc vt r) s i)
      ((J n ((trMono (.arrow (.tcons "Sequence" [a]) (.arrow .int r))).substTyVars vt) :
        TyDenote tc vt (.tcons "Sequence" [trMono a]) → Int → TyDenote tc vt (trMono r))
        s' i) := by
  intro r
  have hl : List.length (α := TyDenote tc vt a) s =
      List.length (α := TyDenote tc vt (trMono a)) s' := List.Rel₂.length_eq hs
  have h' : i.toNat ≤ List.length (α := TyDenote tc vt (trMono a)) s' := by omega
  have h : i.toNat ≤ List.length (α := TyDenote tc vt a) s := by omega
  erw [hI.take_in n hn _ s i h0 h, hJ.take_in n hn _ s' i h0 h']
  exact List.Rel₂.take hs _

/-- `Sequence.drop` in range, on encoded sequences, gives encoded sequences. -/
theorem seqDrop_in (n : String) (hn : n = "Sequence.drop" ∨ n = "Sequence.drop!")
    (a : LMonoTy) (s : TyDenote tc vt (.tcons "Sequence" [a]))
    (s' : TyDenote tc vt (.tcons "Sequence" [trMono a]))
    (hs : EncRel vt (.tcons "Sequence" [a]) s s') (i : Int) (h0 : 0 ≤ i)
    (hb : i ≤ (List.length (α := TyDenote tc vt (trMono a)) s' : Int)) :
    let r : LMonoTy := .tcons "Sequence" [a]
    EncRel vt r
      ((I n ((LMonoTy.arrow (.tcons "Sequence" [a]) (.arrow .int r)).substTyVars vt) :
        TyDenote tc vt (.tcons "Sequence" [a]) → Int → TyDenote tc vt r) s i)
      ((J n ((trMono (.arrow (.tcons "Sequence" [a]) (.arrow .int r))).substTyVars vt) :
        TyDenote tc vt (.tcons "Sequence" [trMono a]) → Int → TyDenote tc vt (trMono r))
        s' i) := by
  intro r
  have hl : List.length (α := TyDenote tc vt a) s =
      List.length (α := TyDenote tc vt (trMono a)) s' := List.Rel₂.length_eq hs
  have h' : i.toNat ≤ List.length (α := TyDenote tc vt (trMono a)) s' := by omega
  have h : i.toNat ≤ List.length (α := TyDenote tc vt a) s := by omega
  erw [hI.drop_in n hn _ s i h0 h, hJ.drop_in n hn _ s' i h0 h']
  exact List.Rel₂.drop hs _

end SeqInRange

/-! ### Curried functions -/

/-- The bindings of named parameters at their types' sorts. -/
@[expose] def srcBinds (ps : List (CoreIdent × LMonoTy)) : List (CoreIdent × LSort) :=
  ps.map fun p => (p.1, p.2.substTyVars vt)

/-- The bindings of named parameters at their translated types' sorts. -/
@[expose] def tgtBinds (ps : List (CoreIdent × LMonoTy)) : List (CoreIdent × LSort) :=
  ps.map fun p => (p.1, (trMono p.2).substTyVars vt)

/-- **Argument lists related by the encoding**, parameter by parameter. -/
@[expose] def ArgsEnc : (ps : List (CoreIdent × LMonoTy)) →
    HList (SortDenote tc) ((srcBinds vt ps).map Prod.snd) →
    HList (SortDenote tc) ((tgtBinds vt ps).map Prod.snd) → Prop
  | [], .nil, .nil => True
  | p :: ps, .cons x xs, .cons y ys =>
    EncRel (tc := tc) vt p.2 x y ∧ ArgsEnc ps xs ys

/-- The translation of a curried type is the curried type of the translations. -/
theorem trMono_mkArrow' (o : LMonoTy) : ∀ is : List LMonoTy,
    trMono (LMonoTy.mkArrow' o is) = LMonoTy.mkArrow' (trMono o) (is.map trMono)
  | [] => rfl
  | i :: is => by
    show LMonoTy.tcons "arrow" [trMono i, trMono (LMonoTy.mkArrow' o is)] = _
    rw [trMono_mkArrow' o is]; rfl

/-- The sort a curried type denotes, over named parameters. -/
theorem sort_mkArrow' (o : LMonoTy) (ps : List (CoreIdent × LMonoTy)) :
    (LMonoTy.mkArrow' o (ps.map Prod.snd)).substTyVars vt =
      LSort.mkArrow (o.substTyVars vt) ((srcBinds vt ps).map Prod.snd) := by
  rw [substTyVars_mkArrow']; simp [srcBinds, List.map_map, Function.comp_def]

/-- The sort the translation of a curried type denotes, over named parameters. -/
theorem sort_trMono_mkArrow' (o : LMonoTy) (ps : List (CoreIdent × LMonoTy)) :
    (trMono (LMonoTy.mkArrow' o (ps.map Prod.snd))).substTyVars vt =
      LSort.mkArrow ((trMono o).substTyVars vt) ((tgtBinds vt ps).map Prod.snd) := by
  rw [trMono_mkArrow', substTyVars_mkArrow']; simp [tgtBinds, List.map_map, Function.comp_def]

/-- **A curried function is encoded** when related argument lists give related results. -/
theorem encRel_curry {o : LMonoTy} :
    ∀ (ps : List (CoreIdent × LMonoTy)) (g₀ : TyDenote tc vt (LMonoTy.mkArrow' o (ps.map Prod.snd)))
      (g₀' : TyDenote tc vt (trMono (LMonoTy.mkArrow' o (ps.map Prod.snd))))
      (g : SortDenote tc (LSort.mkArrow (o.substTyVars vt) ((srcBinds vt ps).map Prod.snd)))
      (g' : SortDenote tc (LSort.mkArrow ((trMono o).substTyVars vt)
        ((tgtBinds vt ps).map Prod.snd))),
      HEq g₀ g → HEq g₀' g' →
      (∀ xs ys, ArgsEnc vt ps xs ys →
        EncRel vt o (SortDenote.applyArgs tc g xs) (SortDenote.applyArgs tc g' ys)) →
      EncRel vt (LMonoTy.mkArrow' o (ps.map Prod.snd)) g₀ g₀'
  | [], g₀, g₀', g, g', h, h', hr => by
    cases h; cases h'
    exact hr .nil .nil trivial
  | p :: ps, g₀, g₀', g, g', h, h', hr => fun x y hxy =>
    encRel_curry ps (g₀ x) (g₀' y) (g x) (g' y)
      (heq_app (f := g₀) (g := g) rfl (congrArg (SortDenote tc) (sort_mkArrow' vt o ps)) h HEq.rfl)
      (heq_app (f := g₀') (g := g') rfl (congrArg (SortDenote tc) (sort_trMono_mkArrow' vt o ps))
        h' HEq.rfl)
      fun xs ys hxs => hr (.cons x xs) (.cons y ys) ⟨hxy, hxs⟩

/-- **Reading a parameter from argument lists related by the encoding gives related values**, when
    the parameters' names are distinct. -/
theorem withArgs_enc (fvS fvT : FreeVarVal CoreLParams tc) :
    ∀ (ps : List (CoreIdent × LMonoTy)), (ps.map Prod.fst).Nodup →
      ∀ (xs : HList (SortDenote tc) ((srcBinds vt ps).map Prod.snd))
        (ys : HList (SortDenote tc) ((tgtBinds vt ps).map Prod.snd)), ArgsEnc vt ps xs ys →
      ∀ x ty, (x, ty) ∈ ps →
        EncRel (tc := tc) vt ty (fvS.withArgs (srcBinds vt ps) xs x (ty.substTyVars vt))
          (fvT.withArgs (tgtBinds vt ps) ys x ((trMono ty).substTyVars vt))
  | [], _, .nil, .nil, _, _, _, h => by cases h
  | p :: ps, hnd, .cons x₀ xs, .cons y₀ ys, ⟨h₀, hr⟩, x, ty, hm => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hm with he | hm
    · cases he
      erw [IdentInterp.withArgs_cons_self (T := CoreLParams) fvS x (ty.substTyVars vt)
          (srcBinds vt ps) x₀ xs,
        IdentInterp.withArgs_cons_self (T := CoreLParams) fvT x ((trMono ty).substTyVars vt)
          (tgtBinds vt ps) y₀ ys]
      exact h₀
    · have hx : x ≠ p.1 := fun he => hnd.1 (he ▸ List.mem_map.2 ⟨(x, ty), hm, rfl⟩)
      erw [IdentInterp.withArgs_cons_of_ne (T := CoreLParams) fvS (ty.substTyVars vt)
          (srcBinds vt ps) x₀ xs hx,
        IdentInterp.withArgs_cons_of_ne (T := CoreLParams) fvT ((trMono ty).substTyVars vt)
          (tgtBinds vt ps) y₀ ys hx]
      exact withArgs_enc fvS fvT ps hnd.2 xs ys hr x ty hm

/-- **A function interpreted by its translated body is encoded**: at the function's type, the
    interpretation `bodyOp` gives its translation `f'` (same name, inputs and output at the
    translated types) by its translated body `b'` under `K` encodes `I`'s interpretation of `f`,
    when `I` is consistent with `f`'s body `b`, `b` translates to `b'`, its free variables are
    `f`'s inputs at their types, and `K` satisfies the term theorem's hypotheses. -/
theorem bodyOp_encoded {RF : Lambda.Factory CoreLParams} {I K : OpInterp tc}
    {rd : (vt : TyVarVal) → TyDenote tc vt regexTy → List Nat → Prop}
    (hI : StrOps I) (hKs : StrOps K) (hKi : IntBoolOps K) (hKr : RegexOps K rd) (hO : OffOps P I K)
    (hops : OpsEncoded RF I K vt) (hseq : SeqSiteOps P RF I K vt)
    (habs : AbsEncoded P T I K vt)
    (inh : TyConstrInterp.AllInhabited tc)
    (fv₀ : FreeVarVal CoreLParams tc) {f f' : LFunc CoreLParams} {b b' : Expr}
    (hname : f'.name = f.name)
    (hin : f'.inputs.toList = f.inputs.toList.map fun p => (p.1, trMono p.2))
    (hout : f'.output = trMono f.output) (hnd : (f.inputs.toList.map Prod.fst).Nodup)
    (htr : Tr P T RF [] b b') (hb : LExpr.HasTypeA (T := CoreLParams) [] b f.output)
    (hfv : ∀ x ty, (x, some ty) ∈ LExpr.freeVars b → (x, ty) ∈ f.inputs.toList)
    (hcons : LFuncG.InterpConsistentBody tc I f b) :
    EncRel vt (LMonoTy.mkArrow' f.output (f.inputs.toList.map Prod.snd))
      (I f.name.name ((LMonoTy.mkArrow' f.output (f.inputs.toList.map Prod.snd)).substTyVars vt))
      (bodyOp inh K f' b' vt fv₀ f.name.name
        ((trMono (LMonoTy.mkArrow' f.output (f.inputs.toList.map Prod.snd))).substTyVars vt)) := by
  have hB : f.bindingsAt vt = srcBinds vt f.inputs.toList := rfl
  have hB' : f'.bindingsAt vt = tgtBinds vt f.inputs.toList := by
    show f'.inputs.toList.map _ = _
    rw [hin]; simp [tgtBinds, List.map_map, Function.comp_def]
  have hS' : f'.sortAt vt = LSort.mkArrow ((trMono f.output).substTyVars vt)
      ((tgtBinds vt f.inputs.toList).map Prod.snd) := by
    simp only [LFuncG.sortAt, hB', hout]
  have hbT : LExpr.HasTypeA (T := CoreLParams) [] b' (trMono f.output) := by
    simpa using tr_typed htr hb
  have hb' : LExpr.HasTypeA (T := CoreLParams) [] b' f'.output := hout ▸ hbT
  refine encRel_curry vt f.inputs.toList _ _
    (I f.name.name (LSort.mkArrow (f.output.substTyVars vt)
      ((srcBinds vt f.inputs.toList).map Prod.snd)))
    (bodyOp inh K f' b' vt fv₀ f.name.name (LSort.mkArrow ((trMono f.output).substTyVars vt)
      ((tgtBinds vt f.inputs.toList).map Prod.snd)))
    (heq_at_sorts _ (sort_mkArrow' vt _ _)) (heq_at_sorts _ (sort_trMono_mkArrow' vt _ _)) ?_
  intro xs ys hxy
  -- The source: `I` is consistent with `f`'s body.
  have e1 : SortDenote.applyArgs tc (I f.name.name (LSort.mkArrow (f.output.substTyVars vt)
      ((srcBinds vt f.inputs.toList).map Prod.snd))) xs =
      LExpr.denote tc I (fv₀.withArgs (srcBinds vt f.inputs.toList) xs) vt .nil b f.output hb :=
    hcons vt fv₀ hb xs
  rw [e1]
  -- The target: `bodyOp` reads `f'` by its body.
  let ys₀ : HList (SortDenote tc) ((f'.bindingsAt vt).map Prod.snd) :=
    cast (by rw [hB']) ys
  have hys : HEq ys ys₀ := (cast_heq _ _).symm
  have hcond : f.name.name = f'.name.name ∧ LSort.mkArrow ((trMono f.output).substTyVars vt)
      ((tgtBinds vt f.inputs.toList).map Prod.snd) = f'.sortAt vt := ⟨by rw [hname], hS'.symm⟩
  have e2 : HEq (SortDenote.applyArgs tc (bodyOp inh K f' b' vt fv₀ f.name.name
      (LSort.mkArrow ((trMono f.output).substTyVars vt)
        ((tgtBinds vt f.inputs.toList).map Prod.snd))) ys)
      (LExpr.denote tc K (fv₀.withArgs (tgtBinds vt f.inputs.toList) ys) vt .nil b'
        (trMono f.output) hbT) := by
    simp only [bodyOp, hcond, and_self, ↓reduceDIte]
    refine (applyArgs_heq' (x₂ := ys₀) (by rw [hB']) (by rw [hout]) (cast_heq _ _) hys).trans ?_
    rw [SortDenote.applyArgs_curry]
    simp only [hb', ↓reduceDIte]
    rw [IdentInterp.withArgs_heq fv₀ hB' hys.symm,
      denote_cast_ty tc K (fv₀.withArgs (tgtBinds vt f.inputs.toList) ys) vt hout hb' hbT .nil]
    exact cast_heq _ _
  rw [eq_of_heq e2]
  -- The term theorem.
  refine tr_sound hI hKs hKi hKr hO hops hseq habs htr (fun x ty hx _ => ?_) hb hbT .nil .nil trivial
  exact withArgs_enc vt fv₀ fv₀ f.inputs.toList hnd xs ys hxy x ty (hfv x ty hx)

/-- **An encoded curried function sends related argument lists to related results**: the converse
    of `encRel_curry`. -/
theorem encRel_apply {o : LMonoTy} :
    ∀ (ps : List (CoreIdent × LMonoTy)) (g₀ : TyDenote tc vt (LMonoTy.mkArrow' o (ps.map Prod.snd)))
      (g₀' : TyDenote tc vt (trMono (LMonoTy.mkArrow' o (ps.map Prod.snd))))
      (g : SortDenote tc (LSort.mkArrow (o.substTyVars vt) ((srcBinds vt ps).map Prod.snd)))
      (g' : SortDenote tc (LSort.mkArrow ((trMono o).substTyVars vt)
        ((tgtBinds vt ps).map Prod.snd))),
      HEq g₀ g → HEq g₀' g' → EncRel vt (LMonoTy.mkArrow' o (ps.map Prod.snd)) g₀ g₀' →
      ∀ xs ys, ArgsEnc vt ps xs ys →
        EncRel vt o (SortDenote.applyArgs tc g xs) (SortDenote.applyArgs tc g' ys)
  | [], g₀, g₀', g, g', h, h', he, .nil, .nil, _ => by
    cases h; cases h'; exact he
  | p :: ps, g₀, g₀', g, g', h, h', he, .cons x xs, .cons y ys, ⟨hxy, hr⟩ =>
    encRel_apply ps (g₀ x) (g₀' y) (g x) (g' y)
      (heq_app (f := g₀) (g := g) rfl (congrArg (SortDenote tc) (sort_mkArrow' vt o ps)) h HEq.rfl)
      (heq_app (f := g₀') (g := g') rfl (congrArg (SortDenote tc) (sort_trMono_mkArrow' vt o ps))
        h' HEq.rfl) (he x y hxy) xs ys hr

/-- **The encoding is single-valued at a type where equality is decided on the encodings**
    (`eqSafe`). -/
theorem encRel_unique {τ : LMonoTy} (hs : eqSafe τ = true) {x : TyDenote tc vt τ}
    {y y' : TyDenote tc vt (trMono τ)} (h : EncRel vt τ x y) (h' : EncRel vt τ x y') : y = y' :=
  (encRel_eq_iff vt τ hs x x y y' h h').1 rfl

/-! ### The guard of a translated recursive function -/

section Guard

variable {K : OpInterp tc} {fv : FreeVarVal CoreLParams tc} {Δ : List LMonoTy}
  {bv : BVarVal tc vt Δ}

/-- A conjunction the phase builds denotes the conjunction of its conjuncts' values. -/
theorem and_denote (hK : IntBoolOps K) {m : ExprSourceLoc} {a b : Expr}
    (h : LExpr.HasTypeA (T := CoreLParams) Δ (app m boolAndOp [a, b]) .bool) :
    ∃ (ha : LExpr.HasTypeA (T := CoreLParams) Δ a .bool)
      (hb : LExpr.HasTypeA (T := CoreLParams) Δ b .bool),
      (LExpr.denote tc K fv vt bv (app m boolAndOp [a, b]) .bool h : Bool) =
        ((LExpr.denote tc K fv vt bv a .bool ha : Bool) &&
          LExpr.denote tc K fv vt bv b .bool hb) := by
  revert h
  dsimp only [app, LExpr.mkApp, boolAndOp_eq]
  intro h
  obtain ⟨ha, hb, -⟩ := hasType_op2.1 h
  refine ⟨ha, hb, ?_⟩
  rw [denote_op2 ha hb h, hK.and]

/-- **A conjunction the phase folds holds only when each conjunct does.** -/
theorem foldAnd_true (hK : IntBoolOps K) (m : ExprSourceLoc) :
    ∀ (cs : List Expr) (acc : Expr)
      (h : LExpr.HasTypeA (T := CoreLParams) Δ
        (cs.foldl (fun acc c' => app m boolAndOp [acc, c']) acc) .bool),
      (LExpr.denote tc K fv vt bv _ .bool h : Bool) = true →
      (∃ ha, (LExpr.denote tc K fv vt bv acc .bool ha : Bool) = true) ∧
        ∀ c ∈ cs, ∃ hc, (LExpr.denote tc K fv vt bv c .bool hc : Bool) = true
  | [], _, h, ht => ⟨⟨h, ht⟩, fun _ hc => by cases hc⟩
  | c :: cs, acc, h, ht => by
    obtain ⟨⟨h1, ht1⟩, hrest⟩ := foldAnd_true hK m cs (app m boolAndOp [acc, c]) h ht
    obtain ⟨ha, hc, he⟩ := and_denote vt hK h1
    rw [he] at ht1
    have ht1 : (LExpr.denote tc K fv vt bv acc .bool ha : Bool) = true ∧
        (LExpr.denote tc K fv vt bv c .bool hc : Bool) = true := Bool.and_eq_true _ _ ▸ ht1
    refine ⟨⟨ha, ht1.1⟩, fun c' hc' => ?_⟩
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact ⟨hc, ht1.2⟩
    · exact hrest c' hc'

/-- An implication the phase writes denotes `!a || b`. -/
theorem implies_denote (hK : IntBoolOps K) {m : ExprSourceLoc} {a b : Expr}
    (h : LExpr.HasTypeA (T := CoreLParams) Δ (app m boolImpliesOp [a, b]) .bool) :
    ∃ (ha : LExpr.HasTypeA (T := CoreLParams) Δ a .bool)
      (hb : LExpr.HasTypeA (T := CoreLParams) Δ b .bool),
      (LExpr.denote tc K fv vt bv (app m boolImpliesOp [a, b]) .bool h : Bool) =
        (!(LExpr.denote tc K fv vt bv a .bool ha : Bool) ||
          LExpr.denote tc K fv vt bv b .bool hb) := by
  revert h
  dsimp only [app, LExpr.mkApp, boolImpliesOp_eq]
  intro h
  obtain ⟨ha, hb, -⟩ := hasType_op2.1 h
  refine ⟨ha, hb, ?_⟩
  rw [denote_op2 ha hb h, hK.implies]

/-- **A guarded formula `C₁ ==> … ==> Cₙ ==> e`** (`guardImp`) holds when some guard is false, and
    otherwise means `e`. -/
theorem guardImp_denote (hK : IntBoolOps K) (m : ExprSourceLoc) (e : Expr) :
    ∀ (cs : List Expr) (h : LExpr.HasTypeA (T := CoreLParams) Δ (guardImp m cs e) .bool),
      ∃ he : LExpr.HasTypeA (T := CoreLParams) Δ e .bool,
        ((∃ c ∈ cs, ∃ hc, (LExpr.denote tc K fv vt bv c .bool hc : Bool) = false) →
          (LExpr.denote tc K fv vt bv _ .bool h : Bool) = true) ∧
        ((∀ c ∈ cs, ∀ hc, (LExpr.denote tc K fv vt bv c .bool hc : Bool) = true) →
          (LExpr.denote tc K fv vt bv _ .bool h : Bool) = LExpr.denote tc K fv vt bv e .bool he)
  | [], h => ⟨h, fun ⟨_, hc, _⟩ => (List.not_mem_nil hc).elim, fun _ => rfl⟩
  | c :: cs, h => by
    obtain ⟨hc, hr, hd⟩ := implies_denote vt hK (a := c) (b := guardImp m cs e) h
    obtain ⟨he, hf, ht⟩ := guardImp_denote hK m e cs hr
    refine ⟨he, ⟨fun ⟨c', hc', hc'T, hv⟩ => ?_, fun hall => ?_⟩⟩
    · show (LExpr.denote tc K fv vt bv (app m boolImpliesOp [c, guardImp m cs e]) .bool h :
        Bool) = _
      rw [hd]
      rcases List.mem_cons.1 hc' with rfl | hc'
      · rw [hv]; rfl
      · rw [hf ⟨c', hc', hc'T, hv⟩, Bool.or_true]
    · show (LExpr.denote tc K fv vt bv (app m boolImpliesOp [c, guardImp m cs e]) .bool h :
        Bool) = _
      rw [hd, hall c List.mem_cons_self hc, ht fun c' hc' => hall c' (List.mem_cons_of_mem _ hc')]
      rfl

/-- `filterMapM`'s loop in `Except`, element by element. -/
theorem exc_filterMapM_loop {ε α β : Type} {f : α → Except ε (Option β)} :
    ∀ {xs : List α} {bs : List β} {ys : List β}, List.filterMapM.loop f xs bs = .ok ys →
      ∃ os, List.Rel₂ (fun a o => f a = .ok o) xs os ∧ ys = bs.reverse ++ os.filterMap id
  | [], bs, ys, h => by
    simp only [List.filterMapM.loop, pure, Except.pure, Except.ok.injEq] at h
    exact ⟨[], .nil, by simp [h]⟩
  | a :: xs, bs, ys, h => by
    simp only [List.filterMapM.loop] at h
    cases hf : f a with
    | error e => rw [hf] at h; cases h
    | ok o =>
      rw [hf] at h
      cases o with
      | none =>
        obtain ⟨os, hr, rfl⟩ := exc_filterMapM_loop h
        exact ⟨none :: os, .cons hf hr, by simp⟩
      | some b =>
        obtain ⟨os, hr, rfl⟩ := exc_filterMapM_loop h
        exact ⟨some b :: os, .cons hf hr, by simp⟩

/-- `filterMapM` in `Except`, element by element. -/
theorem exc_filterMapM_rel {ε α β : Type} {f : α → Except ε (Option β)} {xs : List α}
    {ys : List β} (h : xs.filterMapM f = .ok ys) :
    ∃ os, List.Rel₂ (fun a o => f a = .ok o) xs os ∧ ys = os.filterMap id := by
  obtain ⟨os, hr, he⟩ := exc_filterMapM_loop h
  exact ⟨os, hr, by simpa using he⟩

/-- The type of a carrier is the carrier's string type. -/
theorem eq_strTy_of_carrier {ty : LMonoTy} {c : Strata.Str.Carrier} (h : carrierOfTy? ty = some c) :
    ty = strTy c := by
  unfold carrierOfTy? at h
  split at h
  · rename_i n
    unfold strCarrierOfTyName? at h
    split at h <;> cases h <;> rfl
  · cases h

/-- **Argument values that are encodings where a parameter is a carrier's**, parameter by
    parameter. -/
@[expose] def CarrierArgsEnc : (ps : List (CoreIdent × LMonoTy)) →
    HList (SortDenote tc) ((tgtBinds vt ps).map Prod.snd) → Prop
  | [], .nil => True
  | p :: ps, .cons y ys =>
    (∀ c, c ≠ .smt → carrierOfTy? p.2 = some c → ∃ v : Strata.Str.StrOf c, HEq y v.toSmtEnc) ∧
      CarrierArgsEnc ps ys

/-- **Argument values that are encodings at the carriers' parameters encode argument values**,
    when every parameter is a carrier's or holds no non-SMT string. -/
theorem argsEnc_of_carrierArgsEnc : ∀ (ps : List (CoreIdent × LMonoTy))
    (ys : HList (SortDenote tc) ((tgtBinds vt ps).map Prod.snd)),
    (∀ p ∈ ps, (carrierOfTy? p.2).isSome ∨ tyHasNonSmtStr p.2 = false) →
    CarrierArgsEnc vt ps ys → ∃ xs, ArgsEnc vt ps xs ys
  | [], .nil, _, _ => ⟨.nil, trivial⟩
  | ⟨n, ty⟩ :: ps, .cons y ys, hp, ⟨h0, hr⟩ => by
    obtain ⟨xs, hxs⟩ := argsEnc_of_carrierArgsEnc ps ys (fun p hp' => hp p (.tail _ hp')) hr
    have hx : ∃ x : TyDenote tc vt ty, EncRel vt ty x y := by
      rcases hp (n, ty) (.head _) with hc | hc
      · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hc
        have hty := eq_strTy_of_carrier hc
        subst hty
        cases c with
        | smt => exact ⟨y, HEq.rfl⟩
        | codePoints | units | bytes | units32 =>
          obtain ⟨v, hv⟩ := h0 _ (by decide) hc
          exact ⟨v, eq_of_heq hv⟩
      · refine ⟨cast (show SortDenote tc ((trMono ty).substTyVars vt) = TyDenote tc vt ty by
          rw [trMono_of_free ty hc]) y, ?_⟩
        exact (encRel_iff_heq vt ty hc _ _).2 (cast_heq _ _)
    obtain ⟨x, hx⟩ := hx
    exact ⟨.cons x xs, hx, hxs⟩

/-- The range constraint the phase writes for a parameter, if any (`varConstraints`'s step). -/
@[expose] def paramConstraint (m : ExprSourceLoc) (p : CoreIdent × LMonoTy) :
    Except String (Option Expr) :=
  match carrierOfTy? p.2 with
  | some c => constraint? m c (.read m p.1 (some .string))
  | none => pure none

/-- **The parameters whose range constraints hold have encodings as values**: under a valuation
    reading each parameter as the argument list does, a parameter of a carrier whose constraint
    holds has an encoding as its value. -/
theorem carrierArgsEnc_of_constraints {K : OpInterp tc} {rd : (vt : TyVarVal) →
      TyDenote tc vt regexTy → List Nat → Prop}
    (hKs : StrOps K) (hKi : IntBoolOps K) (hKr : RegexOps K rd) (m : ExprSourceLoc)
    (V : FreeVarVal CoreLParams tc) :
    ∀ (ps : List (CoreIdent × LMonoTy)) (ys : HList (SortDenote tc) ((tgtBinds vt ps).map Prod.snd))
      (os : List (Option Expr)), List.Rel₂ (fun p o => paramConstraint m p = .ok o) ps os →
      (∀ (fv : FreeVarVal CoreLParams tc) n s, (n, s) ∈ tgtBinds vt ps →
        V n s = fv.withArgs (tgtBinds vt ps) ys n s) →
      (ps.map Prod.fst).Nodup →
      (∀ c ∈ os.filterMap id, ∃ hc, (LExpr.denote tc K V vt .nil c .bool hc : Bool) = true) →
      CarrierArgsEnc vt ps ys
  | [], .nil, [], .nil, _, _, _ => trivial
  | ⟨n, ty⟩ :: ps, .cons y ys, o :: os, .cons ho hr, hV, hnd, hall => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    refine ⟨fun c hc hcty => ?_, carrierArgsEnc_of_constraints hKs hKi hKr m V ps ys os hr
      (fun fv n' s hm => ?_) hnd.2 (fun c hc => hall c (by
        simp only [List.filterMap_cons]; split <;> simp_all))⟩
    · have hty := eq_strTy_of_carrier hcty
      subst hty
      simp only [paramConstraint, hcty] at ho
      cases o with
      | none => exact absurd (constraint_none ho) hc
      | some cst =>
        obtain ⟨hcs, htrue⟩ := hall cst (by simp)
        have hy : V n (LMonoTy.substTyVars vt (trMono (strTy c))) = y := by
          rw [hV V n _ (List.mem_cons_self)]
          exact IdentInterp.withArgs_cons_self (T := CoreLParams) V n _ (tgtBinds vt ps) y ys
        have htr : trMono (strTy c) = LMonoTy.string := by cases c <;> rfl
        have hd := (constraint_denote (Δ := []) (bv := .nil) (fv := V) (vt := vt) hKs hKi hKr ho
          (x := .read m n (some .string)) (.read (fun c hc => by simp at hc)) (s := cast (by rw [htr]; rfl)
            (V n (LMonoTy.substTyVars vt (trMono (strTy c))))) (fun h => by
              apply eq_of_heq
              refine HEq.trans ?_ (cast_heq _ _).symm
              rw [denote_fvar]
              exact heq_at_sorts (V n) (by rw [htr])) hcs).1 htrue
        obtain ⟨v, hv⟩ := hd
        refine ⟨v, ?_⟩
        rw [← hy]
        exact (cast_heq _ _).symm.trans (heq_of_eq hv)
    · have hn' : n' ≠ n := by
        intro he; subst he
        obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hm
        exact hnd.1 (List.mem_map.2 ⟨q, hq, by simp only [Prod.mk.injEq] at hqe; exact hqe.1⟩)
      rw [hV fv n' s (List.mem_cons_of_mem _ hm)]
      exact IdentInterp.withArgs_cons_of_ne (T := CoreLParams) fv s _ y ys hn'

end Guard

/-! ### A recursive function's guarded body -/

/-- A value transported along an equality is related to it. -/
theorem rec_heq {α : Sort u} {motive : α → Sort v} {a b : α} (h : a = b) (x : motive a) :
    HEq (h ▸ x : motive b) x := by
  subst h; rfl

/-- Parameters as annotated free variables are typed at their types. -/
theorem rel₂_fvars (m : ExprSourceLoc) : ∀ (ps : List (CoreIdent × LMonoTy)),
    List.Rel₂ (LExpr.HasTypeA (T := CoreLParams) [])
      (ps.map fun p => (LExpr.read m p.1 (some p.2) : Expr)) (ps.map Prod.snd)
  | [] => .nil
  | _ :: ps => .cons (.read (fun c hc => by simp at hc)) (rel₂_fvars m ps)

/-- **A lifted function is consistent with its translated body where its range constraints
    hold**: there the arguments are encodings (`carrierArgsEnc_of_constraints`), and the lifted
    value and the translated body both encode the source function's value, which determines it
    at an `eqSafe` type (`encRel_unique`). -/
theorem consistent_of_constraints {RF : Lambda.Factory CoreLParams} {I J : OpInterp tc}
    {rd : (vt : TyVarVal) → TyDenote tc vt regexTy → List Nat → Prop}
    (hI : StrOps I) (hJs : StrOps J) (hJi : IntBoolOps J) (hJr : RegexOps J rd) (hO : OffOps P I J)
    (hops : OpsEncoded RF I J vt) (hseq : SeqSiteOps P RF I J vt)
    (habs : AbsEncoded P T I J vt) (fv₀ : FreeVarVal CoreLParams tc)
    {f f' : LFunc CoreLParams} {b b' : Expr} {m : ExprSourceLoc}
    (hname : f'.name = f.name)
    (hin : f'.inputs.toList = f.inputs.toList.map fun p => (p.1, trMono p.2))
    (hout : f'.output = trMono f.output) (hnd : (f.inputs.toList.map Prod.fst).Nodup)
    (htr : Tr P T RF [] b b') (hb : LExpr.HasTypeA (T := CoreLParams) [] b f.output)
    (hfv : ∀ x ty, (x, some ty) ∈ LExpr.freeVars b → (x, ty) ∈ f.inputs.toList)
    (hcons : LFuncG.InterpConsistentBody tc I f b) (hsafe : eqSafe f.output = true)
    (hparams : ∀ p ∈ f.inputs.toList, (carrierOfTy? p.2).isSome ∨ tyHasNonSmtStr p.2 = false)
    (os : List (Option Expr))
    (hrel : List.Rel₂ (fun p o => paramConstraint m p = .ok o) f.inputs.toList os)
    (henc : EncRel vt (LMonoTy.mkArrow' f.output (f.inputs.toList.map Prod.snd))
      (I f.name.name ((LMonoTy.mkArrow' f.output (f.inputs.toList.map Prod.snd)).substTyVars vt))
      (J f.name.name
        ((trMono (LMonoTy.mkArrow' f.output (f.inputs.toList.map Prod.snd))).substTyVars vt)))
    (hbT' : LExpr.HasTypeA (T := CoreLParams) [] b' f'.output)
    (args : HList (SortDenote tc) ((f'.bindingsAt vt).map Prod.snd))
    (hall : ∀ c ∈ os.filterMap id, ∃ hc, (LExpr.denote tc J
        (fv₀.withArgs (f'.bindingsAt vt) args) vt .nil c .bool hc : Bool) = true) :
    SortDenote.applyArgs tc (J f'.name.name (f'.sortAt vt)) args =
      LExpr.denote tc J (fv₀.withArgs (f'.bindingsAt vt) args) vt .nil b' f'.output hbT' := by
  have hB' : f'.bindingsAt vt = tgtBinds vt f.inputs.toList := by
    show f'.inputs.toList.map _ = _
    rw [hin]; simp [tgtBinds, List.map_map, Function.comp_def]
  let ys : HList (SortDenote tc) ((tgtBinds vt f.inputs.toList).map Prod.snd) :=
    cast (by rw [hB']) args
  have hys : HEq args ys := (cast_heq _ _).symm
  have hW : fv₀.withArgs (f'.bindingsAt vt) args =
      fv₀.withArgs (tgtBinds vt f.inputs.toList) ys :=
    IdentInterp.withArgs_heq fv₀ hB' hys
  have hcae := carrierArgsEnc_of_constraints vt hJs hJi hJr m _ f.inputs.toList ys os hrel
    (fun fv n s hm => by
      rw [hW]; exact IdentInterp.withArgs_mem_congr fv₀ fv _ ys hm) hnd hall
  obtain ⟨xs, hxs⟩ := argsEnc_of_carrierArgsEnc vt f.inputs.toList ys hparams hcae
  -- The lifted value and the translated body both encode the source's value.
  have h1 := encRel_apply vt f.inputs.toList _ _
    (I f.name.name (LSort.mkArrow (f.output.substTyVars vt)
      ((srcBinds vt f.inputs.toList).map Prod.snd)))
    (J f.name.name (LSort.mkArrow ((trMono f.output).substTyVars vt)
      ((tgtBinds vt f.inputs.toList).map Prod.snd)))
    (heq_at_sorts _ (sort_mkArrow' vt _ _)) (heq_at_sorts _ (sort_trMono_mkArrow' vt _ _))
    henc xs ys hxs
  have e1 : SortDenote.applyArgs tc (I f.name.name (LSort.mkArrow (f.output.substTyVars vt)
      ((srcBinds vt f.inputs.toList).map Prod.snd))) xs =
      LExpr.denote tc I (fv₀.withArgs (srcBinds vt f.inputs.toList) xs) vt .nil b f.output hb :=
    hcons vt fv₀ hb xs
  rw [e1] at h1
  have hbT : LExpr.HasTypeA (T := CoreLParams) [] b' (trMono f.output) := by
    simpa using tr_typed htr hb
  have h2 := tr_sound hI hJs hJi hJr hO hops hseq habs htr (fun x ty hx _ =>
    withArgs_enc vt fv₀ fv₀ f.inputs.toList hnd xs ys hxs x ty (hfv x ty hx)) hb hbT .nil .nil
    trivial
  have heq := encRel_unique vt hsafe h1 h2
  apply eq_of_heq
  refine (applyArgs_heq' (x₂ := ys) (f₂ := J f.name.name (LSort.mkArrow
    ((trMono f.output).substTyVars vt) ((tgtBinds vt f.inputs.toList).map Prod.snd)))
    (by rw [hB']) (by rw [hout]) ?_ hys).trans ?_
  · rw [hname]
    exact heq_at_sorts _ (by simp only [LFuncG.sortAt, hB', hout])
  rw [heq, hW, denote_cast_ty tc J (fv₀.withArgs (tgtBinds vt f.inputs.toList) ys) vt hout
    hbT' hbT .nil]
  exact (cast_heq _ _).symm

/-- **A lifted recursive function with no range constraint is consistent with its translated
    body**: every argument is an encoding. -/
theorem unguarded_consistent {RF : Lambda.Factory CoreLParams} {I J : OpInterp tc}
    {rd : (vt : TyVarVal) → TyDenote tc vt regexTy → List Nat → Prop}
    (hI : StrOps I) (hJs : StrOps J) (hJi : IntBoolOps J) (hJr : RegexOps J rd) (hO : OffOps P I J)
    (hops : OpsEncoded RF I J vt) (hseq : SeqSiteOps P RF I J vt)
    (habs : AbsEncoded P T I J vt) (fv₀ : FreeVarVal CoreLParams tc)
    {f f' : LFunc CoreLParams} {b b' : Expr} {cs : List Expr} {m : ExprSourceLoc}
    (hname : f'.name = f.name)
    (hin : f'.inputs.toList = f.inputs.toList.map fun p => (p.1, trMono p.2))
    (hout : f'.output = trMono f.output) (hnd : (f.inputs.toList.map Prod.fst).Nodup)
    (htr : Tr P T RF [] b b') (hb : LExpr.HasTypeA (T := CoreLParams) [] b f.output)
    (hfv : ∀ x ty, (x, some ty) ∈ LExpr.freeVars b → (x, ty) ∈ f.inputs.toList)
    (hcons : LFuncG.InterpConsistentBody tc I f b) (hsafe : eqSafe f.output = true)
    (hparams : ∀ p ∈ f.inputs.toList, (carrierOfTy? p.2).isSome ∨ tyHasNonSmtStr p.2 = false)
    (hvc : f.inputs.toList.filterMapM (paramConstraint m) = .ok cs) (hg : conj? m cs = none)
    (henc : EncRel vt (LMonoTy.mkArrow' f.output (f.inputs.toList.map Prod.snd))
      (I f.name.name ((LMonoTy.mkArrow' f.output (f.inputs.toList.map Prod.snd)).substTyVars vt))
      (J f.name.name
        ((trMono (LMonoTy.mkArrow' f.output (f.inputs.toList.map Prod.snd))).substTyVars vt)))
    (hbT' : LExpr.HasTypeA (T := CoreLParams) [] b' f'.output)
    (args : HList (SortDenote tc) ((f'.bindingsAt vt).map Prod.snd)) :
    SortDenote.applyArgs tc (J f'.name.name (f'.sortAt vt)) args =
      LExpr.denote tc J (fv₀.withArgs (f'.bindingsAt vt) args) vt .nil b' f'.output hbT' := by
  obtain ⟨os, hrel, rfl⟩ := exc_filterMapM_rel hvc
  refine consistent_of_constraints vt hI hJs hJi hJr hO hops hseq habs fv₀ hname hin hout hnd htr hb hfv
    hcons hsafe hparams os hrel henc hbT' args ?_
  cases hcs : os.filterMap id with
  | nil => intro c hc; cases hc
  | cons => rw [hcs] at hg; cases hg

/-- **A lifted recursive function is consistent with its guarded body**, `if C(x̄) then b' else
    d(x̄)`, at the model's valuation: with the guard true the arguments are encodings, and the
    lifted value and the translated body both encode the source function's value there, which
    determines it at an `eqSafe` type; with the guard false the body is the fallback `d`, read as
    the function itself. -/
theorem guarded_consistent {RF : Lambda.Factory CoreLParams} {I J : OpInterp tc}
    {rd : (vt : TyVarVal) → TyDenote tc vt regexTy → List Nat → Prop}
    (hI : StrOps I) (hJs : StrOps J) (hJi : IntBoolOps J) (hJr : RegexOps J rd) (hO : OffOps P I J)
    (hops : OpsEncoded RF I J vt) (hseq : SeqSiteOps P RF I J vt)
    (habs : AbsEncoded P T I J vt) (fv₀ : FreeVarVal CoreLParams tc)
    {f f' : LFunc CoreLParams} {b b' g : Expr} {cs : List Expr} {m : ExprSourceLoc}
    {d : CoreIdent} (dTy : LMonoTy)
    (hname : f'.name = f.name)
    (hin : f'.inputs.toList = f.inputs.toList.map fun p => (p.1, trMono p.2))
    (hout : f'.output = trMono f.output) (hnd : (f.inputs.toList.map Prod.fst).Nodup)
    (htr : Tr P T RF [] b b') (hb : LExpr.HasTypeA (T := CoreLParams) [] b f.output)
    (hfv : ∀ x ty, (x, some ty) ∈ LExpr.freeVars b → (x, ty) ∈ f.inputs.toList)
    (hcons : LFuncG.InterpConsistentBody tc I f b) (hsafe : eqSafe f.output = true)
    (hparams : ∀ p ∈ f.inputs.toList, (carrierOfTy? p.2).isSome ∨ tyHasNonSmtStr p.2 = false)
    (hvc : f.inputs.toList.filterMapM (paramConstraint m) = .ok cs)
    (hg : conj? m cs = some g)
    (hJd : HEq (J d.name (dTy.substTyVars vt)) (J f.name.name (f'.sortAt vt)))
    (hdTy : dTy = LMonoTy.mkArrow' f'.output (f'.inputs.toList.map Prod.snd))
    (henc : EncRel vt (LMonoTy.mkArrow' f.output (f.inputs.toList.map Prod.snd))
      (I f.name.name ((LMonoTy.mkArrow' f.output (f.inputs.toList.map Prod.snd)).substTyVars vt))
      (J f.name.name
        ((trMono (LMonoTy.mkArrow' f.output (f.inputs.toList.map Prod.snd))).substTyVars vt)))
    (hbody : LExpr.HasTypeA (T := CoreLParams) [] (.ite m g b'
      (LExpr.mkApp m (.op m d (some dTy))
        (f'.inputs.toList.map fun p => .read m p.1 (some p.2)))) f'.output)
    (args : HList (SortDenote tc) ((f'.bindingsAt vt).map Prod.snd)) :
    SortDenote.applyArgs tc (J f'.name.name (f'.sortAt vt)) args =
      LExpr.denote tc J (fv₀.withArgs (f'.bindingsAt vt) args) vt .nil _ f'.output hbody := by
  obtain ⟨hgT, hbT', hdT⟩ := HasTypeA.ite_inv hbody
  rw [denote_ite .nil hgT hbT' hdT]
  cases hgv : (LExpr.denote tc J (fv₀.withArgs (f'.bindingsAt vt) args) vt .nil g .bool hgT : Bool)
  · -- The guard is false: the fallback.
    simp only [Bool.cond_false]
    have hnd' : (f'.inputs.toList.map Prod.fst).Nodup := by
      rw [hin]; simpa [List.map_map, Function.comp_def] using hnd
    have hh : LExpr.HasTypeA (T := CoreLParams) [] (.op m d (some dTy) : Expr)
        (LMonoTy.mkArrow' f'.output (f'.inputs.toList.map Prod.snd)) := hdTy ▸ .op
    have hS : (LMonoTy.mkArrow' f'.output (f'.inputs.toList.map Prod.snd)).substTyVars vt =
        LSort.mkArrow (f'.output.substTyVars vt)
          ((f'.inputs.toList.map Prod.snd).map (LMonoTy.substTyVars vt)) :=
      substTyVars_mkArrow' vt _ _
    have hdS : dTy.substTyVars vt = LSort.mkArrow (f'.output.substTyVars vt)
          ((f'.inputs.toList.map Prod.snd).map (LMonoTy.substTyVars vt)) := by rw [hdTy, hS]
    let gd : SortDenote tc (LSort.mkArrow (f'.output.substTyVars vt)
        ((f'.inputs.toList.map Prod.snd).map (LMonoTy.substTyVars vt))) :=
      cast (congrArg (SortDenote tc) hdS) (J d.name (dTy.substTyVars vt))
    have hhd : HEq (LExpr.denote tc J (fv₀.withArgs (f'.bindingsAt vt) args) vt .nil
        (.op m d (some dTy) : Expr) _ hh) gd := by
      refine HEq.trans ?_ (cast_heq _ _).symm
      rw [denote_op]
      exact rec_heq (motive := fun x => TyDenote tc vt x) _ _
    rw [LExpr.denote_mkApp m _ _ _ hh (rel₂_fvars m _) hdT gd hhd]
    have hargs := Lambda.denoteArgs_params (op := J) vt m fv₀ f'.inputs.toList hnd'
      (fv₀.withArgs (f'.bindingsAt vt) args) args (fun _ _ _ => rfl) (rel₂_fvars m _)
    refine eq_of_heq (applyArgs_heq' ?_ rfl ?_ hargs.symm)
    · show List.map Prod.snd (List.map _ f'.inputs.toList) = _
      simp [List.map_map, Function.comp_def]
    · rw [hname]
      exact hJd.symm.trans (cast_heq _ _).symm
  · -- The guard is true: the arguments are encodings.
    simp only [Bool.cond_true]
    obtain ⟨os, hrel, rfl⟩ := exc_filterMapM_rel hvc
    refine consistent_of_constraints vt hI hJs hJi hJr hO hops hseq habs fv₀ hname hin hout hnd htr hb
      hfv hcons hsafe hparams os hrel henc hbT' args ?_
    cases hcs : os.filterMap id with
    | nil => rw [hcs] at hg; cases hg
    | cons c₀ cs' =>
      rw [hcs] at hg
      simp only [conj?, Option.some.injEq] at hg
      subst hg
      obtain ⟨h0, hrest⟩ := foldAnd_true vt hJi m cs' c₀ hgT hgv
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact h0
      · exact hrest c hc

end Core.StringsToSmt.TermProps

end -- public section
