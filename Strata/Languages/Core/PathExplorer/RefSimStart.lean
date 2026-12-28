/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.RefSimCmd
import all Strata.Languages.Core.PathExplorer.RefSimCmd
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.SymExec
import all Strata.Languages.Core.PathExplorerFresh
import all Strata.Languages.Core.PathExplorerProps
import Strata.Languages.Core.IdentifiersProps
import Strata.Util.ListUtilsProps
import Strata.Util.ListMapProps

/-! # The path explorer against Core's reference semantics: the start of a run

The reference store a run of a procedure starts from, and the explorer's start store tracking
it, for any body shape (`PathExplorer/RefSimCmd` has the per-command part of the simulation).

* `FormalsNotOld`, `ProcFormalsOK`: the facts about a procedure's formals the path explorer's
  proofs read (distinct inputs, distinct outputs, no formal named `old x`), with
  `ProcFormalsOK.formalsNodup` and `ProcFormalsOK.oldFresh` (no formal is another's `old`
  name).
* `EntryValuesOK`: entry values of a modeled factory at the formals' types.
* `procEntryStore`, `procStartV`: the reference store a run of a procedure starts from, and the
  model of the symbols at the start.
* `procStart_typesOK`, `procStart_storeOK`: the explorer's start store is tracked under the
  start model and stands for the entry store, whose values have the declared types.

Public: `FormalsNotOld`, `ProcFormalsOK`, `ProcFormalsOK.formalsNodup`,
`ProcFormalsOK.formalsNotOld`, `ProcFormalsOK.oldFresh`, `EntryValuesOK`, `procEntryStore`,
`procStartV` and `procStart_storeOK`; the other lemmas are private (`import all` reaches them).
-/

namespace Core.SymExec

open Imperative Lambda

public section

/-! ## The formals of a procedure -/

/-- No formal of `p` is named `old x`, for any `x`. -/
@[expose] def FormalsNotOld (p : Procedure) : Prop :=
  ∀ id ∈ p.header.inputs.keys ++ p.header.outputs.keys, ∀ x, id ≠ CoreIdent.mkOld x

/-- The facts about a procedure's formals the path explorer's proofs read: its inputs have
    distinct names, so do its outputs, and no formal is named `old x`. -/
structure ProcFormalsOK (p : Procedure) : Prop where
  inputsNodup : p.header.inputs.keys.Nodup
  outputsNodup : p.header.outputs.keys.Nodup
  ioNotOld : FormalsNotOld p

/-- The formals of a procedure whose inputs and outputs have no duplicates have none. -/
private theorem procFormals_nodup {p : Procedure} (hin : p.header.inputs.keys.Nodup)
    (hout : p.header.outputs.keys.Nodup) : ((procFormals p).map (·.1)).Nodup := by
  rw [ListMap.keys_eq_map_fst] at hin hout
  unfold procFormals
  rw [List.map_append, List.nodup_append]
  refine ⟨hin, (List.filter_sublist.map _).nodup hout, fun a ha b hb hab => ?_⟩
  subst hab
  obtain ⟨⟨x, t⟩, hxt, rfl⟩ := List.mem_map.1 hb
  have hmem := (List.mem_filter.1 hxt).2
  have hk : x ∈ p.header.inputs.keys := by
    rw [ListMap.keys_eq_map_fst]; exact ha
  simp [hk] at hmem

/-- The formals of a procedure whose formals meet `ProcFormalsOK` have distinct names. -/
theorem ProcFormalsOK.formalsNodup {p : Procedure} (hwf : ProcFormalsOK p) :
    ((procFormals p).map (·.1)).Nodup :=
  procFormals_nodup hwf.inputsNodup hwf.outputsNodup

/-- No formal of a procedure whose formals meet `ProcFormalsOK` is an `old` name. -/
theorem ProcFormalsOK.formalsNotOld {p : Procedure} (hwf : ProcFormalsOK p) :
    ∀ xt ∈ procFormals p, ∀ s, xt.1 ≠ CoreIdent.mkOld s := by
  intro xt hx s
  refine hwf.ioNotOld xt.1 ?_ s
  rw [ListMap.keys_eq_map_fst, ListMap.keys_eq_map_fst]
  rcases List.mem_append.1 hx with hx | hx
  · exact List.mem_append_left _ (List.mem_map_of_mem hx)
  · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.1 hx).1)

/-- A procedure whose formals meet `ProcFormalsOK` names no formal as another's `old` name. -/
theorem ProcFormalsOK.oldFresh {p : Procedure} (hwf : ProcFormalsOK p) :
    ∀ a ∈ procFormals p, ∀ b ∈ procFormals p, CoreIdent.mkOld a.1.name ≠ b.1 :=
  fun a _ b hb h => hwf.formalsNotOld b hb a.1.name h.symm

/-- The entry values `ent` give each formal of `p` a value of `M` of the formal's type. -/
@[expose] def EntryValuesOK (M : ModeledFactory CoreLParams) (p : Procedure)
    (ent : CoreIdent → SemValue) : Prop :=
  ∀ x ∈ procFormals p, (ent x.1).tc = M.model.tcInterp ∧ (ent x.1).sort.toMonoTy = x.2

/-! ## The entry store and the start store -/

/-- The entry store of a run of `p` with the entry values `ent`: each formal (`procFormals`)
    bound to its entry value, then each in-out parameter's `old` name bound to the parameter's
    value, as `procStartStore` binds them to symbols, and in the same order. -/
@[expose] def procEntryStore (p : Procedure) (ent : CoreIdent → SemValue) :
    SemanticStore Expression :=
  let E := (procFormals p).foldl (fun (E : SemanticStore Expression) x =>
    fun y => if y = x.1 then some (ent x.1) else E y) (fun _ => none)
  p.header.inputs.keys.foldl (fun (E : SemanticStore Expression) x =>
    if p.header.outputs.keys.contains x then
      match E x with
      | some v => fun y => if y = CoreIdent.mkOld x.name then some v else E y
      | none => E
    else E) E

/-- The model of the symbols at the start of a run of `p` with the entry values `ent`, for the
    symbol prefix `pre`: the symbol `procStartStore` binds each formal to, at the formal's entry
    value. -/
@[expose] def procStartV (pre : String) (p : Procedure) (ent : CoreIdent → SemValue) :
    ValStore CoreLParams :=
  ((procFormals p).foldl (fun x y => (extendV x.1 (symIdent pre x.2 y.1.name) (ent y.1), x.2 + 1))
    (((fun _ => none) : ValStore CoreLParams), 0)).1

/-- Extending a model below the counter `n` at the `n`-th symbol, by a value of `M`, gives a
    model below `n + 1`. -/
private theorem vBelow_extendV {M : ModeledFactory CoreLParams} {pre : String} {n : Nat}
    {name : String} {V : ValStore CoreLParams} {v : SemValue} (hV : VBelow M pre n V)
    (hv : v.tc = M.model.tcInterp) :
    VBelow M pre (n + 1) (extendV V (symIdent pre n name) v) := by
  intro x w hx
  unfold extendV at hx
  split at hx
  · rename_i h; cases hx; exact ⟨⟨n, by omega, name, h⟩, hv⟩
  · obtain ⟨⟨k, hk, a, rfl⟩, htc⟩ := hV x w hx
    exact ⟨⟨k, by omega, a, rfl⟩, htc⟩

/-- Binding each formal of `l` in turn to the next symbol of its type, with the model extended at
    that symbol by the formal's entry value (of `M`, of the formal's type), keeps a store tracked
    (`StoreOK`) and the model below the counter, when no formal is a symbol; the store stands for
    the semantic store with each formal bound to its entry value. -/
private theorem formals_tracks {cfg : ExploreCfg} {M : ModeledFactory CoreLParams}
    {ent : CoreIdent → SemValue} :
    ∀ (l : List (CoreIdent × LMonoTy)) (σ0 : @IStore Expression (symLang cfg))
      (V0 : ValStore CoreLParams) (n0 : Nat),
    (∀ x ∈ l, isSymName cfg.pre x.1 = false) →
    (∀ x ∈ l, (ent x.1).tc = M.model.tcInterp ∧ (ent x.1).sort.toMonoTy = x.2) →
    StoreOK M cfg.pre n0 V0 (@IStore.get _ (symLang cfg) _ σ0) → VBelow M cfg.pre n0 V0 →
    letI := symLang cfg
    (l.foldl (fun x y => (extendV x.1 (symIdent cfg.pre x.2 y.1.name) (ent y.1), x.2 + 1))
        (V0, n0)).2 =
      (l.foldl (fun x y => (x.1.update y.1 (mkSym cfg.pre x.2 y.2 y.1.name), x.2 + 1))
        (σ0, n0)).2 ∧
    StoreOK M cfg.pre
      (l.foldl (fun x y => (x.1.update y.1 (mkSym cfg.pre x.2 y.2 y.1.name), x.2 + 1)) (σ0, n0)).2
      (l.foldl (fun x y => (extendV x.1 (symIdent cfg.pre x.2 y.1.name) (ent y.1), x.2 + 1))
        (V0, n0)).1
      (l.foldl (fun x y => (x.1.update y.1 (mkSym cfg.pre x.2 y.2 y.1.name), x.2 + 1))
        (σ0, n0)).1.get ∧
    VBelow M cfg.pre
      (l.foldl (fun x y => (x.1.update y.1 (mkSym cfg.pre x.2 y.2 y.1.name), x.2 + 1)) (σ0, n0)).2
      (l.foldl (fun x y => (extendV x.1 (symIdent cfg.pre x.2 y.1.name) (ent y.1), x.2 + 1))
        (V0, n0)).1 ∧
    absStoreV M
      (l.foldl (fun x y => (extendV x.1 (symIdent cfg.pre x.2 y.1.name) (ent y.1), x.2 + 1))
        (V0, n0)).1
      (l.foldl (fun x y => (x.1.update y.1 (mkSym cfg.pre x.2 y.2 y.1.name), x.2 + 1))
        (σ0, n0)).1.get =
      l.foldl (fun E x => fun y => if y = x.1 then some (ent x.1) else E y)
        (absStoreV M V0 (@IStore.get _ (symLang cfg) _ σ0))
  | [], _, _, _, _, _, hσ, hV => ⟨rfl, hσ, hV, rfl⟩
  | x :: l, σ0, V0, n0, hx, hent, hσ, hV => by
    letI := symLang cfg
    have hx0 := hx x List.mem_cons_self
    have he0 := hent x List.mem_cons_self
    obtain ⟨h1, h2⟩ := havoc_tracks (name := x.1.name) hσ (Nat.le_refl n0) hx0 he0.1 he0.2
    have ih := formals_tracks l (σ0.update x.1 (mkSym cfg.pre n0 x.2 x.1.name))
      (extendV V0 (symIdent cfg.pre n0 x.1.name) (ent x.1)) (n0 + 1)
      (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      (fun y hy => hent y (List.mem_cons_of_mem _ hy))
      (by rw [IStore.get_update]; exact h1) (vBelow_extendV hV he0.1)
    rw [IStore.get_update, h2] at ih
    simpa only [List.foldl_cons] using ih

/-- Binding the name `y`, not a symbol, to the term a tracked store (`StoreOK`) binds `x` to
    keeps the store tracked; it stands for the semantic store with `y` bound to `x`'s value. -/
private theorem copy_tracks {M : ModeledFactory CoreLParams} {pre : String} {n : Nat}
    {V : ValStore CoreLParams} {σ : RStore Expression} {x y : CoreIdent} {u : Expression.Expr}
    (hσ : StoreOK M pre n V σ) (hx : σ x = some u) (hy : isSymName pre y = false) :
    StoreOK M pre n V (RStore.update σ y u) ∧
      absStoreV M V (RStore.update σ y u) =
        fun z => if z = y then absStoreV M V σ x else absStoreV M V σ z := by
  obtain ⟨hb, hd, ⟨hEnvWF, hΓ⟩, hag⟩ := hσ
  have hxs : isSymName pre x = false := (hb x u hx).1
  have hnoy : ∀ z u', σ z = some u' → y ∉ LExpr.LExpr.getVars u' := fun z u' hz hyu => by
    have := (symBelow_of_getVars (hb z u' hz).2 hyu).isSymName
    rw [hy] at this; cases this
  obtain ⟨ty, hty⟩ := hEnvWF.typed.cover x u hx
  refine ⟨⟨fun z u' hz => ?_, fun z u' hz => ?_,
    ⟨stepWF_update hEnvWF y u ty (hEnvWF.typed.wt x u ty hx hty) (hEnvWF.lc x u hx)
      (hEnvWF.ops x u hx) (annotated_insert_of_not_mem (hEnvWF.annot x u hx) (hnoy x u hx))
      (fun z u' hz _ => hnoy z u' hz), fun z w hz => ?_⟩, storeAnnGround_update hag (hag x u hx)⟩,
    ?_⟩
  · by_cases hzy : z = y
    · subst hzy; simp only [RStore.update, ↓reduceIte, Option.some.injEq] at hz; subst hz
      exact ⟨hy, (hb x _ hx).2⟩
    · simp only [RStore.update, hzy, ↓reduceIte] at hz; exact hb z u' hz
  · by_cases hzy : z = y
    · subst hzy; simp only [RStore.update, ↓reduceIte, Option.some.injEq] at hz; subst hz
      exact hd x _ hx
    · simp only [RStore.update, hzy, ↓reduceIte] at hz; exact hd z u' hz
  · show Map.find? (hEnvWF.typed.tyMap.insert y ty) z = _
    by_cases hzy : z = y
    · subst hzy
      rw [Map.find?_insert_self]
      have hw : absStoreV M V σ x = some w := by
        simpa [mixStore, hy, absStoreV, RStore.update, hx] using hz
      have := hΓ x w (by simp [mixStore, hxs, hw])
      rw [hty] at this; exact this
    · rw [Map.find?_insert_ne _ _ _ _ hzy]
      apply hΓ z w
      unfold mixStore at hz ⊢
      split
      · rename_i h; simpa [h] using hz
      · rename_i h; simpa [h, absStoreV, RStore.update, hzy] using hz
  · funext z
    by_cases hzy : z = y
    · subst hzy; simp [absStoreV, RStore.update, hx]
    · simp [absStoreV, RStore.update, hzy]

/-- Binding, for each name `x` of `l` that `outs` contains, the `old` name of `x` (not a symbol)
    to the term a tracked store binds `x` to keeps the store tracked; it stands for the semantic
    store with each such `old` name bound to `x`'s value. -/
private theorem olds_tracks {cfg : ExploreCfg} {M : ModeledFactory CoreLParams} {n : Nat}
    {V : ValStore CoreLParams} (outs : List CoreIdent) :
    ∀ (l : List CoreIdent) (σ0 : @IStore Expression (symLang cfg)),
    (∀ x ∈ l, isSymName cfg.pre (CoreIdent.mkOld x.name) = false) →
    StoreOK M cfg.pre n V (@IStore.get _ (symLang cfg) _ σ0) →
    letI := symLang cfg
    StoreOK M cfg.pre n V
      (l.foldl (fun σ x => if outs.contains x then
        match σ.get x with
        | some v => σ.update (CoreIdent.mkOld x.name) v
        | none => σ
      else σ) σ0).get ∧
    absStoreV M V
      (l.foldl (fun σ x => if outs.contains x then
        match σ.get x with
        | some v => σ.update (CoreIdent.mkOld x.name) v
        | none => σ
      else σ) σ0).get =
      l.foldl (fun E x => if outs.contains x then
        match E x with
        | some v => fun y => if y = CoreIdent.mkOld x.name then some v else E y
        | none => E
      else E) (absStoreV M V (@IStore.get _ (symLang cfg) _ σ0))
  | [], _, _, hσ => ⟨hσ, rfl⟩
  | x :: l, σ0, hx, hσ => by
    letI := symLang cfg
    have htl := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    simp only [List.foldl_cons]
    by_cases hc : outs.contains x = true
    · simp only [hc, ↓reduceIte]
      cases hv : σ0.get x with
      | none =>
        have hE : absStoreV M V σ0.get x = none := by simp [absStoreV, hv]
        simp only [hE]
        exact olds_tracks outs l σ0 htl hσ
      | some u =>
        obtain ⟨w, hw⟩ := hσ.2.1 x u hv
        have hE : absStoreV M V σ0.get x = some w := by simp [absStoreV, hv, hw]
        obtain ⟨h1, h2⟩ := copy_tracks hσ hv (hx x List.mem_cons_self)
        have ih := olds_tracks outs l (σ0.update (CoreIdent.mkOld x.name) u) htl
          (by rw [IStore.get_update]; exact h1)
        rw [IStore.get_update, h2, hE] at ih
        simp only [hE]
        exact ih
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact olds_tracks outs l σ0 htl hσ

/-- The empty store is tracked at the counter `0` under the empty model. -/
private theorem storeOK_empty (M : ModeledFactory CoreLParams) (pre : String) :
    StoreOK M pre 0 (fun _ => none) (fun _ => none) := by
  refine ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h,
    ⟨{ typed := { tyMap := [], wt := fun _ _ _ h => by simp at h,
                  cover := fun _ _ h => by simp at h },
       lc := fun _ _ h => by simp at h, ops := fun _ _ h => by simp at h,
       annot := fun _ _ h => by simp at h }, fun x w h => ?_⟩, fun _ _ h => by simp at h⟩
  simp [mixStore, absStoreV] at h

/-- Each declared type a run of `p` starts with (`procTypes`) is a formal's type, for the formal
    or its `old` name. -/
private theorem mem_formals_of_procTypes_getElem? {p : Procedure} {y : CoreIdent} {ty : LMonoTy}
    (h : (procTypes p)[y]? = some ty) :
    ∃ x ∈ procFormals p, (y = x.1 ∨ y = CoreIdent.mkOld x.1.name) ∧ ty = x.2 := by
  have key : ∀ (l : List (CoreIdent × LMonoTy)) (tm : Std.TreeMap CoreIdent LMonoTy identCmp),
      (l.foldl (fun tm x => (tm.insert x.1 x.2).insert (CoreIdent.mkOld x.1.name) x.2) tm)[y]? =
        some ty →
      tm[y]? = some ty ∨ ∃ x ∈ l, (y = x.1 ∨ y = CoreIdent.mkOld x.1.name) ∧ ty = x.2 := by
    intro l
    induction l with
    | nil => intro tm h; exact Or.inl h
    | cons x l ih =>
      intro tm h
      rcases ih _ h with h | ⟨x', hx', h'⟩
      · rw [Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_insert] at h
        split at h
        · rename_i he; cases h
          exact Or.inr ⟨x, List.mem_cons_self, Or.inr (Std.LawfulEqCmp.eq_of_compare he).symm, rfl⟩
        · split at h
          · rename_i he; cases h
            exact Or.inr ⟨x, List.mem_cons_self, Or.inl (Std.LawfulEqCmp.eq_of_compare he).symm,
              rfl⟩
          · exact Or.inl h
      · exact Or.inr ⟨x', List.mem_cons_of_mem _ hx', h'⟩
  unfold procTypes at h
  rcases key _ _ h with h | h
  · simp at h
  · exact h

/-- Binding each formal of `l` in turn to its entry value gives each formal's entry value, and
    leaves other names as they were. -/
private theorem fold_formals (ent : CoreIdent → SemValue) :
    ∀ (l : List (CoreIdent × LMonoTy)) (E : SemanticStore Expression) (y : CoreIdent),
      (l.foldl (fun (E : SemanticStore Expression) x =>
        fun y => if y = x.1 then some (ent x.1) else E y) E) y =
      if y ∈ l.map (·.1) then some (ent y) else E y
  | [], E, y => by simp
  | x :: l, E, y => by
    rw [List.foldl_cons, fold_formals ent l]
    by_cases h1 : y ∈ l.map (·.1)
    · simp [h1]
    · by_cases h2 : y = x.1
      · subst h2; simp [h1]
      · simp [h1, h2]

/-- One step of binding in-out parameters' `old` names. -/
private abbrev oldStep (outs : List CoreIdent) (E : SemanticStore Expression) (x : CoreIdent) :
    SemanticStore Expression :=
  if outs.contains x then
    match E x with
    | some v => fun y => if y = CoreIdent.mkOld x.name then some v else E y
    | none => E
  else E

/-- One step of binding `old` names, at a name: the `old` name of `x`, an in-out parameter
    bound in `E`, reads `x`'s value; every other name reads `E`. -/
private theorem oldStep_apply (outs : List CoreIdent) (E : SemanticStore Expression)
    (x y : CoreIdent) :
    oldStep outs E x y =
      if outs.contains x = true ∧ y = CoreIdent.mkOld x.name then (E x).or (E y) else E y := by
  unfold oldStep
  by_cases hc : outs.contains x = true
  · have hc' : x ∈ outs := by simpa using hc
    cases hE : E x with
    | none => by_cases hy : y = CoreIdent.mkOld x.name <;> simp [hc', hy]
    | some v => by_cases hy : y = CoreIdent.mkOld x.name <;> simp [hc', hy]
  · have hc' : x ∉ outs := by simpa using hc
    simp [hc']

/-- Binding `old` names leaves every name that is no `old` name of `l` unchanged. -/
private theorem fold_olds_other (outs : List CoreIdent) :
    ∀ (l : List CoreIdent) (E : SemanticStore Expression) (y : CoreIdent),
      (∀ g ∈ l, y ≠ CoreIdent.mkOld g.name) → (l.foldl (oldStep outs) E) y = E y
  | [], _, _, _ => rfl
  | x :: l, E, y, hy => by
    rw [List.foldl_cons, fold_olds_other outs l _ y (fun g hg => hy g (List.mem_cons_of_mem _ hg)),
      oldStep_apply]
    simp [hy x List.mem_cons_self]

/-- Each value the `old` names' binding gives is one the store gives already, or an in-out
    parameter's value at its `old` name, when no name of `l` is an `old` name of `l`. -/
private theorem fold_olds_lookup (outs : List CoreIdent) :
    ∀ (l : List CoreIdent), (∀ g ∈ l, ∀ g' ∈ l, g ≠ CoreIdent.mkOld g'.name) →
    ∀ (E : SemanticStore Expression) (y : CoreIdent) (w : SemValue),
      (l.foldl (oldStep outs) E) y = some w →
      E y = some w ∨ ∃ g ∈ l, outs.contains g = true ∧ y = CoreIdent.mkOld g.name ∧
        E g = some w
  | [], _, _, _, _, h => .inl h
  | x :: l, hno, E, y, w, h => by
    have hno' : ∀ g ∈ l, ∀ g' ∈ l, g ≠ CoreIdent.mkOld g'.name :=
      fun g hg g' hg' => hno g (List.mem_cons_of_mem _ hg) g' (List.mem_cons_of_mem _ hg')
    rw [List.foldl_cons] at h
    rcases fold_olds_lookup outs l hno' _ y w h with h1 | ⟨g, hg, hgo, rfl, hgE⟩
    · rw [oldStep_apply] at h1
      split at h1
      · rename_i hc
        cases hEx : E x with
        | none => simp only [hEx, Option.none_or] at h1; exact .inl h1
        | some v =>
          simp only [hEx, Option.some_or, Option.some.injEq] at h1
          subst h1
          exact .inr ⟨x, List.mem_cons_self, hc.1, hc.2, hEx⟩
      · exact .inl h1
    · refine .inr ⟨g, List.mem_cons_of_mem _ hg, hgo, rfl, ?_⟩
      rw [oldStep_apply] at hgE
      have : ¬ (g = CoreIdent.mkOld x.name) :=
        hno g (List.mem_cons_of_mem _ hg) x List.mem_cons_self
      simpa [this] using hgE

/-- After binding `old` names, an in-out parameter `g` of `l` bound in `E` has its value at its
    `old` name, when the names of `l` are distinct and none is an `old` name of `l`. -/
private theorem fold_olds_old (outs : List CoreIdent) :
    ∀ (l : List CoreIdent), l.Nodup → (∀ g ∈ l, ∀ g' ∈ l, g ≠ CoreIdent.mkOld g'.name) →
    ∀ (E : SemanticStore Expression) (g : CoreIdent) (v : SemValue), g ∈ l →
      outs.contains g = true → E g = some v →
      (l.foldl (oldStep outs) E) (CoreIdent.mkOld g.name) = some v
  | [], _, _, _, _, _, hg, _, _ => absurd hg List.not_mem_nil
  | x :: l, hnd, hno, E, g, v, hg, hgo, hgE => by
    have hno' : ∀ g ∈ l, ∀ g' ∈ l, g ≠ CoreIdent.mkOld g'.name :=
      fun g hg g' hg' => hno g (List.mem_cons_of_mem _ hg) g' (List.mem_cons_of_mem _ hg')
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hg with rfl | hgl
    · have hnot : ∀ g' ∈ l, CoreIdent.mkOld g.name ≠ CoreIdent.mkOld g'.name :=
        fun g' hg' h => (List.nodup_cons.1 hnd).1 (CoreIdent.eq_of_mkOld_eq h ▸ hg')
      rw [fold_olds_other outs l _ _ hnot, oldStep_apply]
      have hgo' : g ∈ outs := by simpa using hgo
      simp [hgo', hgE]
    · refine fold_olds_old outs l (List.nodup_cons.1 hnd).2 hno' _ g v hgl hgo ?_
      rw [oldStep_apply]
      have : ¬ (g = CoreIdent.mkOld x.name) :=
        hno g (List.mem_cons_of_mem _ hgl) x List.mem_cons_self
      simp [this, hgE]

/-- Every input is a formal. -/
private theorem input_formal {p : Procedure} {x : CoreIdent} (hx : x ∈ p.header.inputs.keys) :
    ∃ b ∈ procFormals p, b.1 = x := by
  rw [ListMap.keys_eq_map_fst] at hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
  exact ⟨b, by unfold procFormals; exact List.mem_append_left _ hb, rfl⟩

/-- The entry store in the form of its two folds. -/
private theorem procEntryStore_eq (p : Procedure) (ent : CoreIdent → SemValue) :
    procEntryStore p ent = p.header.inputs.keys.foldl (oldStep p.header.outputs.keys)
      ((procFormals p).foldl (fun (E : SemanticStore Expression) x =>
        fun y => if y = x.1 then some (ent x.1) else E y) (fun _ => none)) := rfl

/-- No input of a procedure whose formals meet `ProcFormalsOK` is an input's `old` name. -/
private theorem inputs_not_old {p : Procedure} (hwf : ProcFormalsOK p) :
    ∀ g ∈ p.header.inputs.keys, ∀ g' ∈ p.header.inputs.keys, g ≠ CoreIdent.mkOld g'.name := by
  intro g hg g' hg' h
  obtain ⟨a, ha, rfl⟩ := input_formal hg'
  obtain ⟨b, hb, rfl⟩ := input_formal hg
  exact hwf.oldFresh a ha b hb h.symm

/-- The entry store binds each formal to its entry value. -/
private theorem procEntryStore_formal {p : Procedure} {ent : CoreIdent → SemValue}
    (hwf : ProcFormalsOK p)
    {x : CoreIdent} (hx : x ∈ (procFormals p).map (·.1)) :
    procEntryStore p ent x = some (ent x) := by
  rw [procEntryStore_eq, fold_olds_other _ _ _ x ?_, fold_formals]
  · simp [hx]
  · intro g hg h
    obtain ⟨a, ha, rfl⟩ := input_formal hg
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    exact hwf.oldFresh a ha b hb h.symm

/-- The entry store binds the `old` name of each in-out parameter to the parameter's entry
    value. -/
private theorem procEntryStore_old {p : Procedure} {ent : CoreIdent → SemValue}
    (hwf : ProcFormalsOK p) {g : CoreIdent} (hg : g ∈ p.header.inputs.keys)
    (hgo : p.header.outputs.keys.contains g = true) :
    procEntryStore p ent (CoreIdent.mkOld g.name) = some (ent g) := by
  rw [procEntryStore_eq]
  refine fold_olds_old _ _ hwf.inputsNodup (inputs_not_old hwf) _ g _ hg hgo ?_
  obtain ⟨a, ha, rfl⟩ := input_formal hg
  rw [fold_formals]
  simp [List.mem_map_of_mem ha]

/-- Each value the entry store binds is a formal's entry value at the formal, or an in-out
    parameter's entry value at its `old` name. -/
private theorem procEntryStore_lookup' {p : Procedure} {ent : CoreIdent → SemValue}
    (hwf : ProcFormalsOK p)
    {y : CoreIdent} {w : SemValue} (h : procEntryStore p ent y = some w) :
    (y ∈ (procFormals p).map (·.1) ∧ w = ent y) ∨
      ∃ g ∈ p.header.inputs.keys, p.header.outputs.keys.contains g = true ∧
        y = CoreIdent.mkOld g.name ∧ w = ent g := by
  rw [procEntryStore_eq] at h
  rcases fold_olds_lookup _ _ (inputs_not_old hwf) _ y w h with h1 | ⟨g, hg, hgo, rfl, hgE⟩
  · rw [fold_formals] at h1
    split at h1
    · exact .inl ⟨‹_›, (Option.some.inj h1).symm⟩
    · cases h1
  · rw [fold_formals] at hgE
    split at hgE
    · exact .inr ⟨g, hg, hgo, rfl, (Option.some.inj hgE).symm⟩
    · cases hgE

/-- The declared types a run of `p` starts with (`procTypes`) are the sorts of the entry store's
    values (`TypesOK`), for entry values of the formals' types (`EntryValuesOK`) of a procedure
    whose formals meet `ProcFormalsOK`. -/
private theorem procStart_typesOK {p : Procedure} {ent : CoreIdent → SemValue} {n : Nat}
    {M : ModeledFactory CoreLParams} (hwf : ProcFormalsOK p) (hent : EntryValuesOK M p ent) :
    TypesOK { next := n, types := procTypes p } (procEntryStore p ent) := by
  intro y ty w h1 h2
  obtain ⟨a, ha, hya, rfl⟩ := mem_formals_of_procTypes_getElem? h1
  obtain ⟨b, hb, hyb, rfl⟩ : ∃ x ∈ procFormals p, (y = x.1 ∨ y = CoreIdent.mkOld x.1.name) ∧
      w = ent x.1 := by
    rcases procEntryStore_lookup' hwf h2 with ⟨hx, rfl⟩ | ⟨g, hg, -, rfl, rfl⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      exact ⟨b, hb, .inl rfl, rfl⟩
    · obtain ⟨b, hb, rfl⟩ := input_formal hg
      exact ⟨b, hb, .inr rfl, rfl⟩
  have hab : a.1 = b.1 := by
    rcases hya with rfl | rfl <;> rcases hyb with h | h
    · exact h
    · exact absurd h.symm (hwf.oldFresh b hb a ha)
    · exact absurd h (hwf.oldFresh a ha b hb)
    · exact CoreIdent.eq_of_mkOld_eq h
  rw [List.eq_of_mem_of_nodup_fst hwf.formalsNodup ha hb hab]
  exact (hent b hb).2

/-- The start store of a run of `p` (`procStartStore`, under the configuration the run picks,
    `procCfg`) is tracked (`StoreOK`) at the start's counter under the start model
    (`procStartV`) for entry values of `M` of the formals' types, the model is below the counter,
    and the store stands for the entry store (`procEntryStore`). -/
theorem procStart_storeOK {cfg : ExploreCfg} {M : ModeledFactory CoreLParams}
    {p : Procedure} {extraNames : List String} {tag : String} {free : Bool}
    (hfree : ProcNamesFree free p) {ent : CoreIdent → SemValue}
    (hent : EntryValuesOK M p ent) :
    StoreOK M (procCfg cfg p extraNames tag free).pre
        (procStartStore (procCfg cfg p extraNames tag free) p).2
        (procStartV (procCfg cfg p extraNames tag free).pre p ent)
        (@IStore.get _ (symLang (procCfg cfg p extraNames tag free)) _
          (procStartStore (procCfg cfg p extraNames tag free) p).1) ∧
      VBelow M (procCfg cfg p extraNames tag free).pre
        (procStartStore (procCfg cfg p extraNames tag free) p).2
        (procStartV (procCfg cfg p extraNames tag free).pre p ent) ∧
      absStoreV M (procStartV (procCfg cfg p extraNames tag free).pre p ent)
          (@IStore.get _ (symLang (procCfg cfg p extraNames tag free)) _
            (procStartStore (procCfg cfg p extraNames tag free) p).1) =
        procEntryStore p ent := by
  letI := symLang (procCfg cfg p extraNames tag free)
  obtain ⟨-, h1, h2, h3⟩ := formals_tracks (cfg := procCfg cfg p extraNames tag free) (M := M)
    (ent := ent) (procFormals p) (IStore.ofStore (fun _ => none)) (fun _ => none) 0
    (formals_not_sym hfree).1 hent (by rw [IStore.get_ofStore]; exact storeOK_empty M _)
    (fun _ _ h => by simp at h)
  obtain ⟨h4, h5⟩ := olds_tracks (cfg := procCfg cfg p extraNames tag free) (M := M)
    p.header.outputs.keys p.header.inputs.keys _ (formals_not_sym hfree).2 h1
  rw [h3, IStore.get_ofStore] at h5
  exact ⟨h4, h2, h5⟩

end -- public section

end Core.SymExec
