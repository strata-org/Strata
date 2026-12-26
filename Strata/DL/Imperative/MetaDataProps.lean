/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.MetaData
import all Strata.DL.Imperative.MetaData
public import Strata.Util.ListUtilsProps
import Strata.Util.StateMProps

/-! # Properties of metadata

- `MetaData.mapExprs_empty`: mapping the expressions of the empty metadata gives the empty
  metadata.
- `MetaData.mapExprs_id`: mapping the expressions of metadata by the identity changes nothing.
- `MetaData.exprs_mapExprs`: the expressions of mapped metadata are the mapped expressions.
- `MetaData.loopInvariantValues_mapExprs`: so are its loop-invariant values.
- `MetaData.mem_exprs_of_loopInvariant`: a loop invariant is one of the expressions.
- `MetaData.mem_exprs_iff`: the expressions are the values of the expression elements.
- `MetaData.Rel.exists_of_loopInvariant`, `MetaData.Rel.exists_of_loopInvariant_right`: a loop
  invariant of either of two related metadata arrays has a related one in the other.
- `MetaData.mapExprs_mapExprs_of`: a second expression map absorbs a first one that it does not
  distinguish from the identity.
- `MetaData.mapExprs_eq_of_rel`: related metadata arrays agree after mapping their expressions
  by a function that identifies `G`-related expressions.
- `MetaData.Rel.mapExprs_right`: mapping the expressions of the second array by a function that
  keeps `G`-related expressions related preserves the relation.
- `MetaData.mapExprsM_run`: a stateful expression map that maps each expression as a pure map
  does, whatever the state, maps metadata as `MetaData.mapExprs` does.
- `MetaData.pushElem_eq_append`: pushing an entry onto metadata appends it.
-/

namespace Imperative

public section

/-- `mapExprs` of the empty metadata is the empty metadata. -/
theorem MetaData.mapExprs_empty {P : PureExpr} (g : P.Expr → P.Expr) :
    (MetaData.empty : MetaData P).mapExprs g = MetaData.empty := by
  first
  | rfl
  | simp [MetaData.mapExprs, MetaData.mapExprsM, MetaData.empty]

/-- `mapExprs` with the identity is the identity. -/
theorem MetaData.mapExprs_id {P : PureExpr} (md : MetaData P) : md.mapExprs id = md := by
  rcases md with ⟨l⟩
  simp only [MetaData.mapExprs, MetaData.mapExprsM]
  simp only [id_eq, bind_pure_comp, map_pure, List.mapM_toArray, Id.run_map, List.idRun_mapM,
    Array.mk.injEq]
  refine (List.map_congr_left fun x _ => ?_).trans (List.map_id l)
  rcases x with ⟨fld, value⟩
  cases value <;> rfl

/-- The expressions of `md.mapExprs h` are those of `md`, mapped by `h`. -/
theorem MetaData.exprs_mapExprs {P : PureExpr} (h : P.Expr → P.Expr) (md : MetaData P) :
    (md.mapExprs h).exprs = md.exprs.map h := by
  rcases md with ⟨l⟩
  simp only [MetaData.mapExprs, MetaData.mapExprsM, MetaData.exprs]
  simp only [bind_pure_comp, map_pure, List.mapM_toArray, Id.run_map, List.idRun_mapM]
  induction l with
  | nil => rfl
  | cons e l ih =>
    rcases e with ⟨fld, value⟩
    cases value <;> simp_all

/-- Mapping the expressions of metadata by `f` and then `g` is mapping by `g` when `g` cannot tell
    `f e` from `e`. -/
theorem MetaData.mapExprs_mapExprs_of {P : PureExpr} (f g : P.Expr → P.Expr)
    (hgf : ∀ e, g (f e) = g e) (md : MetaData P) :
    (md.mapExprs f).mapExprs g = md.mapExprs g := by
  rcases md with ⟨l⟩
  simp only [MetaData.mapExprs, MetaData.mapExprsM, bind_pure_comp, map_pure,
    List.mapM_toArray, Id.run_map, List.idRun_mapM, Array.mk.injEq, List.map_map]
  refine List.map_congr_left fun e _ => ?_
  rcases e with ⟨fld, v⟩
  cases v <;> simp only [Function.comp_apply, Id.run_pure, hgf]

/-- Related metadata values are equal when the first is not an expression. -/
theorem MetaDataElem.Value.Rel.eq_of_ne_expr {P : PureExpr} {G : P.Expr → P.Expr → Prop}
    {v v' : MetaDataElem.Value P} (h : ∀ e, v ≠ .expr e) (hval : MetaDataElem.Value.Rel G v v') :
    v = v' := by
  cases v with
  | expr e => exact absurd rfl (h e)
  | _ => exact hval

/-- Related metadata values are equal when the second is not an expression. -/
theorem MetaDataElem.Value.Rel.eq_of_ne_expr_right {P : PureExpr} {G : P.Expr → P.Expr → Prop}
    {v v' : MetaDataElem.Value P} (h : ∀ e, v' ≠ .expr e) (hval : MetaDataElem.Value.Rel G v v') :
    v = v' := by
  cases v with
  | expr e =>
    cases v' with
    | expr e' => exact absurd rfl (h e')
    | _ => exact hval
  | _ => exact hval

/-- A value that is not an expression is related to itself. -/
theorem MetaDataElem.Value.Rel.refl_of_ne_expr {P : PureExpr} {G : P.Expr → P.Expr → Prop}
    {v : MetaDataElem.Value P} (h : ∀ e, v ≠ .expr e) : MetaDataElem.Value.Rel G v v := by
  cases v with
  | expr e => exact absurd rfl (h e)
  | _ => rfl

/-- Mapping the expressions of two related metadata arrays by a function that identifies
    `G`-related expressions gives equal arrays. -/
theorem MetaData.mapExprs_eq_of_rel {P : PureExpr} {G : P.Expr → P.Expr → Prop}
    {md md' : MetaData P} (fe : P.Expr → P.Expr)
    (hG : ∀ p q, G p q → fe q = fe p) (h : MetaData.Rel G md md') :
    md'.mapExprs fe = md.mapExprs fe := by
  rcases md with ⟨l⟩
  rcases md' with ⟨l'⟩
  unfold MetaData.Rel at h
  simp only [MetaData.mapExprs, MetaData.mapExprsM, bind_pure_comp, map_pure,
    List.mapM_toArray, Id.run_map, List.idRun_mapM, Array.mk.injEq]
  refine (List.Rel₂.map_eq ?_ h).symm
  intro e e' hee
  obtain ⟨hfld, hval⟩ := hee
  rcases e with ⟨f, v⟩
  rcases e' with ⟨f', v'⟩
  simp only at hfld hval
  subst hfld
  by_cases hex : ∃ x, v = .expr x
  · obtain ⟨x, hx⟩ := hex
    subst hx
    cases v' with
    | expr x' =>
      simp only [MetaDataElem.Value.Rel] at hval
      simp only [hG x x' hval]
    | msg m => cases hval
    | switch b => cases hval
    | provenance p => cases hval
    | generatedBy g => cases hval
  · have hne : ∀ e, v ≠ .expr e := fun e he => hex ⟨e, he⟩
    have heq : v = v' := MetaDataElem.Value.Rel.eq_of_ne_expr hne hval
    subst heq
    cases v with
    | expr x => exact absurd ⟨x, rfl⟩ hex
    | msg m => rfl
    | switch b => rfl
    | provenance p => rfl
    | generatedBy g => rfl

/-- Mapping the expressions of the second of two related metadata arrays by a function that keeps
    `G`-related expressions related preserves the relation. -/
theorem MetaData.Rel.mapExprs_right {P : PureExpr} {G : P.Expr → P.Expr → Prop}
    {md md' : MetaData P} (g : P.Expr → P.Expr) (hg : ∀ p q, G p q → G p (g q))
    (h : MetaData.Rel G md md') : MetaData.Rel G md (md'.mapExprs g) := by
  rcases md with ⟨l⟩
  rcases md' with ⟨l'⟩
  unfold MetaData.Rel at h ⊢
  simp only [MetaData.mapExprs, MetaData.mapExprsM, bind_pure_comp, map_pure,
    List.mapM_toArray, Id.run_map, List.idRun_mapM, List.toList_toArray] at h ⊢
  refine List.Rel₂.map_right _ ?_ h
  intro e e' hee
  obtain ⟨hfld, hval⟩ := hee
  rcases e' with ⟨f', v'⟩
  rcases e with ⟨f, v⟩
  simp only at hfld hval
  subst hfld
  by_cases hex : ∃ x', v' = .expr x'
  · obtain ⟨x', hx'⟩ := hex
    subst hx'
    cases v with
    | expr x =>
      simp only [MetaDataElem.Value.Rel] at hval ⊢
      exact ⟨rfl, hg _ _ hval⟩
    | msg m => cases hval
    | switch b => cases hval
    | provenance p => cases hval
    | generatedBy g => cases hval
  · have hne : ∀ e, v' ≠ .expr e := fun e he => hex ⟨e, he⟩
    have heq : v = v' := MetaDataElem.Value.Rel.eq_of_ne_expr_right hne hval
    subst heq
    cases v with
    | expr x => exact absurd ⟨x, rfl⟩ hex
    | msg m => exact ⟨rfl, rfl⟩
    | switch b => exact ⟨rfl, rfl⟩
    | provenance p => exact ⟨rfl, rfl⟩
    | generatedBy g => exact ⟨rfl, rfl⟩

/-- The loop-invariant values of `md.mapExprs g` are those of `md`, with each expression mapped by
    `g`. -/
theorem MetaData.loopInvariantValues_mapExprs {P : PureExpr} (g : P.Expr → P.Expr)
    (md : MetaData P) :
    (md.mapExprs g).loopInvariantValues = md.loopInvariantValues.map fun v => match v with
      | .expr x => .expr (g x)
      | v => v := by
  rcases md with ⟨l⟩
  simp only [MetaData.mapExprs, MetaData.mapExprsM, MetaData.loopInvariantValues]
  simp only [bind_pure_comp, map_pure, List.mapM_toArray, Id.run_map, List.idRun_mapM]
  induction l with
  | nil => rfl
  | cons e l ih =>
    rcases e with ⟨fld, value⟩
    cases value <;> cases h : (fld == MetaDataElem.Field.label MetaData.loopInvariantKey) <;>
      simp_all

/-- An expression among the loop-invariant values of `md` is related, by the `G` of a
    `MetaData.Rel G md md'`, to an expression of `md'`. -/
theorem MetaData.Rel.exists_of_loopInvariant {P : PureExpr} {G : P.Expr → P.Expr → Prop}
    {md md' : MetaData P} (h : MetaData.Rel G md md') {e : P.Expr}
    (he : MetaDataElem.Value.expr e ∈ md.loopInvariantValues) : ∃ e', G e e' := by
  simp only [MetaData.loopInvariantValues, List.mem_filterMap] at he
  obtain ⟨⟨fld, value⟩, hmem, hv⟩ := he
  obtain ⟨⟨fld', value'⟩, -, -, hrel⟩ := h.exists_of_mem_left hmem
  have hval : value = .expr e := by
    split at hv
    · exact Option.some.inj hv
    · cases hv
  subst hval
  cases value' with
  | expr e' => exact ⟨e', hrel⟩
  | _ => cases hrel

/-- An expression of `md` is the value of one of its elements. -/
theorem MetaData.mem_exprs_iff {P : PureExpr} {md : MetaData P} {e : P.Expr} :
    e ∈ md.exprs ↔ ∃ y ∈ md.toList, y.value = .expr e := by
  simp only [MetaData.exprs, List.mem_filterMap]
  refine exists_congr fun y => and_congr_right fun _ => ?_
  cases y.value <;> simp

/-- A loop-invariant expression of `md` is one of its expressions. -/
theorem MetaData.mem_exprs_of_loopInvariant {P : PureExpr} {md : MetaData P} {e : P.Expr}
    (he : MetaDataElem.Value.expr e ∈ md.loopInvariantValues) : e ∈ md.exprs := by
  simp only [MetaData.loopInvariantValues, MetaData.exprs, List.mem_filterMap] at he ⊢
  obtain ⟨y, hy, hv⟩ := he
  refine ⟨y, hy, ?_⟩
  split at hv
  · rw [Option.some.inj hv]
  · cases hv

/-- Under `MetaData.Rel G md md'`, each loop-invariant expression of `md'` is related by `G` to
    one of `md`. -/
theorem MetaData.Rel.exists_of_loopInvariant_right {P : PureExpr} {G : P.Expr → P.Expr → Prop}
    {md md' : MetaData P} (h : MetaData.Rel G md md') {e' : P.Expr}
    (he : MetaDataElem.Value.expr e' ∈ md'.loopInvariantValues) :
    ∃ e, MetaDataElem.Value.expr e ∈ md.loopInvariantValues ∧ G e e' := by
  simp only [MetaData.loopInvariantValues, List.mem_filterMap] at he ⊢
  obtain ⟨⟨fld', value'⟩, hmem, hv⟩ := he
  obtain ⟨⟨fld, value⟩, hmem0, hfld, hrel⟩ := h.exists_of_mem_right hmem
  simp only at hfld hrel hv
  subst hfld
  split at hv
  · rename_i hk
    cases Option.some.inj hv
    cases value with
    | expr e => exact ⟨e, ⟨⟨fld, .expr e⟩, hmem0, by simp [hk]⟩, hrel⟩
    | _ => cases hrel
  · cases hv

/-- A metadata array whose expressions `h` maps to `k` of them, whatever the state, is mapped by
    `MetaData.mapExprsM h` to `MetaData.mapExprs k`. -/
theorem MetaData.mapExprsM_run {P : PureExpr} {σ : Type} {h : P.Expr → StateM σ P.Expr}
    {k : P.Expr → P.Expr} (hk : ∀ e s, ∃ s', (h e).run s = (k e, s')) (md : MetaData P)
    (s : σ) : ∃ s', (md.mapExprsM h).run s = (md.mapExprs k, s') := by
  rcases md with ⟨l⟩
  let f : MetaDataElem P → MetaDataElem P := fun x => match x.value with
    | .expr y => { x with value := .expr (k y) }
    | _ => x
  obtain ⟨s', hs'⟩ := mapM_run_fst (fun (x : MetaDataElem P) => match x.value with
      | .expr y => do pure { x with value := .expr (← h y) }
      | _ => pure x) f l (fun x _ s => by
        rcases x with ⟨fld, v⟩
        cases v with
        | expr y =>
          obtain ⟨s1, h1⟩ := hk y s
          simp only [StateT.run] at h1
          exact ⟨s1, by simp only [StateT.run, bind, StateT.bind, h1, pure, StateT.pure, f]⟩
        | _ => exact ⟨s, rfl⟩) s
  have hmap : MetaData.mapExprs k (⟨l⟩ : MetaData P) = ⟨l.map f⟩ := by
    simp only [MetaData.mapExprs, MetaData.mapExprsM, List.mapM_toArray, bind_pure_comp,
      map_pure, Id.run_map, List.idRun_mapM, Array.mk.injEq]
    refine List.map_congr_left fun x _ => ?_
    rcases x with ⟨fld, v⟩
    cases v <;> rfl
  refine ⟨s', ?_⟩
  rw [hmap]
  simp only [MetaData.mapExprsM, List.mapM_toArray, StateT.run_map]
  erw [hs']
  rfl
/-- Pushing an entry onto metadata appends it. -/
theorem MetaData.pushElem_eq_append {P : PureExpr} (md : MetaData P) (fld : MetaDataElem.Field P)
    (v : MetaDataElem.Value P) : md.pushElem fld v = md ++ #[{ fld, value := v }] := by
  simp [MetaData.pushElem]

end -- public section

end Imperative
