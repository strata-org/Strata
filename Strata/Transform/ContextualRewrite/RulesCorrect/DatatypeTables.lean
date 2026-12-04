/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.ContextualRewrite.Spec
import all Strata.Transform.ContextualRewrite.RulesCorrect.Datatypes
import all Strata.Transform.ContextualRewrite.Engine
import all Strata.Transform.ContextualRewrite.Rules
import all Strata.DL.Lambda.Denote.Assumptions
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenoteTySubst
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import all Strata.DL.Lambda.LTyUnifyProps
import all Strata.DL.Lambda.LTyProps
import all Strata.Util.ListMapProps
import all Strata.DL.Lambda.FactoryProps
import all Strata.Languages.Core.Factory
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.TypeFactory
import all Strata.DL.Lambda.TypeFactoryProps
import all Strata.DL.Lambda.TypeFactoryWFProps
import all Strata.DL.Lambda.DatatypeFactoryWFProps
import all Strata.DL.Lambda.Denote.LExprDenoteConstrs
import Strata.Transform.ContextualRewrite.RulesCorrect.Connectives
import Strata.DL.Lambda.TypeFactoryTesterProps
import Strata.DL.Lambda.TypeFactoryElimProps

/-! # The datatype theory's model condition holds for a function table

What is proved:

* `DatatypeEnv.ofFactory_model`: the model condition of the datatype theory
  (`DatatypeEnv.Model`) holds in every model of the function table
  (`Factory.InterpConsistent`, `ConstrInterpConsistent`) with inhabited sorts, whose datatype
  functions are the generated ones (`DatatypeFuncs`). The theory's tables record only
  functions of the table found by name in the datatypes (`ofFactory_spec`); a selector applied
  to an application of its constructor gives the field by the selector's evaluator and
  `Factory.InterpConsistent`, read at the constructor applied to free variables, which
  denotes every application of it.
* `testerModeled_of_generated`: each tester the theory recognizes means what it says. It is
  a generated tester under its own name, which, at each constructor of its datatype, is
  whether the constructor is the tester's (`genBlockFactory_tester_interp`, for every block,
  recursive fields included); constructor inversion gives the siblings. -/

namespace Core.ContextualRewrite

open Lambda Imperative

public section

/-! ## The tester and selector tables -/

section Tables

/-- Record `v` at `k`, or mark `k` as given twice. -/
private def insOnce {β : Type} (m : Std.HashMap String (Option β)) (k : String) (v : β) :
    Std.HashMap String (Option β) :=
  m.insert k (if m.contains k then none else some v)

/-- The values the events `evs` give the key `k`. -/
private def occ {β : Type} (evs : List (String × β)) (k : String) : List β :=
  (evs.filter (·.1 == k)).map (·.2)

/-- The map `m` records the events `evs`, each key given once: a key not in `m` has no event,
    and a key with a value has exactly one event, with that value. -/
private def OnceInv {β : Type} (m : Std.HashMap String (Option β)) (evs : List (String × β)) :
    Prop :=
  ∀ k, (m.contains k = false → occ evs k = []) ∧ ∀ v, m.get? k = some (some v) → occ evs k = [v]

/-- The empty map records no event. -/
private theorem onceInv_empty {β : Type} : OnceInv (∅ : Std.HashMap String (Option β)) [] := by
  intro k; simp [occ]

/-- Recording `v` at `k` with `insOnce` records one more event, `(k, v)`. -/
private theorem onceInv_ins {β : Type} {m : Std.HashMap String (Option β)}
    {evs : List (String × β)} (h : OnceInv m evs) (k : String) (v : β) :
    OnceInv (insOnce m k v) (evs ++ [(k, v)]) := by
  intro k'
  by_cases hk : k = k'
  · subst hk
    refine ⟨fun hc => by simp [insOnce, Std.HashMap.contains_insert] at hc, fun v' hv => ?_⟩
    simp only [insOnce, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, beq_self_eq_true,
      ↓reduceIte, Option.some.injEq] at hv
    split at hv
    · cases hv
    · rename_i hc
      cases hv
      have hkey := (h k).1 (by simpa using hc)
      simp only [occ, List.map_eq_nil_iff, List.filter_eq_nil_iff, beq_iff_eq, Prod.forall,
        List.filter_append, BEq.rfl, List.filter_cons_of_pos, List.filter_nil, List.map_append,
        List.map_cons, List.map_nil, List.append_left_eq_self] at hkey ⊢
      exact hkey
  · have hne : (k == k') = false := by simpa using hk
    have hocc : occ (evs ++ [(k, v)]) k' = occ evs k' := by
      simp [occ, List.filter_append, hne]
    rw [hocc]
    refine ⟨fun hc => (h k').1 ?_, fun v' hv => (h k').2 v' ?_⟩
    · simpa [insOnce, Std.HashMap.contains_insert, hne] using hc
    · simpa [insOnce, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, hne] using hv

/-- The entries of a map with values `some v` that a fold keeping them collects. -/
private theorem keep_get {β : Type} (g : Std.HashMap String β → String → Option β →
      Std.HashMap String β)
    (hs : ∀ acc k v, g acc k (some v) = acc.insert k v) (hn : ∀ acc k, g acc k none = acc)
    {m : Std.HashMap String (Option β)} {k : String} {v : β}
    (h : (m.fold (init := ({} : Std.HashMap String β)) g).get? k = some v) :
    m.get? k = some (some v) := by
  rw [Std.HashMap.fold_eq_foldl_toList] at h
  have key : ∀ (l : List (String × Option β)) (acc : Std.HashMap String β),
      (l.foldl (fun a b => g a b.1 b.2) acc).get? k = some v →
        acc.get? k = some v ∨ (k, some v) ∈ l := by
    intro l
    induction l with
    | nil => intro acc h; exact .inl h
    | cons x l ih =>
      intro acc h
      rcases ih _ h with h | h
      · obtain ⟨k', ov⟩ := x
        cases ov with
        | none => dsimp only at h; rw [hn] at h; exact .inl h
        | some w =>
          dsimp only at h; rw [hs] at h
          simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at h
          split at h
          · rename_i hk
            cases h
            exact .inr (by simp_all)
          · exact .inl (by simpa [Std.HashMap.get?_eq_getElem?] using h)
      · exact .inr (List.mem_cons_of_mem _ h)
  rcases key _ _ h with h | h
  · simp [Std.HashMap.get?_eq_getElem?] at h
  · rw [Std.HashMap.get?_eq_getElem?]
    exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mp h

end Tables

/-- The testers of the constructors of `d` other than `c`. -/
private def sibsOf (d : LDatatype Unit) (c : LConstr Unit) : List String :=
  (d.constrs.filter (·.name.name != c.name.name)).map (·.testerName)

/-- The selector table's step at a field of the constructor `c` of `d`, with its index. -/
private def selStep (d : LDatatype Unit) (c : LConstr Unit)
    (b : Std.HashMap String (Option (String × Nat)) × Nat) (a : CoreIdent × LMonoTy) :
    Std.HashMap String (Option (String × Nat)) × Nat :=
  (insOnce b.1 (destructorFuncName d a.1) (c.name.name, b.2), b.2 + 1)

/-- The tables' step at the constructor `c` of `d`. -/
private def ctorStep (d : LDatatype Unit)
    (b : Std.HashMap String (Option (String × List String)) ×
      Std.HashMap String (Option (String × Nat))) (c : LConstr Unit) :
    Std.HashMap String (Option (String × List String)) ×
      Std.HashMap String (Option (String × Nat)) :=
  (insOnce b.1 c.testerName (c.name.name, sibsOf d c),
    (c.args.foldl (fun b a => selStep d c b a) (b.2, 0)).1)

/-- The tables before dropping the names given twice. -/
private def tablesRaw (dts : List (LDatatype Unit)) :
    Std.HashMap String (Option (String × List String)) ×
      Std.HashMap String (Option (String × Nat)) :=
  dts.foldl (fun b d => ((d.constrs.foldl (fun b c => ctorStep d b c) (b.1, b.2)).1,
    (d.constrs.foldl (fun b c => ctorStep d b c) (b.1, b.2)).2)) (∅, ∅)

/-- The tables are those before dropping the names given twice, folded by functions that keep
    the names given once and drop the others. -/
private theorem datatypeTables_eq (dts : List (LDatatype Unit)) :
    ∃ (g₁ : Std.HashMap String (String × List String) → String → Option (String × List String) →
        Std.HashMap String (String × List String))
      (g₂ : Std.HashMap String (String × Nat) → String → Option (String × Nat) →
        Std.HashMap String (String × Nat)),
      ((∀ acc k v, g₁ acc k (some v) = acc.insert k v) ∧ ∀ acc k, g₁ acc k none = acc) ∧
      ((∀ acc k v, g₂ acc k (some v) = acc.insert k v) ∧ ∀ acc k, g₂ acc k none = acc) ∧
      datatypeTables dts =
        ((tablesRaw dts).1.fold (init := {}) g₁, (tablesRaw dts).2.fold (init := {}) g₂) := by
  refine ⟨?g1, ?g2, ?h1, ?h2, ?heq⟩
  case heq =>
    simp only [datatypeTables, List.forIn_pure_yield_eq_foldl, bind_pure_comp,
      map_pure, Id.run_pure, tablesRaw, ctorStep, selStep, insOnce, sibsOf]
    exact rfl
  case h1 => exact ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
  case h2 => exact ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- The entries the tester table is built from. -/
private def testerEvents (dts : List (LDatatype Unit)) : List (String × (String × List String)) :=
  dts.flatMap fun d => d.constrs.map fun c => (c.testerName, (c.name.name, sibsOf d c))

/-- The entries the selector table of the constructor `c` of `d` is built from. -/
private def selEvents (d : LDatatype Unit) (c : LConstr Unit) (j : Nat) :
    List (String × (String × Nat)) :=
  (c.args.zipIdx j).map fun p => (destructorFuncName d p.1.1, (c.name.name, p.2))

/-- The entries the selector table is built from. -/
private def selectorEvents (dts : List (LDatatype Unit)) : List (String × (String × Nat)) :=
  dts.flatMap fun d => d.constrs.flatMap fun c => selEvents d c 0

/-- The selector step over the fields of a constructor records one event for each field, with
    its index. -/
private theorem selFold_inv (d : LDatatype Unit) (c : LConstr Unit) :
    ∀ (args : List (CoreIdent × LMonoTy)) (S : Std.HashMap String (Option (String × Nat)))
      (evs : List (String × (String × Nat))) (j : Nat), OnceInv S evs →
      OnceInv (args.foldl (fun b a => selStep d c b a) (S, j)).1
        (evs ++ (args.zipIdx j).map fun p => (destructorFuncName d p.1.1, (c.name.name, p.2)))
  | [], S, evs, j, h => by simpa using h
  | a :: args, S, evs, j, h => by
    rw [List.foldl_cons, List.zipIdx_cons, List.map_cons, ← List.singleton_append,
      ← List.append_assoc]
    exact selFold_inv d c args _ _ _ (onceInv_ins h _ _)

/-- The tables' step over the constructors of a datatype records one tester event for each
    constructor, and the selector events of its fields. -/
private theorem ctorFold_inv (d : LDatatype Unit) :
    ∀ (cs : List (LConstr Unit)) (T : Std.HashMap String (Option (String × List String)))
      (S : Std.HashMap String (Option (String × Nat))) (evT evS), OnceInv T evT → OnceInv S evS →
      OnceInv (cs.foldl (fun b c => ctorStep d b c) (T, S)).1
          (evT ++ cs.map fun c => (c.testerName, (c.name.name, sibsOf d c))) ∧
        OnceInv (cs.foldl (fun b c => ctorStep d b c) (T, S)).2
          (evS ++ cs.flatMap fun c => selEvents d c 0)
  | [], T, S, evT, evS, hT, hS => by simpa using ⟨hT, hS⟩
  | c :: cs, T, S, evT, evS, hT, hS => by
    rw [List.foldl_cons, List.map_cons, List.flatMap_cons, ← List.singleton_append,
      ← List.append_assoc, ← List.append_assoc]
    exact ctorFold_inv d cs _ _ _ _ (onceInv_ins hT _ _) (selFold_inv d c c.args S evS 0 hS)

/-- The raw tables record the tester and selector events of the datatypes. -/
private theorem tablesRaw_inv (dts : List (LDatatype Unit)) :
    OnceInv (tablesRaw dts).1 (testerEvents dts) ∧ OnceInv (tablesRaw dts).2 (selectorEvents dts) := by
  suffices h : ∀ (dts : List (LDatatype Unit)) T S evT evS, OnceInv T evT → OnceInv S evS →
      OnceInv (dts.foldl (fun b d => ((d.constrs.foldl (fun b c => ctorStep d b c) (b.1, b.2)).1,
        (d.constrs.foldl (fun b c => ctorStep d b c) (b.1, b.2)).2)) (T, S)).1
          (evT ++ testerEvents dts) ∧
      OnceInv (dts.foldl (fun b d => ((d.constrs.foldl (fun b c => ctorStep d b c) (b.1, b.2)).1,
        (d.constrs.foldl (fun b c => ctorStep d b c) (b.1, b.2)).2)) (T, S)).2
          (evS ++ selectorEvents dts) by
    have hall := h dts ∅ ∅ [] [] onceInv_empty onceInv_empty
    simp only [List.nil_append] at hall
    exact hall
  intro dts
  induction dts with
  | nil => intro T S evT evS hT hS; simpa [testerEvents, selectorEvents] using ⟨hT, hS⟩
  | cons d dts ih =>
    intro T S evT evS hT hS
    obtain ⟨h1, h2⟩ := ctorFold_inv d d.constrs T S evT evS hT hS
    have hih := ih _ _ _ _ h1 h2
    simp only [testerEvents, selectorEvents, List.flatMap_cons, List.append_assoc] at hih ⊢
    exact hih

/-- An entry of the tester table: the tester of a constructor, each constructor with that
    tester name being that constructor, with those siblings. -/
private theorem testerTable_get {dts : List (LDatatype Unit)} {k : String}
    {v : String × List String} (h : (datatypeTables dts).1.get? k = some v) :
    (∃ d ∈ dts, ∃ c ∈ d.constrs, c.testerName = k) ∧
    ∀ d ∈ dts, ∀ c ∈ d.constrs, c.testerName = k → v = (c.name.name, sibsOf d c) := by
  obtain ⟨g₁, g₂, ⟨hs, hn⟩, -, heq⟩ := datatypeTables_eq dts
  rw [heq] at h
  have hocc := ((tablesRaw_inv dts).1 k).2 v (keep_get g₁ hs hn h)
  have hmem : ∀ w, (k, w) ∈ testerEvents dts → w = v := by
    intro w hw
    have hocc_w : w ∈ occ (testerEvents dts) k := by
      simp only [occ, List.mem_map, List.mem_filter, beq_iff_eq]
      exact ⟨(k, w), ⟨hw, rfl⟩, rfl⟩
    rw [hocc] at hocc_w; simpa using hocc_w
  refine ⟨?_, fun d hd c hc hk => (hmem _ ?_).symm⟩
  · have hocc_v : v ∈ occ (testerEvents dts) k := by rw [hocc]; simp
    simp only [occ, List.mem_map, List.mem_filter, beq_iff_eq] at hocc_v
    obtain ⟨⟨k', w⟩, ⟨hw, rfl⟩, rfl⟩ := hocc_v
    simp only [testerEvents, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hw
    obtain ⟨d, hd, c, hc, hk, -⟩ := hw
    exact ⟨d, hd, c, hc, hk⟩
  · simp only [testerEvents, List.mem_flatMap, List.mem_map]
    exact ⟨d, hd, c, hc, by rw [hk]⟩

/-- An entry of the selector table: the selector of a field of a constructor. -/
private theorem selectorTable_get {dts : List (LDatatype Unit)} {k : String} {ctor : String}
    {idx : Nat} (h : (datatypeTables dts).2.get? k = some (ctor, idx)) :
    ∃ d ∈ dts, ∃ c ∈ d.constrs, ∃ a, c.args[idx]? = some a ∧
      k = destructorFuncName d a.1 ∧ ctor = c.name.name := by
  obtain ⟨g₁, g₂, -, ⟨hs, hn⟩, heq⟩ := datatypeTables_eq dts
  rw [heq] at h
  have hocc := ((tablesRaw_inv dts).2 k).2 _ (keep_get g₂ hs hn h)
  have hsel : (ctor, idx) ∈ occ (selectorEvents dts) k := by rw [hocc]; simp
  simp only [occ, List.mem_map, List.mem_filter, beq_iff_eq] at hsel
  obtain ⟨⟨k', w⟩, ⟨hw, rfl⟩, rfl⟩ := hsel
  simp only [selectorEvents, selEvents, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hw
  obtain ⟨d, hd, c, hc, ⟨a, i⟩, hai, hk, hctor, hi⟩ := hw
  rw [List.mem_zipIdx_iff_getElem?] at hai
  simp only at hai
  subst hi
  exact ⟨d, hd, c, hc, a, hai, hk.symm, hctor.symm⟩

/-! ## The datatype operators of a function table -/

section OfFactory

/-- A property every step of a fold over an array keeps holds at the end. -/
private theorem foldl_inv {α β : Type} (P : β → Prop) (step : β → α → β) (arr : Array α)
    (init : β) (h0 : P init) (hs : ∀ b a, a ∈ arr → P b → P (step b a)) :
    P (arr.foldl step init) := by
  rw [← Array.foldl_toList]
  exact foldl_invariant P h0 fun b a ha => hs b a (Array.mem_toList_iff.mp ha)

/-- The entries of a map built by inserting, for each function of a table that `cond`
    accepts, its signature at its name. -/
private theorem sigs_get {F : Lambda.Factory CoreLParams} (cond : LFunc CoreLParams → Bool)
    {s : String} {σ : LMonoTy}
    (h : (F.toArray.foldl (fun m f => if cond f = true then m.insert f.name.name (sigOf f) else m)
      (∅ : Std.HashMap String LMonoTy)).get? s = some σ) :
    ∃ g ∈ F.toArray, g.name.name = s ∧ sigOf g = σ ∧ cond g = true := by
  revert h
  refine foldl_inv (fun m : Std.HashMap String LMonoTy => m.get? s = some σ →
    ∃ g ∈ F.toArray, g.name.name = s ∧ sigOf g = σ ∧ cond g = true) _ _ _
    (by simp [Std.HashMap.get?_eq_getElem?]) ?_
  intro m g hg ih h
  split at h
  · rename_i hc
    simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at h
    split at h
    · rename_i hk
      cases h
      exact ⟨g, hg, by simpa using hk, rfl, hc⟩
    · exact ih (by simpa [Std.HashMap.get?_eq_getElem?] using h)
  · exact ih h


/-- What `DatatypeEnv.ofFactory` records: each tester, selector and constructor is a function of
    the table with that name, found in the tables by the name it is read by (`readName`); a
    tester's siblings are among the testers of the other constructors named as its siblings
    (`siblingName`), with its signature, and all of them when it is complete. -/
private structure EnvSpec (F : Lambda.Factory CoreLParams) (dts : List (LDatatype Unit))
    (env : DatatypeEnv) : Prop where
  testers : ∀ t info, env.testers.get? t = some info → ∃ f ∈ F.toArray, f.name.name = t ∧
    (∃ a, sigOf f = .tcons "arrow" [a, .tcons "bool" []]) ∧
    ∃ sibs, (datatypeTables dts).1.get? (readName f) = some (info.ctor, sibs) ∧
      (∀ s ∈ info.siblings, s ∈ sibs.map (siblingName f) ∧
        ∃ g ∈ F.toArray, g.name.name = s ∧ sigOf g = sigOf f) ∧
      (info.complete = true → ∀ s ∈ sibs.map (siblingName f), s ∈ info.siblings)
  selectors : ∀ o info, env.selectors.get? o = some info → ∃ f ∈ F.toArray, f.name.name = o ∧
    (datatypeTables dts).2.get? (readName f) = some info
  ctors : ∀ c n, env.ctors.get? c = some n → ∃ f ∈ F.toArray, f.name.name = c ∧
    f.isConstr = true ∧ f.inputs.length = n

/-- An entry of a map after an insertion is the inserted one or an entry before. -/
private theorem get?_insert_cases {β : Type} {m : Std.HashMap String β} {k k' : String}
    {v v' : β} (h : (m.insert k v).get? k' = some v') : (k = k' ∧ v = v') ∨ m.get? k' = some v' := by
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at h ⊢
  split at h
  · rename_i hk; exact .inl ⟨by simpa using hk, Option.some.inj h⟩
  · exact .inr h

/-- Two functions of a table with the same name are the same. -/
private theorem fn_eq_of_name {F : Lambda.Factory CoreLParams} {f g : LFunc CoreLParams}
    (hf : f ∈ F.toArray) (hg : g ∈ F.toArray) (h : f.name.name = g.name.name) : f = g := by
  have h1 := Factory.getElem?_of_mem_toArray F f hf
  have h2 := Factory.getElem?_of_mem_toArray F g hg
  rw [h] at h1; rw [h1] at h2; exact Option.some.inj h2

/-- Adding a tester found in the tables to the environment keeps `EnvSpec`'s tester part: each
    tester the environment gives is a function of `F` with that name in the tables. -/
private theorem new_tester {F : Lambda.Factory CoreLParams} {dts : List (LDatatype Unit)}
    {TT : Std.HashMap String (String × List String)} {TS : Std.HashMap String LMonoTy}
    (hTT : (datatypeTables dts).1 = TT)
    (hsig : ∀ s σ, TS.get? s = some σ → ∃ g ∈ F.toArray, g.name.name = s ∧ sigOf g = σ ∧
      ∃ a, σ = .tcons "arrow" [a, .tcons "bool" []])
    {f : LFunc CoreLParams} (hf : f ∈ F.toArray) {ctor : String} {sibs : List String}
    (hT : TT.get? (readName f) = some (ctor, sibs))
    (hc : ¬(!TS.contains f.name.name) = true) {env : DatatypeEnv} (ih : EnvSpec F dts env)
    {t : String} {info : CtorInfo}
    (hv : (env.testers.insert f.name.name
      { ctor := ctor,
        siblings := List.filter (fun s => TS.get? s == some (sigOf f))
          (List.map (siblingName f) sibs),
        complete := (List.filter (fun s => TS.get? s == some (sigOf f))
            (List.map (siblingName f) sibs)).length ==
          (List.map (siblingName f) sibs).length }).get? t = some info) :
    ∃ f ∈ F.toArray, f.name.name = t ∧
    (∃ a, sigOf f = .tcons "arrow" [a, .tcons "bool" []]) ∧
    ∃ sibs, (datatypeTables dts).1.get? (readName f) = some (info.ctor, sibs) ∧
      (∀ s ∈ info.siblings, s ∈ sibs.map (siblingName f) ∧
        ∃ g ∈ F.toArray, g.name.name = s ∧ sigOf g = sigOf f) ∧
      (info.complete = true → ∀ s ∈ sibs.map (siblingName f), s ∈ info.siblings) := by
  rcases get?_insert_cases hv with ⟨rfl, rfl⟩ | hv
  · have hcont : TS.contains f.name.name = true := by simpa using hc
    obtain ⟨σ, hσ⟩ : ∃ σ, TS.get? f.name.name = some σ := by
      rw [Std.HashMap.get?_eq_getElem?]
      exact Option.isSome_iff_exists.mp (Std.HashMap.contains_eq_isSome_getElem?.symm.trans hcont)
    obtain ⟨g, hg, hgn, hgσ, a, rfl⟩ := hsig _ _ hσ
    cases fn_eq_of_name hf hg hgn.symm
    refine ⟨f, hf, rfl, ⟨a, hgσ⟩, sibs, hTT ▸ hT, fun s hs => ?_, fun hcomp s hs => ?_⟩
    · obtain ⟨hs1, hs2⟩ := List.mem_filter.mp hs
      obtain ⟨g', hg', hg'n, hg'σ, -⟩ := hsig s _ (by simpa using hs2)
      exact ⟨hs1, g', hg', hg'n, hg'σ⟩
    · have hall := List.length_filter_eq_length_iff.mp (beq_iff_eq.mp hcomp)
      exact List.mem_filter.mpr ⟨hs, hall s hs⟩
  · exact ih.testers t info hv


/-- Adding a selector found in the tables to the environment keeps `EnvSpec`'s selector part:
    each selector the environment gives is a function of `F` with that name in the tables. -/
private theorem new_selector {F : Lambda.Factory CoreLParams} {dts : List (LDatatype Unit)}
    {ST : Std.HashMap String (String × Nat)} (hST : (datatypeTables dts).2 = ST)
    {f : LFunc CoreLParams} (hf : f ∈ F.toArray) {info₀ : String × Nat}
    (hS : ST.get? (readName f) = some info₀) {env : DatatypeEnv}
    (ih : EnvSpec F dts env) {o : String} {info : String × Nat}
    (hv : (env.selectors.insert f.name.name info₀).get? o = some info) :
    ∃ f ∈ F.toArray, f.name.name = o ∧
      (datatypeTables dts).2.get? (readName f) = some info := by
  rcases get?_insert_cases hv with ⟨rfl, rfl⟩ | hv
  · exact ⟨f, hf, rfl, hST ▸ hS⟩
  · exact ih.selectors o info hv

/-- Adding a constructor of `F` to the environment keeps `EnvSpec`'s constructor part: each
    constructor the environment gives is a constructor of `F` with that arity. -/
private theorem new_ctor {F : Lambda.Factory CoreLParams} {dts : List (LDatatype Unit)}
    {f : LFunc CoreLParams} (hf : f ∈ F.toArray) {n : Nat}
    (hc : (f.isConstr && List.length f.inputs == n) = true) {env : DatatypeEnv}
    (ih : EnvSpec F dts env) {c : String} {n' : Nat}
    (hv : (env.ctors.insert f.name.name n).get? c = some n') :
    ∃ f ∈ F.toArray, f.name.name = c ∧ f.isConstr = true ∧ f.inputs.length = n' := by
  rcases get?_insert_cases hv with ⟨rfl, rfl⟩ | hv
  · simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨f, hf, rfl, hc.1, hc.2⟩
  · exact ih.ctors c n' hv

/-- The datatype environment built from `F` and `dts` satisfies `EnvSpec`. -/
private theorem ofFactory_spec (F : Lambda.Factory CoreLParams) (dts : List (LDatatype Unit)) :
    EnvSpec F dts (DatatypeEnv.ofFactory F dts) := by
  unfold DatatypeEnv.ofFactory
  rcases hT : datatypeTables dts with ⟨TT, ST⟩
  dsimp only
  generalize hTS : Array.foldl _ (∅ : Std.HashMap String LMonoTy) F.toArray = TS
  have hsig : ∀ s σ, TS.get? s = some σ → ∃ g ∈ F.toArray, g.name.name = s ∧ sigOf g = σ ∧
      ∃ a, σ = .tcons "arrow" [a, .tcons "bool" []] := by
    intro s σ h
    rw [← hTS] at h
    obtain ⟨g, hg, hn, hσ, hc⟩ := sigs_get _ h
    refine ⟨g, hg, hn, hσ, ?_⟩
    simp only [Bool.and_eq_true] at hc
    obtain ⟨-, hc⟩ := hc
    subst hσ
    split at hc
    · next a heq => exact ⟨a, heq⟩
    · cases hc
  have hTT : (datatypeTables dts).1 = TT := by rw [hT]
  have hST : (datatypeTables dts).2 = ST := by rw [hT]
  refine foldl_inv (EnvSpec F dts) _ _ _ ?_ ?_
  · exact ⟨fun _ _ h => by simp [Std.HashMap.get?_eq_getElem?] at h,
      fun _ _ h => by simp [Std.HashMap.get?_eq_getElem?] at h,
      fun _ _ h => by simp [Std.HashMap.get?_eq_getElem?] at h⟩
  · intro env f hf ih
    refine ⟨fun t info hv => ?_, fun o info hv => ?_, fun c n hv => ?_⟩
    · repeat' (first
        | (simp only [apply_ite DatatypeEnv.testers, apply_ite DatatypeEnv.selectors,
            apply_ite DatatypeEnv.ctors, ite_self] at hv; done)
        | split at hv <;> try simp only [apply_ite DatatypeEnv.testers, ite_self] at hv)
      all_goals first
        | exact ih.testers t info hv
        | exact new_tester hTT hsig hf ‹_› ‹_› ih hv
    · repeat' (first
        | (simp only [apply_ite DatatypeEnv.testers, apply_ite DatatypeEnv.selectors,
            apply_ite DatatypeEnv.ctors, ite_self] at hv; done)
        | split at hv <;> try simp only [apply_ite DatatypeEnv.selectors, ite_self] at hv)
      all_goals first
        | exact ih.selectors o info hv
        | exact new_selector hST hf ‹_› ih hv
    · repeat' (first
        | (simp only [apply_ite DatatypeEnv.testers, apply_ite DatatypeEnv.selectors,
            apply_ite DatatypeEnv.ctors, ite_self] at hv; done)
        | split at hv <;> try simp only [apply_ite DatatypeEnv.ctors, ite_self] at hv)
      all_goals first
        | exact ih.ctors c n hv
        | exact new_ctor hf ‹_› ih hv

end OfFactory

/-! ## The generated functions -/

section Generated

/-- A function `genBlockFactory` generates for a block of `blocks` is one of `generatedFuncs`. -/
private theorem mem_generatedFuncs {blocks : List (List (LDatatype Unit))}
    {b : List (LDatatype Unit)} (hb : b ∈ blocks) {G : Lambda.Factory CoreLParams}
    (hG : genBlockFactory (T := CoreLParams) b = .ok G) {g : LFunc CoreLParams}
    (hg : g ∈ G.toArray.toList) : g ∈ generatedFuncs blocks := by
  simp only [generatedFuncs, List.mem_flatMap]
  exact ⟨b, hb, by rw [hG]; exact hg⟩

/-- The block of a datatype of `blocks.flatten`. -/
private theorem block_of_mem {blocks : List (List (LDatatype Unit))} {d : LDatatype Unit}
    (hd : d ∈ blocks.flatten) : ∃ b ∈ blocks, d ∈ b := List.mem_flatten.mp hd

/-- The datatypes of the type factory of `blocks` are those of the blocks. -/
private theorem allDatatypes_toArray (blocks : List (List (LDatatype Unit))) :
    TypeFactory.allDatatypes (IDMeta := Unit) blocks.toArray = blocks.flatten := by
  simp [TypeFactory.allDatatypes]

/-- A constructor of the table is the constructor function of a constructor of a block, whose
    fields mention only type parameters of its datatype. -/
private theorem constr_generated {F : Lambda.Factory CoreLParams}
    {blocks : List (List (LDatatype Unit))} (hD : DatatypeFuncs F blocks)
    {f : LFunc CoreLParams} (hf : f ∈ F.toArray) (hc : f.isConstr = true) :
    ∃ d ∈ blocks.flatten, ∃ c ∈ d.constrs, f = constrFunc c d ∧
      ∀ a ∈ c.args, ∀ v ∈ LMonoTy.freeVars a.2, v ∈ d.typeArgs := by
  obtain ⟨d, hd, c, hc', rfl⟩ := hD.constrs f hf hc
  rw [allDatatypes_toArray] at hd
  obtain ⟨b, hb, hdb⟩ := block_of_mem hd
  exact ⟨d, hd, c, hc', rfl,
    checkConstructorArgVarsScoped_sound b (hD.checked b hb).2 d hdb c hc'⟩

/-- An annotation consistent with the table of a function of it is an instance of the
    function's signature. -/
private theorem ops_op_inst {F : Lambda.Factory CoreLParams} {m : ExprSourceLoc} {o : String}
    {ty : Option LMonoTy} {g : LFunc CoreLParams} (hg : F[o]? = some g)
    (h : OpsConsistentR F (.op m ⟨o, ()⟩ ty)) : ∃ S, ty = some ((sigOf g).subst S) := by
  cases h with
  | op_notin hn => rw [hg] at hn; cases hn
  | op_in hfn hty =>
    rw [hg] at hfn; cases hfn
    exact ⟨_, by rw [hty]; rfl⟩

end Generated

/-! ## Constructors applied to free variables

A function's evaluator is read at a constructor applied to free variables, whose values are
arbitrary: so it constrains the model at every application of the constructor. -/

section FreeArgs

/-- Valuing a list of types is valuing each. -/
private theorem substTyVars_map_eq (ρ : TyVarVal) :
    ∀ l : List LMonoTy, LMonoTy.substTyVars.map ρ l = l.map (LMonoTy.substTyVars ρ)
  | [] => rfl
  | a :: l => by simp only [LMonoTy.substTyVars.map, List.map_cons, substTyVars_map_eq ρ l]

/-- Type valuations agreeing on the variables of a type value it alike. -/
private theorem substTyVars_congr {v₁ v₂ : TyVarVal} (t : LMonoTy)
    (h : ∀ x ∈ t.freeVars, v₁ x = v₂ x) : t.substTyVars v₁ = t.substTyVars v₂ := by
  induction t with
  | ftvar x => exact h x (by simp [LMonoTy.freeVars])
  | bitvec _ => rfl
  | tcons n args ih =>
    simp only [LMonoTy.substTyVars, substTyVars_map_eq, LSort.tcons.injEq, true_and]
    refine List.map_congr_left fun a ha => ih a ha fun x hx => h x ?_
    simp only [LMonoTy.freeVars]; exact LMonoTys.freeVars_mem_subset ha hx

/-- Type valuations valuing a type alike agree on its variables. -/
private theorem substTyVars_agree {v₁ v₂ : TyVarVal} (t : LMonoTy)
    (h : t.substTyVars v₁ = t.substTyVars v₂) : ∀ x ∈ t.freeVars, v₁ x = v₂ x := by
  induction t with
  | ftvar y =>
    intro x hx; simp only [LMonoTy.freeVars, List.mem_singleton] at hx; subst hx; exact h
  | bitvec _ => intro x hx; simp [LMonoTy.freeVars] at hx
  | tcons n args ih =>
    intro x hx
    simp only [LMonoTy.substTyVars, substTyVars_map_eq, LSort.tcons.injEq, true_and] at h
    simp only [LMonoTy.freeVars] at hx
    obtain ⟨a, ha, hxa⟩ := LMonoTys.freeVars_exists hx
    exact ih a ha (List.map_eq_map_iff.mp h a ha) x hxa


/-- Free variables `argName k, argName (k + 1), …` annotated with `tys`. -/
private def freeArgs : Nat → List LMonoTy → List Expression.Expr
  | _, [] => []
  | k, t :: ts => .fvar default (argName k) (some t) :: freeArgs (k + 1) ts

/-- The free arguments hold no constant, so they are `ctorsIn` in every factory
    (`LExpr.CtorsIn`). -/
private theorem freeArgs_ctorsIn {F : Lambda.Factory CoreLParams} :
    ∀ (k : Nat) (tys : List LMonoTy), ∀ y ∈ freeArgs k tys, y.CtorsIn F
  | _, [], _, h => nomatch h
  | k, _ :: ts, y, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact LExpr.ctorsIn_fvar
    · exact freeArgs_ctorsIn (k + 1) ts y h

/-- The free arguments annotated with `tys` have the types `tys`. -/
private theorem freeArgs_ty : ∀ (k : Nat) (tys : List LMonoTy),
    List.Rel₂ (LExpr.HasTypeA []) (freeArgs k tys) tys
  | _, [] => .nil
  | k, _ :: ts => .cons .fvar (freeArgs_ty (k + 1) ts)

/-- The `i`-th free argument is the variable `argName (k + i)` annotated with the `i`-th type. -/
private theorem freeArgs_getElem? : ∀ (k : Nat) (tys : List LMonoTy) (i : Nat),
    (freeArgs k tys)[i]? = tys[i]?.map fun t => .fvar default (argName (k + i)) (some t)
  | _, [], _ => rfl
  | k, t :: ts, 0 => rfl
  | k, t :: ts, i + 1 => by
    simp only [freeArgs, List.getElem?_cons_succ, freeArgs_getElem? (k + 1) ts i]
    congr; funext t; congr 2; omega

/-- `fv` gives the free variables of `freeArgs k tys` the values `D`. -/
private def Realizes {tc : TyConstrInterp} (fv : FreeVarVal CoreLParams tc) (vt : TyVarVal) :
    (k : Nat) → (tys : List LMonoTy) → HList (SortDenote tc) (tys.map (LMonoTy.substTyVars vt)) →
    Prop
  | _, [], .nil => True
  | k, t :: ts, .cons x xs => fv (argName k) (t.substTyVars vt) = x ∧ Realizes fv vt (k + 1) ts xs

/-- Free-variable valuations that agree on the names `argName j` for `j ≥ k` realize the same
    values. -/
private theorem realizes_congr {tc : TyConstrInterp} {fv₁ fv₂ : FreeVarVal CoreLParams tc}
    {vt : TyVarVal} : ∀ (k : Nat) (tys : List LMonoTy)
      (D : HList (SortDenote tc) (tys.map (LMonoTy.substTyVars vt))),
      (∀ j ≥ k, ∀ s, fv₁ (argName j) s = fv₂ (argName j) s) → Realizes fv₁ vt k tys D →
      Realizes fv₂ vt k tys D
  | _, [], .nil, _, _ => trivial
  | k, t :: ts, .cons x xs, h, ⟨h1, h2⟩ =>
    ⟨(h k (Nat.le_refl k) _).symm.trans h1,
      realizes_congr (k + 1) ts xs (fun j hj s => h j (by omega) s) h2⟩

/-- Some valuation gives the free variables of `freeArgs k tys` any values. -/
private theorem realizes_exists {tc : TyConstrInterp} [TyConstrInterp.AllInhabited tc]
    (vt : TyVarVal) : ∀ (k : Nat) (tys : List LMonoTy)
      (D : HList (SortDenote tc) (tys.map (LMonoTy.substTyVars vt))),
      ∃ fv : FreeVarVal CoreLParams tc, Realizes fv vt k tys D
  | _, [], .nil => ⟨fun _ _ => default, trivial⟩
  | k, t :: ts, .cons x xs => by
    obtain ⟨fv, hfv⟩ := realizes_exists vt (k + 1) ts xs
    classical
    refine ⟨fun y s => if h : y = argName k ∧ s = t.substTyVars vt then h.2 ▸ x else fv y s,
      by simp, realizes_congr (k + 1) ts xs (fun j hj s => ?_) hfv⟩
    have hne : (argName j : CoreIdent) ≠ argName k := fun h => by have := argName_inj h; omega
    simp [hne]

/-- The values `D` are the values of `freeArgs k tys` under a valuation giving them. -/
private theorem denoteArgs_freeArgs {tc : TyConstrInterp} {op : OpInterp tc}
    {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal} : ∀ (k : Nat) (tys : List LMonoTy)
      (D : HList (SortDenote tc) (tys.map (LMonoTy.substTyVars vt))),
      Realizes fv vt k tys D →
      denoteArgs tc op fv vt .nil (freeArgs k tys) tys (freeArgs_ty k tys) = D
  | _, [], .nil, _ => rfl
  | k, t :: ts, .cons x xs, ⟨h1, h2⟩ => by
    show HList.cons _ _ = _
    rw [denoteArgs_freeArgs (k + 1) ts xs h2]
    exact congrArg (HList.cons · xs) h1


/-- The value a valuation giving `D` gives the `i`-th free variable. -/
private theorem realizes_get {tc : TyConstrInterp} {fv : FreeVarVal CoreLParams tc}
    {vt : TyVarVal} : ∀ (k : Nat) (tys : List LMonoTy)
      (D : HList (SortDenote tc) (tys.map (LMonoTy.substTyVars vt))), Realizes fv vt k tys D →
      ∀ (i : Nat) (t : LMonoTy) (hi : (tys.map (LMonoTy.substTyVars vt))[i]? = some (t.substTyVars vt)),
        tys[i]? = some t → fv (argName (k + i)) (t.substTyVars vt) = D.get i hi
  | _, [], .nil, _, i, t, hi, ht => by simp at ht
  | k, t' :: ts, .cons x xs, ⟨h1, h2⟩, 0, t, hi, ht => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ht
    subst ht; exact h1
  | k, t' :: ts, .cons x xs, ⟨h1, h2⟩, i + 1, t, hi, ht => by
    simp only [List.getElem?_cons_succ] at ht
    have := realizes_get (k + 1) ts xs h2 i t (by simpa using hi) ht
    rw [show k + (i + 1) = k + 1 + i by omega, this]; rfl

end FreeArgs

/-- Two casts of a heterogeneous list are one cast. -/
private theorem hlist_cast_cast {f : LSort → Type} {xs ys zs : List LSort} (h₁ : xs = ys)
    (h₂ : ys = zs) (l : HList f xs) : HList.cast h₂ (HList.cast h₁ l) = HList.cast (h₁.trans h₂) l := by
  subst h₁ h₂; rfl

/-- A cast along a reflexive equation is the identity. -/
private theorem hlist_cast_rfl {f : LSort → Type} {xs : List LSort} (h : xs = xs)
    (l : HList f xs) : HList.cast h l = l := rfl

/-- Substitutions giving the same instance of a datatype agree on its type parameters. -/
private theorem dataDefault_subst_pointwise {d : LDatatype Unit} {S₁ S₂ S₃ : Subst}
    (h : ((dataDefault d).subst S₁).subst S₂ = (dataDefault d).subst S₃) :
    ∀ x ∈ d.typeArgs, LMonoTy.subst S₂ (LMonoTy.subst S₁ (.ftvar x)) = LMonoTy.subst S₃ (.ftvar x) := by
  intro x hx
  simp only [dataDefault, data, LMonoTy.subst_tcons_map, LMonoTy.tcons.injEq, true_and,
    List.map_map] at h
  exact List.map_eq_map_iff.mp h x hx

/-- An application of a function to arguments of its input types has its output type. -/
private theorem mkApp_ty {Δ : List LMonoTy} (m : ExprSourceLoc) {T : LMonoTy} :
    ∀ {args : List Expression.Expr} {tys : List LMonoTy} {fn : Expression.Expr},
      LExpr.HasTypeA Δ fn (.mkArrow' T tys) → List.Rel₂ (LExpr.HasTypeA Δ) args tys →
      LExpr.HasTypeA Δ (LExpr.mkApp m fn args) T
  | [], [], _, hfn, .nil => hfn
  | a :: as, _ :: _, fn, hfn, .cons ha has => by
    rw [LMonoTy.mkArrow'_cons] at hfn
    show LExpr.HasTypeA Δ (LExpr.mkApp m (.app m fn a) as) T
    exact mkApp_ty m (.app hfn ha) has

/-- The value of an application of a function to arguments: the function's value applied to
    theirs. -/
private theorem mkApp_den {tc : TyConstrInterp} {op : OpInterp tc}
    {fv : FreeVarVal CoreLParams tc} {vt : TyVarVal} {Δ : List LMonoTy} (bv : BVarVal tc vt Δ)
    (m : ExprSourceLoc) {T : LMonoTy} :
    ∀ {args : List Expression.Expr} {tys : List LMonoTy} {fn : Expression.Expr}
      (hfn : LExpr.HasTypeA Δ fn (.mkArrow' T tys))
      (hargs : List.Rel₂ (LExpr.HasTypeA Δ) args tys)
      (h : LExpr.HasTypeA Δ (LExpr.mkApp m fn args) T),
      LExpr.denote tc op fv vt bv (LExpr.mkApp m fn args) T h =
        SortDenote.applyArgs tc (cast (congrArg (SortDenote tc) (substTyVars_mkArrow' vt T tys))
          (LExpr.denote tc op fv vt bv fn _ hfn)) (denoteArgs tc op fv vt bv args tys hargs)
  | [], [], _, hfn, .nil, h => rfl
  | a :: as, t :: ts, fn, hfn, .cons ha has, h => by
    have hfn' : LExpr.HasTypeA Δ fn (.arrow t (.mkArrow' T ts)) := by
      rw [← LMonoTy.mkArrow'_cons]; exact hfn
    show LExpr.denote tc op fv vt bv (LExpr.mkApp m (.app m fn a) as) T h = _
    rw [mkApp_den bv m (.app hfn' ha) has h, denote_app bv hfn' ha]
    exact (applyArgs_peel _ (substTyVars_mkArrow' vt T ts)
      (substTyVars_mkArrow' vt T (t :: ts)) _ _).symm

/-- **A constructor applied to free variables** at the instance `τ` of its signature: typed
    at the instance of its output, it denotes the constructor function applied to the values
    of the variables. -/
private theorem ctorFree_den {tc : TyConstrInterp} (op : OpInterp tc) (f : LFunc CoreLParams)
    (τ : Subst) (vt : TyVarVal) (fv : FreeVarVal CoreLParams tc)
    (D : HList (SortDenote tc)
      (((f.inputs.map Prod.snd).map (LMonoTy.subst τ)).map (LMonoTy.substTyVars vt)))
    (hD : Realizes fv vt 0 _ D) :
    ∃ hX : LExpr.HasTypeA []
        (LExpr.mkApp default (.op default ⟨f.name.name, ()⟩
          (some (.mkArrow' (f.output.subst τ) ((f.inputs.map Prod.snd).map (LMonoTy.subst τ)))))
          (freeArgs 0 ((f.inputs.map Prod.snd).map (LMonoTy.subst τ))) : Expression.Expr)
        (f.output.subst τ),
      ∃ (hR : (f.output.subst τ).substTyVars vt = f.output.substTyVars (substVal vt τ))
        (hL : (((f.inputs.map Prod.snd).map (LMonoTy.subst τ)).map (LMonoTy.substTyVars vt)) =
          f.inputs.values.map (LMonoTy.substTyVars (substVal vt τ))),
        LExpr.denote tc op fv vt .nil _ _ hX =
          cast (congrArg (SortDenote tc) hR.symm) (constrApp tc op f (substVal vt τ) (HList.cast hL D)) := by
  have hfn := LExpr.HasTypeA.op (T := CoreLParams) (Δ := []) (m := (default : ExprSourceLoc))
    (o := (⟨f.name.name, ()⟩ : CoreIdent))
    (ty := .mkArrow' (f.output.subst τ) ((f.inputs.map Prod.snd).map (LMonoTy.subst τ)))
  have hargs := freeArgs_ty 0 ((f.inputs.map Prod.snd).map (LMonoTy.subst τ))
  refine ⟨mkApp_ty default hfn hargs, ?_⟩
  obtain ⟨hR, hL, heq⟩ := ctor_val op vt (rfl : f.output.subst τ = _) rfl
    (denoteArgs tc op fv vt .nil _ _ hargs)
  refine ⟨hR, hL, ?_⟩
  rw [mkApp_den .nil default hfn hargs, ← denoteArgs_freeArgs 0 _ D hD]
  exact heq

/-- Two values of a constructor function at type valuations giving the same sorts. -/
private theorem constrApp_congr {tc : TyConstrInterp} (op : OpInterp tc) (f : LFunc CoreLParams)
    {v₁ v₂ : TyVarVal} (hO : f.output.substTyVars v₁ = f.output.substTyVars v₂)
    (hI : f.inputs.values.map (LMonoTy.substTyVars v₁) =
      f.inputs.values.map (LMonoTy.substTyVars v₂))
    (args : HList (SortDenote tc) (f.inputs.values.map (LMonoTy.substTyVars v₁))) :
    constrApp tc op f v₁ args =
      cast (congrArg (SortDenote tc) hO.symm) (constrApp tc op f v₂ (HList.cast hI args)) := by
  unfold constrApp
  generalize f.output.substTyVars v₁ = O₁ at *
  generalize f.output.substTyVars v₂ = O₂ at *
  generalize f.inputs.values.map (LMonoTy.substTyVars v₁) = L₁ at *
  generalize f.inputs.values.map (LMonoTy.substTyVars v₂) = L₂ at *
  subst hO hI; rfl

/-! ## Selectors -/

section Selectors

/-- A fold that takes the first constructor named `nm` finds one, if there is one. -/
private theorem foldr_first {R : Type} (nm : CoreIdent) (r : LConstr Unit → Nat → R)
    (st : LConstr Unit × Nat → Option R → Option R)
    (hst : ∀ c i acc, st (c, i) acc = if c.name = nm then some (r c i) else acc) :
    ∀ (l : List (LConstr Unit × Nat)), (∃ p ∈ l, p.1.name = nm) →
      ∃ c₁ i, (c₁, i) ∈ l ∧ c₁.name = nm ∧ List.foldr st none l = some (r c₁ i)
  | [], h => by simp at h
  | (c, i) :: l, h => by
    rw [List.foldr_cons, hst]
    by_cases hp : c.name = nm
    · exact ⟨c, i, List.mem_cons_self, hp, by simp [hp]⟩
    · obtain ⟨q, hq, hqP⟩ := h
      rcases List.mem_cons.mp hq with rfl | hq
      · exact absurd hqP hp
      obtain ⟨c', i', hq', hq'P, heq⟩ := foldr_first nm r st hst l ⟨q, hq, hqP⟩
      exact ⟨c', i', List.mem_cons_of_mem _ hq', hq'P, by simp [hp, heq]⟩

/-- Reading an application of the operator named `nm` as one of a constructor `c₁`. -/
private theorem matchOp_mkApp (m m' : ExprSourceLoc) (nm : CoreIdent) (ty : Option LMonoTy)
    (xs : List Expression.Expr) (c₁ : LConstr Unit) :
    (LExpr.mkApp m (.op m' nm ty) xs : Expression.Expr).matchOp c₁.name =
      if c₁.name = nm then some xs else none := by
  unfold LExpr.matchOp
  rw [getLFuncCall_mkApp_op]
  by_cases h : c₁.name = nm
  · subst h; simp
  · have : (c₁.name == nm) = false := by simpa using h
    simp only [this, Bool.false_eq_true, ↓reduceIte, h]

/-- The datatype's constructor recognition at an application of its constructor. -/
private theorem datatypeGetConstr_mkApp {d : LDatatype Unit} {c : LConstr Unit}
    (hc : c ∈ d.constrs) (m m' : ExprSourceLoc) (ty : Option LMonoTy)
    (xs : List Expression.Expr) :
    ∃ c₁ i, (c₁, i) ∈ d.constrs.zip (List.range d.constrs.length) ∧ c₁.name = c.name ∧
      datatypeGetConstr (T := CoreLParams) d
        (LExpr.mkApp m (.op m' c.name ty) xs) = some (c₁, i, xs) := by
  unfold datatypeGetConstr
  apply foldr_first c.name (fun c₁ i => (c₁, i, xs))
  · intro c' i' acc
    simp only [matchOp_mkApp]
    by_cases h : c'.name = c.name <;> simp [h]
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    refine ⟨(d.constrs[i], i), List.mem_iff_getElem.mpr ⟨i, ?_, ?_⟩, rfl⟩ <;> simp [hi]

/-- **A selector's evaluator at an application of its constructor** gives the field. -/
private theorem destructorEval_ctor {d : LDatatype Unit} {c : LConstr Unit}
    (hc : c ∈ d.constrs) (idx : Nat) (m m' : ExprSourceLoc) (ty : Option LMonoTy)
    {xs : List Expression.Expr} {y : Expression.Expr} (hy : xs[idx]? = some y) :
    destructorConcreteEval (T := CoreLParams) d c idx
      [LExpr.mkApp m (.op m' c.name ty) xs] = some y := by
  obtain ⟨c₁, i, -, hn, heq⟩ := datatypeGetConstr_mkApp hc m m' ty xs
  simp [destructorConcreteEval, heq, hn, hy]

end Selectors

/-- The functions `genBlockFactory` generates for the block of a datatype of `blocks`. -/
private theorem generated_of_datatype {F : Lambda.Factory CoreLParams}
    {blocks : List (List (LDatatype Unit))} (hD : DatatypeFuncs F blocks) {d : LDatatype Unit}
    (hd : d ∈ blocks.flatten) :
    ∃ b ∈ blocks, d ∈ b ∧ ∃ G : Lambda.Factory CoreLParams,
      genBlockFactory (T := CoreLParams) b = .ok G ∧
      G.toArray.toList = elimFuncs (T := CoreLParams) b default
        ++ b.flatMap (fun d => d.constrs.map (fun c => constrFunc (T := CoreLParams) c d))
        ++ b.flatMap (fun d => d.constrs.map (fun c => testerFunc (T := CoreLParams) b d c default))
        ++ b.flatMap (fun d => d.constrs.flatMap (fun c => destructorFuncs (T := CoreLParams) d c))
        ++ b.flatMap (fun d => d.constrs.flatMap (fun c =>
          unsafeDestructorFuncs (T := CoreLParams) d c)) := by
  obtain ⟨b, hb, hdb⟩ := block_of_mem hd
  obtain ⟨G, hG⟩ := hD.generated b hb
  exact ⟨b, hb, hdb, G, hG, genBlockFactory_toArray_toList hG (List.ne_nil_of_mem hdb)⟩

/-- Constructors of one datatype with the same name have the same fields. -/
private theorem ctor_unique {F : Lambda.Factory CoreLParams}
    {blocks : List (List (LDatatype Unit))} (hD : DatatypeFuncs F blocks) {d : LDatatype Unit}
    (hd : d ∈ blocks.flatten) {c c₁ : LConstr Unit} (hc : c ∈ d.constrs) (hc₁ : c₁ ∈ d.constrs)
    (h : c₁.name.name = c.name.name) : c₁.args = c.args := by
  obtain ⟨b, -, hdb, G, -, hlist⟩ := generated_of_datatype hD hd
  have hm : ∀ k ∈ d.constrs, constrFunc (T := CoreLParams) k d ∈ G.toArray := by
    intro k hk
    rw [← Array.mem_toList_iff, hlist]
    simp only [List.mem_append, List.mem_flatMap, List.mem_map]
    exact .inl (.inl (.inl (.inr ⟨d, hdb, k, hk, rfl⟩)))
  have := fn_eq_of_name (hm c₁ hc₁) (hm c hc) h
  exact congrArg (fun g : LFunc CoreLParams => g.inputs) this

/-- **A selector of the table**: a function of the table, an instance of the generated selector
    of a field of a constructor of the datatypes, with its evaluator. -/
private theorem selector_facts {F : Lambda.Factory CoreLParams}
    {blocks : List (List (LDatatype Unit))} (hD : DatatypeFuncs F blocks) {o ctor : String}
    {idx : Nat}
    (h : (DatatypeEnv.ofFactory F blocks.flatten).selectors.get? o = some (ctor, idx)) :
    ∃ f ∈ F.toArray, f.name.name = o ∧ ∃ d ∈ blocks.flatten, ∃ c ∈ d.constrs, ∃ a,
      c.args[idx]? = some a ∧ ctor = c.name.name ∧ ∃ S : Subst,
      f.inputs.map Prod.snd = [(dataDefault d).subst S] ∧ f.output = a.2.subst S ∧
      f.concreteEval = some (fun _ _ => destructorConcreteEval (T := CoreLParams) d c idx) := by
  obtain ⟨f, hf, rfl, hST⟩ := (ofFactory_spec F blocks.flatten).selectors o _ h
  obtain ⟨d, hd, c, hc, ⟨an, aty⟩, ha, hk, rfl⟩ := selectorTable_get hST
  obtain ⟨b, hb, hdb, G, hG, hlist⟩ := generated_of_datatype hD hd
  have hg : mkDestructorFunc (T := CoreLParams) d c idx an aty true ∈ generatedFuncs blocks := by
    refine mem_generatedFuncs hb hG ?_
    rw [hlist]
    simp only [List.mem_append, List.mem_flatMap]
    refine .inl (.inr ⟨d, hdb, c, hc, ?_⟩)
    simp only [destructorFuncs, List.mem_mapIdx]
    exact ⟨idx, (List.getElem?_eq_some_iff.mp ha).1, by
      have := (List.getElem?_eq_some_iff.mp ha).2; simp [this]⟩
  obtain ⟨S, hin, hout, hev, -⟩ := hD.instances f hf _ hg (by simp [mkDestructorFunc, hk])
  refine ⟨f, hf, rfl, d, hd, c, hc, (an, aty), ha, rfl, S, ?_, ?_, ?_⟩
  · rw [hin]; simp [mkDestructorFunc]
  · rw [hout]; rfl
  · rw [hev]; rfl

/-! ## Testers -/

section Testers

/-- **A constructor applied to free variables**, at its own signature. -/
private theorem ctorFree_den0 {tc : TyConstrInterp} (op : OpInterp tc) (f : LFunc CoreLParams)
    (vt : TyVarVal) (fv : FreeVarVal CoreLParams tc)
    (D : HList (SortDenote tc) ((f.inputs.map Prod.snd).map (LMonoTy.substTyVars vt)))
    (hD : Realizes fv vt 0 _ D) :
    ∃ hX : LExpr.HasTypeA []
        (LExpr.mkApp default (.op default ⟨f.name.name, ()⟩
          (some (.mkArrow' f.output (f.inputs.map Prod.snd))))
          (freeArgs 0 (f.inputs.map Prod.snd)) : Expression.Expr) f.output,
      ∃ hL : (f.inputs.map Prod.snd).map (LMonoTy.substTyVars vt) =
          f.inputs.values.map (LMonoTy.substTyVars vt),
        LExpr.denote tc op fv vt .nil _ _ hX = constrApp tc op f vt (HList.cast hL D) := by
  have hfn := LExpr.HasTypeA.op (T := CoreLParams) (Δ := []) (m := (default : ExprSourceLoc))
    (o := (⟨f.name.name, ()⟩ : CoreIdent)) (ty := .mkArrow' f.output (f.inputs.map Prod.snd))
  have hargs := freeArgs_ty 0 (f.inputs.map Prod.snd)
  have hL : (f.inputs.map Prod.snd).map (LMonoTy.substTyVars vt) =
      f.inputs.values.map (LMonoTy.substTyVars vt) := by rw [ListMap.values_eq_map_snd]
  refine ⟨mkApp_ty default hfn hargs, hL, ?_⟩
  rw [mkApp_den .nil default hfn hargs, denoteArgs_freeArgs 0 _ D hD]
  exact applyArgs_transport (op f.name.name) (substTyVars_mkArrow' vt _ _) rfl hL D

/-- The tester of `c` applied to the constructor `c'` of the same datatype: whether `c'` is
    `c`, by the generated tester's meaning at the constructor applied to free variables with
    the arguments' values. -/
private theorem tester_at_ctor {F : Lambda.Factory CoreLParams} {tc : TyConstrInterp}
    [TyConstrInterp.AllInhabited tc] {op : OpInterp tc} (hI : Factory.InterpConsistent tc op F)
    {blocks : List (List (LDatatype Unit))} (hD : DatatypeFuncs F blocks)
    {block : List (LDatatype Unit)} (hb : block ∈ blocks)
    {d : LDatatype Unit} (hd : d ∈ block) {c c' : LConstr Unit} (hc : c ∈ d.constrs)
    (hc' : c' ∈ d.constrs) (vt : TyVarVal)
    (args : HList (SortDenote tc)
      ((constrFunc (T := CoreLParams) c' d).inputs.values.map (LMonoTy.substTyVars vt))) :
    (op c.testerName (arrowS ((dataDefault d).substTyVars vt) .bool) :
        SortDenote tc ((dataDefault d).substTyVars vt) → Bool)
      (constrApp tc op (constrFunc (T := CoreLParams) c' d) vt args) =
      (c.name.name == c'.name.name) := by
  obtain ⟨G, hG⟩ := hD.generated block hb
  have hgen : ∀ g ∈ G.toArray.toList, F[g.name.name]? = some g := fun g hg =>
    hD.kept g (mem_generatedFuncs hb hG hg)
  -- The constructor applied to free variables with the arguments' values.
  have hL0 : ((constrFunc (T := CoreLParams) c' d).inputs.map Prod.snd).map
      (LMonoTy.substTyVars vt) =
      (constrFunc (T := CoreLParams) c' d).inputs.values.map (LMonoTy.substTyVars vt) := by
    rw [ListMap.values_eq_map_snd]
  obtain ⟨fv, hfv⟩ := realizes_exists vt 0 _ (HList.cast hL0.symm args)
  obtain ⟨hX, _, hXden⟩ := ctorFree_den0 op (constrFunc (T := CoreLParams) c' d) vt fv _ hfv
  obtain ⟨hx, hval⟩ := genBlockFactory_tester_interp hI hG hgen (hD.checked block hb).1
    (hD.checked block hb).2 (hD.noArrow block hb) hd hc hc' default default
    (freeArgs_ty 0 (c'.args.map Prod.snd))
  have h := hval vt fv
  rw [show LExpr.denote tc op fv vt .nil _ _ hx = LExpr.denote tc op fv vt .nil _ _ hX from rfl,
    hXden, hlist_cast_cast, hlist_cast_rfl] at h
  exact h

/-- **A tester of the table means what it says** (`TesterModeled`) in every model consistent
    with a table whose datatype functions are the generated ones. The idea: a tester the theory
    recognizes is a generated tester under its own name, whose value at each constructor of its
    datatype is known; constructor inversion gives the siblings. -/
theorem testerModeled_of_generated {F : Lambda.Factory CoreLParams} {tc : TyConstrInterp}
    [TyConstrInterp.AllInhabited tc] {op : OpInterp tc} (hI : Factory.InterpConsistent tc op F)
    (hC : ConstrInterpConsistent tc op F) {blocks : List (List (LDatatype Unit))}
    (hD : DatatypeFuncs F blocks) {t : String} {info : CtorInfo}
    (ht : (DatatypeEnv.ofFactory F blocks.flatten).testers.get? t = some info) :
    TesterModeled F (DatatypeEnv.ofFactory F blocks.flatten).ctors tc op t info := by
  -- The tester's entry: its constructor and siblings.
  obtain ⟨ft, hft, rfl, -, sibs, hTT, hsibs, hcomp⟩ :=
    (ofFactory_spec F blocks.flatten).testers _ info ht
  obtain ⟨⟨d, hdflat, c, hc, hcn⟩, hinfoAll⟩ := testerTable_get hTT
  -- The tester is not a copy, so it is read by its own name.
  have hcopy : isMonoCopy ft = false := by
    cases h : isMonoCopy ft
    · rfl
    · exact absurd hcn.symm (hD.testerCopies ft hft h d hdflat c hc)
  have hdm : readName ft = ft.name.name := by simp [readName, hcopy]
  rw [hdm] at hcn hinfoAll
  have hinfo := hinfoAll d hdflat c hc hcn
  simp only [Prod.mk.injEq] at hinfo
  obtain ⟨hctor, rfl⟩ := hinfo
  rw [← hcn]
  have hren : siblingName ft = id := funext fun x => by simp [siblingName, hcopy]
  obtain ⟨block, hb, hd⟩ := block_of_mem hdflat
  -- The generated functions of the block are those of the table.
  obtain ⟨G, hG⟩ := hD.generated block hb
  have hlist := genBlockFactory_toArray_toList hG (List.ne_nil_of_mem hd)
  have hF : ∀ g ∈ G.toArray.toList, F[g.name.name]? = some g := fun g hg =>
    hD.kept g (mem_generatedFuncs hb hG hg)
  have hFt : F[c.testerName]? = some (testerFunc (T := CoreLParams) block d c default) :=
    hF _ (by
      rw [hlist]; simp only [List.mem_append, List.mem_flatMap, List.mem_map]
      exact .inl (.inl (.inr ⟨d, hd, c, hc, rfl⟩)))
  -- Annotations of the tester are instances of `d → bool`.
  have hann : ∀ m (ty : LMonoTy),
      OpsConsistentR F (.op m ⟨c.testerName, ()⟩ (some (.arrow ty .bool))) →
      ∃ S, ty = (dataDefault d).subst S := by
    intro m ty hop
    obtain ⟨S, hS⟩ := ops_op_inst hFt hop
    simp only [sigOf, testerFunc, LMonoTy.mkArrow'_cons, LMonoTy.mkArrow'_nil, Option.some.injEq,
      LMonoTy.arrow, LMonoTy.subst_tcons_map, List.map_cons, List.map_nil, LMonoTy.tcons.injEq,
      List.cons.injEq, true_and] at hS
    exact ⟨S, hS.1⟩
  -- A constructor of the table giving the tester's argument sort is a constructor of `d`.
  have hctorOf : ∀ (f : LFunc CoreLParams), f ∈ F.toArray → f.isConstr = true →
      ∀ (S : Subst) (vt vt' : TyVarVal),
        f.output.substTyVars vt' = ((dataDefault d).subst S).substTyVars vt →
        ∃ c'' ∈ d.constrs, f = constrFunc c'' d := by
    intro f hf hfc S vt vt' h
    obtain ⟨d'', hd'', c'', hc'', rfl, -⟩ := constr_generated hD hf hfc
    have hn : d''.name = d.name := by
      have h' := h
      simp only [constrFunc, dataDefault, data, LMonoTy.subst_tcons_map, LMonoTy.substTyVars,
        LSort.tcons.injEq] at h'
      exact h'.1
    obtain rfl := hD.names.eq_of_name_eq (by rw [allDatatypes_toArray]; exact hd'')
      (by rw [allDatatypes_toArray]; exact hdflat) hn
    exact ⟨c'', hc'', rfl⟩
  -- The value of the tester of a constructor of `d` at a constructor of `d`.
  have hval : ∀ (k c'' : LConstr Unit), k ∈ d.constrs → c'' ∈ d.constrs → ∀ (vt' : TyVarVal)
      (args : HList (SortDenote tc)
        ((constrFunc (T := CoreLParams) c'' d).inputs.values.map (LMonoTy.substTyVars vt'))),
      (op k.testerName (arrowS ((dataDefault d).substTyVars vt') .bool) :
          SortDenote tc ((dataDefault d).substTyVars vt') → Bool)
        (constrApp tc op (constrFunc (T := CoreLParams) c'' d) vt' args) =
        (k.name.name == c''.name.name) := fun k c'' hk hc'' vt' args =>
    tester_at_ctor hI hD hb hd hk hc'' vt' args
  refine ⟨fun m ty hop f hf hfc _ vt vt' h args => ?_, fun m ty hop vt x => ?_⟩
  · obtain ⟨S, rfl⟩ := hann m ty hop
    obtain ⟨c'', hc'', rfl⟩ := hctorOf f hf hfc S vt vt' h
    revert h
    generalize ((dataDefault d).subst S).substTyVars vt = A
    intro h
    subst h
    refine (hval c c'' hc hc'' vt' args).trans ?_
    rw [hctor]
    show (c.name.name == c''.name.name) = decide (c''.name.name = c.name.name)
    by_cases hn : c''.name.name = c.name.name
    · rw [hn]; simp
    · rw [decide_eq_false hn]; exact beq_eq_false_iff_ne.mpr (Ne.symm hn)
  · obtain ⟨S, rfl⟩ := hann m ty hop
    -- `x` is a constructor of `d` applied to arguments.
    have hds : F.IsDatatypeSort (((dataDefault d).subst S).substTyVars vt) := by
      have hcf := hF (constrFunc (T := CoreLParams) c d) (by
        rw [hlist]; simp only [List.mem_append, List.mem_flatMap, List.mem_map]
        exact .inl (.inl (.inl (.inr ⟨d, hd, c, hc, rfl⟩))))
      exact ⟨_, Factory.getElem?_is_some_implies_mem hcf, rfl, substVal vt S,
        (substTyVars_substVal vt S (dataDefault d)).symm⟩
    obtain ⟨f, hf, hfc, vt', hs, args, hx⟩ := hC.constr_inversion _ x hds
    obtain ⟨c'', hc'', rfl⟩ := hctorOf f hf hfc S vt vt' hs
    revert x hs
    generalize ((dataDefault d).subst S).substTyVars vt = A
    intro x hs hx
    subst hs hx
    simp only
    have hval' := fun k (hk : k ∈ d.constrs) => hval k c'' hk hc'' vt' args
    refine ⟨fun ht s hs => ?_, fun hcompl hall => ?_⟩
    · -- A sibling is the tester of another constructor.
      obtain ⟨hs₁, -⟩ := hsibs s hs
      simp only [hren, List.map_id, sibsOf, List.mem_map, List.mem_filter, bne_iff_ne,
        ne_eq] at hs₁
      obtain ⟨k, ⟨hk, hkn⟩, rfl⟩ := hs₁
      have hct := (hval' c hc).symm.trans ht
      have hcn : c.name.name = c''.name.name := beq_iff_eq.mp hct
      refine (hval' k hk).trans ?_
      exact beq_eq_false_iff_ne.mpr (hcn ▸ hkn)
    · refine (hval' c hc).trans ?_
      by_cases hn : c''.name.name = c.name.name
      · rw [hn]; exact beq_self_eq_true _
      · exfalso
        have hmem : c''.testerName ∈ (sibsOf d c).map (siblingName ft) := by
          simp only [hren, List.map_id, sibsOf, List.mem_map, List.mem_filter, bne_iff_ne, ne_eq]
          exact ⟨c'', ⟨hc'', hn⟩, rfl⟩
        have := (hval' c'' hc'').symm.trans (hall _ (hcomp hcompl _ hmem))
        simp at this

end Testers

/-! ## The model condition -/

/-- **The datatype theory's model condition holds** in every model of the table whose datatype
    functions are those generated for the blocks `blocks`. -/
theorem DatatypeEnv.ofFactory_model {F : Lambda.Factory CoreLParams} {tc : TyConstrInterp}
    [TyConstrInterp.AllInhabited tc] {op : OpInterp tc} (hI : Factory.InterpConsistent tc op F)
    (hC : ConstrInterpConsistent tc op F) {blocks : List (List (LDatatype Unit))}
    (hD : DatatypeFuncs F blocks) :
    (DatatypeEnv.ofFactory F blocks.flatten).Model F tc op := by
  have hspec := ofFactory_spec F blocks.flatten
  refine ⟨hC, ?_, ?_, ?_, ?_, ?_, fun _ _ ht => testerModeled_of_generated hI hC hD ht, ?_⟩
  · -- Each known constructor is a constructor of the table whose inputs mention only type
    -- variables of its output.
    intro c n hk
    obtain ⟨f, hf, rfl, hconstr, hlen⟩ := hspec.ctors c n hk
    refine ⟨f, Factory.getElem?_of_mem_toArray F f hf, hconstr, hlen, ?_⟩
    obtain ⟨d, -, c', -, rfl, hscoped⟩ := constr_generated hD hf hconstr
    intro a ha x hx
    rw [ListMap.values_eq_map_snd] at ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    simp only [constrFunc, freeVars_dataDefault]
    exact hscoped p hp x hx
  · -- Constructors giving a common type are constructors of one datatype.
    intro c c' n n' f f' _ _ hF hF' S S' hS
    obtain ⟨d, hd, k, -, rfl, -⟩ :=
      constr_generated hD (Factory.getElem?_is_some_implies_mem hF)
        (hspec.ctors c n ‹_› |>.elim fun g ⟨hg, hgn, hgc, _⟩ => by
          rw [← hgn, Factory.getElem?_of_mem_toArray F g hg] at hF; cases hF; exact hgc)
    obtain ⟨d', hd', k', -, rfl, -⟩ :=
      constr_generated hD (Factory.getElem?_is_some_implies_mem hF')
        (hspec.ctors c' n' ‹_› |>.elim fun g ⟨hg, hgn, hgc, _⟩ => by
          rw [← hgn, Factory.getElem?_of_mem_toArray F g hg] at hF'; cases hF'; exact hgc)
    simp only [constrFunc, dataDefault, data, LMonoTy.subst_tcons] at hS ⊢
    have hname := (LMonoTy.tcons.inj hS).1
    rw [← allDatatypes_toArray] at hd hd'
    rw [hD.names.eq_of_name_eq hd hd' hname]
  · -- Testers are annotated `A → bool`.
    intro t info ht m ty hop
    obtain ⟨f, hf, rfl, ⟨a, ha⟩, -⟩ := hspec.testers t info ht
    obtain ⟨S, rfl⟩ := ops_op_inst (Factory.getElem?_of_mem_toArray F f hf) hop
    rw [ha]
    exact ⟨a.subst S, by simp [LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.arrow,
      LMonoTy.bool]⟩
  · -- Selectors are annotated as functions.
    intro o info ho m ty hop
    obtain ⟨ctor, idx⟩ := info
    obtain ⟨f, hf, rfl, d, -, c, -, a, -, -, S, hin, hout, -⟩ := selector_facts hD ho
    obtain ⟨S', rfl⟩ := ops_op_inst (Factory.getElem?_of_mem_toArray F f hf) hop
    refine ⟨((dataDefault d).subst S).subst S', (a.2.subst S).subst S', ?_⟩
    simp only [sigOf, hin, hout, LMonoTy.mkArrow', LMonoTy.subst_tcons_map, List.map_cons,
      List.map_nil, LMonoTy.arrow]
  · -- Siblings take the annotations the tester takes.
    intro t info ht s hs m ty hop
    obtain ⟨f, hf, rfl, -, sibs, -, hsib, -⟩ := hspec.testers t info ht
    obtain ⟨g, hg, hgn, hgσ⟩ := (hsib s hs).2
    obtain ⟨S, rfl⟩ := ops_op_inst (Factory.getElem?_of_mem_toArray F f hf) hop
    have hgF := Factory.getElem?_of_mem_toArray F g hg
    rw [hgn] at hgF
    exact .op_in hgF (by rw [← hgσ]; rfl)
  · -- A selector applied to an application of its constructor gives the field.
    intro o ctor idx hsel m ty r hop f hF hfc _
    obtain ⟨fo, hfo, rfl, d, hd, c, hc, a, ha, rfl, S1, hin, hout, hev⟩ := selector_facts hD hsel
    have hFo := Factory.getElem?_of_mem_toArray F fo hfo
    obtain ⟨So, hSo⟩ := ops_op_inst hFo hop
    have hsig : sigOf fo = .arrow ((dataDefault d).subst S1) (a.2.subst S1) := by
      simp only [sigOf, hin, hout, LMonoTy.mkArrow'_cons, LMonoTy.mkArrow'_nil]
    rw [hsig] at hSo
    simp only [Option.some.injEq, LMonoTy.arrow, LMonoTy.subst_tcons_map, List.map_cons,
      List.map_nil, LMonoTy.tcons.injEq, List.cons.injEq, true_and, and_true] at hSo
    obtain ⟨rfl, rfl⟩ := hSo
    obtain ⟨d₁, hd₁, c₁, hc₁, rfl, -⟩ :=
      constr_generated hD (Factory.getElem?_is_some_implies_mem hF) hfc
    have hname : c₁.name.name = c.name.name := Factory.getElem?_name hF
    have hsame : d₁.name = d.name → d₁ = d := fun h => hD.names.eq_of_name_eq
      (by rw [allDatatypes_toArray]; exact hd₁) (by rw [allDatatypes_toArray]; exact hd) h
    obtain ⟨b, hb, hdb, -⟩ := generated_of_datatype hD hd
    have hscoped := checkConstructorArgVarsScoped_sound b (hD.checked b hb).2 d hdb c hc
    refine ⟨fun S hS => ?_, fun vt vt' h hi args => ?_⟩
    · have hn : d₁.name = d.name := by
        simp only [constrFunc, dataDefault, data, LMonoTy.subst_tcons_map,
          LMonoTy.tcons.injEq] at hS
        exact hS.1.symm
      obtain rfl := hsame hn
      have hargs := ctor_unique hD hd hc hc₁ hname
      have hpt := dataDefault_subst_pointwise (S₃ := S) hS
      simp only [constrFunc, hargs, List.getElem?_map, ha, Option.map_some, Option.some.injEq]
      exact (LMonoTy.subst_subst_of_pointwise S1 So S a.2 fun x hx =>
        hpt x (hscoped a (List.mem_of_getElem? ha) x hx)).symm
    · have hn : d₁.name = d.name := by
        have h' := h
        simp only [constrFunc, dataDefault, data, LMonoTy.subst_tcons_map, LMonoTy.substTyVars,
          LSort.tcons.injEq] at h'
        exact h'.1
      obtain rfl := hsame hn
      have hargs := ctor_unique hD hd hc hc₁ hname
      -- One substitution for the selector's instance.
      obtain ⟨τ, hτ⟩ := LMonoTy.exists_subst_subst So S1
        (.tcons "" (dataDefault d₁ :: c.args.map Prod.snd))
      simp only [LMonoTy.subst_tcons_map, List.map_cons, LMonoTy.tcons.injEq, List.cons.injEq,
        true_and, List.map_map] at hτ
      obtain ⟨hτd, hτa⟩ := hτ
      have hτr : (a.2.subst S1).subst So = a.2.subst τ := by
        have := List.map_eq_map_iff.mp hτa a (List.mem_of_getElem? ha)
        simpa using this
      revert h hi
      rw [hτd, hτr]
      intro hi h
      -- The constructor's valuation and the instance's agree on the datatype's parameters.
      have hO : (constrFunc (T := CoreLParams) c₁ d₁).output.substTyVars vt' =
          (constrFunc (T := CoreLParams) c₁ d₁).output.substTyVars (substVal vt τ) :=
        h.trans (substTyVars_substVal vt τ (dataDefault d₁))
      have hagree : ∀ x ∈ d₁.typeArgs, vt' x = substVal vt τ x := fun x hx =>
        substTyVars_agree (dataDefault d₁) hO x (by rw [freeVars_dataDefault]; exact hx)
      have hIn : (constrFunc (T := CoreLParams) c₁ d₁).inputs.values.map (LMonoTy.substTyVars vt') =
          (constrFunc (T := CoreLParams) c₁ d₁).inputs.values.map (LMonoTy.substTyVars (substVal vt τ)) := by
        apply List.map_congr_left
        intro t ht
        rw [ListMap.values_eq_map_snd] at ht
        simp only [constrFunc, hargs] at ht
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
        exact substTyVars_congr _ fun x hx => hagree x (hscoped p hp x hx)
      have hL : (((constrFunc (T := CoreLParams) c₁ d₁).inputs.map Prod.snd).map (LMonoTy.subst τ)).map
            (LMonoTy.substTyVars vt) =
          (constrFunc (T := CoreLParams) c₁ d₁).inputs.values.map (LMonoTy.substTyVars (substVal vt τ)) := by
        rw [List.map_map, ListMap.values_eq_map_snd]
        exact List.map_congr_left fun t _ => substTyVars_substVal vt τ t
      -- The constructor applied to free variables with the arguments' values.
      let D := HList.cast hL.symm (HList.cast hIn args)
      obtain ⟨fv, hfv⟩ := realizes_exists vt 0 _ D
      obtain ⟨hX, _, hL', hden⟩ := ctorFree_den op (constrFunc (T := CoreLParams) c₁ d₁) τ vt fv D hfv
      have htys : (((constrFunc (T := CoreLParams) c₁ d₁).inputs.map Prod.snd).map (LMonoTy.subst τ))[idx]? =
          some (a.2.subst τ) := by
        simp [constrFunc, hargs, ha]
      have hXname : (⟨(constrFunc (T := CoreLParams) c₁ d₁).name.name, ()⟩ : CoreIdent) = c.name := by
        simp only [constrFunc, hname]
      -- The selector's evaluator at it.
      have hres := destructorEval_ctor (d := d₁) hc idx default default
        (some (.mkArrow' ((constrFunc (T := CoreLParams) c₁ d₁).output.subst τ)
          (((constrFunc (T := CoreLParams) c₁ d₁).inputs.map Prod.snd).map (LMonoTy.subst τ))))
        (xs := freeArgs 0 (((constrFunc (T := CoreLParams) c₁ d₁).inputs.map Prod.snd).map (LMonoTy.subst τ)))
        (y := .fvar default (argName idx) (some (a.2.subst τ)))
        (by rw [freeArgs_getElem?, htys]; simp)
      rw [← hXname] at hres
      have hmemF : fo.name.name ∈ F := Factory.getElem?_some_implies_mem hFo
      have hget := Factory.getElem?_some_getElem hFo
      have hICE := hI.2 fo.name.name hmemF _ (by rw [hget, hev])
      rw [hget] at hICE
      have key := hICE vt fv default So _ _ hres
      simp only at key
      generalize hIg : (fo.inputs.map Prod.snd).map (LMonoTy.subst So) = Ig at key
      generalize hOg : fo.output.subst So = Og at key
      rw [hin] at hIg
      rw [hout, hτr] at hOg
      simp only [List.map_cons, List.map_nil, hτd] at hIg
      subst hIg hOg
      have key2 := key (List.forall_mem_singleton.2
        (LExpr.ctorsIn_mkApp (T := CoreLParams) default LExpr.ctorsIn_op
          (freeArgs_ctorsIn 0 _))) LExpr.ctorsIn_fvar
        (.cons hX .nil) .fvar
      have hval : (op fo.name.name (arrowS (LMonoTy.substTyVars vt ((dataDefault d₁).subst τ))
            (LMonoTy.substTyVars vt (a.2.subst τ))) :
            SortDenote tc _ → SortDenote tc _) (LExpr.denote tc op fv vt .nil _ _ hX) =
          fv (argName idx) ((a.2.subst τ).substTyVars vt) := key2.symm
      have hXeq : LExpr.denote tc op fv vt .nil _ _ hX = cast (congrArg (SortDenote tc) h)
          (constrApp tc op (constrFunc (T := CoreLParams) c₁ d₁) vt' args) := by
        have hD' : HList.cast hL' D = HList.cast hIn args := by
          simp only [D]; rw [hlist_cast_cast]; rfl
        rw [hden, constrApp_congr op _ hO hIn args, cast_cast, hD']
        rfl
      rw [← hXeq]
      refine hval.trans ?_
      have hi' : ((((constrFunc (T := CoreLParams) c₁ d₁).inputs.map Prod.snd).map
          (LMonoTy.subst τ)).map (LMonoTy.substTyVars vt))[idx]? =
          some ((a.2.subst τ).substTyVars vt) := by
        rw [List.getElem?_map, htys]; rfl
      have hreal := realizes_get 0 _ D hfv idx (a.2.subst τ) hi' htys
      rw [Nat.zero_add] at hreal
      rw [hreal]
      exact (hlist_get_cast hL.symm (HList.cast hIn args) (hL ▸ hi')).trans
        (hlist_get_cast hIn args hi)

end -- public section

end Core.ContextualRewrite
