/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SSATypingStmts
public import Strata.Transform.SSA.SSACoreProgram
import Strata.Transform.SSA.SSATyping
import Strata.Languages.Core.ProcedureProps
import Strata.Util.OrderedSetProps
import all Strata.Util.OrderedSet
import all Strata.Languages.Core.Typing.Props.TypingSpecProps

/-! # The SSA phase keeps a procedure well typed, closed over its entry names

The SSA phase of a procedure `q` (`Core.WP.ssaProc`) renames each parameter to a fresh entry
name and each `old g` to the entry name of `g` (`entryRen`), and emits an obligation procedure
without parameters whose body reads the entry names. Closed over its entry names at the types
of the parameters they rename (`entrySig`), as outputs, that procedure is well typed
(`ssaProc_wellTyped`) in the context `q` is typed in, when every constructor of the factory the
phase evaluates under is one of that context at its signature.

Key definitions: `entryRen`, `entrySig`.
Key theorem: `ssaProc_wellTyped`. -/

public section

namespace Core.Specification.Analysis.WPPipeline

open Core Lambda TypeSpec SimplifyTyping Imperative Imperative.WP

/-- Renaming `a` to `b` makes `b` the current name of `a`. -/
private theorem Ren.get_set_self (ρ : Ren Expression) (a b : CoreIdent) :
    Ren.get (Ren.set ρ a b) a = b := by
  simp [Ren.get, Ren.set]

/-- Renaming `a` keeps the current name of every other name. -/
private theorem Ren.get_set_ne (ρ : Ren Expression) {a y : CoreIdent} (b : CoreIdent) (h : a ≠ y) :
    Ren.get (Ren.set ρ a b) y = Ren.get ρ y := by
  simp [Ren.get, Ren.set, h]

/-- The first occurrences of a list's elements are distinct. -/
private theorem eraseDups_nodup (xs : List CoreIdent) :
    (Strata.Util.OrderedSet.eraseDups xs).Nodup := by
  have h : ∀ (l : List CoreIdent) (s : Strata.Util.OrderedSet CoreIdent),
      Strata.Util.OrderedKeyedSetWF s →
        Strata.Util.OrderedKeyedSetWF (l.foldl Strata.Util.OrderedSet.insert s) := by
    intro l
    induction l with
    | nil => exact fun _ hs => hs
    | cons b t ih => exact fun s hs => ih _ (hs.insert_wf b)
  unfold Strata.Util.OrderedSet.eraseDups Strata.Util.OrderedSet.toList
  simpa using
    (h xs Strata.Util.OrderedSet.empty Strata.Util.OrderedKeyedSetWF.empty_wf).nodupKeys

/-- Renaming each `a` of `al` to the current name of its `x`: when no `a` is an `x` and equal
    `a`s have equal `x`s, the current name of an `a` is that of its `x` before, and the other
    names keep theirs. -/
private theorem aliasFold_get : ∀ (al : List (CoreIdent × CoreIdent)) (ρ : Ren Expression),
    (∀ a ∈ al, ∀ b ∈ al, a.1 ≠ b.2) → (∀ a ∈ al, ∀ b ∈ al, a.1 = b.1 → a.2 = b.2) →
    (∀ y, y ∉ al.map (·.1) → Ren.get (al.foldl (fun (ρ : Ren Expression) q =>
      Ren.set ρ q.1 (Ren.get ρ q.2)) ρ) y = Ren.get ρ y) ∧
    ∀ a ∈ al, Ren.get (al.foldl (fun (ρ : Ren Expression) q =>
      Ren.set ρ q.1 (Ren.get ρ q.2)) ρ) a.1 = Ren.get ρ a.2
  | [], _, _, _ => ⟨fun _ _ => rfl, nofun⟩
  | (a, x) :: al, ρ, h1, h2 => by
    obtain ⟨ih1, ih2⟩ := aliasFold_get al (Ren.set ρ a (Ren.get ρ x))
      (fun p hp q hq => h1 p (.tail _ hp) q (.tail _ hq))
      (fun p hp q hq => h2 p (.tail _ hp) q (.tail _ hq))
    have hax : a ≠ x := h1 (a, x) List.mem_cons_self (a, x) List.mem_cons_self
    simp only [List.foldl_cons]
    refine ⟨fun y hy => ?_, fun q hq => ?_⟩
    · simp only [List.map_cons, List.mem_cons, not_or] at hy
      rw [ih1 y hy.2, Ren.get_set_ne _ _ (Ne.symm hy.1)]
    · rcases List.mem_cons.1 hq with rfl | hq
      · by_cases hm : a ∈ al.map (·.1)
        · obtain ⟨p, hp, hpa⟩ := List.mem_map.1 hm
          have e := ih2 p hp
          rw [hpa, h2 p (.tail _ hp) (a, x) List.mem_cons_self hpa,
            Ren.get_set_ne _ _ hax] at e
          exact e
        · rw [ih1 a hm, Ren.get_set_self]
      · rw [ih2 q hq, Ren.get_set_ne _ _ (h1 (a, x) List.mem_cons_self q (.tail _ hq))]

/-- Renaming each name of `l` to a fresh name with its own name as base (`f`, from the counter
    `n`): the counter does not decrease, the other names keep their current names, each name of
    `l` gets a fresh name with a counter from `n`, and distinct names of `l` get distinct names. -/
private theorem paramFold_get (f : Ren Expression × Nat → CoreIdent → Ren Expression × Nat)
    (hf : ∀ ρ n x, ∃ k, n ≤ k ∧
      f (ρ, n) x =
        (Ren.set ρ x (freshName (P := Expression) (WPOps.name (P := Expression) x) k), k + 1)) :
    ∀ (l : List CoreIdent) (ρ : Ren Expression) (n : Nat),
      n ≤ (l.foldl f (ρ, n)).2 ∧
      (∀ y, y ∉ l → Ren.get (l.foldl f (ρ, n)).1 y = Ren.get ρ y) ∧
      (∀ x ∈ l, ∃ b k, n ≤ k ∧ Ren.get (l.foldl f (ρ, n)).1 x = freshName (P := Expression) b k) ∧
      (l.Nodup → (l.map (Ren.get (l.foldl f (ρ, n)).1)).Nodup)
  | [], _, _ => ⟨Nat.le_refl _, fun _ _ => rfl, nofun, fun _ => List.nodup_nil⟩
  | z :: l, ρ, n => by
    obtain ⟨j, hj, he⟩ := hf ρ n z
    simp only [List.foldl_cons, he]
    obtain ⟨h1, h2, h3, h4⟩ := paramFold_get f hf l
      (Ren.set ρ z (freshName (WPOps.name (P := Expression) z) j)) (j + 1)
    have hz : z ∉ l →
        Ren.get (l.foldl f (Ren.set ρ z (freshName (WPOps.name (P := Expression) z) j),
          j + 1)).1 z =
        freshName (WPOps.name (P := Expression) z) j := fun hz => by rw [h2 z hz, Ren.get_set_self]
    refine ⟨by omega, fun y hy => ?_, fun x hx => ?_, fun hnd => ?_⟩
    · rw [List.mem_cons, not_or] at hy
      rw [h2 y hy.2, Ren.get_set_ne _ _ (Ne.symm hy.1)]
    · by_cases hxl : x ∈ l
      · obtain ⟨b, k, hk, e⟩ := h3 x hxl
        exact ⟨b, k, by omega, e⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨_, j, hj, hz hxl⟩
        · exact absurd hx hxl
    · obtain ⟨hzl, hnd⟩ := List.nodup_cons.1 hnd
      refine List.nodup_cons.2 ⟨fun hm => ?_, h4 hnd⟩
      obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hm
      obtain ⟨b, k, hk, e⟩ := h3 x hx
      rw [hz hzl, e] at hxe
      have := freshName_counter_inj hxe
      omega

/-- The entry renaming the SSA phase gives the procedure `q` with body `lay`, its fresh names
    avoiding the names of `G`: each parameter to a fresh entry name, then each `old g` of an
    in-out parameter `g` to the entry name of `g` (`Imperative.WP.ssaEntryRen`). -/
@[expose] def entryRen (G : IdSet Expression) (q : Procedure) (lay : Statements) :
    Ren Expression :=
  (ssaEntryRen (inputAvoid G q.paramTys lay) q.entryParams q.oldAliases 0).1

/-- The monotype `q` declares its parameter or `old` name `x` at. -/
@[expose] def paramMonoTy (q : Procedure) (x : CoreIdent) : LMonoTy :=
  ((Tys.get? (P := Expression) q.paramTys x).map LTy.toMonoTypeUnsafe).getD .bool

/-- The entry names of the parameters of `q` with body `lay`, each at the monotype of the
    parameter it renames. -/
@[expose] def entrySig (G : IdSet Expression) (q : Procedure) (lay : Statements) :
    @LMonoTySignature Unit :=
  q.entryParams.map fun x => (Ren.get (entryRen G q lay) x, paramMonoTy q x)

section Header

variable {P : Program} {C : LContext CoreLParams} {q : Procedure}

/-- An alias `(old g, g)` of `q` names an in-out parameter `g`, an input, and `old g` is not a
    parameter. -/
private theorem oldAlias_facts (hq : ProcWellTyped P C [] q) {a : CoreIdent × CoreIdent}
    (h : a ∈ q.oldAliases) :
    ∃ t, (a.2, t) ∈ q.header.getInoutParams.toList ∧ a.1 = CoreIdent.mkOld a.2.name ∧
      a.2 ∈ q.header.inputs.keys ∧ a.1 ∉ q.header.inputs.keys ++ q.header.outputs.keys := by
  obtain ⟨⟨g, t⟩, hg, rfl⟩ := List.mem_map.1 h
  have hk := ((q.header.mem_keys_getInoutParams g).1
    (ListMap.keys_eq_map_fst _ ▸ List.mem_map_of_mem (f := Prod.fst) hg)).1
  exact ⟨t, hg, rfl, hk, hq.oldNamesFresh g hk⟩

/-- The parameters of `q` are its inputs and outputs. -/
private theorem mem_entryParams {x : CoreIdent} :
    x ∈ q.entryParams ↔ x ∈ q.header.inputs.keys ++ q.header.outputs.keys := by
  simp only [Procedure.entryParams, Strata.Util.OrderedSet.mem_eraseDups, ListMap.keys_eq_map_fst,
    List.mem_append]
  exact (congrArg (x ∈ ·) (List.map_append (f := Prod.fst) (l₁ := q.header.inputs)
    (l₂ := q.header.outputs))).to_iff.trans List.mem_append

/-- **The entry renaming of `q`** renames each `old g` as `g`, and distinct parameters to
    distinct names. -/
private theorem entryRen_facts (hq : ProcWellTyped P C [] q) (G : IdSet Expression)
    (lay : Statements) :
    (∀ g t, (g, t) ∈ q.header.getInoutParams.toList →
      Ren.get (entryRen G q lay) (CoreIdent.mkOld g.name) = Ren.get (entryRen G q lay) g) ∧
    (q.entryParams.map (Ren.get (entryRen G q lay))).Nodup := by
  have hal1 : ∀ a ∈ q.oldAliases, ∀ b ∈ q.oldAliases, a.1 ≠ b.2 := fun a ha b hb he => by
    obtain ⟨-, -, -, -, hn⟩ := oldAlias_facts hq ha
    obtain ⟨-, -, -, hb2, -⟩ := oldAlias_facts hq hb
    exact hn (he ▸ List.mem_append_left _ hb2)
  have hal2 : ∀ a ∈ q.oldAliases, ∀ b ∈ q.oldAliases, a.1 = b.1 → a.2 = b.2 :=
    fun a ha b hb he => by
      obtain ⟨-, -, ha1, -, -⟩ := oldAlias_facts hq ha
      obtain ⟨-, -, hb1, -, -⟩ := oldAlias_facts hq hb
      exact CoreIdent.eq_of_mkOld_eq (ha1 ▸ hb1 ▸ he)
  have hnp : ∀ y ∈ q.header.inputs.keys ++ q.header.outputs.keys, y ∉ q.oldAliases.map (·.1) :=
    fun y hy hm => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
      obtain ⟨-, -, -, -, hn⟩ := oldAlias_facts hq ha
      exact hn hy
  unfold entryRen ssaEntryRen
  dsimp only
  obtain ⟨hA1, hA2⟩ := aliasFold_get q.oldAliases _ hal1 hal2
  obtain ⟨-, -, -, hP⟩ := paramFold_get (fun (r : Ren Expression × Nat) x =>
      let f := freshIn (inputAvoid G q.paramTys lay) (WPOps.name (P := Expression) x) r.2
      (Ren.set r.1 x f.1, f.2)) (fun ρ n x =>
    (freshIn_spec (inputAvoid G q.paramTys lay) (WPOps.name (P := Expression) x) n).imp
      fun _ ⟨hk, hle, _⟩ => ⟨hle, by rw [hk]⟩) q.entryParams [] 0
  refine ⟨fun g t hg => ?_, ?_⟩
  · have hgo : (CoreIdent.mkOld g.name, g) ∈ q.oldAliases := List.mem_map.2 ⟨(g, t), hg, rfl⟩
    obtain ⟨-, -, -, hgi, -⟩ := oldAlias_facts hq hgo
    have e1 := hA2 _ hgo
    dsimp only at e1
    rw [e1, hA1 g (hnp g (List.mem_append_left _ hgi))]
  · rw [List.map_congr_left fun x hx => hA1 x (hnp x (mem_entryParams.1 hx))]
    exact hP (eraseDups_nodup _)

/-- In a list with distinct keys, a key has one value. -/
private theorem pair_unique : ∀ {l : List (CoreIdent × LMonoTy)}, (l.map Prod.fst).Nodup →
    ∀ {x a b}, (x, a) ∈ l → (x, b) ∈ l → a = b
  | [], _, _, _, _, h, _ => nomatch h
  | (y, c) :: l, hnd, x, a, b, ha, hb => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 ha with ha | ha <;> rcases List.mem_cons.1 hb with hb | hb
    · cases ha; cases hb; rfl
    · cases ha; exact absurd (List.mem_map_of_mem (f := Prod.fst) hb) hnd.1
    · cases hb; exact absurd (List.mem_map_of_mem (f := Prod.fst) ha) hnd.1
    · exact pair_unique hnd.2 ha hb

/-- In a signature with distinct keys, a key is found at its value. -/
private theorem listMap_find?_of_mem : ∀ {m : List (CoreIdent × LMonoTy)}, (m.map Prod.fst).Nodup →
    ∀ {x t}, (x, t) ∈ m → ListMap.find? m x = some t
  | [], _, _, _, h => nomatch h
  | (y, c) :: m, hnd, x, t, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [ListMap.find?]
    rcases List.mem_cons.1 h with h | h
    · cases h; simp
    · have hne : y ≠ x := fun he => hnd.1 (by subst he; exact List.mem_map.2 ⟨_, h, rfl⟩)
      simp only [hne, ↓reduceIte]
      exact listMap_find?_of_mem hnd.2 h

/-- The type a list of typed names records for `x`, when every pair of `x` has it. -/
private theorem tys_get_of_uniform {l : List (CoreIdent × LTy)} {x : CoreIdent} {τ : LTy}
    (hmem : (x, τ) ∈ l) (hall : ∀ p ∈ l, p.1 = x → p.2 = τ) :
    Tys.get? (P := Expression) l x = some τ := by
  unfold Tys.get?
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome
    (p := fun p : CoreIdent × LTy => p.1 == x)).2
    ⟨_, hmem, beq_self_eq_true x⟩)
  rw [hp, Option.map_some, hall p (List.mem_of_find?_eq_some hp)
    (by simpa using List.find?_some hp)]

/-- **The types `q` gives its names**: an input, an output that is not an input, or the `old`
    copy of an in-out parameter has the trivial scheme over the type of its formal. -/
private theorem paramTys_get (hq : ProcWellTyped P C [] q) {x : CoreIdent} {t : LMonoTy}
    (h : (x, t) ∈ q.header.inputs.toList ∨
      (x ∉ q.header.inputs.keys ∧ (x, t) ∈ q.header.outputs.toList) ∨
      (x ∉ q.header.inputs.keys ∧ x ∉ q.header.outputs.keys ∧
        ∃ g, (g, t) ∈ q.header.getInoutParams.toList ∧ x = CoreIdent.mkOld g.name)) :
    Tys.get? (P := Expression) q.paramTys x = some (.forAll [] t) := by
  have hin := ListMap.keys_eq_map_fst _ ▸ hq.inputsNodup
  have hout := ListMap.keys_eq_map_fst _ ▸ hq.outputsNodup
  have kin : ∀ {y s}, (y, s) ∈ q.header.inputs.toList → y ∈ q.header.inputs.keys := fun h =>
    ListMap.keys_eq_map_fst _ ▸ List.mem_map_of_mem (f := Prod.fst) h
  have kout : ∀ {y s}, (y, s) ∈ q.header.outputs.toList → y ∈ q.header.outputs.keys := fun h =>
    ListMap.keys_eq_map_fst _ ▸ List.mem_map_of_mem (f := Prod.fst) h
  have gin : ∀ {g s}, (g, s) ∈ q.header.getInoutParams.toList → (g, s) ∈ q.header.inputs.toList :=
    fun h => (List.mem_filter.1 h).1
  have hold : ∀ {g s}, (g, s) ∈ q.header.getInoutParams.toList →
      CoreIdent.mkOld g.name ∉ q.header.inputs.keys ++ q.header.outputs.keys :=
    fun h => hq.oldNamesFresh _ (kin (gin h))
  unfold Procedure.paramTys
  refine tys_get_of_uniform ?_ fun p hp hpx => ?_
  · rcases h with h | ⟨-, h⟩ | ⟨-, -, g, hg, rfl⟩
    · exact List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_append_left _ h, rfl⟩)
    · exact List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_append_right _ h, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.2 ⟨_, hg, rfl⟩)
  rcases List.mem_append.1 hp with hp | hp
  · obtain ⟨⟨y, s⟩, hy, rfl⟩ := List.mem_map.1 hp
    simp only at hpx ⊢
    subst hpx
    rcases List.mem_append.1 hy with hy | hy
    · rcases h with h | ⟨hn, -⟩ | ⟨hn, -⟩
      · rw [pair_unique hin hy h]
      all_goals exact absurd (kin hy) hn
    · rcases h with h | ⟨-, h⟩ | ⟨-, hn, -⟩
      · rw [hq.inoutTypesEqual _ _ _ h (listMap_find?_of_mem hout hy)]
      · rw [pair_unique hout hy h]
      · exact absurd (kout hy) hn
  · obtain ⟨⟨g', s⟩, hg', rfl⟩ := List.mem_map.1 hp
    simp only at hpx ⊢
    rcases h with h | ⟨-, h⟩ | ⟨-, -, g, hg, rfl⟩
    · exact absurd (hpx ▸ List.mem_append_left _ (kin h)) (hold hg')
    · exact absurd (hpx ▸ List.mem_append_right _ (kout h)) (hold hg')
    · rw [CoreIdent.eq_of_mkOld_eq hpx] at hg'
      rw [pair_unique hin (gin hg') (gin hg)]

end Header

section Proc

variable {P : Program} {C : LContext CoreLParams} {q : Procedure}

/-- A procedure without inputs scopes its body by its outputs alone. -/
private theorem procBodyScopes_noInputs_find? {Q : Procedure} (hi : Q.header.inputs = [])
    (x : CoreIdent) :
    (procBodyScopes [] Q).find? x = (formalsScope Q.header.outputs).find? x := by
  have hg : Q.header.getInoutParams = [] := by
    unfold Procedure.Header.getInoutParams Core.getInoutParams
    rw [hi]
    rfl
  have e1 : (formalsScope ([] : @LMonoTySignature Unit)).find? x = none :=
    formalsScope_find?_of_not_mem _ nofun
  have e2 : (formalsScope (oldInoutSig (ListMap.toList ([] : @LMonoTySignature Unit)))).find? x =
      none := formalsScope_find?_of_not_mem _ nofun
  rw [procBodyScopes_find?, hg, hi, e1, e2]
  cases (formalsScope Q.header.outputs).find? x <;> rfl

/-- A type of an input or output of `q` that `q` records for `x` is the monotype of `x`, and
    it is well kinded and ground. -/
private theorem param_facts (hq : ProcWellTyped P C [] q) (hta : q.header.typeArgs = [])
    {x : CoreIdent} {t : LMonoTy} (hin : t ∈ q.header.inputs.values ++ q.header.outputs.values)
    (hget : Tys.get? (P := Expression) q.paramTys x = some (.forAll [] t)) :
    paramMonoTy q x = t ∧ C.WellKindedTy t ∧ t.freeVars = [] := by
  refine ⟨by simp [paramMonoTy, hget, LTy.toMonoTypeUnsafe], hq.signatureWellKinded t hin,
    List.eq_nil_iff_forall_not_mem.2 fun v hv => ?_⟩
  have := hq.noUndeclaredVars v (by
    rcases List.mem_append.1 hin with h | h
    · exact List.mem_append_left _ (LMonoTys.freeVars_mem_subset h hv)
    · exact List.mem_append_right _ (LMonoTys.freeVars_mem_subset h hv))
  rw [hta] at this
  exact absurd this List.not_mem_nil

/-- Every parameter of `q` has a well-kinded ground monotype, which `q` gives it. -/
private theorem entryParam_facts (hq : ProcWellTyped P C [] q) (hta : q.header.typeArgs = [])
    {x : CoreIdent} (hx : x ∈ q.entryParams) :
    ∃ t, Tys.get? (P := Expression) q.paramTys x = some (.forAll [] t) ∧
      paramMonoTy q x = t ∧ C.WellKindedTy t ∧ t.freeVars = [] := by
  rcases List.mem_append.1 (mem_entryParams.1 hx) with h | h
  · obtain ⟨⟨y, t⟩, ht, rfl⟩ := List.mem_map.1 (ListMap.keys_eq_map_fst _ ▸ h)
    have hget := paramTys_get hq (.inl ht)
    exact ⟨t, hget, param_facts hq hta (List.mem_append_left _
      (ListMap.values_eq_map_snd _ ▸ List.mem_map.2 ⟨_, ht, rfl⟩)) hget⟩
  · by_cases hi : x ∈ q.header.inputs.keys
    · obtain ⟨⟨y, t⟩, ht, rfl⟩ := List.mem_map.1 (ListMap.keys_eq_map_fst _ ▸ hi)
      have hget := paramTys_get hq (.inl ht)
      exact ⟨t, hget, param_facts hq hta (List.mem_append_left _
        (ListMap.values_eq_map_snd _ ▸ List.mem_map.2 ⟨_, ht, rfl⟩)) hget⟩
    · obtain ⟨⟨y, t⟩, ht, rfl⟩ := List.mem_map.1 (ListMap.keys_eq_map_fst _ ▸ h)
      have hget := paramTys_get hq (.inr (.inl ⟨hi, ht⟩))
      exact ⟨t, hget, param_facts hq hta (List.mem_append_right _
        (ListMap.values_eq_map_snd _ ▸ List.mem_map.2 ⟨_, ht, rfl⟩)) hget⟩

/-- The entry signature has distinct names. -/
private theorem entrySig_nodup (hq : ProcWellTyped P C [] q) (G : IdSet Expression)
    (lay : Statements) : ((entrySig G q lay).map Prod.fst).Nodup := by
  rw [entrySig, List.map_map]
  exact (entryRen_facts hq G lay).2

/-- The entry name of a parameter has its monotype in the scope of the entry signature. -/
private theorem entrySig_find? (hq : ProcWellTyped P C [] q) (G : IdSet Expression)
    (lay : Statements) {x : CoreIdent} (hx : x ∈ q.entryParams) :
    (formalsScope (entrySig G q lay)).find? (Ren.get (entryRen G q lay) x) =
      some (.forAll [] (paramMonoTy q x)) :=
  formalsScope_find?_of_mem _ (ListMap.keys_eq_map_fst _ ▸ entrySig_nodup hq G lay)
    (List.mem_map.2 ⟨x, hx, rfl⟩)

/-- **The SSA phase keeps a procedure well typed, closed over its entry names.** Let `q` be well
    typed in the context `C` with no type parameter, with the structured body `lay` well typed
    under a typing that gives each parameter and `old` copy the type `q` gives it
    (`ObligationExtraction.WPPipelineEntryWellTyped`). When every constructor of the factory
    `fac` is one of `C` at its signature, the obligation procedure `ssaProc fac G q` gives, with
    the entry signature added to its outputs, is well typed in `C`. -/
theorem ssaProc_wellTyped {fac : Lambda.Factory CoreLParams}
    (hctor : ∀ n as s, fac.isGroundConstr n as s = Bool.true →
      C.functions.isGroundConstr n as s = Bool.true)
    {P' : Program} {G : IdSet Expression} {lay : Statements} {o : Bool}
    (hq : ProcWellTyped P C [] q) (hta : q.header.typeArgs = []) (hb : q.body = .structured lay o)
    (hent : ∃ Γ, Statements.WellTyped Γ lay ∧ ∀ x ∈ Block.freeVars lay, ∀ T, Γ x = some T →
      x ∈ q.entryParams ∨ x ∈ q.oldAliases.map (·.1) →
        Tys.get? (P := Expression) q.paramTys x = some T)
    {d : Decl} (h : Core.WP.ssaProc fac G q = .ok (some d)) :
    ∃ Q md, d = .proc Q md ∧ Q.header.name = q.header.name ∧ ProcWellTyped P' C []
      { Q with header := { Q.header with outputs := Q.header.outputs ++ entrySig G q lay } } := by
  unfold Core.WP.ssaProc at h
  rw [hb] at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  split at h
  · cases h
  rename_i r hss
  simp only [Except.ok.injEq, Option.some.injEq] at h
  subst h
  refine ⟨_, _, rfl, rfl, ?_⟩
  obtain ⟨ρ0, so⟩ := r
  simp only [Core.WP.ssaLoopFree] at hss
  obtain ⟨hρ0, hbody⟩ := ssaEntry_ok hss
  obtain ⟨s1, h1, -⟩ := ssaBody_ok hbody
  change ρ0 = entryRen G q lay at hρ0
  subst hρ0
  have hspec := ssaEntryRen_spec (inputAvoid G q.paramTys lay) q.entryParams q.oldAliases 0
    (Procedure.oldAliases_mem q)
  obtain ⟨Γ, ⟨⟨hR0, hC0, hW0⟩, -⟩, hty⟩ := hent
  have hty' : ∀ x ∈ Block.freeVars lay, ∀ T, Γ x = some T → x ∈ (entryRen G q lay).map (·.1) →
      Tys.get? (P := Expression) q.paramTys x = some T := fun x hx T hT hk => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk
    exact hty p.1 hx T hT (hspec.2.1 p hp).2
  have hI := ssaEntry_initsTyped_renamed (typedOpLaws _) hss hW0 hR0 hty'
  have hC := ssaEntry_condsTyped_renamed (typedOpLaws _) hss hW0 hR0 hC0 hty'
  have hbt := hq.bodyTyped
  rw [hb] at hbt
  obtain ⟨_, tsF, _, hW⟩ := hbt
  have hG : stmtsCollect annotTyVars LMonoTy.freeVars lay = [] := by
    have h0 : procCollect annotTyVars LMonoTy.freeVars q = [] :=
      List.eq_nil_iff_forall_not_mem.2 fun v hv => by
        simpa [hta] using hq.annotTyVarsBound v hv
    simp only [procCollect, bodyCollect, hb, List.append_eq_nil_iff] at h0
    exact h0.2
  -- The current value of a renamed name.
  have hlook : ∀ x, x ∈ q.entryParams ∨ x ∈ q.oldAliases.map (·.1) →
      (entryMap (P := Expression) q.paramTys (entryRen G q lay))[x]? =
        some (.name (Ren.get (entryRen G q lay) x) (Tys.get? (P := Expression) q.paramTys x)) :=
    fun x hx => by
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome
        (p := fun p : CoreIdent × CoreIdent => p.1 == x)).2
          (by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hspec.2.2 x hx)
              exact ⟨p, hp, beq_self_eq_true _⟩))
      unfold entryRen
      rw [entryMap_lookup (P := Expression), hp]
      simp [Ren.get, hp]
  let Qc : Procedure :=
    { header := { name := q.header.name, typeArgs := [], inputs := [], outputs := entrySig G q lay }
      spec := { preconditions := [], postconditions := [] }
      body := .structured so.out false }
  have hots : ∀ y, (procBodyScopes [] Qc).find? y = (formalsScope (entrySig G q lay)).find? y :=
    procBodyScopes_noInputs_find? (Q := Qc) rfl
  have hR : SRel C (procBodyScopes [] q) (procBodyScopes [] Qc)
      (entryMap (P := Expression) q.paramTys (entryRen G q lay)) := by
    intro x τ hx
    have hfin := procBodyScopes_find?_some (ts := []) rfl hq.inputsNodup hq.outputsNodup hx
    have key : ∀ z t, z ∈ q.entryParams → x ∈ q.entryParams ∨ x ∈ q.oldAliases.map (·.1) →
        Ren.get (entryRen G q lay) x = Ren.get (entryRen G q lay) z →
        Tys.get? (P := Expression) q.paramTys x = some (.forAll [] t) →
        Tys.get? (P := Expression) q.paramTys z = some (.forAll [] t) →
        ∃ T, LTy.forAll [] t = .forAll [] T ∧ C.WellKindedTy T ∧ T.freeVars = [] ∧ ∃ v,
          (entryMap (P := Expression) q.paramTys (entryRen G q lay))[x]? = some v ∧
            SValOK C (procBodyScopes [] Qc) T v := fun z t hz hx' he hgx hgz => by
      obtain ⟨t', hgz', hm, hk, hg⟩ := entryParam_facts hq hta hz
      rw [hgz] at hgz'
      cases hgz'
      refine ⟨t, rfl, hk, hg, _, hlook x hx', hgx, ?_⟩
      rw [hots, he, entrySig_find? hq G lay hz, hm]
    rcases hfin with ⟨t, ht, rfl⟩ | ⟨hni, t, ht, rfl⟩ | ⟨hni, hno, g, t, hg, rfl, rfl⟩
    · have hxp : x ∈ q.entryParams := mem_entryParams.2 (List.mem_append_left _
        (ListMap.keys_eq_map_fst _ ▸ List.mem_map.2 ⟨_, ht, rfl⟩))
      have hget := paramTys_get hq (.inl ht)
      exact key x t hxp (.inl hxp) rfl hget hget
    · have hxp : x ∈ q.entryParams := mem_entryParams.2 (List.mem_append_right _
        (ListMap.keys_eq_map_fst _ ▸ List.mem_map.2 ⟨_, ht, rfl⟩))
      have hget := paramTys_get hq (.inr (.inl ⟨hni, ht⟩))
      exact key x t hxp (.inl hxp) rfl hget hget
    · have hgi : (g, t) ∈ q.header.inputs.toList := (List.mem_filter.1 hg).1
      have hgp : g ∈ q.entryParams := mem_entryParams.2 (List.mem_append_left _
        (ListMap.keys_eq_map_fst _ ▸ List.mem_map.2 ⟨_, hgi, rfl⟩))
      exact key g t hgp (.inr (List.mem_map.2 ⟨_, List.mem_map.2 ⟨(g, t), hg, rfl⟩, rfl⟩))
        ((entryRen_facts hq G lay).1 g t hg)
        (paramTys_get hq (.inr (.inr ⟨hni, hno, g, hg, rfl⟩))) (paramTys_get hq (.inl hgi))
  have hF : SFresh ⟨(ssaEntryRen (inputAvoid G q.paramTys lay) q.entryParams q.oldAliases 0).2,
      inputAvoid G q.paramTys lay, entryMap (P := Expression) q.paramTys (entryRen G q lay), [], 0,
      {}, []⟩
      (procBodyScopes [] Qc) := by
    intro y τ hy
    rw [hots] at hy
    have hyk : y ∈ (entrySig G q lay).map Prod.fst := by
      refine Classical.byContradiction fun hn => ?_
      rw [formalsScope_find?_of_not_mem _ (ListMap.keys_eq_map_fst _ ▸ hn)] at hy
      cases hy
    rw [entrySig, List.map_map] at hyk
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hyk
    obtain ⟨p, hp, he⟩ := Ren.get_mem (hspec.2.2 x (.inl hx))
    exact ssaEntryRen_namesOK _ _ _ (Procedure.oldAliases_mem q)
      (D := [Ren.get (entryRen G q lay) x]) (fun z hz => .inl (by
        rw [List.mem_singleton.1 hz]
        exact (show Ren.get (entryRen G q lay) x = p.2 from he) ▸ List.mem_map_of_mem hp)) _
      List.mem_cons_self
  obtain ⟨⟨ots', hw⟩, hcol, hmod⟩ := ssaList_wellTyped (P' := P') hctor lay h1 _ tsF _ hW hG hR
    hF hI hC
  have hsig : ∀ ty ∈ (entrySig G q lay).map Prod.snd, C.WellKindedTy ty ∧ ty.freeVars = [] :=
    fun ty hty => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (by simpa [entrySig, List.map_map] using hty)
      obtain ⟨t, -, hm, hk, hg⟩ := entryParam_facts hq hta hx
      exact hm ▸ ⟨hk, hg⟩
  show ProcWellTyped P' C [] Qc
  exact {
    inputsNodup := List.nodup_nil
    outputsNodup := ListMap.keys_eq_map_fst _ ▸ entrySig_nodup hq G lay
    oldNamesFresh := nofun
    inoutTypesEqual := fun _ _ _ h => nomatch h
    typeArgsNodup := List.nodup_nil
    noUndeclaredVars := fun v hv => by
      have hs : ∀ ty ∈ (entrySig G q lay).values, ty.freeVars ⊆ [] := fun ty hty => by
        rw [(hsig ty (by simpa [ListMap.values_eq_map_snd] using hty)).2]
        exact List.Subset.refl _
      rcases List.mem_append.1 hv with hv | hv
      · exact absurd hv (by simp [Qc, ListMap.values, LMonoTys.freeVars])
      · exact absurd (LMonoTys.freeVars_subset hs hv) List.not_mem_nil
    annotTyVarsBound := fun v hv => by
      simp [Qc, procCollect, bodyCollect, hcol, ListMap.values] at hv
    signatureWellKinded := fun ty hty => (hsig ty (by
      simpa [Qc, ListMap.values_eq_map_snd, ListMap.values] using hty)).1
    modRights := fun v hv => absurd (show v ∈ Imperative.Block.modifiedVars so.out from hv)
      (by rw [hmod]; exact List.not_mem_nil)
    preconditionsTyped := fun _ h => nomatch h
    postconditionsTyped := fun _ h => nomatch h
    bodyTyped := .structured _ _ _ hw }

end Proc

end Core.Specification.Analysis.WPPipeline

end -- public section
