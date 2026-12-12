/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.ProgramType
public import Strata.Languages.Core.Analysis.WPPipelineSoundness
import all Strata.Languages.Core.Program
import all Strata.Languages.Core.ProgramType
import all Strata.Languages.Core.Procedure
import all Strata.Languages.Core.Statement
import Strata.Util.ExceptProps

/-! # What the procedure-scope check accepts

`Program.checkProcedureScope` rejects a call to a procedure placed later outside the caller's
procedure block. So in a program it accepts whose procedure names are distinct, every callee of
a procedure is placed before it, or the declarations from the procedure to the callee are
procedures of one procedure block. In a program without procedure blocks whose calls all name
procedures of the program, every procedure is therefore declared after the procedures it calls
(`Specification.Analysis.WPPipeline.CalleesDeclaredBefore`).

Key theorems: `checkProcedureScope_calls`, `checkProcedureScope_calleesDeclaredBefore`.

These are properties of `ProgramType.lean`, but they are not in `Typing/Props/ProgramTypeProps.lean`:
`CalleesDeclaredBefore` is defined in `Analysis/WPPipelineSoundness.lean`, which imports
`ProgramTypeProps.lean` (through `Transform/MonomorphizeFunctionsProps.lean`), so that file cannot
import it. -/

public section

namespace Core

/-- **An invariant of a successful loop over the positions `s` to `s + m - 1`** in `Except`
    whose body never stops early: `I k b` holds of the state `b` after the positions before
    `k`. -/
private theorem forIn'_range'_inv {β ε : Type} (I : Nat → β → Prop) :
    ∀ (m s : Nat) (l : List Nat), l = List.range' s m →
      ∀ (f : (a : Nat) → a ∈ l → β → Except ε (ForInStep β)) (b r : β),
      (∀ a h b r, I a b → f a h b = .ok r → ∃ b', r = .yield b' ∧ I (a + 1) b') →
      I s b → forIn' l b f = .ok r → I (s + m) r
  | 0, s, l, hl, _, b, r, _, hb, h => by
    subst hl
    cases h
    exact hb
  | m + 1, s, [], hl, _, _, _, _, _, _ => nomatch hl.trans List.range'_succ
  | m + 1, s, a :: l, hl, f, b, r, hf, hb, h => by
    obtain ⟨rfl, hl⟩ := List.cons.inj (hl.trans List.range'_succ)
    rw [List.forIn'_cons] at h
    rcases hfa : f a List.mem_cons_self b with e | st <;> rw [hfa] at h
    · cases h
    · obtain ⟨b', rfl, hb'⟩ := hf a _ b st hb hfa
      have hI := forIn'_range'_inv I m (a + 1) l hl _ b' r (fun x h b r => hf x _ b r) hb' h
      rwa [Nat.add_right_comm, Nat.add_assoc] at hI


/-- **A successful loop over the positions `0` to `m - 1`** in `Except`, with no state, whose
    body never stops early, ran its body to a `yield` at every position. -/
private theorem forIn'_range'_yield {ε : Type} (m : Nat)
    (f : (a : Nat) → a ∈ List.range' 0 m → PUnit → Except ε (ForInStep PUnit))
    (hd : ∀ a h, f a h () ≠ .ok (.done ())) (h : forIn' (List.range' 0 m) () f = .ok ()) :
    ∀ a h, f a h () = .ok (.yield ()) := by
  have hI := forIn'_range'_inv (fun k _ => ∀ a h, a < k → f a h () = .ok (.yield ())) m 0 _ rfl
    f () () ?_ (fun _ _ h => absurd h (Nat.not_lt_zero _)) h
  · exact fun a h => hI a h (by simpa using (List.mem_range'_1.1 h).2)
  · intro a h _ r hb hf
    rcases r with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · exact absurd hf (hd a h)
    · refine ⟨(), rfl, fun a' h' ha' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 ha' with ha' | rfl
      · exact hb a' h' ha'
      · exact hf
/-- The position the first loop of the check records for each procedure name: the first
    position, among those before `k`, of a procedure of that name. -/
private def IndexInv (ds : Array Decl) (k : Nat) (idx : Std.HashMap String Nat) : Prop :=
  (∀ n j, idx[n]? = some j → ∃ q md, ds[j]? = some (Decl.proc q md) ∧ q.header.name.name = n) ∧
    ∀ j < k, ∀ q md, ds[j]? = some (Decl.proc q md) → (idx[q.header.name.name]?).isSome

/-- The span the second loop of the check records for each position `k` from `n - c` on: the last
    position `e` from which every declaration from `k` to `e` has the block tag of `k`. -/
private def RunInv (tags : Array (Option String)) (c : Nat) (re : Array Nat) : Prop :=
  re.size = tags.size ∧ ∀ k, tags.size - c ≤ k → k < tags.size →
    ∃ e, re[k]? = some e ∧ k ≤ e ∧ e < tags.size ∧ ∀ l, k ≤ l → l ≤ e → tags[l]? = tags[k]?

/-- Two procedures of one name in a program whose procedure names are distinct are at one
    position. -/
private theorem procAt_unique {p : Program} (hu : p.ProcNamesUnique) {a b : Nat} {q₁ q₂ : Procedure}
    {md₁ md₂ : Imperative.MetaData Expression} (ha : p.decls[a]? = some (Decl.proc q₁ md₁))
    (hb : p.decls[b]? = some (Decl.proc q₂ md₂)) (hn : q₁.header.name.name = q₂.header.name.name) :
    a = b := by
  have key : ∀ (l : List Decl) (a b : Nat) (x y : Decl), a < b → l[a]? = some x → l[b]? = some y →
      Decl.isProcNamed q₂.header.name.name x → Decl.isProcNamed q₂.header.name.name y →
      2 ≤ (l.filter (Decl.isProcNamed q₂.header.name.name)).length := by
    intro l
    induction l with
    | nil => intro a b x y _ hx; cases hx
    | cons d l ih =>
      intro a b x y hab hx hy hpx hpy
      cases a with
      | zero =>
        cases b with
        | zero => omega
        | succ b =>
          cases Option.some.inj hx
          rw [List.filter_cons_of_pos hpx, List.length_cons]
          exact Nat.succ_le_succ
            (List.length_pos_of_mem (List.mem_filter.2 ⟨List.mem_of_getElem? hy, hpy⟩))
      | succ a =>
        cases b with
        | zero => omega
        | succ b =>
          have h2 := ih a b x y (by omega) hx hy hpx hpy
          by_cases hd : Decl.isProcNamed q₂.header.name.name d
          · rw [List.filter_cons_of_pos hd, List.length_cons]; omega
          · rw [List.filter_cons_of_neg hd]; exact h2
  have h₁ : Decl.isProcNamed q₂.header.name.name (Decl.proc q₁ md₁) := by
    simp [Decl.isProcNamed, hn]
  have h₂ : Decl.isProcNamed q₂.header.name.name (Decl.proc q₂ md₂) := by simp [Decl.isProcNamed]
  rcases Nat.lt_trichotomy a b with hab | rfl | hab
  · exact absurd (hu _) (Nat.not_le_of_lt (key _ _ _ _ _ hab ha hb h₁ h₂))
  · rfl
  · exact absurd (hu _) (Nat.not_le_of_lt (key _ _ _ _ _ hab hb ha h₂ h₁))

/-- **What the procedure-scope check accepts**: when `checkProcedureScope` accepts `p` and the
    procedure names of `p` are distinct, every callee of the procedure at position `i` that is a
    procedure of `p`, at position `j`, is placed at or before `i`, or every declaration from `i`
    to `j` carries one procedure block tag. -/
theorem checkProcedureScope_calls {p : Program} (h : Program.checkProcedureScope p = .ok ())
    (hu : p.ProcNamesUnique) :
    ∀ (i : Nat) q md, p.decls[i]? = some (Decl.proc q md) → ∀ cs ∈ q.callSites,
      ∀ (j : Nat) q' md', p.decls[j]? = some (Decl.proc q' md') →
        q'.header.name.name = cs.procName →
      j ≤ i ∨ ∃ t, ∀ k : Nat, i ≤ k → k ≤ j → (p.decls[k]?.bind Decl.procBlockTag?) = some t := by
  intro i q md hi cs hcs j q' md' hj hn
  unfold Program.checkProcedureScope at h
  simp only [Std.Legacy.Range.forIn'_eq_forIn'_range', Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one] at h
  replace h := (Except.bind_is_ok _ _ _).1 h
  obtain ⟨idx, hidx, h⟩ := h
  replace h := (Except.bind_is_ok _ _ _).1 h
  obtain ⟨re, hre, h⟩ := h
  have hI := forIn'_range'_inv (fun k b => IndexInv p.decls.toArray k b.1) _ 0 _ rfl _ _ _ ?_ ?_
    hidx
  rotate_left
  · intro a ha b r hb hf
    clear h
    have ha' : a < p.decls.toArray.size := by
      simp only [List.size_toArray, List.mem_range'_1, Nat.zero_le, Nat.zero_add, true_and] at ha ⊢
      omega
    obtain ⟨hs, hc⟩ := hb
    have hkeep : (∀ q md, p.decls.toArray[a] ≠ Decl.proc q md) →
        (∃ b', r = .yield b' ∧ b'.1 = b.1) →
        ∃ b', r = .yield b' ∧ IndexInv p.decls.toArray (a + 1) b'.1 := by
      rintro hne ⟨b', rfl, hb'⟩
      refine ⟨b', rfl, ?_⟩
      rw [hb']
      refine ⟨hs, fun j hj q md hqj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact hc j hj q md hqj
      · rw [Array.getElem?_eq_getElem ha'] at hqj
        exact absurd (Option.some.inj hqj) (hne q md)
    split at hf
    · rename_i q₀ md₀ heq
      have hq₀ : p.decls.toArray[a]? = some (Decl.proc q₀ md₀) := by
        rw [Array.getElem?_eq_getElem ha', heq]
      split at hf <;> cases hf <;> refine ⟨_, rfl, fun n j hj => ?_, fun j hj q md hqj => ?_⟩
      · rw [Std.HashMap.getElem?_insert] at hj
        split at hj
        · cases hj; exact ⟨q₀, md₀, hq₀, beq_iff_eq.1 ‹_›⟩
        · exact hs n j hj
      · rw [Std.HashMap.getElem?_insert]
        split
        · rfl
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact hc j hj q md hqj
          · rw [hq₀] at hqj; cases hqj; simp_all
      · exact hs n j hj
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact hc j hj q md hqj
        · rw [hq₀] at hqj; cases hqj
          rename_i hnc
          rw [← Std.HashMap.contains_eq_isSome_getElem?]
          simpa using hnc
    · rename_i f md heq
      refine hkeep (fun q md' h => by rw [heq] at h; cases h) ?_
      split at hf <;> cases hf <;> exact ⟨_, rfl, rfl⟩
    · rename_i fs md heq
      refine hkeep (fun q md' h => by rw [heq] at h; cases h) ?_
      split at hf
      · obtain ⟨s, -, hf⟩ := (Except.bind_is_ok _ _ _).1 hf
        cases hf
        exact ⟨_, rfl, rfl⟩
      · cases hf
        exact ⟨_, rfl, rfl⟩
    · refine hkeep (fun q md h => by simp_all) ?_
      cases hf
      exact ⟨_, rfl, rfl⟩
  · exact ⟨by simp, by simp⟩
  have hR := forIn'_range'_inv (RunInv (p.decls.toArray.map (·.procBlockTag?))) _ 0 _ rfl _ _ _
    ?_ ?_ hre
  rotate_left
  · intro a ha b r hb hf
    clear h
    simp only [List.mem_range'_1, List.size_toArray] at ha
    cases hf
    obtain ⟨hsz, hb⟩ := hb
    simp only [Array.size_map, List.size_toArray] at hsz hb ⊢
    refine ⟨_, rfl, by simp [hsz], fun k hk hkn => ?_⟩
    simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hsz]
    split
    · rename_i hk'
      subst hk'
      simp only [show p.decls.length - 1 - a < p.decls.length by omega, ite_true]
      split
      · rename_i hc
        obtain ⟨e, he, hle, hlt, hall⟩ := hb (p.decls.length - 1 - a + 1) (by omega)
          (by
            refine Nat.lt_of_not_le fun hge => ?_
            rw [Array.getElem?_eq_none (by simpa using hge)] at hc
            simp at hc)
        refine ⟨_, rfl, ?_, by rw [getElem!_def, he]; simpa, fun l hl1 hl2 => ?_⟩
        · rw [getElem!_def, he]
          simp only [Nat.sub_le_iff_le_add]
          omega
        rw [getElem!_def, he] at hl2
        rcases Nat.eq_or_lt_of_le hl1 with rfl | hl1
        · rfl
        · rw [hall l (by omega) hl2]
          simp only [beq_iff_eq] at hc
          have hsz : p.decls.length - 1 - a < (p.decls.toArray.map (·.procBlockTag?)).size := by
            simp only [List.map_toArray, List.size_toArray, List.length_map]
            omega
          rw [hc, getElem!_def, Array.getElem?_eq_getElem hsz]
      · exact ⟨_, rfl, Nat.le_refl _, by omega, fun l hl1 hl2 => by
        obtain rfl := Nat.le_antisymm hl2 hl1
        rfl⟩
    · simp only [Array.size_map, List.size_toArray] at hk hkn
      simpa using hb k (by omega) hkn
  · exact ⟨by simp, fun k hk hkn => by
    simp only [List.map_toArray, List.size_toArray, List.length_map, Nat.sub_zero] at hk hkn
    omega⟩
  obtain ⟨⟨⟩, h, -⟩ := (Except.bind_is_ok _ _ _).1 h
  simp only [Nat.zero_add] at hI hR
  obtain ⟨hR₁, hR⟩ := hR
  simp only [Array.size_map, List.size_toArray, Nat.sub_self, Nat.zero_le, true_imp_iff,
    Array.getElem?_map, List.getElem?_toArray] at hR
  have hidxAt : ∀ (a : Nat) q md, p.decls[a]? = some (Decl.proc q md) →
      idx.1[q.header.name.name]? = some a := by
    intro a q₀ md₀ ha
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
      (hI.2 a (List.getElem?_eq_some_iff.1 ha).1 q₀ md₀ (by simpa using ha))
    obtain ⟨q₁, md₁, hq₁, hn₁⟩ := hI.1 _ _ hb
    simp only [List.getElem?_toArray] at hq₁
    rw [hb, procAt_unique hu hq₁ ha hn₁]
  have hil : i < p.decls.length := (List.getElem?_eq_some_iff.1 hi).1
  have hall := forIn'_range'_yield _ _ ?_ h i (List.mem_range'_1.2 ⟨Nat.zero_le _, by simpa⟩)
  rotate_left
  · intro a ha hd
    repeat' split at hd
    all_goals first
      | (simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hd;
         done)
      | (obtain ⟨_, -, hd⟩ := (Except.bind_is_ok _ _ _).1 hd; cases hd)
      | cases hd
  have hqi : p.decls.toArray[i] = Decl.proc q md := by
    simp only [List.getElem_toArray]
    exact (List.getElem?_eq_some_iff.1 hi).2
  simp only [hqi, Decl.attachedBlock?, Std.HashMap.get?_eq_getElem?, hidxAt i q md hi] at hall
  obtain ⟨u, hx, -⟩ := (Except.bind_is_ok _ _ _).1 hall
  have hcall := List.forIn_yield_ok_mem _ _ _ ?_ hx cs hcs
  rotate_left
  · intro x _
    split <;> (try split) <;> simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure,
      Except.pure]
  simp only [← hn, hidxAt j q' md' hj] at hcall
  split at hcall
  · rename_i hc
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with hc | ⟨⟨hs, ht⟩, hje⟩
    · exact .inl hc
    · right
      obtain ⟨t, htag⟩ := Option.isSome_iff_exists.1 hs
      have hlt : i + 1 < p.decls.length := by
        refine Nat.lt_of_not_le fun hge => ?_
        rw [Array.getElem?_eq_none (by simpa using hge)] at ht
        cases ht
      obtain ⟨e, he, -, -, hspan⟩ := hR (i + 1) hlt
      rw [getElem!_def, he] at hje
      refine ⟨t, fun k hik hkj => ?_⟩
      rcases Nat.eq_or_lt_of_le hik with rfl | hik
      · rw [hi]; exact htag
      · have hk := hspan k hik (by simp only at hje; omega)
        simp only [Array.getElem?_map, List.getElem?_toArray] at ht
        rw [ht, htag] at hk
        cases hdk : p.decls[k]? <;>
          simp only [hdk, Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq,
            Option.bind_some] at hk ⊢
        exact hk
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hcall


/-- The procedure names a procedure calls are the names of its call sites. -/
private theorem calledProcedureNames_eq_callSites (q : Procedure) :
    q.calledProcedureNames = q.callSites.map (·.procName) := by
  rcases q with ⟨_, _, _ | _ | _⟩
  · simp [Procedure.callSites, Statements.calledProcedureNames]
  · simp only [Procedure.calledProcedureNames, Procedure.Body.calledProcedureNames,
      Procedure.callSites, List.map_flatMap]
    rfl
  · rfl

/-- **The procedure-scope check gives `CalleesDeclaredBefore`** for a program without procedure
    blocks: when `checkProcedureScope` accepts `p`, no declaration of `p` carries a procedure
    block tag, the procedure names of `p` are distinct, and every name a procedure calls is the
    name of a procedure of `p`, then every procedure of `p` is declared after the procedures it
    calls other than itself. -/
theorem checkProcedureScope_calleesDeclaredBefore {p : Program}
    (h : Program.checkProcedureScope p = .ok ()) (hu : p.ProcNamesUnique)
    (hnb : ∀ d ∈ p.decls, d.procBlockTag? = none)
    (hc : ∀ (i : Nat) q md, p.decls[i]? = some (Decl.proc q md) → ∀ n ∈ q.calledProcedureNames,
      ∃ j : Nat, ∃ q' md', p.decls[j]? = some (Decl.proc q' md') ∧ q'.header.name.name = n) :
    Specification.Analysis.WPPipeline.CalleesDeclaredBefore p := by
  intro i q md hi n hn hne
  obtain ⟨j, q', md', hj, hjn⟩ := hc i q md hi n hn
  rw [calledProcedureNames_eq_callSites] at hn
  obtain ⟨cs, hcs, rfl⟩ := List.mem_map.1 hn
  refine ⟨j, Nat.lt_of_not_le fun hij => ?_, q', md', hj, hjn⟩
  rcases checkProcedureScope_calls h hu i q md hi cs hcs j q' md' hj hjn with hji | ⟨t, ht⟩
  · obtain rfl := Nat.le_antisymm hji hij
    cases hi.symm.trans hj
    exact hne hjn.symm
  · have hti := ht i (Nat.le_refl _) hij
    rw [hi, Option.bind_some, hnb _ (List.mem_of_getElem? hi)] at hti
    cases hti
end Core

end -- public section
