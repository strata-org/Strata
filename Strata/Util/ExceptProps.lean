/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Init
public import Strata.Util.ListUtils
import Strata.Util.ListUtilsProps

/-!
## `Except` Utilities
-/

public section

namespace Except

/-- `Except`'s bind on a success, as a rewrite. -/
theorem ok_bind {E α β} (a : α) (h : α → Except E β) :
    ((Except.ok a : Except E α) >>= h) = h a := rfl

/-- `Except`'s bind on an error, as a rewrite. -/
theorem error_bind {E α β} (e : E) (h : α → Except E β) :
    ((Except.error e : Except E α) >>= h) = .error e := rfl

/-- If `mapError f e` succeeds with `v`, then `e` succeeds with `v`. -/
theorem mapError_ok_h' {α β γ : Type} {f : α → β} {e : Except α γ} {v : γ}
    (h : Except.mapError f e = .ok v) : e = .ok v := by
  cases e with
  | error a => simp [Except.mapError] at h
  | ok val => simp only [Except.mapError, ok.injEq] at h; exact congrArg Except.ok h

/-! ### Inverting `Except` binds and guards

Peeling the `Except` do-notation of a type checker / validation pass whose body
is a sequence of guards (`let _ ← check …`) followed by a result. These invert a
successful overall run into success of each factor. -/

/-- Bind inversion: a bind succeeds exactly when it factors through a
    successful intermediate result. The `mp` direction replaces manual case
    analysis whose `error` branches are impossible. -/
theorem bind_is_ok {E α β} (m : Except E α) (h : α → Except E β) (r : β) :
    ((m >>= h) = .ok r) ↔ ∃ (a : α), m = .ok a ∧ h a = .ok r := by
  match m with
  | .ok a => simp [Bind.bind, Except.bind]
  | .error e => simp [Bind.bind, Except.bind]

/-- A handler that always fails cannot make a failed computation succeed. -/
theorem ok_of_tryCatch {ε α : Type} {x : Except ε α}
    {handler : ε → Except ε α} {a : α}
    (h : tryCatch x handler = .ok a) (hh : ∀ e, ∃ e', handler e = .error e') :
    x = .ok a := by
  cases x with
  | error e =>
    obtain ⟨e', he'⟩ := hh e
    simp only [tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, he',
      reduceCtorEq] at h
  | ok b =>
    simp only [tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch,
      Except.ok.injEq] at h
    rw [h]

/-- An `if` whose then-branch fails succeeds exactly when its condition is false and its
    else-branch succeeds. -/
theorem ite_error_then_eq_ok {ε β : Type} {c : Prop} [Decidable c]
    {x : Except ε β} {e : ε} {b : β} :
    (if c then Except.error e else x) = .ok b ↔ ¬ c ∧ x = .ok b := by
  split <;> simp_all

/-- `pure a` succeeds with `b` exactly when `a = b`. -/
theorem pure_is_ok {E α} {a b : α} : ((pure a : Except E α) = .ok b) ↔ a = b := by
  simp [pure, Except.pure]

/-- `throw e` never succeeds. -/
theorem throw_is_ok {E α} {e : E} {b : α} : ((throw e : Except E α) = .ok b) ↔ False := by
  simp [throw, throwThe, MonadExceptOf.throw]

/-- An `if` whose else-branch fails succeeds exactly when its condition holds and its
    then-branch succeeds. -/
theorem ite_error_else_eq_ok {ε β : Type} {c : Prop} [Decidable c]
    {x : Except ε β} {e : ε} {b : β} :
    (if c then x else Except.error e) = .ok b ↔ c ∧ x = .ok b := by
  split <;> simp_all

/-- A guard sequenced before the rest of a `do`-block: the block succeeds exactly
when the guard and the rest both succeed. The `Unit` case of `bind_is_ok`. -/
theorem seq_guard_ok_iff {ε α : Type} {g : Except ε Unit} {rest : Except ε α} {res : α} :
    (do let _ ← g; rest) = Except.ok res ↔ g = Except.ok () ∧ rest = Except.ok res := by
  rw [bind_is_ok]
  exact ⟨fun ⟨⟨⟩, hg, hr⟩ => ⟨hg, hr⟩, fun ⟨hg, hr⟩ => ⟨(), hg, hr⟩⟩

/-- An invariant kept by every step of a successful `l.foldlM F init` holds of its result. -/
theorem foldlM_inv {σ α ε : Type} (F : σ → α → Except ε σ) (I : σ → Prop) :
    ∀ (l : List α) (init r : σ), I init → (∀ s a s', a ∈ l → I s → F s a = .ok s' → I s') →
      l.foldlM F init = .ok r → I r := fun l => by
  induction l <;> intro init r hinit hstep h
  all_goals simp only [List.foldlM_nil, List.foldlM_cons, pure_is_ok, bind_is_ok] at h; grind

end Except

/-- An invariant of a successful `for` loop in `Except` whose body never stops early. -/
theorem forIn_except_inv {α β ε : Type} (P : List α → β → Prop)
    (f : α → β → Except ε (ForInStep β)) :
    ∀ (l pre : List α) (b r : β), P pre b →
      (∀ pre' a b b', a ∈ l → P pre' b → f a b = .ok (.yield b') → P (pre' ++ [a]) b') →
      (∀ a b b', a ∈ l → f a b ≠ .ok (.done b')) →
      forIn l b f = .ok r → P (pre ++ l) r
  | [], pre, b, r, hb, _, _, h => by
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; simpa using hb
  | a :: l, pre, b, r, hb, hf, hd, h => by
    rw [List.forIn_cons] at h
    cases hfa : f a b with
    | error e => rw [hfa] at h; cases h
    | ok st =>
      rw [hfa] at h
      cases st with
      | done b' => exact absurd hfa (hd a b b' List.mem_cons_self)
      | yield b' =>
        have := forIn_except_inv P f l (pre ++ [a]) b' r (hf pre a b b' List.mem_cons_self hb hfa)
          (fun pre' a' b b' hm => hf pre' a' b b' (List.mem_cons_of_mem _ hm))
          (fun a' b b' hm => hd a' b b' (List.mem_cons_of_mem _ hm)) h
        simpa using this

/-- A loop in `Except` whose body succeeds on every element, from every state, does not fail. -/
theorem forIn_except_ne_error {α β ε : Type} {f : α → β → Except ε (ForInStep β)} :
    ∀ (l : List α), (∀ a ∈ l, ∀ b, ∃ r, f a b = .ok r) → ∀ b (e : ε), forIn l b f ≠ .error e
  | [], _, _, _ => nofun
  | a :: l, h, b, e => by
    obtain ⟨r, hr⟩ := h a List.mem_cons_self b
    rw [List.forIn_cons, hr]
    cases r with
    | done b' => exact nofun
    | yield b' => exact forIn_except_ne_error l (fun a ha => h a (List.mem_cons_of_mem _ ha)) b' e

/-- An invariant of a `for` loop in `Except` over `L` whose body never stops early, when the
    step knows its position in `L`: `I pre b` holds of the state `b` after the prefix `pre`. -/
theorem forIn_except_inv_pos {α β ε : Type} {L : List α} (f : α → β → Except ε (ForInStep β))
    (I : List α → β → Prop)
    (hy : ∀ pre a rest b b', pre ++ a :: rest = L → I pre b → f a b = .ok (.yield b') →
      I (pre ++ [a]) b')
    (hd : ∀ a b b', f a b ≠ .ok (.done b')) :
    ∀ (pre l : List α) (b r : β), pre ++ l = L → I pre b → forIn l b f = .ok r → I L r
  | pre, [], b, r, hL, hI, h => by
    simp only [List.append_nil] at hL
    cases h
    exact hL ▸ hI
  | pre, a :: l, b, r, hL, hI, h => by
    rw [List.forIn_cons] at h
    rcases hf : f a b with e | ⟨b'⟩ | ⟨b'⟩ <;> rw [hf] at h
    · cases h
    · exact absurd hf (hd a b b')
    · exact forIn_except_inv_pos f I hy hd (pre ++ [a]) l b' r (by simpa using hL)
        (hy pre a l b b' hL hI hf) h

/-- A `for` loop whose body always continues with `g`'s next state is the left fold of `g`, in
    any lawful monad. -/
theorem List.forIn_eq_foldl_of_yield {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    (l : List α) (f : α → β → m (ForInStep β)) (g : β → α → β)
    (h : ∀ a b, f a b = pure (.yield (g b a))) (init : β) :
    forIn l init f = pure (l.foldl g init) := by
  have hf : f = fun a b => pure (.yield (g b a)) := funext fun a => funext fun b => h a b
  subst hf
  exact List.forIn_pure_yield_eq_foldl (fun a b => g b a) init

/-- If a `for` loop whose body never returns `done` succeeds, the body yields on every
    element. -/
theorem List.forIn_yield_ok_mem {α ε} (l : List α)
    (b : α → Except ε (ForInStep PUnit)) (u : PUnit)
    (hne : ∀ x ∈ l, b x ≠ Except.ok (ForInStep.done PUnit.unit))
    (h : forIn l PUnit.unit (fun x _ => b x) = Except.ok u) :
    ∀ x ∈ l, b x = Except.ok (ForInStep.yield PUnit.unit) := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a as ih =>
    simp only [List.forIn_cons] at h
    intro x hx
    cases hb : b a with
    | error _ => rw [hb] at h; simp only [bind, Except.bind] at h; contradiction
    | ok step =>
      cases step with
      | done _ => exact absurd (by rw [hb]) (hne a (List.mem_cons_self ..))
      | yield r =>
        cases r
        rw [hb] at h
        simp only [bind, Except.bind] at h
        rcases List.mem_cons.mp hx with rfl | hx'
        · rw [hb]
        · exact ih (fun y hy => hne y (List.mem_cons_of_mem a hy)) h x hx'

/-- A `for` loop whose body yields on every element succeeds. -/
theorem List.forIn_ok_of_yield {α ε : Type} (l : List α) (b : α → Except ε (ForInStep PUnit))
    (h : ∀ x ∈ l, b x = .ok (ForInStep.yield PUnit.unit)) :
    forIn l PUnit.unit (fun x _ => b x) = .ok PUnit.unit := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.forIn_cons, h a List.mem_cons_self]
    exact ih fun x hx => h x (List.mem_cons_of_mem a hx)

/-- One step of a successful `for` loop over a nonempty list: the body succeeds on the head, and
    either stops there or the loop over the tail succeeds from the new state. -/
theorem List.forIn_cons_ok_inv {α σ ε} {a : α} {as : List α} {init res : σ}
    {f : α → σ → Except ε (ForInStep σ)}
    (h : forIn (a :: as) init f = .ok res) :
    ∃ r, f a init = .ok r ∧
      ((∃ b, r = .done b ∧ res = b) ∨ (∃ b, r = .yield b ∧ forIn as b f = .ok res)) := by
  rw [List.forIn_cons, Except.bind_is_ok] at h
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r, hr, ?_⟩
  cases r with
  | done b => exact Or.inl ⟨b, rfl, (Except.ok.inj h).symm⟩
  | yield b => exact Or.inr ⟨b, rfl, h⟩

/-- Every state of a successful loop whose every step on an element of the list, from a state
    satisfying an invariant, yields a state satisfying it satisfies the invariant, when the
    initial state does. -/
theorem List.forIn_yield_inv {α σ ε : Type} (I : σ → Prop)
    (f : α → σ → Except ε (ForInStep σ)) :
    ∀ (xs : List α), (∀ a ∈ xs, ∀ s r, I s → f a s = .ok r → ∃ s', r = .yield s' ∧ I s') →
      ∀ (init res : σ), I init → forIn xs init f = .ok res → I res := by
  intro xs
  induction xs with
  | nil =>
    intro _ init res hI h
    rw [List.forIn_nil] at h
    cases h
    exact hI
  | cons a as ih =>
    intro hf init res hI h
    obtain ⟨r, hr, hcase⟩ := List.forIn_cons_ok_inv h
    obtain ⟨s', rfl, hI'⟩ := hf a List.mem_cons_self init r hI hr
    rcases hcase with ⟨b, hb, -⟩ | ⟨b, hb, hrest⟩
    · cases hb
    · cases hb
      exact ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) _ res hI' hrest

/-- A successful loop whose body maps one element to a result and prepends it to the second
    component of the state ends with that component extended by results related by `Q` to the
    elements, in reverse order, when each step on an element of the list preserves an invariant
    `I` of the first component that holds initially. The final first component satisfies `I`. -/
theorem List.forIn_collect_spec {σ ε α β} (I : σ → Prop) (Q : α → β → Prop)
    (f : α → σ × List β → Except ε (ForInStep (σ × List β))) :
    ∀ (xs : List α), (∀ x ∈ xs, ∀ s r, I s.1 → f x s = .ok r →
      ∃ y s', r = .yield (s', y :: s.2) ∧ I s' ∧ Q x y) →
    ∀ (init res : σ × List β), I init.1 → forIn xs init f = .ok res →
      I res.1 ∧ ∃ ys, res.2 = ys.reverse ++ init.2 ∧ List.Rel₂ Q xs ys := by
  intro xs
  induction xs with
  | nil =>
    intro _ init res hI h
    rw [List.forIn_nil] at h
    cases h
    exact ⟨hI, [], rfl, List.Rel₂.nil⟩
  | cons a as ih =>
    intro hf init res hI h
    obtain ⟨r, hr, hcase⟩ := List.forIn_cons_ok_inv h
    obtain ⟨y, s', rfl, hI', hQ⟩ := hf a List.mem_cons_self init r hI hr
    rcases hcase with ⟨b, hb, -⟩ | ⟨b, hb, hrest⟩
    · cases hb
    · cases hb
      obtain ⟨hIres, ys, hys, hrel⟩ :=
        ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) _ res hI' hrest
      refine ⟨hIres, y :: ys, ?_, List.Rel₂.cons hQ hrel⟩
      rw [hys, List.reverse_cons, List.append_assoc]
      rfl

/-- A successful `mapM` relates each input, in order, to the output `f` returns for it. -/
theorem mapM_except_rel₂ {α β ε : Type _} (f : α → Except ε β) :
    ∀ (as : List α) (bs : List β), as.mapM f = .ok bs →
      List.Rel₂ (fun a b => f a = .ok b) as bs
  | [], bs, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact .nil
  | a :: as, bs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := (Except.bind_is_ok _ _ _).mp h
    obtain ⟨bs', hbs', h⟩ := (Except.bind_is_ok _ _ _).mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact .cons hb (mapM_except_rel₂ f as bs' hbs')

/-- If `mapM f` succeeds, `f` succeeds on every input, with a result among the outputs. -/
theorem mapM_except_mem_left {α β ε : Type _} (f : α → Except ε β) :
    ∀ (as : List α) (bs : List β), as.mapM f = .ok bs →
      ∀ a ∈ as, ∃ b ∈ bs, f a = .ok b :=
  fun as bs h _ ha => (mapM_except_rel₂ f as bs h).exists_of_mem_left ha

/-- `mapM` success gives, for each output, a witnessing input. -/
theorem mapM_except_mem_right {α β ε : Type _} (f : α → Except ε β) :
    ∀ (as : List α) (bs : List β), as.mapM f = .ok bs →
      ∀ b ∈ bs, ∃ a ∈ as, f a = .ok b :=
  fun as bs h _ hb => (mapM_except_rel₂ f as bs h).exists_of_mem_right hb

/-- A successful `flatMapM` is the concatenation of the lists `f` returns for each input. -/
theorem flatMapM_except_ok {α β ε : Type} (f : α → Except ε (List β)) :
    ∀ (as : List α) (bs : List β), as.flatMapM f = .ok bs →
      ∃ bss, List.Rel₂ (fun a b => f a = .ok b) as bss ∧ bs = bss.flatten
  | [], bs, h => by
    simp only [List.flatMapM_nil, pure, Except.pure, Except.ok.injEq] at h
    exact ⟨[], .nil, h.symm⟩
  | a :: as, bs, h => by
    rw [List.flatMapM_cons] at h
    obtain ⟨b, hb, h⟩ := (Except.bind_is_ok _ _ _).mp h
    obtain ⟨bs', hbs', h⟩ := (Except.bind_is_ok _ _ _).mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨bss, hrel, rfl⟩ := flatMapM_except_ok f as bs' hbs'
    exact ⟨b :: bss, .cons hb hrel, by simp [h]⟩

/-- A successful `flatMapM` succeeds on every input, and its result holds exactly the elements
    of the lists `f` returns for the inputs. -/
theorem flatMapM_except_mem {α β ε : Type} {f : α → Except ε (List β)} {l : List α}
    {r : List β} (h : l.flatMapM f = .ok r) :
    (∀ x ∈ l, ∃ rx, f x = .ok rx) ∧ ∀ y, y ∈ r ↔ ∃ x ∈ l, ∃ rx, f x = .ok rx ∧ y ∈ rx := by
  obtain ⟨bss, hrel, rfl⟩ := flatMapM_except_ok f l r h
  refine ⟨fun x hx => (hrel.exists_of_mem_left hx).elim fun b hb => ⟨b, hb.2⟩, fun y => ?_⟩
  simp only [List.mem_flatten]
  constructor
  · rintro ⟨b, hb, hy⟩
    obtain ⟨x, hx, hfx⟩ := hrel.exists_of_mem_right hb
    exact ⟨x, hx, b, hfx, hy⟩
  · rintro ⟨x, hx, rx, hfx, hy⟩
    obtain ⟨b, hb, hfb⟩ := hrel.exists_of_mem_left hx
    exact ⟨b, hb, Except.ok.inj (hfb.symm.trans hfx) ▸ hy⟩

/-- If a `for` loop that throws when `b` fails succeeds, `b` holds on every element. -/
theorem forIn_guard_all {ε α : Type} (b : α → Bool) (e : α → ε) :
    ∀ (xs : List α) (s r : PUnit),
      (forIn xs s (fun (a : α) (_ : PUnit) =>
        if (!b a) = true then (Except.error (e a) : Except ε (ForInStep PUnit))
        else Except.ok (ForInStep.yield PUnit.unit))) = Except.ok r →
      ∀ a ∈ xs, b a = true := by
  intro xs
  induction xs with
  | nil => intro s r _ a ha; exact absurd ha (by simp)
  | cons x xs ih =>
    intro s r h a ha
    rw [List.forIn_cons] at h
    by_cases hbx : b x = true
    · simp only [hbx, Bool.not_true, Bool.false_eq_true, ite_false,
        pure, Except.pure] at h
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hbx
      · exact ih _ _ (by simpa [bind, Except.bind] using h) a ha'
    · simp only [Bool.not_eq_true] at hbx
      simp only [hbx, Bool.not_false, ite_true, bind, Except.bind, reduceCtorEq] at h

/-- If a left fold of the check `f` succeeds, `f` succeeds on every element. -/
theorem foldlM_check_ok {α ε : Type _} (f : α → Except ε Unit) (l : List α) :
    ∀ u : Unit, List.foldlM (fun _ a => f a) u l = .ok () → ∀ a ∈ l, f a = .ok () := by
  induction l with
  | nil => intro _ _ a ha; exact absurd ha (by simp)
  | cons b rest ih =>
    intro u h a ha
    simp only [List.foldlM_cons, bind, Except.bind] at h
    split at h
    · exact absurd h (by simp)
    · rename_i v hv
      rcases List.mem_cons.mp ha with rfl | ha'
      · rw [hv]
      · exact ih v h a ha'

/-- If a right fold of the check `f` succeeds, `f` succeeds on every element. -/
theorem foldrM_check_ok {α ε : Type _} (f : α → Except ε Unit) :
    ∀ (l : List α), List.foldrM (fun a acc => do let _ ← f a; .ok acc) () l = .ok () →
      ∀ a ∈ l, f a = .ok () := by
  intro l
  induction l with
  | nil => intro _ a ha; exact absurd ha (by simp)
  | cons b rest ih =>
    intro h a ha
    rw [List.foldrM_cons] at h
    simp only [bind, Except.bind] at h
    split at h
    · exact absurd h (by simp)
    rename_i v hv
    split at h
    · exact absurd h (by simp)
    rename_i hb
    rcases List.mem_cons.mp ha with rfl | ha'
    · rw [hb]
    · exact ih hv a ha'

namespace Except

/-- A successful fold whose steps each extend `blk` of the accumulator by a sublist of `g` of
    the item they process extends it by a sublist of `g` of the items, in order. -/
theorem foldlM_ok_sublist {ε A D B : Type} {f : A → D → Except ε A} {blk : A → List B}
    {g : D → List B} :
    ∀ {ds : List D} {acc out : A}, ds.foldlM f acc = .ok out →
      (∀ a d a', f a d = .ok a' → ∃ X, blk a' = blk a ++ X ∧ List.Sublist X (g d)) →
      ∃ X, blk out = blk acc ++ X ∧ List.Sublist X (ds.flatMap g)
  | [], acc, out, h, _ => by
    rw [List.foldlM_nil] at h
    obtain rfl : acc = out := Except.ok.inj h
    exact ⟨[], by simp, List.nil_sublist _⟩
  | d :: ds, acc, out, h, hstep => by
    rw [List.foldlM_cons] at h
    obtain ⟨a, ha, h⟩ := (bind_is_ok _ _ _).1 h
    obtain ⟨X, hX, hXg⟩ := hstep _ _ _ ha
    obtain ⟨Y, hY, hYg⟩ := foldlM_ok_sublist h hstep
    exact ⟨X ++ Y, by rw [hY, hX, List.append_assoc],
      by rw [List.flatMap_cons]; exact hXg.append hYg⟩

/-- An invariant `I n` of the state before the item numbered `n` of a successful fold over
    `l.zipIdx n`, kept by each step, holds after the last item. -/
theorem foldlM_zipIdx_inv {σ α ε : Type} {F : σ → α × Nat → Except ε σ}
    (I : Nat → σ → Prop) :
    ∀ {l : List α} {n : Nat} {s r : σ}, (l.zipIdx n).foldlM F s = .ok r → I n s →
      (∀ n s a s', I n s → F s (a, n) = .ok s' → I (n + 1) s') → I (n + l.length) r
  | [], n, s, r, h, hs, _ => by
    rw [List.zipIdx_nil, List.foldlM_nil] at h
    obtain rfl : s = r := Except.ok.inj h
    exact hs
  | a :: l, n, s, r, h, hs, hstep => by
    rw [List.zipIdx_cons, List.foldlM_cons] at h
    obtain ⟨s', hs', h⟩ := (bind_is_ok _ _ _).1 h
    have hrec := foldlM_zipIdx_inv I h (hstep n s a s' hs hs') hstep
    rw [List.length_cons, show n + (l.length + 1) = n + 1 + l.length by omega]
    exact hrec

end Except
