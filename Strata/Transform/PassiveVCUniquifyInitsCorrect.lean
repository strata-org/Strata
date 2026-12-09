/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.PassiveVCUniquifyCorrect
public import Strata.Transform.Passive.Simulation
import all Strata.Transform.PassiveVCGenCoreProgram
import Strata.DL.Util.StringGenProps
import all Strata.DL.Imperative.Cmd
import Strata.Util.OrderedSetProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import Strata.Languages.Core.InstWellFormedSemanticsEval

/-! # Renaming sibling declarations apart before lowering a structured body

`Core.PassiveVC.uniquifyInits` gives a fresh name to every declaration of a name declared
earlier in the traversal, in the rest of its block. This file shows that a run of a loop-free,
call-free source list is matched, step for step, by a run of the renamed list: the events have
the same kind, label, metadata and factory, and their conditions the same value; the stores
agree up to the renaming.

Key definitions: `Core.PassiveVC.StmtRelI`, `Core.PassiveVC.ListRelI`.

Key theorems: `Core.PassiveVC.uniquifyInits_listRelI`. -/

public section

namespace Core
namespace PassiveVC

open Imperative

/-- The state of `uniquifyInits`: the names declared so far, the names a fresh name must not
    take, and per name the next suffix to try. -/
abbrev UState := Std.HashSet String × Std.HashSet String × Std.HashMap String Nat

/-- The `k`-th name `uniquifyInits` tries for a redeclaration of the name `n`: `n$u`, then
    `n$u_1`, `n$u_2`, …. -/
@[expose] def freshInitName (n : String) (k : Nat) : String :=
  if k == 0 then s!"{n}$u" else s!"{s!"{n}$u"}_{k}"

/-- The search loop of `uniquifyInits` and `uniquifyLabels`, over a list of rounds: from `k`,
    stop at the first candidate `f k` not in `T`. It ends at a candidate not in `T`, unless every
    candidate it tries is in `T`. -/
private theorem forIn_search_fresh (T : Std.HashSet String) (f : Nat → String) :
    ∀ (l : List Nat) (k : Nat),
      T.contains (f (Id.run (forIn (m := Id) l k fun _ s =>
        if (!T.contains (f s)) = true then pure (ForInStep.done s)
        else pure (ForInStep.yield (s + 1))))) = false ∨
      ∀ j < l.length, T.contains (f (k + j)) = true
  | [], k => by
    by_cases h : T.contains (f k) = true
    · exact .inr fun j hj => by simp at hj
    · exact .inl (by simpa using h)
  | a :: l, k => by
    by_cases h : T.contains (f k) = true
    · have e : Id.run (forIn (m := Id) (a :: l) k fun _ s =>
          if (!T.contains (f s)) = true then pure (ForInStep.done s)
          else pure (ForInStep.yield (s + 1))) = Id.run (forIn (m := Id) l (k + 1) fun _ s =>
          if (!T.contains (f s)) = true then pure (ForInStep.done s)
          else pure (ForInStep.yield (s + 1))) := by
        have h' : f k ∈ T := by simpa using h
        simp [List.forIn_cons, h']
      rw [e]
      rcases forIn_search_fresh T f l (k + 1) with h' | h'
      · exact .inl h'
      · refine .inr fun j hj => ?_
        rcases j with _ | j
        · simpa using h
        · simpa [Nat.add_assoc, Nat.add_comm 1] using h' j (by simpa using hj)
    · refine .inl ?_
      have e : Id.run (forIn (m := Id) (a :: l) k fun _ s =>
          if (!T.contains (f s)) = true then pure (ForInStep.done s)
          else pure (ForInStep.yield (s + 1))) = k := by
        have h' : f k ∉ T := by simpa using h
        simp [List.forIn_cons, h']
      rw [e]; simpa using h

/-- **The search loop finds a name not taken**: from any start, `T.size + 1` rounds over
    pairwise distinct candidates end at a candidate not in `T`, as `T` holds at most `T.size`
    of them. -/
private theorem search_fresh (T : Std.HashSet String) (f : Nat → String)
    (hf : ∀ a b, f a = f b → a = b) (k : Nat) :
    T.contains (f (Id.run (forIn (m := Id) [0:T.size + 1] k fun _ s =>
      if (!T.contains (f s)) = true then pure (ForInStep.done s)
      else pure (ForInStep.yield (s + 1))))) = false := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  rcases forIn_search_fresh T f _ k with h | h
  · exact h
  · exfalso
    have hlen : (List.range' 0 [0:T.size + 1].size [0:T.size + 1].step).length = T.size + 1 := by
      simp [Std.Legacy.Range.size]
    let L := (List.range (T.size + 1)).map fun j => f (k + j)
    have hnd : L.Nodup := List.Pairwise.map _ (fun a b hab heq => hab (by
      have := hf _ _ heq; omega)) List.nodup_range
    have hsub : L ⊆ T.toList := fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact Std.HashSet.mem_toList.2 (by simpa using h j (by simpa [hlen] using hj))
    have hle := List.Nodup.length_le_of_subset hnd hsub
    simp only [L, List.length_map, List.length_range, Std.HashSet.length_toList] at hle
    omega

/-- The candidate names for one name are pairwise distinct. -/
private theorem freshInitName_inj (n : String) (a b : Nat)
    (h : freshInitName n a = freshInitName n b) : a = b := by
  unfold freshInitName at h
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · have hlen := congrArg String.length h
    simp [ToString.toString] at hlen
    have h1 : "_".length = 1 := by decide
    omega
  · have hlen := congrArg String.length h
    simp [ToString.toString] at hlen
    have h1 : "_".length = 1 := by decide
    omega
  · simp only [Nat.reduceBeqDiff, Bool.false_eq_true, ↓reduceIte, Nat.toString_eq_repr,
      String.append_right_inj] at h
    have h2 := Nat_eq_of_toString_eq (x := a + 1) (y := b + 1) h
    omega

mutual
/-- **A statement and its image under `uniquifyInits`**, from the renamings `R` and the state
    `st` to the renamings `R'` in effect after it and the state `st'`. A declaration of a name
    declared before gets the candidate name `freshInitName x k`, not taken, and satisfying `F`;
    any other declaration keeps its name; expressions and written variables are renamed by
    `R`. -/
inductive StmtRelI (F : String → Prop) :
    Renames → UState → Statement → Statement → Renames → UState → Prop
  | initRen {R st x ty e md k nx} : st.1.contains x.name = true →
      st.2.1.contains (freshInitName x.name k) = false → F (freshInitName x.name k) →
      StmtRelI F R st (.init x ty e md)
        (.init ⟨freshInitName x.name k, x.metadata⟩ ty (e.map R.expr) md)
        (R.insert x.name (⟨freshInitName x.name k, x.metadata⟩, ty.toMonoType?))
        (st.1.insert (freshInitName x.name k), st.2.1.insert (freshInitName x.name k), nx)
  | initKeep {R st x ty e md} : st.1.contains x.name = false →
      StmtRelI F R st (.init x ty e md) (.init x ty (e.map R.expr) md) R
        (st.1.insert x.name, st.2.1.insert x.name, st.2.2)
  | set {R st x e md} : StmtRelI F R st (.set x e md) (.set (R.ident x) (R.expr e) md) R st
  | havoc {R st x md} : StmtRelI F R st (.havoc x md) (.havoc (R.ident x) md) R st
  | assert {R st l e md} : StmtRelI F R st (.assert l e md) (.assert l (R.expr e) md) R st
  | assume {R st l e md} : StmtRelI F R st (.assume l e md) (.assume l (R.expr e) md) R st
  | cover {R st l e md} : StmtRelI F R st (.cover l e md) (.cover l (R.expr e) md) R st
  | exit {R st l md} : StmtRelI F R st (.exit l md) (.exit l md) R st
  | typeDecl {R st t md} : StmtRelI F R st (.typeDecl t md) (.typeDecl t md) R st
  | block {R Rb st st' l b b' md} : ListRelI F R st b b' Rb st' →
      StmtRelI F R st (.block l b md) (.block l b' md) R st'
  | ite {R Rt Rf st st₁ st₂ c t t' f f' md} : ListRelI F R st t t' Rt st₁ →
      ListRelI F R st₁ f f' Rf st₂ →
      StmtRelI F R st (.ite c t f md) (.ite (c.map R.expr) t' f' md) R st₂

/-- **A list and its image under `uniquifyInits`**, from the renamings `R` and the state `st` to
    the renamings `R'` in effect after it and the state `st'`: statement by statement
    (`StmtRelI`), each with the renamings the ones before it leave in effect. -/
inductive ListRelI (F : String → Prop) : Renames → UState → Statements → Statements →
    Renames → UState → Prop
  | nil {R st} : ListRelI F R st [] [] R st
  | cons {R R₁ R₂ st st₁ st₂ s s' ss ss'} : StmtRelI F R st s s' R₁ st₁ →
      ListRelI F R₁ st₁ ss ss' R₂ st₂ → ListRelI F R st (s :: ss) (s' :: ss') R₂ st₂
end

/-- The rest of a loop-free list is loop-free. -/
private theorem noLoops_tail {s : Statement} {ss : Statements}
    (h : Block.noLoops (s :: ss) = Bool.true) : Block.noLoops ss = Bool.true := by
  rw [Block.noLoops_cons, Bool.and_eq_true] at h; exact h.2

/-- The head of a loop-free list is loop-free. -/
private theorem noLoops_head {s : Statement} {ss : Statements}
    (h : Block.noLoops (s :: ss) = Bool.true) : Stmt.noLoops s = Bool.true := by
  rw [Block.noLoops_cons, Bool.and_eq_true] at h; exact h.1

/-- The rest of a call-free list is call-free. -/
private theorem noCalls_tail {s : Statement} {ss : Statements}
    (h : Statements.noCalls (s :: ss) = Bool.true) : Statements.noCalls ss = Bool.true := by
  simp only [Statements.noCalls, Block.allSubstmts, Bool.and_eq_true] at h ⊢; exact h.2

/-- The image of a declaration under `uniquifyInits`. -/
private theorem uniquifyInits_init (R : Renames) (x : Expression.Ident) (ty : Expression.Ty)
    (e : ExprOrNondet Expression) (md : MetaData Expression) (rest : Statements) (st : UState) :
    (st.1.contains x.name = true ∧ ∃ k nx, st.2.1.contains (freshInitName x.name k) = false ∧
      (uniquifyInits R (.init x ty e md :: rest)).run st =
        (.init ⟨freshInitName x.name k, x.metadata⟩ ty (e.map R.expr) md ::
          ((uniquifyInits (R.insert x.name (⟨freshInitName x.name k, x.metadata⟩,
            ty.toMonoType?)) rest).run (st.1.insert (freshInitName x.name k),
              st.2.1.insert (freshInitName x.name k), nx)).1,
         ((uniquifyInits (R.insert x.name (⟨freshInitName x.name k, x.metadata⟩,
            ty.toMonoType?)) rest).run (st.1.insert (freshInitName x.name k),
              st.2.1.insert (freshInitName x.name k), nx)).2)) ∨
    (st.1.contains x.name = false ∧
      (uniquifyInits R (.init x ty e md :: rest)).run st =
        (.init x ty (e.map R.expr) md ::
          ((uniquifyInits R rest).run (st.1.insert x.name, st.2.1.insert x.name, st.2.2)).1,
         ((uniquifyInits R rest).run (st.1.insert x.name, st.2.1.insert x.name, st.2.2)).2)) := by
  rcases st with ⟨declared, taken, next⟩
  rw [uniquifyInits]
  simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set,
    MonadStateOf.set, pure]
  by_cases hc : declared.contains x.name = true
  · refine .inl ⟨hc, ?k, ?nx, ?fresh, ?eq⟩
    case eq => simp only [hc, ↓reduceIte]; rfl
    case fresh => exact search_fresh _ (freshInitName x.name) (freshInitName_inj _) _
  · refine .inr ⟨by simpa using hc, ?_⟩
    simp only [hc, Bool.false_eq_true, ↓reduceIte]; rfl

/-- **`uniquifyInits` relates a loop-free, call-free list to its output** (`ListRelI`), when
    `F` holds of every candidate name of every name the list declares. -/
theorem uniquifyInits_listRelI (F : String → Prop) (R : Renames) (ss : Statements)
    (st : UState) (hnl : Block.noLoops ss = Bool.true) (hnc : Statements.noCalls ss = Bool.true)
    (hF : ∀ x ∈ Block.initVars (C := Command) ss, ∀ k, F (freshInitName x.name k)) :
    ∃ R', ListRelI F R st ss ((uniquifyInits R ss).run st).1 R'
      ((uniquifyInits R ss).run st).2 := by
  match ss with
  | [] => rw [uniquifyInits]; exact ⟨R, .nil⟩
  | .cmd (.cmd (.init x ty e md)) :: rest =>
    have hr := fun R' st' => uniquifyInits_listRelI F R' rest st' (noLoops_tail hnl)
      (noCalls_tail hnc) (fun y hy => hF y (by simp [Block.initVars, Block.definedVars, hy]))
    rcases uniquifyInits_init R x ty e md rest st with ⟨hc, k, nx, hk, heq⟩ | ⟨hc, heq⟩
    · rw [heq]
      exact (hr _ _).elim fun R' h => ⟨R', .cons (.initRen hc hk (hF x (by
        simp [Block.initVars, Block.definedVars, Stmt.definedVars, HasVarsImp.definedVars,
          CmdExt.definedVars, Cmd.definedVars]) k)) h⟩
    · rw [heq]
      exact (hr _ _).elim fun R' h => ⟨R', .cons (.initKeep hc) h⟩
  | .cmd (.cmd (.set x (.det e) md)) :: rest =>
    rw [uniquifyInits]
    exact (uniquifyInits_listRelI F R rest _ (noLoops_tail hnl) (noCalls_tail hnc)
      (fun y hy => hF y (by simp [Block.initVars, Block.definedVars, hy]))).elim
      fun R' h => ⟨R', .cons .set h⟩
  | .cmd (.cmd (.set x .nondet md)) :: rest =>
    rw [uniquifyInits]
    exact (uniquifyInits_listRelI F R rest _ (noLoops_tail hnl) (noCalls_tail hnc)
      (fun y hy => hF y (by simp [Block.initVars, Block.definedVars, hy]))).elim
      fun R' h => ⟨R', .cons .havoc h⟩
  | .cmd (.cmd (.assert l e md)) :: rest =>
    rw [uniquifyInits]
    exact (uniquifyInits_listRelI F R rest _ (noLoops_tail hnl) (noCalls_tail hnc)
      (fun y hy => hF y (by simp [Block.initVars, Block.definedVars, hy]))).elim
      fun R' h => ⟨R', .cons .assert h⟩
  | .cmd (.cmd (.assume l e md)) :: rest =>
    rw [uniquifyInits]
    exact (uniquifyInits_listRelI F R rest _ (noLoops_tail hnl) (noCalls_tail hnc)
      (fun y hy => hF y (by simp [Block.initVars, Block.definedVars, hy]))).elim
      fun R' h => ⟨R', .cons .assume h⟩
  | .cmd (.cmd (.cover l e md)) :: rest =>
    rw [uniquifyInits]
    exact (uniquifyInits_listRelI F R rest _ (noLoops_tail hnl) (noCalls_tail hnc)
      (fun y hy => hF y (by simp [Block.initVars, Block.definedVars, hy]))).elim
      fun R' h => ⟨R', .cons .cover h⟩
  | .cmd (.call _ _ _ _) :: rest =>
    simp [Statements.noCalls, Block.allSubstmts, Stmt.allSubstmts, Statement.isNotCall] at hnc
  | .exit l md :: rest =>
    rw [uniquifyInits]
    · exact (uniquifyInits_listRelI F R rest _ (noLoops_tail hnl) (noCalls_tail hnc)
        (fun y hy => hF y (by simp [Block.initVars, Block.definedVars, hy]))).elim
        fun R' h => ⟨R', .cons .exit h⟩
    all_goals nofun
  | .typeDecl t md :: rest =>
    rw [uniquifyInits]
    · exact (uniquifyInits_listRelI F R rest _ (noLoops_tail hnl) (noCalls_tail hnc)
        (fun y hy => hF y (by simp [Block.initVars, Block.definedVars, hy]))).elim
        fun R' h => ⟨R', .cons .typeDecl h⟩
    all_goals nofun
  | .block l b md :: rest =>
    have hb : Block.noLoops b = Bool.true := by
      have h := noLoops_head hnl; rwa [Stmt.noLoops_block] at h
    have heq : (uniquifyInits R (.block l b md :: rest)).run st =
        (.block l ((uniquifyInits R b).run st).1 md ::
          ((uniquifyInits R rest).run ((uniquifyInits R b).run st).2).1,
         ((uniquifyInits R rest).run ((uniquifyInits R b).run st).2).2) := by
      rw [uniquifyInits]; rfl
    rw [heq]
    have hncb : Statements.noCalls b = Bool.true := by
      simp only [Statements.noCalls, Block.allSubstmts, Stmt.allSubstmts,
        Bool.and_eq_true] at hnc ⊢
      exact hnc.1.2
    obtain ⟨Rb, hb'⟩ := uniquifyInits_listRelI F R b st hb hncb fun y hy => hF y (by
      simp [Block.initVars, Block.definedVars, Stmt.definedVars, hy])
    obtain ⟨R', hr⟩ := uniquifyInits_listRelI F R rest ((uniquifyInits R b).run st).2
      (noLoops_tail hnl) (noCalls_tail hnc)
      fun y hy => hF y (by simp [Block.initVars, Block.definedVars, hy])
    exact ⟨R', .cons (.block hb') hr⟩
  | .ite c t f md :: rest =>
    have hh := noLoops_head hnl
    rw [Stmt.noLoops_ite, Bool.and_eq_true] at hh
    have heq : (uniquifyInits R (.ite c t f md :: rest)).run st =
        (.ite (c.map R.expr) ((uniquifyInits R t).run st).1
            ((uniquifyInits R f).run ((uniquifyInits R t).run st).2).1 md ::
          ((uniquifyInits R rest).run
            ((uniquifyInits R f).run ((uniquifyInits R t).run st).2).2).1,
         ((uniquifyInits R rest).run
            ((uniquifyInits R f).run ((uniquifyInits R t).run st).2).2).2) := by
      rw [uniquifyInits]; rfl
    rw [heq]
    simp only [Statements.noCalls, Block.allSubstmts, Stmt.allSubstmts,
      Bool.and_eq_true] at hnc
    obtain ⟨Rt, ht⟩ := uniquifyInits_listRelI F R t st hh.1 hnc.1.2.1 fun y hy => hF y (by
      simp [Block.initVars, Block.definedVars, Stmt.definedVars, hy])
    obtain ⟨Rf, hf⟩ := uniquifyInits_listRelI F R f ((uniquifyInits R t).run st).2 hh.2
      hnc.1.2.2 fun y hy => hF y (by
        simp [Block.initVars, Block.definedVars, Stmt.definedVars, hy])
    obtain ⟨R', hr⟩ := uniquifyInits_listRelI F R rest
      ((uniquifyInits R f).run ((uniquifyInits R t).run st).2).2 (noLoops_tail hnl) hnc.2
      fun y hy => hF y (by simp [Block.initVars, Block.definedVars, hy])
    exact ⟨R', .cons (.ite ht hf) hr⟩
  | .loop .. :: rest =>
    have h := noLoops_head hnl
    rw [Stmt.noLoops_loop] at h
    cases h
termination_by sizeOf ss

/-- The declared names are among the taken ones. -/
@[expose] def UState.WF (st : UState) : Prop := ∀ n, n ∈ st.1 → n ∈ st.2.1

mutual
/-- A statement's image declares each of its names once, each not declared before and declared
    after it, and the state grows (keeping `UState.WF`). -/
private theorem StmtRelI.inits {F : String → Prop} {R R' : Renames} {st st' : UState}
    {s s' : Statement} (h : StmtRelI F R st s s' R' st') (hwf : st.WF) :
    st'.WF ∧ (∀ n, n ∈ st.1 → n ∈ st'.1) ∧ (∀ n, n ∈ st.2.1 → n ∈ st'.2.1) ∧
    (∀ x ∈ Stmt.definedVars (C := Command) s' false, x.name ∈ st'.1 ∧ x.name ∉ st.1) ∧
    (Stmt.definedVars (C := Command) s' false).Nodup := by
  cases h with
  | initRen hc hk _ =>
    refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_, ?_, ?_⟩
    · simp only [Std.HashSet.mem_insert] at hn ⊢
      rcases hn with h | h
      · exact .inl h
      · exact .inr (hwf n h)
    · exact Std.HashSet.mem_insert.2 (.inr hn)
    · exact Std.HashSet.mem_insert.2 (.inr hn)
    · intro x hx
      simp only [Stmt.definedVars, HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars,
        List.mem_singleton] at hx
      subst hx
      refine ⟨Std.HashSet.mem_insert.2 (.inl (by simp)), fun h => ?_⟩
      have h' := hwf _ h
      rw [Std.HashSet.mem_iff_contains, hk] at h'; cases h'
    · simp [Stmt.definedVars, HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars]
  | initKeep hc =>
    refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_, ?_, ?_⟩
    · simp only [Std.HashSet.mem_insert] at hn ⊢
      rcases hn with h | h
      · exact .inl h
      · exact .inr (hwf n h)
    · exact Std.HashSet.mem_insert.2 (.inr hn)
    · exact Std.HashSet.mem_insert.2 (.inr hn)
    · intro x hx
      simp only [Stmt.definedVars, HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars,
        List.mem_singleton] at hx
      subst hx
      exact ⟨Std.HashSet.mem_insert.2 (.inl (by simp)), fun h => by
        rw [Std.HashSet.mem_iff_contains, hc] at h; cases h⟩
    · simp [Stmt.definedVars, HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars]
  | set | havoc | assert | assume | cover | exit | typeDecl =>
    exact ⟨hwf, fun _ h => h, fun _ h => h, by
      simp [Stmt.definedVars, HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars],
      by simp [Stmt.definedVars, HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars]⟩
  | block hb =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ListRelI.inits hb hwf
    exact ⟨h1, h2, h3, by simpa [Stmt.definedVars] using h4, by simpa [Stmt.definedVars] using h5⟩
  | ite ht hf =>
    obtain ⟨t1, t2, t3, t4, t5⟩ := ListRelI.inits ht hwf
    obtain ⟨f1, f2, f3, f4, f5⟩ := ListRelI.inits hf t1
    refine ⟨f1, fun n h => f2 n (t2 n h), fun n h => f3 n (t3 n h), ?_, ?_⟩
    · intro x hx
      simp only [Stmt.definedVars, Bool.false_eq_true, ite_false, List.mem_append] at hx
      rcases hx with hx | hx
      · exact ⟨f2 _ (t4 x hx).1, (t4 x hx).2⟩
      · exact ⟨(f4 x hx).1, fun h => (f4 x hx).2 (t2 _ h)⟩
    · simp only [Stmt.definedVars, Bool.false_eq_true, ite_false]
      exact List.nodup_append.2 ⟨t5, f5, fun a ha b hb hab => (f4 b hb).2 (hab ▸ (t4 a ha).1)⟩

/-- A list's image declares each of its names once, each not declared before and declared
    after it, and the state grows (keeping `UState.WF`). -/
private theorem ListRelI.inits {F : String → Prop} {R R' : Renames} {st st' : UState}
    {ss ss' : Statements} (h : ListRelI F R st ss ss' R' st') (hwf : st.WF) :
    st'.WF ∧ (∀ n, n ∈ st.1 → n ∈ st'.1) ∧ (∀ n, n ∈ st.2.1 → n ∈ st'.2.1) ∧
    (∀ x ∈ Block.definedVars (C := Command) ss' false, x.name ∈ st'.1 ∧ x.name ∉ st.1) ∧
    (Block.definedVars (C := Command) ss' false).Nodup := by
  cases h with
  | nil => exact ⟨hwf, fun _ h => h, fun _ h => h, by simp [Block.definedVars],
      by simp [Block.definedVars]⟩
  | cons hs hr =>
    obtain ⟨s1, s2, s3, s4, s5⟩ := StmtRelI.inits hs hwf
    obtain ⟨r1, r2, r3, r4, r5⟩ := ListRelI.inits hr s1
    refine ⟨r1, fun n h => r2 n (s2 n h), fun n h => r3 n (s3 n h), ?_, ?_⟩
    · intro x hx
      simp only [Block.definedVars, List.mem_append] at hx
      rcases hx with hx | hx
      · exact ⟨r2 _ (s4 x hx).1, (s4 x hx).2⟩
      · exact ⟨(r4 x hx).1, fun h => (r4 x hx).2 (s2 _ h)⟩
    · simp only [Block.definedVars]
      exact List.nodup_append.2 ⟨s5, r5, fun a ha b hb hab => (r4 b hb).2 (hab ▸ (s4 a ha).1)⟩
end

/-- **The output of `uniquifyInits` declares every name once** (`Block.uniqueInits`), for a
    loop-free, call-free list, from a state whose declared names are taken. -/
theorem uniquifyInits_uniqueInits (R : Renames) (ss : Statements) (st : UState)
    (hnl : Block.noLoops ss = Bool.true) (hnc : Statements.noCalls ss = Bool.true)
    (hwf : st.WF) :
    Block.uniqueInits (C := Command) ((uniquifyInits R ss).run st).1 :=
  (uniquifyInits_listRelI (fun _ => True) R ss st hnl hnc fun _ _ _ => trivial).elim
    fun _ h => (ListRelI.inits h hwf).2.2.2.2

/-! ## Exits and free variables of the output -/

mutual
/-- A statement's image under `uniquifyInits` has the `exit`s of the statement, covered by the
    same labels. -/
private theorem StmtRelI.exitsCovered {F : String → Prop} {R R' : Renames} {st st' : UState}
    {s s' : Statement} (h : StmtRelI F R st s s' R' st') {labels : List String}
    (hc : Stmt.exitsCoveredByBlocks labels s) : Stmt.exitsCoveredByBlocks labels s' := by
  cases h with
  | initRen | initKeep | set | havoc | assert | assume | cover | exit | typeDecl => exact hc
  | block hb => exact ListRelI.exitsCovered hb hc
  | ite ht hf => exact ⟨ListRelI.exitsCovered ht hc.1, ListRelI.exitsCovered hf hc.2⟩

/-- A list's image under `uniquifyInits` has the `exit`s of the list, covered by the same
    labels. -/
private theorem ListRelI.exitsCovered {F : String → Prop} {R R' : Renames} {st st' : UState}
    {ss ss' : Statements} (h : ListRelI F R st ss ss' R' st') {labels : List String}
    (hc : Block.exitsCoveredByBlocks labels ss) : Block.exitsCoveredByBlocks labels ss' := by
  cases h with
  | nil => trivial
  | cons hs hr => exact ⟨StmtRelI.exitsCovered hs hc.1, ListRelI.exitsCovered hr hc.2⟩
end

/-- **The output of `uniquifyInits` has its `exit`s covered** when the list does. -/
theorem uniquifyInits_exitsCovered (R : Renames) (ss : Statements) (st : UState)
    (hnl : Block.noLoops ss = Bool.true) (hnc : Statements.noCalls ss = Bool.true)
    (hcov : Block.exitsCoveredByBlocks [] ss) :
    Block.exitsCoveredByBlocks [] ((uniquifyInits R ss).run st).1 :=
  (uniquifyInits_listRelI (fun _ => True) R ss st hnl hnc fun _ _ _ => trivial).elim
    fun _ h => h.exitsCovered hcov

/-! ## The simulation -/

/-- **The stores before and after renaming**, for the source names `S`: a source name `x`
    holds in the target, at its new name `R.ident x`, the value it has in the source, and the
    source defines no other name. -/
@[expose] def StoreRelI (S : String → Prop) (R : Renames) (σ σ' : CoreStore) : Prop :=
  (∀ x : Expression.Ident, S x.name → σ' (R.ident x) = σ x) ∧
  (∀ x : Expression.Ident, ¬ S x.name → σ x = none)

/-- A name of a Core expression's free-variable list is a name of its `freeVars`. -/
private theorem mem_getFvars_iff' {e : Expression.Expr} {x : CoreIdent} :
    x ∈ HasFvars.getFvars (P := Expression) e ↔ ∃ ty, (x, ty) ∈ e.freeVars := by
  show x ∈ Lambda.LExpr.LExpr.getVars e ↔ _
  rw [Lambda.getVars_eq_freeVars_idents]
  simp

/-- The renaming of a variable not renamed is the variable. -/
private theorem Renames.ident_of_none {R : Renames} {x : Expression.Ident}
    (h : R[x.name]? = none) : R.ident x = x := by
  simp [Renames.ident, h]

/-- **Renaming keeps the value of an expression**: in related stores, an expression whose
    variables are source names has the value its renaming has in the target. -/
theorem eval_renames {S : String → Prop} {R : Renames} {σ σ' : CoreStore}
    (f : Expression.Factory) (e : Expression.Expr) (hrel : StoreRelI S R σ σ')
    (hS : ∀ y ∈ HasFvars.getFvars (P := Expression) e, S y.name) :
    Expression.eval f σ' (R.expr e) = Expression.eval f σ e := by
  have hx : ∀ x ty, (x, ty) ∈ e.freeVars → σ' (R.ident x) = σ x := fun x ty hx =>
    hrel.1 x (hS x (mem_getFvars_iff'.2 ⟨ty, hx⟩))
  unfold Renames.expr
  split
  · rename_i hemp
    refine (Lambda.LExpr.denoteEval_congr e fun x ty hxe => ?_).symm
    have h := hx x ty hxe
    rw [Renames.ident_of_none (Std.HashMap.getElem?_of_isEmpty hemp)] at h
    exact h.symm
  · refine Lambda.LExpr.denoteEval_substFvarsBy _ e (fun x ty r hxe hr => ?_)
      (fun x ty hxe hn => ?_)
    · obtain ⟨⟨x', tx⟩, hget, rfl⟩ := Option.map_eq_some_iff.1 hr
      refine .inl ⟨_, x', tx, rfl, ?_⟩
      have h := hx x ty hxe
      simp only [Renames.ident, hget] at h
      exact h
    · have h := hx x ty hxe
      rw [Renames.ident_of_none (by simpa [Std.HashMap.get?_eq_getElem?] using hn)] at h
      exact h

/-- The target store defines only names taken by the state `st` or not of a candidate form
    (`F`). -/
@[expose] def TBI (F : String → Prop) (st : UState) (σ' : CoreStore) : Prop :=
  ∀ y : Expression.Ident, (σ' y).isSome → y.name ∈ st.2.1 ∨ ¬ F y.name

/-- The renamings in effect: their names are declared, their new names are taken and are not
    source names, and distinct names get distinct new names. -/
@[expose] def RenInvI (S F : String → Prop) (R : Renames) (st : UState) : Prop :=
  (∀ (n : String) (p : Expression.Ident × Option Lambda.LMonoTy), R[n]? = some p → n ∈ st.1) ∧
  (∀ (n : String) (p : Expression.Ident × Option Lambda.LMonoTy), R[n]? = some p →
    p.1.name ∈ st.2.1 ∧ ¬ S p.1.name ∧ F p.1.name) ∧
  (∀ (n m : String) (p q : Expression.Ident × Option Lambda.LMonoTy), R[n]? = some p →
    R[m]? = some q → p.1.name = q.1.name → n = m)

/-- A source name is taken or not of a candidate form. -/
@[expose] def SInvI (S F : String → Prop) (st : UState) : Prop :=
  ∀ n, S n → n ∈ st.2.1 ∨ ¬ F n

/-- The renamings `R` agree with the renamings `R₀` of an enclosing block on the source names
    its parent store `σp` defines. -/
@[expose] def AgreeI (S : String → Prop) (R₀ R : Renames) (σp : CoreStore) : Prop :=
  ∀ z : Expression.Ident, S z.name → (σp z).isSome → R.ident z = R₀.ident z

/-- **The invariant of related environments** under the renamings `R`, the state `st` and the
    enclosing blocks `stack` (their renamings and source parent stores). -/
structure LeafI (S F : String → Prop) (stack : List (Renames × CoreStore)) (R : Renames)
    (st : UState) (ρ ρ' : Imperative.Env Expression) : Prop where
  fac : ρ'.factory = ρ.factory
  store : StoreRelI S R ρ.store ρ'.store
  tb : TBI F st ρ'.store
  ren : RenInvI S F R st
  sinv : SInvI S F st
  stack : ∀ p ∈ stack, AgreeI S p.1 R p.2 ∧ ∀ z, (p.2 z).isSome → (ρ.store z).isSome

/-- The names a list declares, writes or reads are source names. -/
@[expose] def CodeNamesI (S : String → Prop) (ss : Statements) : Prop :=
  ∀ x ∈ Block.definedVars (C := Command) ss false ++ Block.modifiedVars (C := Command) ss ++
    Block.getVars (C := Command) ss, S x.name

/-- The names a statement declares, writes or reads are source names. -/
@[expose] def StmtNamesI (S : String → Prop) (s : Statement) : Prop :=
  ∀ x ∈ Stmt.definedVars (C := Command) s false ++ Stmt.modifiedVars (C := Command) s ++
    Stmt.getVars (C := Command) s, S x.name

/-- Events matched by renaming: the same kind, label, metadata and factory, and their
    conditions the same value in their stores. -/
@[expose] def EvRelI : Imperative.Event Expression → Imperative.Event Expression → Prop :=
  Event.Matches fun a a' => a.factory = a'.factory ∧ a.label = a'.label ∧
    a.metadata = a'.metadata ∧
    Expression.eval a.factory a.store a.expr = Expression.eval a'.factory a'.store a'.expr

/-- **A configuration and its renaming**, under the enclosing blocks `stack`, with the renamings
    `R` in effect and the state `st` reached when it terminates. -/
inductive CfgRelI (S F : String → Prop) :
    List (Renames × CoreStore) → Renames → UState →
    Config Expression Command → Config Expression Command → Prop
  | stmts {stack R R' st st' ss ss' ρ ρ'} : ListRelI F R st ss ss' R' st' → CodeNamesI S ss →
      LeafI S F stack R st ρ ρ' → CfgRelI S F stack R' st' (.stmts ss ρ) (.stmts ss' ρ')
  | stmt {stack R R' st st' s s' ρ ρ'} : StmtRelI F R st s s' R' st' → StmtNamesI S s →
      LeafI S F stack R st ρ ρ' → CfgRelI S F stack R' st' (.stmt s ρ) (.stmt s' ρ')
  | terminal {stack R st ρ ρ'} : LeafI S F stack R st ρ ρ' →
      CfgRelI S F stack R st (.terminal ρ) (.terminal ρ')
  | exiting {stack R st R₀ st₀ l ρ ρ'} : LeafI S F stack R st ρ ρ' →
      CfgRelI S F stack R₀ st₀ (.exiting l ρ) (.exiting l ρ')
  | seq {stack R R' st st' c c' rest rest'} : CfgRelI S F stack R st c c' →
      ListRelI F R st rest rest' R' st' → CodeNamesI S rest →
      CfgRelI S F stack R' st' (.seq c rest) (.seq c' rest')
  | block {stack R Ri st sti lab σp σp' c c'} : CfgRelI S F ((R, σp) :: stack) Ri sti c c' →
      StoreRelI S R σp σp' → TBI F st σp' → RenInvI S F R st → SInvI S F st →
      (∀ p ∈ stack, AgreeI S p.1 R p.2 ∧ ∀ z, (p.2 z).isSome → (σp z).isSome) →
      (∀ n, n ∈ sti.1 → n ∈ st.1) → (∀ n, n ∈ sti.2.1 → n ∈ st.2.1) →
      CfgRelI S F stack R st (.block lab σp c) (.block lab σp' c')

/-- Core identifiers with the same name are equal. -/
private theorem ident_ext {x y : Expression.Ident} (h : x.name = y.name) : x = y := by
  cases x; cases y; simp only at h; subst h; rfl

/-- The renaming of a variable with a renaming in effect. -/
private theorem Renames.ident_of_some {R : Renames} {x : Expression.Ident}
    {p : Expression.Ident × Option Lambda.LMonoTy} (h : R[x.name]? = some p) :
    R.ident x = p.1 := by
  simp [Renames.ident, Std.HashMap.get?_eq_getElem?, h]

/-- The renaming after adding a renaming of `n`. -/
private theorem Renames.ident_insert (R : Renames) (n : String)
    (p : Expression.Ident × Option Lambda.LMonoTy) (z : Expression.Ident) :
    Renames.ident (R.insert n p) z = if z.name = n then p.1 else R.ident z := by
  simp only [Renames.ident, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, beq_iff_eq]
  by_cases h : n = z.name
  · simp [h]
  · simp [h, Ne.symm h]

/-- The new name of a source name is the name itself, or a taken name that is no source name. -/
private theorem RenInvI.ident {S F : String → Prop} {R : Renames} {st : UState}
    (h : RenInvI S F R st) (z : Expression.Ident) :
    R.ident z = z ∨ ((R.ident z).name ∈ st.2.1 ∧ ¬ S (R.ident z).name) := by
  cases hz : R[z.name]? with
  | none => exact .inl (Renames.ident_of_none hz)
  | some p =>
    rw [Renames.ident_of_some hz]
    exact .inr ⟨(h.2.1 _ _ hz).1, (h.2.1 _ _ hz).2.1⟩

/-- The renaming is injective on source names. -/
private theorem RenInvI.ident_inj {S F : String → Prop} {R : Renames} {st : UState}
    (h : RenInvI S F R st) {z w : Expression.Ident} (hz : S z.name) (hw : S w.name)
    (he : R.ident z = R.ident w) : z = w := by
  cases hz' : R[z.name]? with
  | none =>
    cases hw' : R[w.name]? with
    | none => rwa [Renames.ident_of_none hz', Renames.ident_of_none hw'] at he
    | some q =>
      rw [Renames.ident_of_none hz', Renames.ident_of_some hw'] at he
      exact absurd (he ▸ hz) (h.2.1 _ _ hw').2.1
  | some p =>
    cases hw' : R[w.name]? with
    | none =>
      rw [Renames.ident_of_some hz', Renames.ident_of_none hw'] at he
      exact absurd (he ▸ hw) (h.2.1 _ _ hz').2.1
    | some q =>
      rw [Renames.ident_of_some hz', Renames.ident_of_some hw'] at he
      exact ident_ext (h.2.2 _ _ _ _ hz' hw' (congrArg Lambda.Identifier.name he))

/-- `LeafI` holds of any later state whose declared and taken names include the earlier ones. -/
private theorem LeafI.mono {S F : String → Prop} {stack : List (Renames × CoreStore)}
    {R : Renames} {st st₂ : UState} {ρ ρ' : Imperative.Env Expression}
    (h : LeafI S F stack R st ρ ρ') (h1 : ∀ n, n ∈ st.1 → n ∈ st₂.1)
    (h2 : ∀ n, n ∈ st.2.1 → n ∈ st₂.2.1) : LeafI S F stack R st₂ ρ ρ' :=
  ⟨h.fac, h.store, fun y hy => (h.tb y hy).imp_left (h2 _),
    ⟨fun n p hp => h1 _ (h.ren.1 n p hp),
      fun n p hp => ⟨h2 _ (h.ren.2.1 n p hp).1, (h.ren.2.1 n p hp).2⟩, h.ren.2.2⟩,
    fun n hn => (h.sinv n hn).imp_left (h2 _), h.stack⟩

/-- Declaring a source name `x` at `v` in the source and its new name `x'` at `v` in the target
    keeps the stores related under renamings `R₁` that rename `x` to `x'` and agree with `R`
    elsewhere, when no other source name is renamed to `x'`. -/
private theorem StoreRelI.init {S : String → Prop} {R R₁ : Renames} {σ σ' σ₁ : CoreStore}
    {x x' : Expression.Ident} {v : Expression.Val}
    (hrel : StoreRelI S R σ σ') (hinit : InitState Expression σ x v σ₁) (hS : S x.name)
    (hR₁ : ∀ z, Renames.ident R₁ z = if z.name = x.name then x' else R.ident z)
    (hne : ∀ z : Expression.Ident, S z.name → z.name ≠ x.name → R.ident z ≠ x') :
    StoreRelI S R₁ σ₁ (fun y => if y = x' then some v else σ' y) := by
  cases hinit with
  | init _ hx hother =>
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · rw [hR₁]
      by_cases hzx : z.name = x.name
      · rw [ident_ext hzx]; simp [hx]
      · have hzx' : x ≠ z := fun h => hzx (h ▸ rfl)
        simp only [hzx, ite_false, hne z hz hzx, hother z hzx']
        exact hrel.1 z hz
    · have hzx' : x ≠ z := fun h => hz (h ▸ hS)
      rw [hother z hzx']; exact hrel.2 z hz

/-- Writing a source name `x` in the source and its new name in the target keeps the stores
    related. -/
private theorem StoreRelI.update {S F : String → Prop} {R : Renames} {st : UState}
    {σ σ' σ₁ : CoreStore} {x : Expression.Ident} {v : Expression.Val}
    (hrel : StoreRelI S R σ σ') (hren : RenInvI S F R st)
    (hupd : UpdateState Expression σ x v σ₁) (hS : S x.name) :
    UpdateState Expression σ' (R.ident x) v (fun y => if y = R.ident x then some v else σ' y) ∧
    StoreRelI S R σ₁ (fun y => if y = R.ident x then some v else σ' y) := by
  cases hupd with
  | update hprev hx hother =>
    refine ⟨.update (by rw [hrel.1 x hS]; exact hprev) (by simp) fun y hy => by
      simp [Ne.symm hy], fun z hz => ?_, fun z hz => ?_⟩
    · by_cases hzx : z = x
      · subst hzx; simp [hx]
      · have hne : R.ident z ≠ R.ident x := fun h => hzx (hren.ident_inj hz hS h)
        simp only [hne, ite_false, hother z (Ne.symm hzx)]
        exact hrel.1 z hz
    · have hzx' : x ≠ z := fun h => hz (h ▸ hS)
      rw [hother z hzx']; exact hrel.2 z hz

/-- A step of a command keeps the parent stores of the enclosing blocks defined and the
    renamings agreeing with theirs, when no name a parent defines is declared. -/
private theorem stack_keep {S : String → Prop} {stack : List (Renames × CoreStore)}
    {R R₁ : Renames} {σ σ₁ : CoreStore}
    (h : ∀ p ∈ stack, AgreeI S p.1 R p.2 ∧ ∀ z, (p.2 z).isSome → (σ z).isSome)
    (hdef : ∀ z, (σ z).isSome → (σ₁ z).isSome)
    (hR : ∀ z : Expression.Ident, S z.name → (σ z).isSome → Renames.ident R₁ z = R.ident z) :
    ∀ p ∈ stack, AgreeI S p.1 R₁ p.2 ∧ ∀ z, (p.2 z).isSome → (σ₁ z).isSome :=
  fun p hp => ⟨fun z hz hpz => (hR z hz ((h p hp).2 z hpz)).trans ((h p hp).1 z hz hpz),
    fun z hpz => hdef z ((h p hp).2 z hpz)⟩

variable {π : String → Option Procedure}

/-- **A command step and its renaming**: a step of a source command (other than a call) is
    matched by a step of its renaming with matched events, to related environments under the
    renamings and state after it. -/
private theorem cmdStep {S F : String → Prop} {stack : List (Renames × CoreStore)}
    {R R₁ : Renames} {st st₁ : UState} {c : Command} {s' : Statement}
    {ρ ρ' : Imperative.Env Expression}
    {σ₁ : CoreStore} {ev : List (Imperative.Event Expression)}
    (hrel : StmtRelI F R st (.cmd c) s' R₁ st₁) (hnames : StmtNamesI S (.cmd c))
    (hleaf : LeafI S F stack R st ρ ρ') (hev : EvalCommandE π ρ.factory ρ.store c σ₁ ev) :
    ∃ c' σ₁' ev', s' = .cmd c' ∧ EvalCommandE π ρ'.factory ρ'.store c' σ₁' ev' ∧
      List.Rel₂ EvRelI ev ev' ∧
      LeafI S F stack R₁ st₁ { ρ with store := σ₁ } { ρ' with store := σ₁' } := by
  have hfac := hleaf.fac
  have hevalS : ∀ e : Expression.Expr, (∀ y ∈ HasFvars.getFvars (P := Expression) e, S y.name) →
      Expression.eval ρ'.factory ρ'.store (R.expr e) = Expression.eval ρ.factory ρ.store e :=
    fun e he => hfac ▸ eval_renames ρ.factory e hleaf.store he
  cases hrel with
  | assert =>
    cases hev with
    | cmd_sem h =>
      cases h with
      | eval_assert =>
        refine ⟨_, _, _, rfl, .cmd_sem .eval_assert, .cons ⟨hfac.symm, rfl, rfl, ?_⟩ .nil, hleaf⟩
        exact (hevalS _ fun y hy => hnames y (by simp [Stmt.getVars, HasVarsImp.readVars,
          CmdExt.readVars, Cmd.getVars, hy])).symm
  | assume =>
    cases hev with
    | cmd_sem h =>
      cases h with
      | eval_assume =>
        refine ⟨_, _, _, rfl, .cmd_sem .eval_assume, .cons ⟨hfac.symm, rfl, rfl, ?_⟩ .nil, hleaf⟩
        exact (hevalS _ fun y hy => hnames y (by simp [Stmt.getVars, HasVarsImp.readVars,
          CmdExt.readVars, Cmd.getVars, hy])).symm
  | cover =>
    cases hev with
    | cmd_sem h =>
      cases h with
      | eval_cover =>
        refine ⟨_, _, _, rfl, .cmd_sem .eval_cover, .cons ⟨hfac.symm, rfl, rfl, ?_⟩ .nil, hleaf⟩
        exact (hevalS _ fun y hy => hnames y (by simp [Stmt.getVars, HasVarsImp.readVars,
          CmdExt.readVars, Cmd.getVars, hy])).symm
  | set =>
    rename_i x e md
    have hxS : S x.name := hnames x (by simp [Stmt.modifiedVars, HasVarsImp.modifiedVars,
      CmdExt.modifiedVars, Cmd.modifiedVars])
    cases hev with
    | cmd_sem h =>
      cases h with
      | eval_set hv hupd hty hvar =>
        obtain ⟨hupd', hrel'⟩ := hleaf.store.update hleaf.ren hupd hxS
        have hv' : Expression.eval ρ'.factory ρ'.store (R.expr e) = some _ :=
          (hevalS e fun y hy => hnames y (by simp [Stmt.getVars, HasVarsImp.readVars,
            CmdExt.readVars, Cmd.getVars, ExprOrNondet.getVars, hy])).trans hv
        obtain ⟨prev, ty, hp, hpty, hvty⟩ := hty
        refine ⟨_, _, _, rfl, .cmd_sem (.eval_set hv' hupd' ⟨prev, ty, ?_, hfac ▸ hpty, hfac ▸ hvty⟩
          (hfac ▸ hvar)), .nil, ⟨hfac, hrel', fun y hy => ?_, hleaf.ren, hleaf.sinv, ?_⟩⟩
        · rw [hleaf.store.1 x hxS]; exact hp
        · by_cases hyx : y = R.ident x
          · subst hyx
            exact hleaf.tb _ (by rw [hleaf.store.1 x hxS, hp]; rfl)
          · simp only [hyx, ite_false] at hy
            exact hleaf.tb y hy
        · exact stack_keep hleaf.stack (fun z hz => UpdateState_preserves_isSome hupd hz)
            fun _ _ _ => rfl
  | havoc =>
    rename_i x md
    have hxS : S x.name := hnames x (by simp [Stmt.modifiedVars, HasVarsImp.modifiedVars,
      CmdExt.modifiedVars, Cmd.modifiedVars])
    cases hev with
    | cmd_sem h =>
      cases h with
      | eval_set_nondet hupd hty hvar =>
        obtain ⟨hupd', hrel'⟩ := hleaf.store.update hleaf.ren hupd hxS
        obtain ⟨prev, ty, hp, hpty, hvty⟩ := hty
        refine ⟨_, _, _, rfl,
          .cmd_sem (.eval_set_nondet hupd' ⟨prev, ty, ?_, hfac ▸ hpty, hfac ▸ hvty⟩
          (hfac ▸ hvar)), .nil, ⟨hfac, hrel', fun y hy => ?_, hleaf.ren, hleaf.sinv, ?_⟩⟩
        · rw [hleaf.store.1 x hxS]; exact hp
        · by_cases hyx : y = R.ident x
          · subst hyx
            exact hleaf.tb _ (by rw [hleaf.store.1 x hxS, hp]; rfl)
          · simp only [hyx, ite_false] at hy
            exact hleaf.tb y hy
        · exact stack_keep hleaf.stack (fun z hz => UpdateState_preserves_isSome hupd hz)
            fun _ _ _ => rfl
  | initRen hc hk hFk =>
    rename_i x ty e md k nx
    let x' : Expression.Ident := ⟨freshInitName x.name k, x.metadata⟩
    have hxS : S x.name := hnames x (by simp [Stmt.definedVars, HasVarsImp.definedVars,
      CmdExt.definedVars, Cmd.definedVars])
    have hk' : freshInitName x.name k ∉ st.2.1 := fun h => by
      rw [Std.HashSet.mem_iff_contains, hk] at h; cases h
    have hx'S : ¬ S x'.name := fun h => (hleaf.sinv _ h).elim hk' (· hFk)
    have hfresh : ρ'.store x' = none := by
      cases h : ρ'.store x' with
      | none => rfl
      | some w => exact ((hleaf.tb x' (by simp [h])).elim hk' (· hFk)).elim
    have hne : ∀ z : Expression.Ident, S z.name → z.name ≠ x.name → R.ident z ≠ x' :=
      fun z hz _ he => by
        rcases hleaf.ren.ident z with h | ⟨h, -⟩
        · exact hx'S ((h.symm.trans he) ▸ hz)
        · rw [he] at h; exact hk' h
    have hR₁ : ∀ z, Renames.ident (R.insert x.name (x', ty.toMonoType?)) z =
        if z.name = x.name then x' else R.ident z := fun z => Renames.ident_insert _ _ _ z
    have hren : RenInvI S F (R.insert x.name (x', ty.toMonoType?))
        (st.1.insert (freshInitName x.name k), st.2.1.insert (freshInitName x.name k), nx) := by
      refine ⟨fun n p hp => ?_, fun n p hp => ?_, fun n m p q hp hq hpq => ?_⟩
      · rw [Std.HashMap.getElem?_insert] at hp
        split at hp
        · rename_i h; simp only [beq_iff_eq] at h; subst h
          exact Std.HashSet.mem_insert.2 (.inr (Std.HashSet.mem_iff_contains.2 hc))
        · exact Std.HashSet.mem_insert.2 (.inr (hleaf.ren.1 n p hp))
      · rw [Std.HashMap.getElem?_insert] at hp
        split at hp
        · cases hp; exact ⟨Std.HashSet.mem_insert.2 (.inl (beq_self_eq_true _)), hx'S, hFk⟩
        · obtain ⟨h1, h2, h3⟩ := hleaf.ren.2.1 n p hp
          exact ⟨Std.HashSet.mem_insert.2 (.inr h1), h2, h3⟩
      · rw [Std.HashMap.getElem?_insert] at hp hq
        split at hp <;> split at hq
        · rename_i h h'; simp only [beq_iff_eq] at h h'; exact h.symm.trans h'
        · cases hp
          have hq1 := (hleaf.ren.2.1 m q hq).1
          rw [← hpq] at hq1; exact absurd hq1 hk'
        · cases hq
          have hp1 := (hleaf.ren.2.1 n p hp).1
          rw [hpq] at hp1; exact absurd hp1 hk'
        · exact hleaf.ren.2.2 n m p q hp hq hpq
    have hinit' : ∀ v σ₁, InitState Expression ρ.store x v σ₁ →
        InitState Expression ρ'.store x' v (fun y => if y = x' then some v else ρ'.store y) :=
      fun v σ₁ _ => .init hfresh (by simp) fun y hy => by simp [Ne.symm hy]
    have hleaf₁ : ∀ v σ₁, InitState Expression ρ.store x v σ₁ →
        LeafI S F stack (R.insert x.name (x', ty.toMonoType?))
          (st.1.insert (freshInitName x.name k), st.2.1.insert (freshInitName x.name k), nx)
          { ρ with store := σ₁ }
          { ρ' with store := fun y => if y = x' then some v else ρ'.store y } :=
      fun v σ₁ hinit => ⟨hfac, hleaf.store.init hinit hxS hR₁ hne, fun y hy => by
          by_cases hyx : y = x'
          · subst hyx; exact .inl (Std.HashSet.mem_insert.2 (.inl (beq_self_eq_true _)))
          · simp only [hyx, ite_false] at hy
            exact (hleaf.tb y hy).imp_left fun h => Std.HashSet.mem_insert.2 (.inr h),
        hren, fun n hn => (hleaf.sinv n hn).imp_left fun h => Std.HashSet.mem_insert.2 (.inr h),
        stack_keep hleaf.stack (fun z hz => InitState_preserves_isSome hinit hz) fun z _ hz => by
          rw [hR₁]
          have hzx : z.name ≠ x.name := fun h => by
            cases hinit with
            | init hx _ _ => rw [ident_ext h, hx] at hz; cases hz
          simp [hzx]⟩
    cases e with
    | det e0 =>
      cases hev with
      | cmd_sem h =>
        cases h with
        | eval_init hv hinit hty hvar =>
          have hv' := (hevalS e0 fun y hy => hnames y (by simp [Stmt.getVars,
            HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars, ExprOrNondet.getVars, hy])).trans hv
          exact ⟨_, _, _, rfl,
            .cmd_sem (.eval_init hv' (hinit' _ _ hinit) (hfac ▸ hty) (hfac ▸ hvar)),
            .nil, hleaf₁ _ _ hinit⟩
    | nondet =>
      cases hev with
      | cmd_sem h =>
        cases h with
        | eval_init_unconstrained hinit hty hvar =>
          exact ⟨_, _, _, rfl, .cmd_sem (.eval_init_unconstrained (hinit' _ _ hinit) (hfac ▸ hty)
            (hfac ▸ hvar)), .nil, hleaf₁ _ _ hinit⟩
  | initKeep hc =>
    rename_i x ty e md
    have hxS : S x.name := hnames x (by simp [Stmt.definedVars, HasVarsImp.definedVars,
      CmdExt.definedVars, Cmd.definedVars])
    have hxd : x.name ∉ st.1 := fun h => by
      rw [Std.HashSet.mem_iff_contains, hc] at h; cases h
    have hRx : R.ident x = x := Renames.ident_of_none (by
      cases h : R[x.name]? with
      | none => rfl
      | some p => exact absurd (hleaf.ren.1 _ _ h) hxd)
    have hne : ∀ z : Expression.Ident, S z.name → z.name ≠ x.name → R.ident z ≠ x :=
      fun z hz hzx he => by
        rcases hleaf.ren.ident z with h | ⟨-, h⟩
        · exact hzx (congrArg Lambda.Identifier.name (h.symm.trans he))
        · exact h (he ▸ hxS)
    have hR₁ : ∀ z, Renames.ident R z = if z.name = x.name then x else R.ident z := fun z => by
      by_cases hzx : z.name = x.name
      · simp [ident_ext hzx, hRx]
      · simp [hzx]
    have hinit' : ∀ v σ₁, InitState Expression ρ.store x v σ₁ →
        InitState Expression ρ'.store x v (fun y => if y = x then some v else ρ'.store y) :=
      fun v σ₁ hinit => .init (by
        cases hinit with
        | init hx _ _ => rw [← hRx, hleaf.store.1 x hxS, hx]) (by simp)
        fun y hy => by simp [Ne.symm hy]
    have hleaf₁ : ∀ v σ₁, InitState Expression ρ.store x v σ₁ →
        LeafI S F stack R (st.1.insert x.name, st.2.1.insert x.name, st.2.2)
          { ρ with store := σ₁ }
          { ρ' with store := fun y => if y = x then some v else ρ'.store y } :=
      fun v σ₁ hinit => ⟨hfac, hleaf.store.init hinit hxS hR₁ hne, fun y hy => by
          by_cases hyx : y = x
          · subst hyx; exact .inl (Std.HashSet.mem_insert.2 (.inl (beq_self_eq_true _)))
          · simp only [hyx, ite_false] at hy
            exact (hleaf.tb y hy).imp_left fun h => Std.HashSet.mem_insert.2 (.inr h),
        ⟨fun n p hp => Std.HashSet.mem_insert.2 (.inr (hleaf.ren.1 n p hp)),
          fun n p hp => ⟨Std.HashSet.mem_insert.2 (.inr (hleaf.ren.2.1 n p hp).1),
            (hleaf.ren.2.1 n p hp).2⟩, hleaf.ren.2.2⟩,
        fun n hn => (hleaf.sinv n hn).imp_left fun h => Std.HashSet.mem_insert.2 (.inr h),
        stack_keep hleaf.stack (fun z hz => InitState_preserves_isSome hinit hz)
          fun _ _ _ => rfl⟩
    cases e with
    | det e0 =>
      cases hev with
      | cmd_sem h =>
        cases h with
        | eval_init hv hinit hty hvar =>
          have hv' := (hevalS e0 fun y hy => hnames y (by simp [Stmt.getVars,
            HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars, ExprOrNondet.getVars, hy])).trans hv
          exact ⟨_, _, _, rfl,
            .cmd_sem (.eval_init hv' (hinit' _ _ hinit) (hfac ▸ hty) (hfac ▸ hvar)),
            .nil, hleaf₁ _ _ hinit⟩
    | nondet =>
      cases hev with
      | cmd_sem h =>
        cases h with
        | eval_init_unconstrained hinit hty hvar =>
          exact ⟨_, _, _, rfl, .cmd_sem (.eval_init_unconstrained (hinit' _ _ hinit) (hfac ▸ hty)
            (hfac ▸ hvar)), .nil, hleaf₁ _ _ hinit⟩

/-- **Leaving a block keeps the environments related** under the renamings and state of the
    block: the source and the target project their stores through their parent stores. -/
private theorem LeafI.project {S F : String → Prop} {stack : List (Renames × CoreStore)}
    {R R₂ : Renames} {st st₂ : UState} {σp σp' : CoreStore} {ρ ρ' : Imperative.Env Expression}
    (h : LeafI S F ((R, σp) :: stack) R₂ st₂ ρ ρ') (hp : StoreRelI S R σp σp')
    (htb : TBI F st σp') (hren : RenInvI S F R st) (hsinv : SInvI S F st)
    (hstack : ∀ p ∈ stack, AgreeI S p.1 R p.2 ∧ ∀ z, (p.2 z).isSome → (σp z).isSome) :
    LeafI S F stack R st { ρ with store := projectStore σp ρ.store }
      { ρ' with store := projectStore σp' ρ'.store } := by
  obtain ⟨hagree, hdef⟩ := h.stack _ List.mem_cons_self
  refine ⟨h.fac, ⟨fun z hz => ?_, fun z hz => ?_⟩, fun y hy => ?_, hren, hsinv,
    fun p hp' => ⟨(hstack p hp').1, fun z hz => ?_⟩⟩
  · simp only [projectStore, hp.1 z hz]
    split
    · rename_i hs
      rw [← hagree z hz hs, h.store.1 z hz]
    · rfl
  · simp only [projectStore, hp.2 z hz, Option.isSome_none, Bool.false_eq_true, ite_false]
  · simp only [projectStore] at hy
    split at hy
    · exact htb y ‹_›
    · simp at hy
  · simp only [projectStore, (hstack p hp').2 z hz, ite_true]
    exact hdef z ((hstack p hp').2 z hz)

mutual
/-- The state after a statement's image declares and takes the names of the state before. -/
private theorem StmtRelI.mono {F : String → Prop} {R R' : Renames} {st st' : UState}
    {s s' : Statement} (h : StmtRelI F R st s s' R' st') :
    (∀ n, n ∈ st.1 → n ∈ st'.1) ∧ (∀ n, n ∈ st.2.1 → n ∈ st'.2.1) := by
  cases h with
  | initRen | initKeep => exact ⟨fun _ h => Std.HashSet.mem_insert.2 (.inr h),
      fun _ h => Std.HashSet.mem_insert.2 (.inr h)⟩
  | set | havoc | assert | assume | cover | exit | typeDecl => exact ⟨fun _ h => h, fun _ h => h⟩
  | block hb => exact ListRelI.mono hb
  | ite ht hf =>
    exact ⟨fun n h => (ListRelI.mono hf).1 n ((ListRelI.mono ht).1 n h),
      fun n h => (ListRelI.mono hf).2 n ((ListRelI.mono ht).2 n h)⟩

/-- The state after a list's image declares and takes the names of the state before. -/
private theorem ListRelI.mono {F : String → Prop} {R R' : Renames} {st st' : UState}
    {ss ss' : Statements} (h : ListRelI F R st ss ss' R' st') :
    (∀ n, n ∈ st.1 → n ∈ st'.1) ∧ (∀ n, n ∈ st.2.1 → n ∈ st'.2.1) := by
  cases h with
  | nil => exact ⟨fun _ h => h, fun _ h => h⟩
  | cons hs hr =>
    exact ⟨fun n h => (ListRelI.mono hr).1 n ((StmtRelI.mono hs).1 n h),
      fun n h => (ListRelI.mono hr).2 n ((StmtRelI.mono hs).2 n h)⟩
end

/-- The names of a list are those of its head and of its rest. -/
private theorem CodeNamesI.cons {S : String → Prop} {s : Statement} {ss : Statements}
    (h : CodeNamesI S (s :: ss)) : StmtNamesI S s ∧ CodeNamesI S ss := by
  constructor <;> intro x hx <;> apply h x <;>
    simp only [Block.definedVars, Block.modifiedVars, Block.getVars, List.mem_append] at hx ⊢ <;>
    grind

/-- The names of a block are those of its body. -/
private theorem StmtNamesI.block {S : String → Prop} {l : String} {b : Statements}
    {md : MetaData Expression} (h : StmtNamesI S (.block l b md)) : CodeNamesI S b :=
  fun x hx => h x (by simpa [Stmt.definedVars, Stmt.modifiedVars, Stmt.getVars] using hx)

/-- The names of a conditional are those of its guard and branches. -/
private theorem StmtNamesI.ite {S : String → Prop} {c : ExprOrNondet Expression}
    {t f : Statements} {md : MetaData Expression} (h : StmtNamesI S (.ite c t f md)) :
    (∀ y ∈ c.getVars, S y.name) ∧ CodeNamesI S t ∧ CodeNamesI S f := by
  refine ⟨fun y hy => h y ?_, fun y hy => h y ?_, fun y hy => h y ?_⟩ <;>
    simp only [Stmt.definedVars, Stmt.modifiedVars, Stmt.getVars, Bool.false_eq_true, ite_false,
      List.mem_append] at hy ⊢ <;> grind

/-- Entering a block or a branch keeps the environments related under the enclosing blocks
    extended with this one, whose renamings are those in effect. -/
private theorem LeafI.enter {S F : String → Prop} {stack : List (Renames × CoreStore)}
    {R : Renames} {st : UState} {ρ ρ' : Imperative.Env Expression}
    (h : LeafI S F stack R st ρ ρ') : LeafI S F ((R, ρ.store) :: stack) R st ρ ρ' := by
  refine ⟨h.fac, h.store, h.tb, h.ren, h.sinv, fun p hp => ?_⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨fun _ _ _ => rfl, fun _ h => h⟩
  · exact h.stack p hp

/-- **One step and its renaming**: a step of a related source configuration is matched by a
    step of the target with matched events, to related configurations. -/
theorem CfgRelI.step {S F : String → Prop} {stack : List (Renames × CoreStore)}
    {R : Renames} {st : UState} {c c' d : Config Expression Command}
    {ev : List (Imperative.Event Expression)}
    (h : StepStmtE Expression (EvalCommandE π) c ev d) (hr : CfgRelI S F stack R st c c') :
    ∃ d' ev', StepStmtE Expression (EvalCommandE π) c' ev' d' ∧ List.Rel₂ EvRelI ev ev' ∧
      CfgRelI S F stack R st d d' := by
  induction h generalizing stack R st c' with
  | step_cmd hc =>
    cases hr with
    | stmt hs hn hl =>
      obtain ⟨c', σ₁', ev', rfl, hc', hev, hl'⟩ := cmdStep hs hn hl hc
      exact ⟨_, ev', .step_cmd hc', hev, .terminal hl'⟩
  | step_block =>
    cases hr with
    | stmt hs hn hl =>
      cases hs with
      | block hb =>
        have hm := ListRelI.mono hb
        have hl' := hl.mono hm.1 hm.2
        exact ⟨_, [], .step_block, .nil, .block (.stmts hb hn.block hl.enter) hl.store hl'.tb
          hl'.ren hl'.sinv hl.stack (fun _ h => h) fun _ h => h⟩
  | step_ite_true hc =>
    cases hr with
    | stmt hs hn hl =>
      cases hs with
      | ite ht hf =>
        obtain ⟨hcn, hnt, -⟩ := hn.ite
        have hm := ListRelI.mono hf
        have hl' := (hl.mono (ListRelI.mono ht).1 (ListRelI.mono ht).2).mono hm.1 hm.2
        have hc' := (eval_renames _ _ hl.store
          (fun y hy => hcn y (by simpa [ExprOrNondet.getVars] using hy))).trans hc
        exact ⟨_, [], .step_ite_true (by rw [hl.fac]; exact hc'), .nil,
          .block (.stmts ht hnt hl.enter) hl.store hl'.tb hl'.ren hl'.sinv hl.stack hm.1 hm.2⟩
  | step_ite_false hc =>
    cases hr with
    | stmt hs hn hl =>
      cases hs with
      | ite ht hf =>
        obtain ⟨hcn, -, hnf⟩ := hn.ite
        have hm := ListRelI.mono ht
        have hlt := hl.mono hm.1 hm.2
        have hl' := hlt.mono (ListRelI.mono hf).1 (ListRelI.mono hf).2
        have hc' := (eval_renames _ _ hl.store
          (fun y hy => hcn y (by simpa [ExprOrNondet.getVars] using hy))).trans hc
        exact ⟨_, [], .step_ite_false (by rw [hl.fac]; exact hc'), .nil,
          .block (.stmts hf hnf hlt.enter) hl.store hl'.tb hl'.ren hl'.sinv hl.stack
            (fun _ h => h) fun _ h => h⟩
  | step_ite_nondet_true =>
    cases hr with
    | stmt hs hn hl =>
      cases hs with
      | ite ht hf =>
        obtain ⟨-, hnt, -⟩ := hn.ite
        have hm := ListRelI.mono hf
        have hl' := (hl.mono (ListRelI.mono ht).1 (ListRelI.mono ht).2).mono hm.1 hm.2
        exact ⟨_, [], .step_ite_nondet_true, .nil,
          .block (.stmts ht hnt hl.enter) hl.store hl'.tb hl'.ren hl'.sinv hl.stack hm.1 hm.2⟩
  | step_ite_nondet_false =>
    cases hr with
    | stmt hs hn hl =>
      cases hs with
      | ite ht hf =>
        obtain ⟨-, -, hnf⟩ := hn.ite
        have hm := ListRelI.mono ht
        have hlt := hl.mono hm.1 hm.2
        have hl' := hlt.mono (ListRelI.mono hf).1 (ListRelI.mono hf).2
        exact ⟨_, [], .step_ite_nondet_false, .nil,
          .block (.stmts hf hnf hlt.enter) hl.store hl'.tb hl'.ren hl'.sinv hl.stack
            (fun _ h => h) fun _ h => h⟩
  | step_loop_enter | step_loop_exit | step_loop_nondet_enter | step_loop_nondet_exit =>
    cases hr with
    | stmt hs => cases hs
  | step_exit =>
    cases hr with
    | stmt hs hn hl =>
      cases hs with
      | exit => exact ⟨_, [], .step_exit, .nil, .exiting hl⟩
  | step_typeDecl =>
    cases hr with
    | stmt hs hn hl =>
      cases hs with
      | typeDecl => exact ⟨_, [], .step_typeDecl, .nil, .terminal hl⟩
  | step_stmts_nil =>
    cases hr with
    | stmts hs hn hl =>
      cases hs with
      | nil => exact ⟨_, [], .step_stmts_nil, .nil, .terminal hl⟩
  | step_stmts_cons =>
    cases hr with
    | stmts hs hn hl =>
      cases hs with
      | cons hs hrest =>
        obtain ⟨hn1, hn2⟩ := hn.cons
        exact ⟨_, [], .step_stmts_cons, .nil, .seq (.stmt hs hn1 hl) hrest hn2⟩
  | step_seq_inner _ ih =>
    cases hr with
    | seq hc hrest hn =>
      obtain ⟨d', ev', hd, hev, hr'⟩ := ih hc
      exact ⟨_, ev', .step_seq_inner hd, hev, .seq hr' hrest hn⟩
  | step_seq_done =>
    cases hr with
    | seq hc hrest hn =>
      cases hc with
      | terminal hl => exact ⟨_, [], .step_seq_done, .nil, .stmts hrest hn hl⟩
  | step_seq_exit =>
    cases hr with
    | seq hc hrest hn =>
      cases hc with
      | exiting hl => exact ⟨_, [], .step_seq_exit, .nil, .exiting hl⟩
  | step_block_body _ ih =>
    cases hr with
    | block hc hp htb hren hsinv hstack h1 h2 =>
      obtain ⟨d', ev', hd, hev, hr'⟩ := ih hc
      exact ⟨_, ev', .step_block_body hd, hev, .block hr' hp htb hren hsinv hstack h1 h2⟩
  | step_block_done =>
    cases hr with
    | block hc hp htb hren hsinv hstack h1 h2 =>
      cases hc with
      | terminal hl =>
        exact ⟨_, [], .step_block_done, .nil, .terminal (hl.project hp htb hren hsinv hstack)⟩
  | step_block_exit_match hm =>
    cases hr with
    | block hc hp htb hren hsinv hstack h1 h2 =>
      cases hc with
      | exiting hl =>
        exact ⟨_, [], .step_block_exit_match hm, .nil,
          .terminal (hl.project hp htb hren hsinv hstack)⟩
  | step_block_exit_mismatch hm =>
    cases hr with
    | block hc hp htb hren hsinv hstack h1 h2 =>
      cases hc with
      | exiting hl =>
        exact ⟨_, [], .step_block_exit_mismatch hm, .nil,
          .exiting (hl.project hp htb hren hsinv hstack)⟩

/-- **A run and its renaming**: a run of a related source configuration is matched by a run of
    the target with pointwise matched events, to related configurations. -/
theorem CfgRelI.star {S F : String → Prop} {stack : List (Renames × CoreStore)}
    {R : Renames} {st : UState} {c c' d : Config Expression Command}
    {tr : List (Imperative.Event Expression)}
    (h : StepStmtStarE Expression (EvalCommandE π) c tr d) (hr : CfgRelI S F stack R st c c') :
    ∃ d' tr', StepStmtStarE Expression (EvalCommandE π) c' tr' d' ∧ List.Rel₂ EvRelI tr tr' ∧
      CfgRelI S F stack R st d d' := by
  induction h generalizing c' with
  | refl => exact ⟨_, [], .refl _, .nil, hr⟩
  | step _ _ _ _ _ h1 _ ih =>
    obtain ⟨m', ev', hm, hev, hr'⟩ := CfgRelI.step h1 hr
    obtain ⟨d', tr', hd, htr, hr''⟩ := ih hr'
    exact ⟨d', ev' ++ tr', .step _ _ _ _ _ hm hd, hev.append htr, hr''⟩

/-- A pointwise relation of a concatenation splits into relations of its parts. -/
private theorem rel₂_append_inv {α β : Type _} {Rel : α → β → Prop} :
    ∀ {a b : List α} {c : List β}, List.Rel₂ Rel (a ++ b) c →
      ∃ a' b', c = a' ++ b' ∧ List.Rel₂ Rel a a' ∧ List.Rel₂ Rel b b'
  | [], _, _, h => ⟨[], _, rfl, .nil, h⟩
  | _ :: _, _, _, .cons hx h =>
    (rel₂_append_inv h).elim fun a' ⟨b', he, ha, hb⟩ => ⟨_ :: a', b', he ▸ rfl, .cons hx ha, hb⟩

/-- Every element on the right of a pointwise relation is related to one on the left. -/
private theorem rel₂_mem_right {α β : Type _} {Rel : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Rel₂ Rel l l' → ∀ y ∈ l', ∃ x ∈ l, Rel x y
  | _, _, .nil, _, hy => by cases hy
  | _, _, .cons hx h, y, hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, hx⟩
    · obtain ⟨x, hx', hr⟩ := rel₂_mem_right h y hy
      exact ⟨x, List.mem_cons_of_mem _ hx', hr⟩

/-- **Matched events keep a claimed failure**: a trace matched by `EvRelI` to one that ends in a
    failing check of kind `k` and id `a`, every assumption before it holding, ends in a failing
    check of the same kind and id, every assumption before it holding. -/
theorem claimK_of_evRelI {k : Bool} {a : AssertId Expression} {e : Expression.Expr}
    {tr tr' : List (Imperative.Event Expression)} (h : Imperative.WP.ClaimK k a e tr)
    (hr : List.Rel₂ EvRelI tr tr') : ∃ e', Imperative.WP.ClaimK k a e' tr' := by
  obtain ⟨evs, arg, rfl, hassm, hfail, -⟩ := h
  obtain ⟨evs', last, rfl, hevs, hlast⟩ := rel₂_append_inv hr
  cases hlast with
  | cons hev hnil =>
    cases hnil
    rename_i ev'
    refine ⟨ev'.condition.expr, evs', ev'.condition, ?_, fun c hc => ?_, ?_, rfl⟩
    · cases k <;> cases ev' <;> simp_all [EvRelI, Event.Matches, Event.condition]
    · obtain ⟨x, hx, hrx⟩ := rel₂_mem_right hevs _ hc
      cases x with
      | assume c0 =>
        obtain ⟨hf, -, -, he⟩ := hrx
        have h0 : Expression.eval c0.factory c0.store c0.expr =
            some (HasBool.ttVal c0.factory) := hassm c0 hx
        show Expression.eval c.factory c.store c.expr = some (HasBool.ttVal c.factory)
        rw [← he, ← hf]; exact h0
      | assert _ | cover _ => exact hrx.elim
    · cases k <;> cases ev' <;> simp only [EvRelI, Event.Matches, Bool.false_eq_true,
        ite_false, ite_true] at hev hfail ⊢
      all_goals first
        | exact hev.elim
        | (obtain ⟨hf, hl, hm, he⟩ := hev
           obtain ⟨hl', hm', hx, hv⟩ := hfail
           exact ⟨hl.symm.trans hl', hm.symm.trans hm', rfl, hf ▸ (he.symm.trans hv)⟩)

/-- The candidate names of the names `ss` declares. -/
@[expose] def UFresh (ss : Statements) (n : String) : Prop :=
  ∃ x ∈ Block.initVars (C := Command) ss, ∃ k, n = freshInitName x.name k

/-- The source names of a renaming of `ss` from the state `st₀`: the taken names, and every name
    that is no candidate name. -/
@[expose] def UNames (st₀ : UState) (ss : Statements) (n : String) : Prop :=
  n ∈ st₀.2.1 ∨ ¬ UFresh ss n

/-- **A run of a body is a run of its `uniquifyInits` renaming.**  For a loop-free, call-free
    list `ss` whose declared, written and read names are all taken by the state `st₀`, from an
    environment `ρ` each of whose names is taken by `st₀` or is no candidate name of a name `ss`
    declares: every run of `ss` from `ρ` is matched by a run of
    `(uniquifyInits {} ss).run st₀` from `ρ` whose events match it pointwise (`EvRelI`: same
    kind, label, metadata, factory, and value of the condition); a terminating (exiting) run is
    matched by a terminating (exiting, with the same label) run, the final stores related by
    some renaming (`StoreRelI`, over the source names `UNames st₀ ss`), the factories equal. -/
theorem uniquifyInits_run (ss : Statements) (st₀ : UState)
    (hnl : Block.noLoops ss = Bool.true) (hnc : Statements.noCalls ss = Bool.true)
    (hnames : ∀ x ∈ Block.definedVars (C := Command) ss false ++
      Block.modifiedVars (C := Command) ss ++ Block.getVars (C := Command) ss, x.name ∈ st₀.2.1)
    {ρ : Imperative.Env Expression}
    (hentry : ∀ y, (ρ.store y).isSome → y.name ∈ st₀.2.1 ∨
      ∀ x ∈ Block.initVars (C := Command) ss, ∀ k, y.name ≠ freshInitName x.name k)
    {tr : List (Imperative.Event Expression)} {c : Config Expression Command}
    (h : StepStmtStarE Expression (EvalCommandE π) (.stmts ss ρ) tr c) :
    ∃ c' tr', StepStmtStarE Expression (EvalCommandE π)
        (.stmts ((uniquifyInits {} ss).run st₀).1 ρ) tr' c' ∧ List.Rel₂ EvRelI tr tr' ∧
      (∀ ρf, c = .terminal ρf → ∃ ρf' R, c' = .terminal ρf' ∧ ρf'.factory = ρf.factory ∧
        StoreRelI (UNames st₀ ss) R ρf.store ρf'.store) ∧
      (∀ l ρf, c = .exiting l ρf → ∃ ρf' R, c' = .exiting l ρf' ∧ ρf'.factory = ρf.factory ∧
        StoreRelI (UNames st₀ ss) R ρf.store ρf'.store) := by
  have hnotF : ∀ n, (∀ x ∈ Block.initVars (C := Command) ss, ∀ k, n ≠ freshInitName x.name k) →
      ¬ UFresh ss n := fun n hn ⟨x, hx, k, he⟩ => hn x hx k he
  obtain ⟨R', hrel⟩ := uniquifyInits_listRelI (UFresh ss) {} ss st₀ hnl hnc
    fun x hx k => ⟨x, hx, k, rfl⟩
  have hempty : ∀ (n : String), ({} : Renames)[n]? = none := fun n => by simp
  have hleaf : LeafI (UNames st₀ ss) (UFresh ss) [] {} st₀ ρ ρ := by
    refine ⟨rfl, ⟨fun x _ => by rw [Renames.ident_of_none (hempty _)], fun x hx => ?_⟩,
      fun y hy => (hentry y hy).imp_right (hnotF _), ⟨fun n p hp => by simp at hp,
        fun n p hp => by simp at hp, fun n m p q hp => by simp at hp⟩, fun _ hn => hn, nofun⟩
    cases h : ρ.store x with
    | none => rfl
    | some _ => exact absurd ((hentry x (by simp [h])).imp_right (hnotF _)) hx
  obtain ⟨c', tr', hrun, htr, hr⟩ := CfgRelI.star h
    (.stmts hrel (fun x hx => .inl (hnames x hx)) hleaf)
  refine ⟨c', tr', hrun, htr, fun ρf hc => ?_, fun l ρf hc => ?_⟩
  · subst hc
    cases hr with
    | terminal hl => exact ⟨_, _, rfl, hl.fac, hl.store⟩
  · subst hc
    cases hr with
    | exiting hl => exact ⟨_, _, rfl, hl.fac, hl.store⟩

/-! ## Free variables of the output -/

/-- A free variable of a renamed expression is the renaming of a free variable of the
    expression. -/
private theorem exprFV_renames (R : Renames) (e : Expression.Expr) :
    ∀ x ∈ exprFV (P := Expression) (R.expr e), ∃ y ∈ exprFV (P := Expression) e, x = R.ident y := by
  intro x hx
  obtain ⟨ty, hx⟩ := mem_getFvars_iff'.1 (Strata.Util.OrderedSet.mem_eraseDups.1 hx)
  suffices h : ∃ y ty, (y, ty) ∈ e.freeVars ∧ x = R.ident y by
    obtain ⟨y, ty, hy, rfl⟩ := h
    exact ⟨y, Strata.Util.OrderedSet.mem_eraseDups.2 (mem_getFvars_iff'.2 ⟨ty, hy⟩), rfl⟩
  unfold Renames.expr at hx
  split at hx
  · rename_i hemp
    exact ⟨x, ty, hx, (Renames.ident_of_none (Std.HashMap.getElem?_of_isEmpty hemp)).symm⟩
  · rcases Lambda.LExpr.mem_freeVars_substFvarsBy hx with ⟨hx', hn⟩ | ⟨y, tyy, r, hy, hr, hxr⟩
    · exact ⟨x, ty, hx', (Renames.ident_of_none (by
        simpa [Std.HashMap.get?_eq_getElem?] using hn)).symm⟩
    · obtain ⟨⟨x', tx⟩, hget, rfl⟩ := Option.map_eq_some_iff.1 hr
      simp only [Lambda.LExpr.freeVars, List.mem_singleton, Prod.mk.injEq] at hxr
      refine ⟨y, tyy, hy, ?_⟩
      rw [hxr.1, Renames.ident_of_some (p := (x', tx)) (by
        simpa [Std.HashMap.get?_eq_getElem?] using hget)]

/-- The renamings in effect rename only declared names. -/
@[expose] def KeysDeclared (R : Renames) (st : UState) : Prop :=
  ∀ (n : String) (p : Expression.Ident × Option Lambda.LMonoTy), R[n]? = some p → n ∈ st.1

/-- Free variables of a renamed list or statement come from the source's, renamed. -/
private abbrev FVFrom (R : Renames) (out src : List Expression.Ident) : Prop :=
  ∀ x ∈ out, ∃ y ∈ src, x = R.ident y

/-- Free variables of two parts come from the sources of the two parts. -/
private theorem fvCons {R : Renames} {out src a a₀ b b₀ : List Expression.Ident}
    (h₁ : FVFrom R a a₀) (h₂ : FVFrom R b b₀) (e₁ : out = a ++ b) (e₂ : src = a₀ ++ b₀) :
    FVFrom R out src := fun x hx => by
  subst e₁ e₂
  rcases List.mem_append.1 hx with h | h
  · obtain ⟨y, hy, rfl⟩ := h₁ x h; exact ⟨y, List.mem_append_left _ hy, rfl⟩
  · obtain ⟨y, hy, rfl⟩ := h₂ x h; exact ⟨y, List.mem_append_right _ hy, rfl⟩

mutual
/-- A free variable of a statement's image is the renaming of one of the statement's. -/
private theorem StmtRelI.freeVars {F : String → Prop} {R R' : Renames} {st st' : UState}
    {s s' : Statement} (h : StmtRelI F R st s s' R' st') (hk : KeysDeclared R st) :
    FVFrom R (Stmt.freeVars s') (Stmt.freeVars s) := by
  cases h with
  | initRen h1 h2 h3 =>
    rename_i x ty e md k nx
    cases e with
    | det e0 => exact exprFV_renames R e0
    | nondet => exact fun _ hx => by simp [Stmt.freeVars, ExprOrNondet.map] at hx
  | initKeep h1 =>
    rename_i x ty e md
    cases e with
    | det e0 => exact exprFV_renames R e0
    | nondet => exact fun _ hx => by simp [Stmt.freeVars, ExprOrNondet.map] at hx
  | set =>
    intro x hx
    simp only [Stmt.freeVars, List.mem_cons] at hx ⊢
    rcases hx with rfl | hx
    · exact ⟨_, .inl rfl, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := exprFV_renames R _ x hx
      exact ⟨y, .inr hy, rfl⟩
  | havoc => exact fun x hx => ⟨_, List.mem_singleton_self _, List.eq_of_mem_singleton hx⟩
  | assert | assume | cover => exact exprFV_renames R _
  | exit | typeDecl => exact fun _ hx => by simp [Stmt.freeVars] at hx
  | block hb => exact ListRelI.freeVars hb hk
  | ite ht hf =>
    rename_i Rt Rf st₁ c t t' f f' md
    intro x hx
    simp only [Stmt.freeVars, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · cases c with
      | det c0 =>
        obtain ⟨y, hy, rfl⟩ := exprFV_renames R c0 x hx
        exact ⟨y, by simp [Stmt.freeVars, hy], rfl⟩
      | nondet => simp [ExprOrNondet.map] at hx
    · obtain ⟨y, hy, rfl⟩ := ListRelI.freeVars ht hk x hx
      exact ⟨y, by simp [Stmt.freeVars, hy], rfl⟩
    · obtain ⟨y, hy, rfl⟩ := ListRelI.freeVars hf
        (fun n p hp => (ListRelI.mono ht).1 _ (hk n p hp)) x hx
      exact ⟨y, by simp [Stmt.freeVars, hy], rfl⟩

/-- A free variable of a list's image is the renaming of one of the list's. -/
private theorem ListRelI.freeVars {F : String → Prop} {R R' : Renames} {st st' : UState}
    {ss ss' : Statements} (h : ListRelI F R st ss ss' R' st') (hk : KeysDeclared R st) :
    FVFrom R (Block.freeVars ss') (Block.freeVars ss) := by
  match h with
  | .nil => exact fun _ hx => by simp [Block.freeVars] at hx
  | .cons (@StmtRelI.initRen _ _ _ x ty e md k nx h1 h2 h3) hr =>
      have hk' : KeysDeclared (R.insert x.name (⟨freshInitName x.name k, x.metadata⟩,
          ty.toMonoType?)) (st.1.insert (freshInitName x.name k),
            st.2.1.insert (freshInitName x.name k), nx) := fun n p hp => by
        rw [Std.HashMap.getElem?_insert] at hp
        split at hp
        · rename_i h; simp only [beq_iff_eq] at h; subst h
          exact Std.HashSet.mem_insert.2 (.inr (Std.HashSet.mem_iff_contains.2 h1))
        · exact Std.HashSet.mem_insert.2 (.inr (hk n p hp))
      have ih := ListRelI.freeVars hr hk'
      intro z hz
      simp only [Block.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
      rcases hz with hz | ⟨hz, hne⟩
      · cases e with
        | det e0 =>
          obtain ⟨y, hy, rfl⟩ := exprFV_renames R e0 z hz
          exact ⟨y, by simp [Block.freeVars, hy], rfl⟩
        | nondet => simp [ExprOrNondet.map] at hz
      · obtain ⟨y, hy, rfl⟩ := ih z hz
        rw [Renames.ident_insert] at hne ⊢
        by_cases hyx : y.name = x.name
        · simp [hyx] at hne
        · simp only [hyx, ite_false]
          refine ⟨y, ?_, rfl⟩
          simp only [Block.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq]
          exact .inr ⟨hy, fun h => hyx (h ▸ rfl)⟩
  | .cons (@StmtRelI.initKeep _ _ _ x ty e md h1) hr =>
      have hkd : KeysDeclared R (st.1.insert x.name, st.2.1.insert x.name, st.2.2) :=
        fun n p hp => Std.HashSet.mem_insert.2 (.inr (hk n p hp))
      have hxd : x.name ∉ st.1 := fun h => by
        rw [Std.HashSet.mem_iff_contains, h1] at h; cases h
      have hRx : R.ident x = x := Renames.ident_of_none (by
        cases h : R[x.name]? with
        | none => rfl
        | some p => exact absurd (hk _ _ h) hxd)
      have ih := ListRelI.freeVars hr hkd
      intro z hz
      simp only [Block.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
      rcases hz with hz | ⟨hz, hne⟩
      · cases e with
        | det e0 =>
          obtain ⟨y, hy, rfl⟩ := exprFV_renames R e0 z hz
          exact ⟨y, by simp [Block.freeVars, hy], rfl⟩
        | nondet => simp [ExprOrNondet.map] at hz
      · obtain ⟨y, hy, rfl⟩ := ih z hz
        refine ⟨y, ?_, rfl⟩
        simp only [Block.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq]
        exact .inr ⟨hy, fun h => hne (h ▸ hRx)⟩
  | .cons (hs@StmtRelI.set) hr =>
    exact fvCons (StmtRelI.freeVars hs hk) (ListRelI.freeVars hr hk)
      (by simp only [Block.freeVars]) (by simp only [Block.freeVars])
  | .cons (hs@StmtRelI.havoc) hr =>
    exact fvCons (StmtRelI.freeVars hs hk) (ListRelI.freeVars hr hk)
      (by simp only [Block.freeVars]) (by simp only [Block.freeVars])
  | .cons (hs@StmtRelI.assert) hr =>
    exact fvCons (StmtRelI.freeVars hs hk) (ListRelI.freeVars hr hk)
      (by simp only [Block.freeVars]) (by simp only [Block.freeVars])
  | .cons (hs@StmtRelI.assume) hr =>
    exact fvCons (StmtRelI.freeVars hs hk) (ListRelI.freeVars hr hk)
      (by simp only [Block.freeVars]) (by simp only [Block.freeVars])
  | .cons (hs@StmtRelI.cover) hr =>
    exact fvCons (StmtRelI.freeVars hs hk) (ListRelI.freeVars hr hk)
      (by simp only [Block.freeVars]) (by simp only [Block.freeVars])
  | .cons (hs@StmtRelI.exit) hr =>
    exact fvCons (StmtRelI.freeVars hs hk) (ListRelI.freeVars hr hk)
      (by simp only [Block.freeVars]) (by simp only [Block.freeVars])
  | .cons (hs@StmtRelI.typeDecl) hr =>
    exact fvCons (StmtRelI.freeVars hs hk) (ListRelI.freeVars hr hk)
      (by simp only [Block.freeVars]) (by simp only [Block.freeVars])
  | .cons (hs@(StmtRelI.block _)) hr =>
    exact fvCons (StmtRelI.freeVars hs hk) (ListRelI.freeVars hr
      fun n p hp => (StmtRelI.mono hs).1 _ (hk n p hp))
      (by simp only [Block.freeVars]) (by simp only [Block.freeVars])
  | .cons (hs@(StmtRelI.ite _ _)) hr =>
    exact fvCons (StmtRelI.freeVars hs hk) (ListRelI.freeVars hr
      fun n p hp => (StmtRelI.mono hs).1 _ (hk n p hp))
      (by simp only [Block.freeVars]) (by simp only [Block.freeVars])
end

/-- **The free variables of the output of `uniquifyInits` are free variables of the list**, for
    a loop-free, call-free list. -/
theorem uniquifyInits_freeVars_subset (ss : Statements) (st : UState)
    (hnl : Block.noLoops ss = Bool.true) (hnc : Statements.noCalls ss = Bool.true) :
    ∀ x ∈ Block.freeVars ((uniquifyInits {} ss).run st).1, x ∈ Block.freeVars ss := by
  intro x hx
  obtain ⟨_, h⟩ := uniquifyInits_listRelI (fun _ => True) {} ss st hnl hnc fun _ _ _ => trivial
  obtain ⟨y, hy, rfl⟩ := h.freeVars (fun n p hp => by simp at hp) x hx
  rwa [Renames.ident_of_none (by simp)]

/-- The output of `uniquifyInits` on a loop-free, call-free list without free variables has
    none. -/
theorem uniquifyInits_freeVars_nil (ss : Statements) (st : UState)
    (hnl : Block.noLoops ss = Bool.true) (hnc : Statements.noCalls ss = Bool.true)
    (h : Block.freeVars ss = []) : Block.freeVars ((uniquifyInits {} ss).run st).1 = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun x hx => by
    simpa [h] using uniquifyInits_freeVars_subset ss st hnl hnc x hx

end PassiveVC
end Core
