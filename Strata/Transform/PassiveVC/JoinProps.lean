/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Init.Data.Array.QSort.Basic
import all Strata.DL.Imperative.PassiveVCGen
public import Init.Data.Array.Perm
public import Init.Data.Array.QSort.Basic
public import Init.Data.Vector.Perm
public import Strata.Transform.PassiveVC.RenameSim
import Strata.Util.ArrayProps

/-! # The join of `passifyLabel` and the incarnation invariants it keeps

`passifyLabel` processes one block: it computes the block's entry incarnation map from its
processed predecessors (at a join, the largest incarnation of each key written since the
immediate dominator, with equalities appended to the predecessors, and fresh incarnations for
inlined variables that need a reset), then passifies the block's commands. This module states
`passifyLabel` as a composition of named parts (`passifyLabel_eq`, by `rfl`), and proves the
facts of the join the simulation needs: incarnation maps stay well formed under one ownership of
the incarnation numbers along the whole fold (`PInv`), entry maps extend the exit maps of the
processed ancestors (`Ext`, `ExtInv`), and the entry map of a join holds, for each key, the
predecessor's entry (`joinParts_nonkey`), the largest incarnation (`joinParts_plain`,
`joinParts_agreed`) or a fresh one (`joinParts_reset`).

Key definitions: `jPreds`, `jKeys`, `jMaxOf`, `jSyncs`, `jPlain`, `jAgreed`, `jReset`,
`joinParts`, `entryParts`, `blockStep`, `PInv`, `Ext`, `ExtInv`, `StepAnc`.

Key theorems: `passifyLabel_eq`, `foldl_passifyLabel_pInv`, `passifyLabel_extInv`,
`joinParts_nonkey`, `joinParts_plain`, `joinParts_agreed`, `joinParts_reset`,
`jBodies_getD`. -/

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen
public section

/-- `IncWF` reads only the two incarnation indexes of a map. -/
theorem IncWF.congr {own : Nat → String} {b : Nat} {m m' : IncMap Expression}
    (h : IncWF own b m) (hv : m'.byVar = m.byVar) (hi : m'.byInc = m.byInc) : IncWF own b m' := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨hv ▸ hi ▸ h1, hv ▸ hi ▸ h2⟩

/-- A write allocates the counter for its variable. -/
theorem processWrite_shape (nm : Naming) (tys : TyMap Expression) (inline : Expression.Ty → Bool)
    (c : Nat) (m : IncMap Expression) (x : Expression.Ident) (rhs : ExprOrNondet Expression)
    (md : MetaData Expression) :
    (processWrite nm tys inline c m x rhs md).1 = c + 1 ∧
      (processWrite nm tys inline c m x rhs md).2.1 = incSet m x c := by
  unfold processWrite
  split
  · split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- A command keeps the counter and the incarnation indexes, or allocates the counter for one
    variable (its declaration also records the declaration's incarnation). -/
private theorem processCmd_shape (nm : Naming) (tys : TyMap Expression)
    (inline : Expression.Ty → Bool) (c : Nat) (m : IncMap Expression) (cmd : Cmd Expression) :
    let r := processCmd nm tys inline c m cmd
    (r.1 = c ∧ r.2.1.byVar = m.byVar ∧ r.2.1.byInc = m.byInc) ∨
      ∃ x, r.1 = c + 1 ∧ r.2.1.byVar = (incSet m x c).byVar ∧
        r.2.1.byInc = (incSet m x c).byInc := by
  cases cmd with
  | init x _ rhs md | set x rhs md =>
    obtain ⟨h1, h2⟩ := processWrite_shape nm tys inline c m x rhs md
    exact .inr ⟨x, h1, by simp [processCmd, h2], by simp [processCmd, h2]⟩
  | assert | check | assume | cover => exact .inl ⟨rfl, rfl, rfl⟩

/-- An ownership extended at `c` by the key of `x`. -/
@[expose] def ownAt (own : Nat → String) (c : Nat) (k : String) : Nat → String :=
  fun n => if n = c then k else own n

/-- Allocating the counter `c` for `x` keeps a map well formed, under the ownership extended at
    `c` and the bound `c + 1`. -/
theorem IncWF.alloc {own : Nat → String} {c : Nat} {m : IncMap Expression} (h : IncWF own c m)
    (hc : 0 < c) (x : Expression.Ident) :
    IncWF (ownAt own c (toString x)) (c + 1) (PassiveVCGen.incSet m x c) :=
  (h.mono (Nat.le_succ c) fun _ hn => ite_eq_right (Nat.ne_of_lt hn)).incSet hc (Nat.lt_succ_self c)
    (ite_eq_left rfl)

/-- **A block's commands keep incarnation maps well formed.**  The fold of `processCmds` from
    the counter `c > 0` and a map well formed below `c` ends with a larger counter and a map
    well formed below it, under an ownership agreeing with the old one below `c`. -/
theorem processCmds_incWF (nm : Naming) (tys : TyMap Expression) (inline : Expression.Ty → Bool) :
    ∀ (cs : List (Cmd Expression)) (acc : Nat × IncMap Expression × Array (Cmd Expression) ×
        Inlined Expression) (own : Nat → String), 0 < acc.1 → IncWF own acc.1 acc.2.1 →
      ∃ own', (∀ n, n < acc.1 → own' n = own n) ∧ acc.1 ≤ (cs.foldl (pcStep nm tys inline) acc).1 ∧
        IncWF own' (cs.foldl (pcStep nm tys inline) acc).1 (cs.foldl (pcStep nm tys inline) acc).2.1
  | [], _, own, _, h => ⟨own, fun _ _ => rfl, Nat.le_refl _, h⟩
  | cmd :: cs, acc, own, hc, h => by
    rw [List.foldl_cons]
    rcases processCmd_shape nm tys inline acc.1 acc.2.1 cmd with ⟨h1, h2, h3⟩ | ⟨x, h1, h2, h3⟩
    · obtain ⟨own', ho, hle, hw⟩ := processCmds_incWF nm tys inline cs
        (pcStep nm tys inline acc cmd) own (h1.symm ▸ hc) (h1.symm ▸ h.congr h2 h3)
      exact ⟨own', fun n hn => ho n (h1.symm ▸ hn), h1 ▸ hle, hw⟩
    · obtain ⟨own', ho, hle, hw⟩ := processCmds_incWF nm tys inline cs
        (pcStep nm tys inline acc cmd) _ (h1.symm ▸ Nat.succ_pos _)
        (h1.symm ▸ (h.alloc hc x).congr h2 h3)
      exact ⟨own', fun n hn => (ho n (h1.symm ▸ Nat.lt_succ_of_lt hn)).trans
        (ite_eq_right (Nat.ne_of_lt hn)), Nat.le_of_succ_le (h1 ▸ hle :), hw⟩

end
end Core.PassiveVC

/-! `passifyLabel` as a composition of named parts (`passifyLabel_eq`, by `rfl`). -/

namespace Imperative.PassiveVCGen
public section
variable {P : PureExpr} [ToString P.Ident] [HasIdent P] [HasFvar P] [HasFvars P]
  [HasSubstFvar P] [HasBool P] [HasInt P] [HasIntOps P]

/-- The processed predecessors of `label`. -/
@[expose] def jPreds (preds : Std.HashMap String (List String)) (st : PState P) (label : String) :
    List String :=
  (dedupLabels (preds.getD label [])).filter st.exits.contains

/-- The join's bound: the counter after the immediate dominator. -/
@[expose] def jSince (idom : Std.HashMap String String) (st : PState P) (label : String) : Nat :=
  ((idom.get? label).bind st.counters.get?).getD 0

/-- The predecessors with their exit maps. -/
@[expose] def jPexits (st : PState P) (ps : List String) : List (String × IncMap P) :=
  ps.map fun pl => (pl, (st.exits.get? pl).getD {})

/-- The keys written since the bound on some predecessor, sorted. -/
@[expose] def jKeys (pexits : List (String × IncMap P)) (since : Nat) : Array String :=
  (Std.HashSet.ofList (pexits.flatMap fun (_, m) => keysFrom m since)).toArray
    |>.qsort (· < ·)

/-- The inlined definition of a variable's incarnation in a map. -/
@[expose] def jDefOf (nm : Naming) (st : PState P) (m : IncMap P) (k : String) : Option P.Expr :=
  match m.byVar.get? k with
  | some (x, n) => st.inlinedDefs.get? (toString (incarnate (P := P) nm x n))
  | none => none

/-- Declared after the bound on every predecessor that has it. -/
@[expose] def jDeclaredBelow (pexits : List (String × IncMap P)) (since : Nat) (k : String) :
    Bool :=
  pexits.all fun (_, m) => !m.byVar.contains k || (m.declAt.get? k).any (· ≥ since)

/-- An inlined variable that needs no reset. -/
@[expose] def jIsAgreed (nm : Naming) (st : PState P) (sameDef : P.Expr → P.Expr → Bool)
    (dbu : Bool) (pexits : List (String × IncMap P)) (since : Nat) (k : String) : Bool :=
  (dbu && (!pexits.all (fun (_, m) => m.byVar.contains k) || jDeclaredBelow pexits since k)) ||
  match (pexits.map fun (_, m) => jDefOf nm st m k) with
  | some d :: rest => rest.all fun o => match o with | some d' => sameDef d d' | none => false
  | _ => false

/-- A variable inlined on some predecessor. -/
@[expose] def jIsInl (nm : Naming) (st : PState P) (pexits : List (String × IncMap P))
    (k : String) : Bool :=
  pexits.any fun (_, m) => (jDefOf nm st m k).isSome

/-- One step of `jMaxOf`. -/
@[expose] def jMaxStep (k : String) (best : Option (String × P.Ident × Nat))
    (q : String × IncMap P) : Option (String × P.Ident × Nat) :=
  match q.2.byVar.get? k, best with
  | some (x, n), some (_, _, n') => if n > n' then some (k, x, n) else best
  | some (x, n), none => some (k, x, n)
  | none, _ => best

/-- The largest incarnation of a key among the predecessors. -/
@[expose] def jMaxOf (pexits : List (String × IncMap P)) (k : String) :
    Option (String × P.Ident × Nat) :=
  pexits.foldl (jMaxStep k) none

/-- The declaration fold: each key keeps its earliest declaration. -/
@[expose] def jDeclStep (pexits : List (String × IncMap P)) (m : IncMap P) (k : String) :
    IncMap P :=
  match pexits.filterMap (fun (_, pm) => pm.declAt.get? k) with
  | [] => m
  | d :: ds => { m with declAt := m.declAt.insert k (ds.foldl min d) }

/-- The reset fold: a fresh incarnation for a key. -/
@[expose] def jResetStep (pexits : List (String × IncMap P)) (mc : IncMap P × Nat) (k : String) :
    IncMap P × Nat :=
  match pexits.findSome? fun (_, pm) => (pm.byVar.get? k).map (·.1) with
  | some x => (incSet mc.1 x mc.2, mc.2 + 1)
  | none => (mc.1, mc.2)

/-- The equalities appended to one predecessor. -/
@[expose] def jSyncs (nm : Naming) (tys : TyMap P) (joined : List (String × P.Ident × Nat))
    (pexit : IncMap P) : List (Cmd P) :=
  joined.filterMap fun (k, x, n) =>
    let pe := incGetKey pexit k
    if n != pe then
      some (Cmd.assume "" (HasIntOps.eq (incFvar nm tys x n) (incFvar nm tys x pe)) .empty)
    else none

/-- The bodies with the equalities appended to every predecessor. -/
@[expose] def jBodies (nm : Naming) (tys : TyMap P) (joined : List (String × P.Ident × Nat))
    (pexits : List (String × IncMap P)) (bodies : Std.HashMap String (Array (Cmd P))) :
    Std.HashMap String (Array (Cmd P)) :=
  pexits.foldl (fun bodies (pl, pexit) =>
    bodies.insert pl ((bodies.getD pl #[]) ++ (jSyncs nm tys joined pexit).toArray)) bodies

/-- The plain keys of a join: those inlined on no predecessor. -/
@[expose] def jPlain (nm : Naming) (st : PState P) (pexits : List (String × IncMap P))
    (keys : Array String) : List String :=
  (keys.toList.partition (jIsInl nm st pexits)).2

/-- The agreed keys of a join: inlined on some predecessor and kept without a reset
    (`jIsAgreed`). -/
@[expose] def jAgreed (nm : Naming) (st : PState P) (sameDef : P.Expr → P.Expr → Bool)
    (dbu : Bool) (pexits : List (String × IncMap P)) (since : Nat) (keys : Array String) :
    List String :=
  ((keys.toList.partition (jIsInl nm st pexits)).1.partition
    (jIsAgreed nm st sameDef dbu pexits since)).1

/-- The reset keys of a join: inlined on some predecessor and not agreed (`jIsAgreed`). -/
@[expose] def jReset (nm : Naming) (st : PState P) (sameDef : P.Expr → P.Expr → Bool)
    (dbu : Bool) (pexits : List (String × IncMap P)) (since : Nat) (keys : Array String) :
    List String :=
  ((keys.toList.partition (jIsInl nm st pexits)).1.partition
    (jIsAgreed nm st sameDef dbu pexits since)).2

/-- The entry state of a join (at least two processed predecessors, the first `p0`). -/
@[expose] def joinParts (nm : Naming) (tys : TyMap P) (sameDef : P.Expr → P.Expr → Bool)
    (dbu : Bool) (idom : Std.HashMap String String) (st : PState P) (label : String)
    (ps : List String) (p0 : String) :
    IncMap P × Std.HashMap String (Array (Cmd P)) × Nat × Array (Cmd P) :=
  let since := jSince idom st label
  let pexits := jPexits st ps
  let keys := jKeys pexits since
  let joined := (jPlain nm st pexits keys).filterMap (jMaxOf pexits)
  let kept := (jAgreed nm st sameDef dbu pexits since keys).filterMap (jMaxOf pexits)
  let base := (joined ++ kept).foldl (fun m (_, x, n) => incSet m x n) ((st.exits.get? p0).getD {})
  let base := keys.foldl (jDeclStep pexits) base
  let reset := jReset nm st sameDef dbu pexits since keys
  let bc := reset.foldl (jResetStep pexits) (base, st.counter)
  (bc.1, jBodies nm tys joined pexits st.bodies, bc.2,
    if reset.isEmpty then #[] else #[Cmd.assume joinResetLabel HasBool.tt .empty])

/-- The entry state of `label`: by the number of processed predecessors. -/
@[expose] def entryParts (nm : Naming) (tys : TyMap P) (sameDef : P.Expr → P.Expr → Bool)
    (dbu : Bool) (preds : Std.HashMap String (List String)) (idom : Std.HashMap String String)
    (st : PState P) (label : String) :
    IncMap P × Std.HashMap String (Array (Cmd P)) × Nat × Array (Cmd P) :=
  match jPreds preds st label with
  | [] => ({}, st.bodies, st.counter, #[])
  | [pl] => ((st.exits.get? pl).getD {}, st.bodies, st.counter, #[])
  | p0 :: _ => joinParts nm tys sameDef dbu idom st label (jPreds preds st label) p0

/-- Processing the block of `label` from its entry state. -/
@[expose] def blockStep (nm : Naming) (tys : TyMap P) (inline : P.Ty → Bool)
    (blocks : Std.HashMap String (PBlock P)) (st : PState P) (label : String)
    (J : IncMap P × Std.HashMap String (Array (Cmd P)) × Nat × Array (Cmd P)) : PState P :=
  match blocks.get? label with
  | none   => { st with bodies := J.2.1, counter := J.2.2.1 }
  | some b =>
    let (counter', exitMap, body, defs) := processCmds nm tys inline J.2.2.1 J.1 b.cmds
    { counter  := counter'
      exits    := st.exits.insert label exitMap
      counters := st.counters.insert label counter'
      bodies   := J.2.1.insert label ((J.2.1.getD label #[]) ++ J.2.2.2 ++ body.toArray)
      inlined  := st.inlined ++ defs
      inlinedDefs := defs.foldl (fun m (v, e) => m.insert (toString v) e) st.inlinedDefs
      choices  := st.choices.insert label (blockChoices J.2.2.1 b.cmds) }

/-- `passifyLabel` is `blockStep` applied to the entry state `entryParts` of the label. -/
theorem passifyLabel_eq (nm : Naming) (tys : TyMap P) (inline : P.Ty → Bool)
    (sameDef : P.Expr → P.Expr → Bool) (dbu : Bool) (blocks : Std.HashMap String (PBlock P))
    (preds : Std.HashMap String (List String)) (idom : Std.HashMap String String)
    (st : PState P) (label : String) :
    passifyLabel nm tys inline sameDef dbu blocks preds idom st label =
      blockStep nm tys inline blocks st label
        (entryParts nm tys sameDef dbu preds idom st label) := by
  rfl

omit [HasSubstFvar P] in
/-- The entry state of a label with at least two processed predecessors is the join of them. -/
theorem entryParts_join (nm : Naming) (tys : TyMap P) (sameDef : P.Expr → P.Expr → Bool)
    (dbu : Bool) (preds : Std.HashMap String (List String)) (idom : Std.HashMap String String)
    (st : PState P) (label : String) {p0 p1 : String} {r : List String}
    (h : jPreds preds st label = p0 :: p1 :: r) :
    entryParts nm tys sameDef dbu preds idom st label =
      joinParts nm tys sameDef dbu idom st label (p0 :: p1 :: r) p0 := by
  simp only [entryParts, h]

omit [HasSubstFvar P] in
/-- The entry state of a label with one processed predecessor is that predecessor's exit map,
    with the bodies and counter unchanged. -/
theorem entryParts_single (nm : Naming) (tys : TyMap P) (sameDef : P.Expr → P.Expr → Bool)
    (dbu : Bool) (preds : Std.HashMap String (List String)) (idom : Std.HashMap String String)
    (st : PState P) (label : String) {pl : String} (h : jPreds preds st label = [pl]) :
    entryParts nm tys sameDef dbu preds idom st label =
      ((st.exits.get? pl).getD {}, st.bodies, st.counter, #[]) := by
  simp only [entryParts, h]

omit [HasSubstFvar P] in
/-- The entry state of a label with no processed predecessor is the empty map, with the bodies
    and counter unchanged. -/
theorem entryParts_nil (nm : Naming) (tys : TyMap P) (sameDef : P.Expr → P.Expr → Bool)
    (dbu : Bool) (preds : Std.HashMap String (List String)) (idom : Std.HashMap String String)
    (st : PState P) (label : String) (h : jPreds preds st label = []) :
    entryParts nm tys sameDef dbu preds idom st label = ({}, st.bodies, st.counter, #[]) := by
  simp only [entryParts, h]

end
end Imperative.PassiveVCGen

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen
public section

/-- The largest incarnation `jMaxOf` picks for a key is the incarnation of that key in some
    predecessor's map. -/
theorem jMaxOf_mem {pexits : List (String × IncMap Expression)} {k : String}
    {e : String × Expression.Ident × Nat} (h : jMaxOf pexits k = some e) :
    e.1 = k ∧ ∃ q ∈ pexits, q.2.byVar[k]? = some (e.2.1, e.2.2) := by
  suffices H : ∀ (L : List (String × IncMap Expression))
      (best : Option (String × Expression.Ident × Nat)),
      (∀ e, best = some e → e.1 = k ∧ ∃ q ∈ pexits, q.2.byVar[k]? = some (e.2.1, e.2.2)) →
      (∀ q ∈ L, q ∈ pexits) → ∀ e, L.foldl (jMaxStep k) best = some e →
        e.1 = k ∧ ∃ q ∈ pexits, q.2.byVar[k]? = some (e.2.1, e.2.2) from
    H pexits none (fun _ h => nomatch h) (fun _ h => h) e h
  intro L
  induction L with
  | nil => exact fun best hb _ e he => hb e he
  | cons q L ih =>
    intro best hb hL e he
    rw [List.foldl_cons] at he
    refine ih _ ?_ (fun q' h' => hL q' (List.mem_cons_of_mem _ h')) e he
    intro e' he'
    have hq := hL q List.mem_cons_self
    have hget : ∀ x n, q.2.byVar.get? k = some (x, n) → e' = (k, x, n) →
        e'.1 = k ∧ ∃ q ∈ pexits, q.2.byVar[k]? = some (e'.2.1, e'.2.2) := by
      rintro x n hx rfl
      exact ⟨rfl, q, hq, by rw [← Std.TreeMap.get?_eq_getElem?]; exact hx⟩
    unfold jMaxStep at he'
    rcases hx : q.2.byVar.get? k with _ | ⟨x, n⟩ <;> rcases best with _ | ⟨a, b, n'⟩ <;>
      simp only [hx] at he'
    · exact nomatch he'
    · exact hb e' he'
    · exact hget x n hx (Option.some.inj he').symm
    · split at he'
      · exact hget x n hx (Option.some.inj he').symm
      · exact hb e' he'

/-- Setting incarnations each allocated and owned by its variable keeps a map well formed. -/
private theorem IncWF.foldl_incSet {own : Nat → String} {b : Nat} :
    ∀ (L : List (String × Expression.Ident × Nat)) {m : IncMap Expression},
      (∀ e ∈ L, 0 < e.2.2 ∧ e.2.2 < b ∧ own e.2.2 = toString e.2.1) → IncWF own b m →
      IncWF own b (L.foldl (fun m (e : String × Expression.Ident × Nat) =>
        PassiveVCGen.incSet m e.2.1 e.2.2) m)
  | [], _, _, h => h
  | e :: L, _, hL, h => by
    obtain ⟨h1, h2, h3⟩ := hL e List.mem_cons_self
    exact IncWF.foldl_incSet L (fun e' h' => hL e' (List.mem_cons_of_mem _ h')) (h.incSet h1 h2 h3)

/-- The declaration fold keeps the incarnation indexes. -/
theorem foldl_jDeclStep (pexits : List (String × IncMap Expression)) :
    ∀ (L : List String) (m : IncMap Expression),
      (L.foldl (jDeclStep pexits) m).byVar = m.byVar ∧
        (L.foldl (jDeclStep pexits) m).byInc = m.byInc
  | [], _ => ⟨rfl, rfl⟩
  | k :: L, m => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := foldl_jDeclStep pexits L (jDeclStep pexits m k)
    rw [h1, h2]
    unfold jDeclStep
    split <;> exact ⟨rfl, rfl⟩

/-- The reset fold allocates fresh incarnations: the counter grows, and the map stays well
    formed under an ownership agreeing below the old counter. -/
private theorem foldl_jResetStep (pexits : List (String × IncMap Expression)) :
    ∀ (L : List String) (mc : IncMap Expression × Nat) (own : Nat → String), 0 < mc.2 →
      IncWF own mc.2 mc.1 →
      ∃ own', (∀ n, n < mc.2 → own' n = own n) ∧ mc.2 ≤ (L.foldl (jResetStep pexits) mc).2 ∧
        IncWF own' (L.foldl (jResetStep pexits) mc).2 (L.foldl (jResetStep pexits) mc).1
  | [], _, own, _, h => ⟨own, fun _ _ => rfl, Nat.le_refl _, h⟩
  | k :: L, mc, own, hc, h => by
    rw [List.foldl_cons]
    unfold jResetStep
    split
    · rename_i x _
      obtain ⟨own', ho, hle, hw⟩ := foldl_jResetStep pexits L (incSet mc.1 x mc.2, mc.2 + 1) _
        (Nat.succ_pos _) (h.alloc hc x)
      exact ⟨own', fun n hn => (ho n (Nat.lt_succ_of_lt hn)).trans (ite_eq_right (Nat.ne_of_lt hn)),
        Nat.le_of_succ_le hle, hw⟩
    · exact foldl_jResetStep pexits L mc own hc h

/-- **The incarnation invariant of the passification state** under the ownership `own`: the
    counter is positive and every processed block's exit map is well formed below it. -/
@[expose] def PInv (own : Nat → String) (st : PState Expression) : Prop :=
  0 < st.counter ∧ ∀ l m, st.exits.get? l = some m → IncWF own st.counter m

/-- Under `PInv`, the exit map of any label, the empty map when it has none, is well formed
    below the counter. -/
theorem PInv.getD {own : Nat → String} {st : PState Expression} (h : PInv own st) (l : String) :
    IncWF own st.counter ((st.exits.get? l).getD {}) := by
  cases hl : st.exits.get? l with
  | none => exact incWF_empty own _
  | some m => exact h.2 l m hl

/-- Under `PInv`, the exit map of every predecessor listed by `jPexits` is well formed below the
    counter. -/
theorem PInv.pexits {own : Nat → String} {st : PState Expression} (h : PInv own st)
    {ps : List String} {q : String × IncMap Expression} (hq : q ∈ jPexits st ps) :
    IncWF own st.counter q.2 := by
  obtain ⟨pl, -, rfl⟩ := List.mem_map.1 hq
  exact h.getD pl

section
variable (nm : Naming) (tys : TyMap Expression) (inline : Expression.Ty → Bool)
  (sameDef : Expression.Expr → Expression.Expr → Bool) (dbu : Bool)
  (blocks : Std.HashMap String (PBlock Expression)) (preds : Std.HashMap String (List String))
  (idom : Std.HashMap String String)

/-- **The entry map of a block is well formed** below the entry counter, which is at least the
    state's, under an ownership agreeing with the state's below the state's counter. -/
theorem entryParts_incWF {own : Nat → String} {st : PState Expression} (h : PInv own st)
    (label : String) :
    ∃ own', (∀ n, n < st.counter → own' n = own n) ∧
      st.counter ≤ (entryParts nm tys sameDef dbu preds idom st label).2.2.1 ∧
      IncWF own' (entryParts nm tys sameDef dbu preds idom st label).2.2.1
        (entryParts nm tys sameDef dbu preds idom st label).1 := by
  rcases hps : jPreds preds st label with _ | ⟨p0, _ | ⟨p1, r⟩⟩
  · rw [entryParts_nil nm tys sameDef dbu preds idom st label hps]
    exact ⟨own, fun _ _ => rfl, Nat.le_refl _, incWF_empty own _⟩
  · rw [entryParts_single nm tys sameDef dbu preds idom st label hps]
    exact ⟨own, fun _ _ => rfl, Nat.le_refl _, h.getD p0⟩
  · rw [entryParts_join nm tys sameDef dbu preds idom st label hps]
    unfold joinParts
    dsimp only
    refine foldl_jResetStep _ _ (_, st.counter) own h.1 ?_
    refine (IncWF.foldl_incSet _ (fun e he => ?_) (h.getD p0)).congr
      (by rw [← Array.foldl_toList]; exact (foldl_jDeclStep _ _ _).1)
      (by rw [← Array.foldl_toList]; exact (foldl_jDeclStep _ _ _).2)
    obtain ⟨k, hk⟩ : ∃ k, jMaxOf (jPexits st (p0 :: p1 :: r)) k = some e :=
      (List.mem_append.1 he).elim (fun h => (List.mem_filterMap.1 h).imp fun _ h => h.2)
        (fun h => (List.mem_filterMap.1 h).imp fun _ h => h.2)
    obtain ⟨rfl, q, hq, hqv⟩ := jMaxOf_mem hk
    obtain ⟨hx, hn, hb, ho, -⟩ := (h.pexits hq).1 _ _ _ hqv
    exact ⟨hn, hb, ho.trans hx.symm⟩


/-- **One block keeps the incarnation invariant**, under an ownership agreeing below the old
    counter, and the counter only grows. -/
theorem passifyLabel_pInv {own : Nat → String} {st : PState Expression} (h : PInv own st)
    (label : String) :
    ∃ own', (∀ n, n < st.counter → own' n = own n) ∧
      st.counter ≤ (passifyLabel nm tys inline sameDef dbu blocks preds idom st label).counter ∧
      PInv own' (passifyLabel nm tys inline sameDef dbu blocks preds idom st label) := by
  rw [passifyLabel_eq nm tys inline sameDef dbu blocks preds idom st label]
  obtain ⟨own1, ho1, hle1, hw1⟩ := entryParts_incWF nm tys sameDef dbu preds idom h label
  generalize entryParts nm tys sameDef dbu preds idom st label = J at ho1 hle1 hw1
  have hold : ∀ b, b ≥ J.2.2.1 → ∀ own', (∀ n, n < J.2.2.1 → own' n = own1 n) →
      ∀ l m, st.exits.get? l = some m → IncWF own' b m := fun b hb own' ho' l m hm =>
    (h.2 l m hm).mono (by omega) fun n hn => (ho' n (by omega)).trans (ho1 n hn)
  unfold blockStep
  split
  · exact ⟨own1, ho1, hle1, Nat.lt_of_lt_of_le h.1 hle1,
      hold _ (Nat.le_refl _) own1 (fun _ _ => rfl)⟩
  · rename_i b _
    obtain ⟨own2, ho2, hle2, hw2⟩ := processCmds_incWF nm tys inline b.cmds (J.2.2.1, J.1, #[], #[])
      own1 (Nat.lt_of_lt_of_le h.1 hle1) hw1
    have hpos := Nat.lt_of_lt_of_le h.1 hle1
    refine ⟨own2, fun n hn => (ho2 n (by omega)).trans (ho1 n hn),
      by simp only [processCmds_eq]; omega, by simp only [processCmds_eq]; omega, fun l m hm => ?_⟩
    simp only [processCmds_eq, Std.HashMap.get?_insert] at hm ⊢
    split at hm
    · cases hm; exact hw2
    · exact hold _ hle2 own2 ho2 l m hm

/-- **The incarnation invariant along the block order**, from the initial state. -/
theorem foldl_passifyLabel_pInv :
    ∀ (order : List String) (st : PState Expression) (own : Nat → String), PInv own st →
      ∃ own', (∀ n, n < st.counter → own' n = own n) ∧
        st.counter ≤
          (order.foldl (passifyLabel nm tys inline sameDef dbu blocks preds idom) st).counter ∧
        PInv own' (order.foldl (passifyLabel nm tys inline sameDef dbu blocks preds idom) st)
  | [], _, own, h => ⟨own, fun _ _ => rfl, Nat.le_refl _, h⟩
  | l :: order, st, own, h => by
    obtain ⟨own1, ho1, hle1, h1⟩ :=
      passifyLabel_pInv nm tys inline sameDef dbu blocks preds idom h l
    obtain ⟨own2, ho2, hle2, h2⟩ := foldl_passifyLabel_pInv order _ own1 h1
    exact ⟨own2, fun n hn => (ho2 n (by omega)).trans (ho1 n hn), by rw [List.foldl_cons]; omega,
      h2⟩
end

end
end Core.PassiveVC

namespace Core.PassiveVC

/-- The partition loop of `Array.qsort` permutes its vector. -/
private theorem qpartition_loop_perm {α : Type} {n : Nat} (lt : α → α → Bool) (lo hi : Nat)
    (hhi : hi < n) (pivot : α) (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k)
    (w : k ≤ hi) : (Array.qpartition.loop lt lo hi hhi pivot as i k ilo ik w).2.Perm as := by
  fun_induction Array.qpartition.loop with
  | case1 as i k _ _ _ h hlt ih => exact ih.trans (Vector.swap_perm (by omega) (by omega))
  | case2 as i k _ _ _ h hlt ih => exact ih
  | case3 as i k _ _ _ h => exact Vector.swap_perm (by omega) (by omega)

/-- The partition step of `Array.qsort` permutes its vector. -/
private theorem qpartition_perm {α : Type} {n : Nat} (as : Vector α n) (lt : α → α → Bool)
    (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    (Array.qpartition as lt lo hi w hlo hhi).2.Perm as := by
  unfold Array.qpartition
  refine (qpartition_loop_perm ..).trans ?_
  have hs : ∀ (c : Bool) (bs : Vector α n) (i j : Nat) (hi : i < n) (hj : j < n),
      (if c then bs.swap i j hi hj else bs).Perm bs := fun c bs i j hi hj => by
    cases c
    · exact .refl _
    · exact Vector.swap_perm hi hj
  exact (hs _ _ _ _ _ _).trans ((hs _ _ _ _ _ _).trans (hs _ _ _ _ _ _))

/-- The recursive sort of `Array.qsort` permutes its vector. -/
private theorem qsort_sort_perm {α : Type} (lt : α → α → Bool) {n : Nat} (as : Vector α n)
    (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    (Array.qsort.sort lt as lo hi w hlo hhi).Perm as := by
  fun_induction Array.qsort.sort with
  | case1 as0 lo hi w hlo hhi _ _ _ _ hp _ =>
    have hq := qpartition_perm as0 lt lo hi w hlo hhi
    rw [hp] at hq
    exact hq
  | case2 as0 lo hi w hlo hhi _ _ _ _ hp _ _ ih2 ih1 =>
    have hq := qpartition_perm as0 lt lo hi w hlo hhi
    rw [hp] at hq
    exact ih1.trans (ih2.trans hq)
  | case3 => exact .refl _

/-- `Array.qsort` permutes its array. -/
private theorem qsort_perm {α : Type} (as : Array α) (lt : α → α → Bool) :
    (as.qsort lt).Perm as := by
  unfold Array.qsort
  split
  · exact .refl _
  · exact (Vector.perm_iff_toArray_perm.1 (qsort_sort_perm ..)).trans (.refl _)

end Core.PassiveVC

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen
public section

/-- A key of a join was written at the bound or later on some predecessor. -/
theorem mem_jKeys {pexits : List (String × IncMap Expression)} {since : Nat} {k : String}
    (h : k ∈ (jKeys pexits since).toList) : ∃ q ∈ pexits, k ∈ keysFrom q.2 since := by
  unfold jKeys at h
  have h1 := (Array.mem_qsort _ _ _).1 h
  rw [Array.mem_toList_iff, Std.HashSet.mem_toArray, Std.HashSet.mem_ofList] at h1
  obtain ⟨q, hq, hk⟩ := List.mem_flatMap.1 (List.contains_iff_mem.1 h1)
  exact ⟨q, hq, hk⟩

/-- A step of `jMaxOf` keeps a found incarnation or raises it. -/
private theorem jMaxStep_some (k : String) {best : Option (String × Expression.Ident × Nat)}
    {e : String × Expression.Ident × Nat} (hb : best = some e) (q : String × IncMap Expression) :
    ∃ e', jMaxStep k best q = some e' ∧ e.2.2 ≤ e'.2.2 := by
  subst hb
  obtain ⟨a, b, m'⟩ := e
  unfold jMaxStep
  rcases q.2.byVar.get? k with _ | ⟨y, m⟩
  · exact ⟨_, rfl, Nat.le_refl _⟩
  · simp only
    split
    · exact ⟨_, rfl, by simp only; omega⟩
    · exact ⟨_, rfl, Nat.le_refl _⟩

/-- A step of `jMaxOf` at a map having the key finds an incarnation at least its own. -/
private theorem jMaxStep_get (k : String) (best : Option (String × Expression.Ident × Nat))
    {q : String × IncMap Expression} {y : Expression.Ident} {m : Nat}
    (hq : q.2.byVar[k]? = some (y, m)) :
    ∃ e', jMaxStep k best q = some e' ∧ m ≤ e'.2.2 := by
  unfold jMaxStep
  rw [Std.TreeMap.get?_eq_getElem?, hq]
  rcases best with _ | ⟨a, b, m'⟩
  · exact ⟨_, rfl, Nat.le_refl _⟩
  · simp only
    split
    · exact ⟨_, rfl, Nat.le_refl _⟩
    · exact ⟨_, rfl, by simp only; omega⟩

/-- Folding `jMaxStep` from a found incarnation finds an incarnation at least as large. -/
private theorem foldl_jMaxStep_some (k : String) :
    ∀ (L : List (String × IncMap Expression)) {best : Option (String × Expression.Ident × Nat)}
      {e : String × Expression.Ident × Nat}, best = some e →
      ∃ e', L.foldl (jMaxStep k) best = some e' ∧ e.2.2 ≤ e'.2.2
  | [], _, e, hb => ⟨e, hb, Nat.le_refl _⟩
  | q :: L, _, _, hb => by
    obtain ⟨e1, h1, hle1⟩ := jMaxStep_some k hb q
    obtain ⟨e2, h2, hle2⟩ := foldl_jMaxStep_some k L h1
    exact ⟨e2, h2, Nat.le_trans hle1 hle2⟩

/-- The incarnation `jMaxOf` picks is at least that of every predecessor having the key. -/
theorem jMaxOf_ge {pexits : List (String × IncMap Expression)} {k : String}
    {q : String × IncMap Expression} (hq : q ∈ pexits) {x : Expression.Ident} {n : Nat}
    (hx : q.2.byVar[k]? = some (x, n)) :
    ∃ e, jMaxOf pexits k = some e ∧ n ≤ e.2.2 := by
  obtain ⟨L1, L2, rfl⟩ := List.append_of_mem hq
  unfold jMaxOf
  rw [List.foldl_append, List.foldl_cons]
  obtain ⟨e1, h1, hle1⟩ := jMaxStep_get k (L1.foldl (jMaxStep k) none) hx
  obtain ⟨e2, h2, hle2⟩ := foldl_jMaxStep_some k L2 h1
  exact ⟨e2, h2, Nat.le_trans hle1 hle2⟩

/-- **`m'` extends `m` from `c` on**: every variable of `m'` has its incarnation in `m`, or one
    allocated at `c` or later. -/
@[expose] def Ext (c : Nat) (m m' : IncMap Expression) : Prop :=
  ∀ k : String, m'.byVar[k]? = m.byVar[k]? ∨ ∃ x n, m'.byVar[k]? = some (x, n) ∧ c ≤ n

/-- A map extends itself. -/
theorem Ext.refl (c : Nat) (m : IncMap Expression) : Ext c m m := fun _ => .inl rfl

/-- Extension from `c` on is transitive. -/
theorem Ext.trans {c : Nat} {m m' m'' : IncMap Expression} (h : Ext c m m') (h' : Ext c m' m'') :
    Ext c m m'' := fun k => (h' k).elim (fun e => e ▸ h k) .inr

/-- Extension reads only the variable index of the extending map. -/
theorem Ext.congr {c : Nat} {m m' m'' : IncMap Expression} (h : Ext c m m')
    (hv : m''.byVar = m'.byVar) : Ext c m m'' := fun k => hv ▸ h k

/-- Setting an incarnation allocated at `c` or later keeps an extension from `c` on. -/
theorem Ext.incSet {c : Nat} {m m' : IncMap Expression} (h : Ext c m m') (x : Expression.Ident)
    {n : Nat} (hn : c ≤ n) : Ext c m (PassiveVCGen.incSet m' x n) := by
  intro k
  simp only [PassiveVCGen.incSet, Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq]
  split
  · exact .inr ⟨x, n, rfl, hn⟩
  · exact h k

/-- Setting incarnations allocated at `c` or later keeps an extension from `c` on. -/
private theorem Ext.foldl_incSet {c : Nat} {m : IncMap Expression} :
    ∀ (L : List (String × Expression.Ident × Nat)) {m' : IncMap Expression},
      (∀ e ∈ L, c ≤ e.2.2) → Ext c m m' →
      Ext c m (L.foldl (fun m (e : String × Expression.Ident × Nat) =>
        PassiveVCGen.incSet m e.2.1 e.2.2) m')
  | [], _, _, h => h
  | e :: L, _, hL, h =>
    Ext.foldl_incSet L (fun e' h' => hL e' (List.mem_cons_of_mem _ h'))
      (h.incSet e.2.1 (hL e List.mem_cons_self))

/-- A block's commands only allocate incarnations at the counter or later. -/
private theorem processCmds_ext (nm : Naming) (tys : TyMap Expression)
    (inline : Expression.Ty → Bool)
    (c : Nat) (m : IncMap Expression) :
    ∀ (cs : List (Cmd Expression)) (acc : Nat × IncMap Expression × Array (Cmd Expression) ×
        Inlined Expression), c ≤ acc.1 → Ext c m acc.2.1 →
      Ext c m (cs.foldl (pcStep nm tys inline) acc).2.1
  | [], _, _, h => h
  | cmd :: cs, acc, hc, h => by
    rw [List.foldl_cons]
    rcases processCmd_shape nm tys inline acc.1 acc.2.1 cmd with ⟨h1, h2, -⟩ | ⟨x, h1, h2, -⟩
    · exact processCmds_ext nm tys inline c m cs _ (h1.symm ▸ hc) (h.congr h2)
    · exact processCmds_ext nm tys inline c m cs _ (h1.symm ▸ Nat.le_succ_of_le hc)
        ((h.incSet x hc).congr h2)

/-- The reset fold only allocates incarnations at the counter or later. -/
private theorem foldl_jResetStep_ext (pexits : List (String × IncMap Expression)) {c : Nat}
    {m : IncMap Expression} :
    ∀ (L : List String) (mc : IncMap Expression × Nat), c ≤ mc.2 → Ext c m mc.1 →
      Ext c m (L.foldl (jResetStep pexits) mc).1
  | [], _, _, h => h
  | k :: L, mc, hc, h => by
    rw [List.foldl_cons]
    unfold jResetStep
    split
    · exact foldl_jResetStep_ext pexits L _ (Nat.le_succ_of_le hc) (h.incSet _ hc)
    · exact foldl_jResetStep_ext pexits L mc hc h

/-- **A join extends every map its predecessors extend**, from a bound at most the join's: its
    variables keep the first predecessor's incarnation, or take an incarnation written at the
    join's bound or later, or a fresh one. -/
private theorem joinParts_ext (nm : Naming) (tys : TyMap Expression)
    (sameDef : Expression.Expr → Expression.Expr → Bool)
    (dbu : Bool) (idom : Std.HashMap String String) {own : Nat → String} {st : PState Expression}
    (hP : PInv own st) (label : String) {ps : List String} {p0 : String} (hp0 : p0 ∈ ps)
    {c : Nat} {mD : IncMap Expression} (hq : ∀ pl ∈ ps, Ext c mD ((st.exits.get? pl).getD {}))
    (hcs : c ≤ jSince idom st label) (hcnt : c ≤ st.counter) :
    Ext c mD (joinParts nm tys sameDef dbu idom st label ps p0).1 := by
  unfold joinParts
  dsimp only
  refine foldl_jResetStep_ext _ _ (_, st.counter) hcnt ?_
  refine (Ext.foldl_incSet _ (fun e he => ?_) (hq p0 hp0)).congr
    (by rw [← Array.foldl_toList]; exact (foldl_jDeclStep _ _ _).1)
  obtain ⟨k, hkK, hk⟩ : ∃ k, k ∈ (jKeys (jPexits st ps) (jSince idom st label)).toList ∧
      jMaxOf (jPexits st ps) k = some e := by
    rcases List.mem_append.1 he with h | h <;> obtain ⟨k, hk, he⟩ := List.mem_filterMap.1 h
    · simp only [jPlain, List.partition_eq_filter_filter, List.mem_filter] at hk
      exact ⟨k, hk.1, he⟩
    · simp only [jAgreed, List.partition_eq_filter_filter, List.mem_filter] at hk
      exact ⟨k, hk.1.1, he⟩
  obtain ⟨q, hq, hkq⟩ := mem_jKeys hkK
  obtain ⟨x, n, hx, hn⟩ := ((hP.pexits hq).mem_keysFrom _ k).1 hkq
  obtain ⟨e', he', hle⟩ := jMaxOf_ge hq hx
  cases hk.symm.trans he'
  omega

/-- **The extension invariant of the passification state** for the ancestry `A` (the
    dominator tree): every processed block's exit map extends the exit map of each processed
    ancestor from the ancestor's counter on; ancestors' counters are at most their
    descendants'; every recorded counter is at most the state's. -/
@[expose] def ExtInv (A : String → String → Prop) (st : PState Expression) : Prop :=
  (∀ D b mD mb cD, A D b → st.exits.get? D = some mD → st.counters.get? D = some cD →
    st.exits.get? b = some mb → Ext cD mD mb) ∧
  (∀ D b cD cb, A D b → st.counters.get? D = some cD → st.counters.get? b = some cb → cD ≤ cb) ∧
  (∀ D c, st.counters.get? D = some c → c ≤ st.counter)

/-- The ancestry facts at the step of `label`: `label` is not processed and has no processed
    descendant, its processed ancestors are recorded, and its ancestors other than itself are
    those of its only predecessor, or of its immediate dominator `i` at a join, which is an
    ancestor of every predecessor. -/
@[expose] def StepAnc (A : String → String → Prop) (preds : Std.HashMap String (List String))
    (idom : Std.HashMap String String) (st : PState Expression) (label : String) : Prop :=
  st.exits.get? label = none ∧ st.counters.get? label = none ∧
  (∀ b, A label b → b = label ∨ (st.exits.get? b = none ∧ st.counters.get? b = none)) ∧
  (∀ D, A D label → D = label ∨ ∃ mD cD, st.exits.get? D = some mD ∧ st.counters.get? D = some cD) ∧
  (jPreds preds st label = [] → ∀ D, A D label → D = label) ∧
  (∀ pl, jPreds preds st label = [pl] → ∀ D, A D label → D = label ∨ A D pl) ∧
  (∀ p0 p1 r, jPreds preds st label = p0 :: p1 :: r → ∃ i, idom.get? label = some i ∧
    A i label ∧ i ≠ label ∧ (∀ D, A D label → D = label ∨ A D i) ∧
    ∀ pl ∈ jPreds preds st label, A i pl)

/-- The processed predecessors of a block: its predecessors that are processed. -/
theorem mem_jPreds_iff {preds : Std.HashMap String (List String)} {st : PState Expression}
    {l pl : String} :
    pl ∈ jPreds preds st l ↔ pl ∈ preds.getD l [] ∧ (st.exits.get? pl).isSome := by
  simp [jPreds, List.mem_filter, mem_dedupLabels, Std.HashMap.get?_eq_getElem?,
    Std.HashMap.contains_iff_mem]

/-- A processed predecessor has an exit map. -/
theorem mem_jPreds {preds : Std.HashMap String (List String)} {st : PState Expression}
    {label pl : String} (h : pl ∈ jPreds preds st label) : ∃ m, st.exits.get? pl = some m :=
  Option.isSome_iff_exists.1 (mem_jPreds_iff.1 h).2

section
variable (nm : Naming) (tys : TyMap Expression) (inline : Expression.Ty → Bool)
  (sameDef : Expression.Expr → Expression.Expr → Bool) (dbu : Bool)
  (blocks : Std.HashMap String (PBlock Expression)) (preds : Std.HashMap String (List String))
  (idom : Std.HashMap String String)

/-- The entry map of a block extends the exit map of each of its processed proper ancestors,
    from the ancestor's counter on. -/
private theorem entryParts_ext {A : String → String → Prop} (hT : ∀ a b c, A a b → A b c → A a c)
    {own : Nat → String} {st : PState Expression} (hP : PInv own st) (hE : ExtInv A st)
    {label : String} (hS : StepAnc A preds idom st label) {D : String} (hD : A D label)
    (hne : D ≠ label) {mD : IncMap Expression} {cD : Nat} (hmD : st.exits.get? D = some mD)
    (hcD : st.counters.get? D = some cD) :
    Ext cD mD (entryParts nm tys sameDef dbu preds idom st label).1 := by
  obtain ⟨-, -, -, hanc, h0, h1, h2⟩ := hS
  rcases hps : jPreds preds st label with _ | ⟨p0, _ | ⟨p1, r⟩⟩
  · exact absurd (h0 hps D hD) hne
  · rw [entryParts_single nm tys sameDef dbu preds idom st label hps]
    obtain ⟨m, hm⟩ := mem_jPreds (hps ▸ List.mem_singleton_self p0)
    rw [hm]
    exact hE.1 D p0 mD m cD ((h1 p0 hps D hD).resolve_left hne) hmD hcD hm
  · rw [entryParts_join nm tys sameDef dbu preds idom st label hps]
    obtain ⟨i, hi, hil, hine, hDi, hip⟩ := h2 p0 p1 r hps
    obtain ⟨-, ci, -, hci⟩ := (hanc i hil).resolve_left hine
    have hAi := (hDi D hD).resolve_left hne
    refine joinParts_ext nm tys sameDef dbu idom hP label List.mem_cons_self (fun pl hpl => ?_)
      ?_ (hE.2.2 D cD hcD)
    · obtain ⟨m, hm⟩ := mem_jPreds (hps ▸ hpl)
      rw [hm]
      exact hE.1 D pl mD m cD (hT _ _ _ hAi (hip pl (hps ▸ hpl))) hmD hcD hm
    · simp only [jSince, hi, Option.bind_some, hci, Option.getD_some]
      exact hE.2.1 D i cD ci hAi hcD hci

/-- A block's commands only raise the counter. -/
theorem processCmds_counter_le (nm : Naming) (tys : TyMap Expression)
    (inline : Expression.Ty → Bool) :
    ∀ (cs : List (Cmd Expression)) (acc : Nat × IncMap Expression × Array (Cmd Expression) ×
      Inlined Expression), acc.1 ≤ (cs.foldl (pcStep nm tys inline) acc).1
  | [], _ => Nat.le_refl _
  | cmd :: cs, acc => by
    rw [List.foldl_cons]
    refine Nat.le_trans ?_ (processCmds_counter_le nm tys inline cs _)
    show acc.1 ≤ (processCmd nm tys inline acc.1 acc.2.1 cmd).1
    rcases processCmd_shape nm tys inline acc.1 acc.2.1 cmd with ⟨h1, -⟩ | ⟨_, h1, -⟩ <;> omega

/-- **One block keeps the extension invariant**, at a step where the ancestry facts hold. -/
theorem passifyLabel_extInv {A : String → String → Prop} (hT : ∀ a b c, A a b → A b c → A a c)
    {own : Nat → String} {st : PState Expression} (hP : PInv own st) (hE : ExtInv A st)
    {label : String} (hS : StepAnc A preds idom st label) :
    ExtInv A (passifyLabel nm tys inline sameDef dbu blocks preds idom st label) := by
  have hJ := fun D hD hne mD cD hmD hcD =>
    entryParts_ext nm tys sameDef dbu preds idom hT hP hE hS (D := D) hD hne (mD := mD) (cD := cD)
      hmD hcD
  obtain ⟨-, -, hle1, -⟩ := entryParts_incWF nm tys sameDef dbu preds idom hP label
  obtain ⟨-, -, hdesc, -, -, -, -⟩ := hS
  rw [passifyLabel_eq nm tys inline sameDef dbu blocks preds idom st label]
  generalize entryParts nm tys sameDef dbu preds idom st label = J at hJ hle1
  unfold blockStep
  split
  · exact ⟨hE.1, hE.2.1, fun D c hc => Nat.le_trans (hE.2.2 D c hc) hle1⟩
  · rename_i b _
    simp only [processCmds_eq]
    have hcnt := processCmds_counter_le nm tys inline b.cmds (J.2.2.1, J.1, #[], #[])
    generalize hR' : b.cmds.foldl (pcStep nm tys inline) (J.2.2.1, J.1, #[], #[]) = R at hcnt
    have hX : ∀ D mD cD, st.exits.get? D = some mD → st.counters.get? D = some cD →
        A D label → D ≠ label → Ext cD mD R.2.1 := fun D mD cD hmD hcD hD hne =>
      hR' ▸ processCmds_ext nm tys inline cD mD b.cmds (J.2.2.1, J.1, #[], #[])
        (Nat.le_trans (hE.2.2 D cD hcD) hle1) (hJ D hD hne mD cD hmD hcD)
    refine ⟨fun D b' mD mb cD hD hmD hcD hmb => ?_, fun D b' cD cb hD hcD hcb => ?_,
      fun D c hc => ?_⟩
    · simp only [Std.HashMap.get?_insert, beq_iff_eq] at hmD hcD hmb
      rcases Classical.em (label = b') with rfl | hbl
      · rw [ite_eq_left rfl] at hmb
        cases hmb
        rcases Classical.em (label = D) with rfl | hDl
        · rw [ite_eq_left rfl] at hmD; cases hmD; exact Ext.refl _ _
        · rw [ite_eq_right hDl] at hmD hcD; exact hX D mD cD hmD hcD hD (Ne.symm hDl)
      · rw [ite_eq_right hbl] at hmb
        rcases Classical.em (label = D) with rfl | hDl
        · exact absurd hmb (((hdesc b' hD).resolve_left (Ne.symm hbl)).1 ▸ nofun)
        · rw [ite_eq_right hDl] at hmD hcD; exact hE.1 D b' mD mb cD hD hmD hcD hmb
    · simp only [Std.HashMap.get?_insert, beq_iff_eq] at hcD hcb
      rcases Classical.em (label = b') with rfl | hbl
      · rw [ite_eq_left rfl] at hcb
        cases hcb
        rcases Classical.em (label = D) with rfl | hDl
        · rw [ite_eq_left rfl] at hcD; cases hcD; exact Nat.le_refl _
        · rw [ite_eq_right hDl] at hcD
          exact Nat.le_trans (hE.2.2 D cD hcD) (Nat.le_trans hle1 hcnt)
      · rw [ite_eq_right hbl] at hcb
        rcases Classical.em (label = D) with rfl | hDl
        · exact absurd hcb (((hdesc b' hD).resolve_left (Ne.symm hbl)).2 ▸ nofun)
        · rw [ite_eq_right hDl] at hcD; exact hE.2.1 D b' cD cb hD hcD hcb
    · simp only [Std.HashMap.get?_insert] at hc
      split at hc
      · cases hc; exact Nat.le_refl _
      · exact Nat.le_trans (hE.2.2 D c hc) (Nat.le_trans hle1 hcnt)

end

end
end Core.PassiveVC

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen
public section

/-- A key of a predecessor at the bound or later is a key of the join. -/
private theorem mem_jKeys_of {pexits : List (String × IncMap Expression)} {since : Nat} {k : String}
    {q : String × IncMap Expression} (hq : q ∈ pexits) (hk : k ∈ keysFrom q.2 since) :
    k ∈ (jKeys pexits since).toList := by
  unfold jKeys
  refine (Array.mem_qsort _ _ _).2 ?_
  rw [Array.mem_toList_iff, Std.HashSet.mem_toArray, Std.HashSet.mem_ofList]
  exact List.contains_iff_mem.2 (List.mem_flatMap.2 ⟨q, hq, hk⟩)

/-- **Predecessors agree on a key the join does not look at**: when every predecessor's map
    extends `mI` from the join's bound on, a key absent from the join's keys has `mI`'s entry in
    every predecessor. -/
theorem nonkey_eq {own : Nat → String} {b : Nat} {pexits : List (String × IncMap Expression)}
    {since : Nat} {mI : IncMap Expression} (hW : ∀ q ∈ pexits, IncWF own b q.2)
    (hX : ∀ q ∈ pexits, Ext since mI q.2) {k : String}
    (hk : k ∉ (jKeys pexits since).toList) {q : String × IncMap Expression} (hq : q ∈ pexits) :
    q.2.byVar[k]? = mI.byVar[k]? :=
  (hX q hq k).resolve_right fun ⟨x, n, hx, hn⟩ =>
    hk (mem_jKeys_of hq (((hW q hq).mem_keysFrom since k).2 ⟨x, n, hx, hn⟩))

/-- Setting incarnations of variables whose keys differ from `k` keeps `k`'s entry. -/
private theorem foldl_incSet_byVar_ne {k : String} :
    ∀ (L : List (String × Expression.Ident × Nat)) (m : IncMap Expression),
      (∀ e ∈ L, toString e.2.1 ≠ k) →
      (L.foldl (fun m (e : String × Expression.Ident × Nat) => incSet m e.2.1 e.2.2) m).byVar[k]? =
        m.byVar[k]?
  | [], _, _ => rfl
  | e :: L, m, h => by
    rw [List.foldl_cons, foldl_incSet_byVar_ne L _ fun e' h' => h e' (List.mem_cons_of_mem _ h')]
    simp only [incSet, Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq,
      ite_eq_right (h e List.mem_cons_self)]

/-- The reset fold over keys other than `k` keeps `k`'s entry, when each predecessor lists each
    variable under its own key. -/
private theorem foldl_jResetStep_byVar_ne {own : Nat → String} {b : Nat}
    {pexits : List (String × IncMap Expression)} (hW : ∀ q ∈ pexits, IncWF own b q.2) {k : String} :
    ∀ (L : List String) (mc : IncMap Expression × Nat), k ∉ L →
      (L.foldl (jResetStep pexits) mc).1.byVar[k]? = mc.1.byVar[k]?
  | [], _, _ => rfl
  | k' :: L, mc, hk => by
    rw [List.foldl_cons, foldl_jResetStep_byVar_ne hW L _ (fun h => hk (List.mem_cons_of_mem _ h))]
    unfold jResetStep
    split
    · rename_i x hx
      obtain ⟨q, hq, hqx⟩ := List.exists_of_findSome?_eq_some hx
      obtain ⟨⟨y, n⟩, hy, rfl⟩ := Option.map_eq_some_iff.1 hqx
      have hyk := ((hW q hq).1 k' y n (by rwa [← Std.TreeMap.get?_eq_getElem?])).1
      simp only [incSet, Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq]
      rw [ite_eq_right (fun (h : toString y = k) => hk (h ▸ hyk ▸ List.mem_cons_self))]
    · rfl

/-- The variables a join sets take their keys among the join's keys. -/
private theorem joined_key {own : Nat → String} {b : Nat}
    {pexits : List (String × IncMap Expression)}
    (hW : ∀ q ∈ pexits, IncWF own b q.2) {L : List String} {e : String × Expression.Ident × Nat}
    (he : e ∈ L.filterMap (jMaxOf pexits)) : ∃ k ∈ L, e.1 = k ∧ toString e.2.1 = k := by
  obtain ⟨k, hk, hm⟩ := List.mem_filterMap.1 he
  obtain ⟨rfl, q, hq, hqv⟩ := jMaxOf_mem hm
  exact ⟨_, hk, rfl, ((hW q hq).1 _ _ _ hqv).1⟩

/-- A plain key of a join is one of its keys. -/
private theorem mem_jPlain {nm : Naming} {st : PState Expression}
    {pexits : List (String × IncMap Expression)}
    {keys : Array String} {k : String} (h : k ∈ jPlain nm st pexits keys) : k ∈ keys.toList := by
  simp only [jPlain, List.partition_eq_filter_filter, List.mem_filter] at h
  exact h.1

/-- An agreed key of a join is one of its keys. -/
private theorem mem_jAgreed {nm : Naming} {st : PState Expression}
    {sameDef : Expression.Expr → Expression.Expr → Bool}
    {dbu : Bool} {pexits : List (String × IncMap Expression)} {since : Nat}
    {keys : Array String} {k : String} (h : k ∈ jAgreed nm st sameDef dbu pexits since keys) :
    k ∈ keys.toList := by
  simp only [jAgreed, List.partition_eq_filter_filter, List.mem_filter] at h
  exact h.1.1

/-- A reset key of a join is one of its keys. -/
private theorem mem_jReset {nm : Naming} {st : PState Expression}
    {sameDef : Expression.Expr → Expression.Expr → Bool}
    {dbu : Bool} {pexits : List (String × IncMap Expression)} {since : Nat}
    {keys : Array String} {k : String} (h : k ∈ jReset nm st sameDef dbu pexits since keys) :
    k ∈ keys.toList := by
  simp only [jReset, List.partition_eq_filter_filter, List.mem_filter] at h
  exact h.1.1

/-- **A join keeps the first predecessor's entry of a key it does not look at.** -/
theorem joinParts_nonkey (nm : Naming) (tys : TyMap Expression)
    (sameDef : Expression.Expr → Expression.Expr → Bool) (dbu : Bool)
    (idom : Std.HashMap String String) {own : Nat → String} {b : Nat} {st : PState Expression}
    (label : String) {ps : List String} (p0 : String)
    (hW : ∀ q ∈ jPexits st ps, IncWF own b q.2) {k : String}
    (hk : k ∉ (jKeys (jPexits st ps) (jSince idom st label)).toList) :
    (joinParts nm tys sameDef dbu idom st label ps p0).1.byVar[k]? =
      ((st.exits.get? p0).getD {}).byVar[k]? := by
  unfold joinParts
  dsimp only
  rw [foldl_jResetStep_byVar_ne hW _ _ (fun h => hk (mem_jReset h))]
  rw [← Array.foldl_toList, (foldl_jDeclStep _ _ _).1]
  refine foldl_incSet_byVar_ne _ _ fun e he hek => hk ?_
  rcases List.mem_append.1 he with h | h <;> obtain ⟨k', hk', -, hs⟩ := joined_key hW h
  · exact hs.symm.trans hek ▸ mem_jPlain hk'
  · exact hs.symm.trans hek ▸ mem_jAgreed hk'

/-- Setting incarnations in which the only entry for `k` is `e`: once `e` is listed, `k` ends at
    `e`'s incarnation. -/
private theorem foldl_incSet_byVar_unique {k : String} {e : String × Expression.Ident × Nat} :
    ∀ (L : List (String × Expression.Ident × Nat)) (m : IncMap Expression),
      (∀ e' ∈ L, toString e'.2.1 = k → e' = e) → toString e.2.1 = k →
      (m.byVar[k]? = some (e.2.1, e.2.2) ∨ e ∈ L) →
      (L.foldl (fun m (e : String × Expression.Ident × Nat) => incSet m e.2.1 e.2.2) m).byVar[k]? =
        some (e.2.1, e.2.2)
  | [], _, _, _, h => h.resolve_right List.not_mem_nil
  | e0 :: L, m, hu, hk, h => by
    rw [List.foldl_cons]
    refine foldl_incSet_byVar_unique L _ (fun e' h' => hu e' (List.mem_cons_of_mem _ h')) hk ?_
    simp only [incSet, Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq]
    by_cases h0 : toString e0.2.1 = k
    · rw [ite_eq_left h0, hu e0 List.mem_cons_self h0]; exact .inl rfl
    · rw [ite_eq_right h0]
      rcases h with h | h
      · exact .inl h
      · rcases List.mem_cons.1 h with rfl | h
        · exact absurd hk h0
        · exact .inr h

/-- **A join sets a plain key to its largest incarnation among the predecessors.** -/
theorem joinParts_plain (nm : Naming) (tys : TyMap Expression)
    (sameDef : Expression.Expr → Expression.Expr → Bool) (dbu : Bool)
    (idom : Std.HashMap String String) {own : Nat → String} {b : Nat} {st : PState Expression}
    (label : String) {ps : List String} (p0 : String)
    (hW : ∀ q ∈ jPexits st ps, IncWF own b q.2) {k : String}
    (hk : k ∈ jPlain nm st (jPexits st ps) (jKeys (jPexits st ps) (jSince idom st label)))
    {e : String × Expression.Ident × Nat} (he : jMaxOf (jPexits st ps) k = some e) :
    (joinParts nm tys sameDef dbu idom st label ps p0).1.byVar[k]? = some (e.2.1, e.2.2) := by
  unfold joinParts
  dsimp only
  rw [foldl_jResetStep_byVar_ne hW _ _ (fun h => ?_)]
  · rw [← Array.foldl_toList, (foldl_jDeclStep _ _ _).1]
    obtain ⟨-, q, hq, hqv⟩ := jMaxOf_mem he
    have hek : toString e.2.1 = k := ((hW q hq).1 _ _ _ hqv).1
    refine foldl_incSet_byVar_unique _ _ (fun e' h' hk' => ?_) hek
      (.inr (List.mem_append_left _ (List.mem_filterMap.2 ⟨k, hk, he⟩)))
    obtain ⟨k', hm⟩ : ∃ k', jMaxOf (jPexits st ps) k' = some e' :=
      (List.mem_append.1 h').elim (fun h => (List.mem_filterMap.1 h).imp fun _ h => h.2)
        (fun h => (List.mem_filterMap.1 h).imp fun _ h => h.2)
    obtain ⟨-, q', hq', hqv'⟩ := jMaxOf_mem hm
    have hk'' : k' = k := ((hW q' hq').1 _ _ _ hqv').1.symm.trans hk'
    subst hk''
    exact Option.some.inj (hm.symm.trans he)
  · simp only [jPlain, jReset, List.partition_eq_filter_filter, List.mem_filter] at hk h
    exact absurd h.1.2 (by simpa using hk.2)

/-- Appending the equalities leaves the body of a block that is no predecessor unchanged. -/
theorem jBodies_getD_not_mem (nm : Naming) (tys : TyMap Expression)
    (joined : List (String × Expression.Ident × Nat)) {l : String} :
    ∀ (pexits : List (String × IncMap Expression))
      (bodies : Std.HashMap String (Array (Cmd Expression))),
      l ∉ pexits.map (·.1) → (jBodies nm tys joined pexits bodies).getD l #[] = bodies.getD l #[]
  | [], _, _ => rfl
  | q :: pexits, bodies, hl => by
    simp only [List.map_cons, List.mem_cons, not_or] at hl
    unfold jBodies
    rw [List.foldl_cons]
    refine (jBodies_getD_not_mem nm tys joined pexits _ hl.2).trans ?_
    rw [Std.HashMap.getD_insert, ite_eq_right (fun h => hl.1 (beq_iff_eq.1 h).symm)]

/-- **Each predecessor's body gets its equalities appended once**, the predecessors being
    distinct. -/
theorem jBodies_getD (nm : Naming) (tys : TyMap Expression)
    (joined : List (String × Expression.Ident × Nat)) {pl : String} {X : IncMap Expression} :
    ∀ (pexits : List (String × IncMap Expression))
      (bodies : Std.HashMap String (Array (Cmd Expression))),
      (pexits.map (·.1)).Nodup → (pl, X) ∈ pexits →
      (jBodies nm tys joined pexits bodies).getD pl #[] =
        bodies.getD pl #[] ++ (jSyncs nm tys joined X).toArray
  | [], _, _, h => nomatch h
  | q :: pexits, bodies, hnd, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold jBodies
    rw [List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | h
    · refine (jBodies_getD_not_mem nm tys joined pexits _ hnd.1).trans ?_
      rw [Std.HashMap.getD_insert, ite_eq_left (beq_self_eq_true _)]
    · have hne : q.1 ≠ pl := fun he => hnd.1 (he ▸ List.mem_map_of_mem (f := (·.1)) h)
      refine (jBodies_getD nm tys joined pexits _ hnd.2 h).trans ?_
      rw [Std.HashMap.getD_insert, ite_eq_right (fun h' => hne (beq_iff_eq.1 h'))]

end
end Core.PassiveVC

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen
public section

/-- The reset fold never lowers the counter. -/
private theorem foldl_jResetStep_counter_le (pexits : List (String × IncMap Expression)) :
    ∀ (L : List String) (mc : IncMap Expression × Nat), mc.2 ≤ (L.foldl (jResetStep pexits) mc).2
  | [], _ => Nat.le_refl _
  | k :: L, mc => by
    rw [List.foldl_cons]
    refine Nat.le_trans ?_ (foldl_jResetStep_counter_le pexits L _)
    unfold jResetStep
    split
    · exact Nat.le_succ _
    · exact Nat.le_refl _

/-- **The reset fold gives a listed key a fresh incarnation**: when some predecessor has `k`,
    folding over a list without repeats that contains `k` sets `k` to an incarnation of its own
    variable allocated by the fold (at least the starting counter, below the final one). -/
private theorem foldl_jResetStep_byVar_mem {own : Nat → String} {b : Nat}
    {pexits : List (String × IncMap Expression)} (hW : ∀ q ∈ pexits, IncWF own b q.2)
    {k : String} (hex : ∃ q ∈ pexits, (q.2.byVar[k]?).isSome) :
    ∀ (L : List String) (mc : IncMap Expression × Nat), L.Nodup → k ∈ L →
      ∃ x n, (L.foldl (jResetStep pexits) mc).1.byVar[k]? = some (x, n) ∧ toString x = k ∧
        mc.2 ≤ n ∧ n < (L.foldl (jResetStep pexits) mc).2
  | [], _, _, h => nomatch h
  | k' :: L, mc, hnd, hk => by
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hk with rfl | hk
    · obtain ⟨q, hq, hqs⟩ := hex
      obtain ⟨⟨y, n⟩, hy⟩ := Option.isSome_iff_exists.1 hqs
      have hfs : (pexits.findSome? fun (_, pm) => (pm.byVar.get? k).map (·.1)).isSome := by
        rw [List.findSome?_isSome_iff]
        exact ⟨q, hq, by simp [Std.TreeMap.get?_eq_getElem?, hy]⟩
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hfs
      obtain ⟨q', hq', hqx⟩ := List.exists_of_findSome?_eq_some hx
      obtain ⟨⟨x', n'⟩, hx', rfl⟩ := Option.map_eq_some_iff.1 hqx
      have hxk := ((hW q' hq').1 k x' n' (by rwa [← Std.TreeMap.get?_eq_getElem?])).1
      have hstep : jResetStep pexits mc k = (incSet mc.1 x' mc.2, mc.2 + 1) := by
        simp only [jResetStep, hx]
      rw [hstep, foldl_jResetStep_byVar_ne hW L _ hnd.1]
      refine ⟨x', mc.2, ?_, hxk, Nat.le_refl _, Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
        (foldl_jResetStep_counter_le pexits L (incSet mc.1 x' mc.2, mc.2 + 1))⟩
      simp [incSet, hxk]
    · obtain ⟨x, n, h1, h2, h3, h4⟩ := foldl_jResetStep_byVar_mem hW hex L _ hnd.2 hk
      refine ⟨x, n, h1, h2, Nat.le_trans ?_ h3, h4⟩
      unfold jResetStep
      split
      · exact Nat.le_succ _
      · exact Nat.le_refl _

/-- The keys of a join are distinct. -/
private theorem jKeys_nodup (pexits : List (String × IncMap Expression)) (since : Nat) :
    (jKeys pexits since).toList.Nodup := by
  unfold jKeys
  refine (Array.perm_iff_toList_perm.1 (qsort_perm _ _)).nodup_iff.2 ?_
  rw [Std.HashSet.toList_toArray]
  exact (Std.HashSet.distinct_toList (m := Std.HashSet.ofList _)).imp ne_of_beq_false

/-- **A join sets an agreed key to its largest incarnation among the predecessors.** -/
theorem joinParts_agreed (nm : Naming) (tys : TyMap Expression)
    (sameDef : Expression.Expr → Expression.Expr → Bool) (dbu : Bool)
    (idom : Std.HashMap String String) {own : Nat → String} {b : Nat} {st : PState Expression}
    (label : String) {ps : List String} (p0 : String)
    (hW : ∀ q ∈ jPexits st ps, IncWF own b q.2) {k : String}
    (hk : k ∈ jAgreed nm st sameDef dbu (jPexits st ps) (jSince idom st label)
      (jKeys (jPexits st ps) (jSince idom st label)))
    {e : String × Expression.Ident × Nat} (he : jMaxOf (jPexits st ps) k = some e) :
    (joinParts nm tys sameDef dbu idom st label ps p0).1.byVar[k]? = some (e.2.1, e.2.2) := by
  unfold joinParts
  dsimp only
  rw [foldl_jResetStep_byVar_ne hW _ _ (fun h => ?_)]
  · rw [← Array.foldl_toList, (foldl_jDeclStep _ _ _).1]
    obtain ⟨-, q, hq, hqv⟩ := jMaxOf_mem he
    have hek : toString e.2.1 = k := ((hW q hq).1 _ _ _ hqv).1
    refine foldl_incSet_byVar_unique _ _ (fun e' h' hk' => ?_) hek
      (.inr (List.mem_append_right _ (List.mem_filterMap.2 ⟨k, hk, he⟩)))
    obtain ⟨k', hm⟩ : ∃ k', jMaxOf (jPexits st ps) k' = some e' :=
      (List.mem_append.1 h').elim (fun h => (List.mem_filterMap.1 h).imp fun _ h => h.2)
        (fun h => (List.mem_filterMap.1 h).imp fun _ h => h.2)
    obtain ⟨-, q', hq', hqv'⟩ := jMaxOf_mem hm
    have hk'' : k' = k := ((hW q' hq').1 _ _ _ hqv').1.symm.trans hk'
    subst hk''
    exact Option.some.inj (hm.symm.trans he)
  · simp only [jAgreed, jReset, List.partition_eq_filter_filter, List.mem_filter] at hk h
    exact absurd h.2 (by simpa using hk.2)

/-- **A join gives a reset key a fresh incarnation** of its own variable: at least the
    counter before the join, below the counter after it. -/
theorem joinParts_reset (nm : Naming) (tys : TyMap Expression)
    (sameDef : Expression.Expr → Expression.Expr → Bool) (dbu : Bool)
    (idom : Std.HashMap String String) {own : Nat → String} {b : Nat} {st : PState Expression}
    (label : String) {ps : List String} (p0 : String)
    (hW : ∀ q ∈ jPexits st ps, IncWF own b q.2) {k : String}
    (hk : k ∈ jReset nm st sameDef dbu (jPexits st ps) (jSince idom st label)
      (jKeys (jPexits st ps) (jSince idom st label))) :
    ∃ x n, (joinParts nm tys sameDef dbu idom st label ps p0).1.byVar[k]? = some (x, n) ∧
      toString x = k ∧ st.counter ≤ n ∧
        n < (joinParts nm tys sameDef dbu idom st label ps p0).2.2.1 := by
  obtain ⟨q, hq, hkq⟩ := mem_jKeys (mem_jReset hk)
  obtain ⟨x, n, hx, -⟩ := ((hW q hq).mem_keysFrom _ k).1 hkq
  have hnd : (jReset nm st sameDef dbu (jPexits st ps) (jSince idom st label)
      (jKeys (jPexits st ps) (jSince idom st label))).Nodup := by
    simp only [jReset, List.partition_eq_filter_filter]
    exact ((jKeys_nodup _ _).filter _).filter _
  unfold joinParts
  dsimp only
  exact foldl_jResetStep_byVar_mem hW ⟨q, hq, by simp [hx]⟩ _ _ hnd hk

end
end Core.PassiveVC
