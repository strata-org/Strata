/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.InoutArgs
public import Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.InoutArgs
import all Strata.Languages.Cortex.Module
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsFrame
import Strata.Languages.Cortex.CopyAssignedInputsProps
import all Init.Data.String.TakeDrop
import Init.Data.String.Lemmas.Pattern.TakeDrop.String

/-! # Properties of `InoutArgs`

The facts about the lowering that the simulation reads: a command is kept, or is a call whose
arguments that a write to a target would change are read into fresh temporaries, then whose
non-in-place in-out positions write their arguments to their targets before the call
(`lowerCmd_cases`); the temporaries of a body are distinct and have the prefix `$inoutArg`
(`lowerBlocks_names`); a block of a body is the lowered block in its lowering
(`lowerBlocks_lookup`); the pass refuses no call of its input (`run_eq`).

## Key definitions

- `tempPfx`, `IsTemp`: the prefix of the temporaries, which no name of the input has.
- `lowerProc`, `CallsOk`: the pass on a procedure, and the calls it does not refuse.
- `callTemps`, `groupCmds`: the temporaries and the commands of a lowered call.

## Key theorems

- `run_eq`, `lowerCall_eq`, `freshTemps_spec`, `lowerBlocks_names`, `lowerBlocks_lookup`,
  `getElem?_foldl_set`.
-/

namespace Cortex.InoutArgs

open Imperative Lambda

public section

@[expose] def tempPfx : String := "$inoutArg"

/-- The name `x` has the prefix `tempPfx`: a *temporary*, a name the input binds nowhere. -/
@[expose] def IsTemp (x : Core.Expression.Ident) : Bool := tempPfx.isPrefixOf x.name

/-- The pass on a procedure. -/
@[expose] def lowerProc (Γ : UnorderedProgram) (p : Procedure) : Procedure :=
  { p with body := p.body.map (lowerBody Γ) }

/-- The pass refuses no call of a body of `Γ` (`callRefusal?`). -/
@[expose] def CallsOk (Γ : UnorderedProgram) : Prop :=
  ∀ p ∈ Γ.procedures, ∀ b, p.body = some b → ∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds,
    callRefusal? Γ c = none

/-- The pass lowers every procedure, of an input none of whose calls it refuses. -/
theorem run_eq {Γ Γ' : UnorderedProgram} (h : run Γ = .ok Γ') :
    Γ' = { Γ with procedures := Γ.procedures.map (lowerProc Γ) } ∧ CallsOk Γ := by
  unfold run at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i hn
    simp only [Except.ok.injEq] at h
    refine ⟨h ▸ rfl, fun p hp b hb lb hlb c hc => ?_⟩
    have h1 := List.findSome?_eq_none_iff.1 hn p hp
    simp only [procRefusal?, hb, Option.bind_some, List.findSome?_eq_none_iff] at h1
    have h2 := h1 lb hlb
    simp only [Option.map_eq_none_iff, List.findSome?_eq_none_iff] at h2
    exact h2 c hc

/-- A program the pass accepts has no refusal for its time binders
(`UnorderedProgram.timeBinderRefusal?`). -/
theorem run_timeBinderRefusal {Γ Γ' : UnorderedProgram} (h : run Γ = .ok Γ') :
    Γ.timeBinderRefusal? = none := by
  unfold run at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  · assumption

/-- A program the pass accepts has no state-reading function. -/
theorem run_stateFunctions {Γ Γ' : UnorderedProgram} (h : run Γ = .ok Γ') :
Γ.stateFunctions = [] := by
  unfold run at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  · cases hl : Γ.stateFunctions <;> simp_all

/-- A call the pass does not refuse has no target of `copyPositions` that is a target of the call
more than once, no argument of `snapPositions` of a class type, and no argument that is a field
read if it has a position of `copyPositions`. -/
theorem callRefusal_none {Γ : UnorderedProgram} {lhs : List Core.Expression.Ident} {q : ProcName}
    {args : List Expr} {md : MD} {p : Procedure} (h : callRefusal? Γ (.call lhs q args md) = none)
    (hp : Γ.findProcedure? q = some p) :
    targetRepeats p lhs args = false ∧ (∀ s ∈ snapPositions p lhs args,
      (Sem.eraseTy (Program.unordered Γ).ctx s.2.2).toMonoType? ≠ some Sem.compositeTy) ∧
    ((copyPositions p lhs args).isEmpty = true ∨ ∀ e ∈ args, isFieldRead e = false) := by
  simp only [callRefusal?, hp] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i h1 h2 h3
        refine ⟨by simpa using h1, fun s hs he => h2 (List.any_eq_true.2 ⟨s, hs, by simp [he]⟩),
          ?_⟩
        simpa [List.any_eq_true, Decidable.or_iff_not_imp_left] using h3

/-- A position of `copyPositions`: input index, output index, argument, target, input type. -/
abbrev Pt := Nat × Nat × Expr × Core.Expression.Ident × LTy

/-- An argument of `snapPositions` with its temporary: index, argument, input type, temporary. -/
abbrev St := (Nat × Expr × LTy) × String

/-- The arguments of `snapPositions` of a call, with the temporaries `freshTemps` gives from
`used`. -/
@[expose] def callTemps (p : Procedure) (used : List String) (lhs : List Core.Expression.Ident)
    (args : List Expr) : List St :=
  (snapPositions p lhs args).zip (freshTemps used (snapPositions p lhs args))

/-- The commands of a lowered call. -/
@[expose] def groupCmds (sts : List St) (pts : List Pt) (lhs : List Core.Expression.Ident)
    (q : ProcName) (args : List Expr) (md : MD) : List IRCmd :=
  snapPre sts md ++ groupPre (copyArgs (snapArgs args sts) pts) md ++
    [.call lhs q (groupArgs (snapArgs args sts) pts) md]

/-- A call is lowered to its group of commands, with the temporaries `callTemps` gives. -/
theorem lowerCall_eq (p : Procedure) (used : List String) (lhs : List Core.Expression.Ident)
    (q : ProcName) (args : List Expr) (md : MD) :
    lowerCall p used lhs q args md = (snapDecls (callTemps p used lhs args),
      groupCmds (callTemps p used lhs args) (copyPositions p lhs args) lhs q args md,
      used ++ freshTemps used (snapPositions p lhs args)) := (rfl)


/-- A name `freshLabel` builds from `tempPfx` has that prefix. -/
private theorem isPrefix_freshLabel (used : List String) :
    tempPfx.isPrefixOf (freshLabel tempPfx used) = true := by
  have hb : ∀ i : Nat, tempPfx.isPrefixOf s!"{tempPfx}{i}" = true := fun i => by
    unfold String.isPrefixOf
    rw [String.startsWith_string_iff]
    simp only [String.toList_append]
    exact List.prefix_append _ _
  have hgo : ∀ fuel i, tempPfx.isPrefixOf (freshLabel.go tempPfx used i fuel) = true := by
    intro fuel
    induction fuel with
    | zero => exact hb
    | succ k ih => intro i; simp only [freshLabel.go]; split <;> simp_all
  unfold freshLabel
  split
  · unfold String.isPrefixOf; rw [String.startsWith_string_iff]; simp
  · exact hgo _ _

/-- The temporaries `freshTemps` builds: one per element, distinct, outside `used`, with the
prefix of the temporaries. -/
theorem freshTemps_spec {α : Type} (used : List String) (xs : List α) :
    (freshTemps used xs).length = xs.length ∧ (freshTemps used xs).Nodup ∧
      (∀ t ∈ freshTemps used xs, t ∉ used) ∧ ∀ t ∈ freshTemps used xs, tempPfx.isPrefixOf t := by
  induction xs generalizing used with
  | nil => exact ⟨rfl, .nil, nofun, nofun⟩
  | cons _ xs ih =>
    obtain ⟨hl, hnd, hn, hp⟩ := ih (used ++ [freshLabel "$inoutArg" used])
    have hf := HeapExplicit.freshLabel_not_mem "$inoutArg" used
    refine ⟨by simp [freshTemps, hl], List.nodup_cons.2 ⟨fun hm => hn _ hm (by simp), hnd⟩,
      fun t ht => ?_, fun t ht => ?_⟩
    · rcases List.mem_cons.1 ht with rfl | ht
      · exact hf
      · exact fun hu => hn t ht (List.mem_append_left _ hu)
    · rcases List.mem_cons.1 ht with rfl | ht
      · exact isPrefix_freshLabel used
      · exact hp t ht

/-! ## The positions of a lowered call -/

/-- An in-out position of `p` pairs an input and an output of the same name. -/
theorem mem_inoutPositions {p : Procedure} {i j : Nat} (h : (i, j) ∈ inoutPositions p) :
    ∃ o xt, p.outputs[j]? = some o ∧ p.inputs[i]? = some xt ∧ xt.1.name = o.1.name := by
  obtain ⟨⟨⟨x, ty⟩, j'⟩, hm, he⟩ := List.mem_filterMap.1 h
  obtain ⟨i', hi', he⟩ := Option.map_eq_some_iff.1 he
  cases he
  obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hi'
  exact ⟨(x, ty), _, List.mem_zipIdx_iff_getElem?.1 hm, List.getElem?_eq_getElem hlt,
    by simpa using hp⟩

/-- A position of a lowered call: an in-out position whose argument and target exist, with the
input's type, whose argument is not its target. -/
theorem mem_copyPositions {p : Procedure} {lhs : List Core.Expression.Ident} {args : List Expr}
    {i j : Nat} {a : Expr} {x : Core.Expression.Ident} {ty : LTy}
    (h : (i, j, a, x, ty) ∈ copyPositions p lhs args) :
    (i, j) ∈ inoutPositions p ∧ args[i]? = some a ∧ lhs[j]? = some x ∧
      (∃ n, p.inputs[i]? = some (n, ty)) ∧ inPlace lhs args i j = false := by
  obtain ⟨⟨i', j'⟩, hm, he⟩ := List.mem_filterMap.1 h
  simp only at he
  split at he
  · rename_i a' x' n' ty' ha hx hxt
    split at he
    · cases he
    · rename_i hip
      cases he
      exact ⟨hm, ha, hx, ⟨n', hxt⟩, by simpa using hip⟩
  · cases he
/-- `filterMap` keeps distinct keys distinct when each result's key is its argument's. -/
private theorem nodup_filterMap_key {α β γ : Type _} (f : α → Option β) (g : β → γ) (k : α → γ)
    (hk : ∀ a b, f a = some b → g b = k a) :
    ∀ l : List α, (l.map k).Nodup → ((l.filterMap f).map g).Nodup
  | [], _ => .nil
  | a :: l, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have ih := nodup_filterMap_key f g k hk l hnd.2
    rw [List.filterMap_cons]
    split
    · exact ih
    · rename_i b hb
      refine List.nodup_cons.2 ⟨fun hm => hnd.1 ?_, ih⟩
      obtain ⟨b', hb', he⟩ := List.mem_map.1 hm
      obtain ⟨a', ha', hfa⟩ := List.mem_filterMap.1 hb'
      rw [← hk a b hb, ← he, hk a' b' hfa]
      exact List.mem_map_of_mem ha'

/-- The outputs of the in-out positions of `p` are distinct. -/
theorem inoutPositions_nodup (p : Procedure) : ((inoutPositions p).map Prod.snd).Nodup := by
  refine nodup_filterMap_key _ _ Prod.snd (fun a b h => ?_) _ ?_
  · obtain ⟨i, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
  · rw [List.zipIdx_eq_zip_range', List.map_snd_zip (by simp)]
    exact List.nodup_range'

/-- The targets' positions of a lowered call are distinct. -/
theorem copyPositions_nodup (p : Procedure) (lhs : List Core.Expression.Ident) (args : List Expr) :
    ((copyPositions p lhs args).map (·.2.1)).Nodup := by
  refine nodup_filterMap_key _ _ Prod.snd (fun a b h => ?_) _ (inoutPositions_nodup p)
  simp only at h
  split at h
  · split at h
    · cases h
    · cases h; rfl
  · cases h

/-- An argument of `snapPositions`: the argument at its index, with the type of the input there,
that `needsSnap` selects. -/
theorem mem_snapPositions {p : Procedure} {lhs : List Core.Expression.Ident} {args : List Expr}
    {k : Nat} {b : Expr} {ty : LTy} (h : (k, b, ty) ∈ snapPositions p lhs args) :
    args[k]? = some b ∧ (∃ n, p.inputs[k]? = some (n, ty)) ∧
      needsSnap (copyPositions p lhs args) k b = true := by
  obtain ⟨⟨⟨b', xt⟩, k'⟩, hm, he⟩ := List.mem_filterMap.1 h
  simp only at he
  split at he
  · cases he
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some] at hm
    exact ⟨hm.1, ⟨xt.1, hm.2⟩, by assumption⟩
  · cases he

/-- An argument at an index with an input that `snapPositions` does not read into a temporary
is not selected by `needsSnap`. -/
theorem needsSnap_of_not_mem {p : Procedure} {lhs : List Core.Expression.Ident} {args : List Expr}
    {k : Nat} {b : Expr} {xt : Core.Expression.Ident × LTy} (hb : args[k]? = some b)
    (hx : p.inputs[k]? = some xt) (hn : ∀ s ∈ snapPositions p lhs args, s.1 ≠ k) :
    needsSnap (copyPositions p lhs args) k b = false := by
  cases hs : needsSnap (copyPositions p lhs args) k b
  · rfl
  refine absurd rfl (hn (k, b, xt.2) (List.mem_filterMap.2 ⟨((b, xt), k), ?_, by simp [hs]⟩))
  rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some]
  exact ⟨hb, hx⟩

/-- The indices of `snapPositions` are distinct. -/
theorem snapPositions_nodup (p : Procedure) (lhs : List Core.Expression.Ident) (args : List Expr) :
    ((snapPositions p lhs args).map (·.1)).Nodup := by
  refine nodup_filterMap_key _ _ Prod.snd (fun a b h => ?_) _ ?_
  · simp only at h
    split at h
    · cases h; rfl
    · cases h
  · rw [List.zipIdx_eq_zip_range', List.map_snd_zip (by simp)]
    exact List.nodup_range'

/-! ## Lists updated at positions -/

/-- A list updated at the positions `g b` with `h b`, for each `b` of `pts` in turn: at each index,
the last update there, or the list's element when none is there. -/
theorem getElem?_foldl_set {α β : Type _} (g : β → Nat) (h : β → α) :
    ∀ (pts : List β) (l : List α) (n : Nat),
      (∃ b ∈ pts, g b = n ∧ (pts.foldl (fun ls b => ls.set (g b) (h b)) l)[n]? =
          l[n]?.map fun _ => h b) ∨
        ((∀ b ∈ pts, g b ≠ n) ∧ (pts.foldl (fun ls b => ls.set (g b) (h b)) l)[n]? = l[n]?)
  | [], l, n => .inr ⟨nofun, rfl⟩
  | b :: pts, l, n => by
    rw [List.foldl_cons]
    rcases getElem?_foldl_set g h pts (l.set (g b) (h b)) n with ⟨b', hb', hg, he⟩ | ⟨hn, he⟩
    · refine .inl ⟨b', .tail _ hb', hg, he.trans ?_⟩
      rw [List.getElem?_set]
      by_cases hbn : g b = n
      · rcases Nat.lt_or_ge n l.length with hlt | hge
        · simp [hbn, hlt]
        · simp [hbn, Nat.not_lt.2 hge]
      · simp [hbn]
    · rw [he, List.getElem?_set]
      by_cases hbn : g b = n
      · refine .inl ⟨b, .head _, hbn, ?_⟩
        rcases Nat.lt_or_ge n l.length with hlt | hge
        · simp [hbn, hlt]
        · simp [hbn, Nat.not_lt.2 hge]
      · exact .inr ⟨fun b'' hb'' => (List.mem_cons.1 hb'').elim (· ▸ hbn) (hn b''),
          by simp [hbn]⟩

/-- Updating a list at positions keeps its length. -/
theorem length_foldl_set {α β : Type _} (g : β → Nat) (h : β → α) :
    ∀ (pts : List β) (l : List α), (pts.foldl (fun ls b => ls.set (g b) (h b)) l).length = l.length
  | [], _ => rfl
  | _ :: pts, _ => (length_foldl_set g h pts _).trans List.length_set

/-! ## Lowered commands and blocks -/

/-- The name a declaration of a temporary declares. -/
@[expose] def declName : IRCmd → String
  | .cmd (.init x _ _ _) => x.name
  | _ => ""

/-- A command is kept, or is a call of a procedure of `Γ`, lowered to its group of commands with
the temporaries `callTemps` gives. -/
theorem lowerCmd_cases {Γ : UnorderedProgram} {u : List String} {c : IRCmd} :
    (lowerCmd Γ u c = ([], [c], u)) ∨ ∃ lhs q args md p, c = .call lhs q args md ∧
      Γ.findProcedure? q = some p ∧
      lowerCmd Γ u c = (snapDecls (callTemps p u lhs args),
        groupCmds (callTemps p u lhs args) (copyPositions p lhs args) lhs q args md,
        u ++ freshTemps u (snapPositions p lhs args)) := by
  cases c with
  | call lhs q args md =>
    simp only [lowerCmd]
    split
    · rename_i p hp; exact .inr ⟨lhs, q, args, md, p, rfl, hp, lowerCall_eq _ _ _ _ _ _⟩
    · exact .inl rfl
  | _ => exact .inl rfl

/-- The declarations of a lowered call declare its temporaries. -/
theorem snapDecls_names (p : Procedure) (u : List String) (lhs : List Core.Expression.Ident)
    (args : List Expr) :
    (snapDecls (callTemps p u lhs args)).map declName =
      freshTemps u (snapPositions p lhs args) := by
  simp only [snapDecls, callTemps, List.map_map]
  rw [show (declName ∘ fun st : St => IRCmd.cmd (.init (ident st.2) st.1.2.2 .nondet .empty))
    = Prod.snd from rfl, List.map_snd_zip (by simp [(freshTemps_spec u _).1])]

/-- A declaration of a lowered call declares a temporary at a type, nondeterministically. -/
theorem mem_snapDecls {sts : List St} {c : IRCmd} (h : c ∈ snapDecls sts) :
    ∃ st ∈ sts, c = .cmd (.init (ident st.2) st.1.2.2 .nondet .empty) := by
  obtain ⟨st, hst, rfl⟩ := List.mem_map.1 h
  exact ⟨st, hst, rfl⟩

/-- The declarations of the temporaries of lowered commands: the names they add to `used`,
distinct, outside `used`, with the prefix of the temporaries. -/
@[expose] def DeclsFresh (u : List String) (d : List IRCmd) (u' : List String) : Prop :=
  u' = u ++ d.map declName ∧ (d.map declName).Nodup ∧
    ∀ n ∈ d.map declName, n ∉ u ∧ tempPfx.isPrefixOf n

/-- A lowered command declares fresh temporaries. -/
theorem lowerCmd_fresh (Γ : UnorderedProgram) (u : List String) (c : IRCmd) :
    DeclsFresh u (lowerCmd Γ u c).1 (lowerCmd Γ u c).2.2 := by
  rcases lowerCmd_cases (Γ := Γ) (u := u) (c := c) with h | ⟨lhs, q, args, md, p, -, -, h⟩
  · rw [h]; exact ⟨by simp, .nil, nofun⟩
  · rw [h]
    unfold DeclsFresh
    rw [snapDecls_names]
    obtain ⟨-, hnd, hn, hp⟩ := freshTemps_spec u (snapPositions p lhs args)
    exact ⟨rfl, hnd, fun n hm => ⟨hn n hm, hp n hm⟩⟩

/-- Lowered commands declare fresh temporaries. -/
theorem lowerCmds_fresh (Γ : UnorderedProgram) :
    ∀ (u : List String) (cs : List IRCmd),
      DeclsFresh u (lowerCmds Γ u cs).1 (lowerCmds Γ u cs).2.2
  | u, [] => ⟨by simp [lowerCmds], .nil, nofun⟩
  | u, c :: cs => by
    obtain ⟨h1, n1, f1⟩ := lowerCmd_fresh Γ u c
    obtain ⟨h2, n2, f2⟩ := lowerCmds_fresh Γ (lowerCmd Γ u c).2.2 cs
    simp only [lowerCmds]
    refine ⟨by rw [h2, h1]; simp, ?_, fun n hn => ?_⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨n1, n2, fun a ha b hb hab => ?_⟩
      subst hab
      exact (f2 a hb).1 (h1 ▸ List.mem_append_right _ ha)
    · rw [List.map_append, List.mem_append] at hn
      rcases hn with hn | hn
      · exact f1 n hn
      · obtain ⟨hn', hp⟩ := f2 n hn
        exact ⟨fun hu => hn' (h1 ▸ List.mem_append_left _ hu), hp⟩

/-- The declaration of a temporary of a call of `p` into `lhs` with arguments `args`, for the
temporaries `callTemps` gives from some names. -/
@[expose] def TempDecl (Γ : UnorderedProgram) (cs : List IRCmd) (c : IRCmd) : Prop :=
  ∃ lhs q args md p u₀, .call lhs q args md ∈ cs ∧ Γ.findProcedure? q = some p ∧
    ∃ st ∈ callTemps p u₀ lhs args, c = .cmd (.init (ident st.2) st.1.2.2 .nondet .empty)

/-- Every declaration of lowered commands is the declaration of a temporary of a call among
them. -/
theorem lowerCmds_decls (Γ : UnorderedProgram) :
    ∀ (u : List String) (cs : List IRCmd), ∀ c ∈ (lowerCmds Γ u cs).1, TempDecl Γ cs c
  | u, [], c, hc => by simp [lowerCmds] at hc
  | u, c₀ :: cs, c, hc => by
    simp only [lowerCmds, List.mem_append] at hc
    rcases hc with hc | hc
    · rcases lowerCmd_cases (Γ := Γ) (u := u) (c := c₀) with h |
        ⟨lhs, q, args, md, p, rfl, hp, h⟩
      · rw [h] at hc; cases hc
      · rw [h] at hc
        obtain ⟨st, hst, rfl⟩ := mem_snapDecls hc
        exact ⟨lhs, q, args, md, p, u, .head _, hp, st, hst, rfl⟩
    · obtain ⟨lhs, q, args, md, p, u₀, hm, hp, h⟩ := lowerCmds_decls Γ _ cs c hc
      exact ⟨lhs, q, args, md, p, u₀, .tail _ hm, hp, h⟩

/-- The declarations of lowered blocks declare distinct temporaries, outside `used`, with the
prefix of the temporaries, each the declaration of a temporary of a call of a block. -/
theorem lowerBlocks_names (Γ : UnorderedProgram) :
    ∀ (u : List String) (bs : List (Label × LBlock)),
      ((lowerBlocks Γ u bs).1.map declName).Nodup ∧
        (∀ n ∈ (lowerBlocks Γ u bs).1.map declName, n ∉ u ∧ tempPfx.isPrefixOf n) ∧
        ∀ c ∈ (lowerBlocks Γ u bs).1, ∃ lb ∈ bs, TempDecl Γ lb.2.cmds c
  | u, [] => ⟨.nil, nofun, nofun⟩
  | u, (l, blk) :: bs => by
    obtain ⟨h1, n1, f1⟩ := lowerCmds_fresh Γ u blk.cmds
    obtain ⟨n2, f2, d2⟩ := lowerBlocks_names Γ (lowerCmds Γ u blk.cmds).2.2 bs
    simp only [lowerBlocks]
    refine ⟨?_, fun n hn => ?_, fun c hc => ?_⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨n1, n2, fun a ha b hb hab => ?_⟩
      subst hab
      exact (f2 a hb).1 (h1 ▸ List.mem_append_right _ ha)
    · rw [List.map_append, List.mem_append] at hn
      rcases hn with hn | hn
      · exact f1 n hn
      · obtain ⟨hn', hp⟩ := f2 n hn
        exact ⟨fun hu => hn' (h1 ▸ List.mem_append_left _ hu), hp⟩
    · rcases List.mem_append.1 hc with hc | hc
      · exact ⟨(l, blk), .head _, lowerCmds_decls Γ u blk.cmds c hc⟩
      · obtain ⟨lb, hlb, h⟩ := d2 c hc
        exact ⟨lb, .tail _ hlb, h⟩

/-- A block of lowered blocks is a block of the input with its commands lowered, from some names,
declaring only declarations of the lowered blocks. -/
theorem mem_lowerBlocks (Γ : UnorderedProgram) :
    ∀ (u : List String) (bs : List (Label × LBlock)), ∀ lb' ∈ (lowerBlocks Γ u bs).2,
      ∃ lb ∈ bs, ∃ u₀, lb' = (lb.1, { lb.2 with cmds := (lowerCmds Γ u₀ lb.2.cmds).2.1 }) ∧
        ∀ c ∈ (lowerCmds Γ u₀ lb.2.cmds).1, c ∈ (lowerBlocks Γ u bs).1
  | u, [], _, h => by simp [lowerBlocks] at h
  | u, (l, blk) :: bs, lb', h => by
    have h2 : (lowerBlocks Γ u ((l, blk) :: bs)).2 =
        (l, { blk with cmds := (lowerCmds Γ u blk.cmds).2.1 }) ::
          (lowerBlocks Γ (lowerCmds Γ u blk.cmds).2.2 bs).2 := rfl
    have h1 : (lowerBlocks Γ u ((l, blk) :: bs)).1 =
        (lowerCmds Γ u blk.cmds).1 ++ (lowerBlocks Γ (lowerCmds Γ u blk.cmds).2.2 bs).1 := rfl
    rw [h2] at h
    rw [h1]
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨(l, blk), .head _, u, rfl, fun c hc => List.mem_append_left _ hc⟩
    · obtain ⟨lb, hlb, u₀, rfl, hd⟩ := mem_lowerBlocks Γ _ bs lb' h
      exact ⟨lb, .tail _ hlb, u₀, rfl, fun c hc => List.mem_append_right _ (hd c hc)⟩

/-- The block of the lowered blocks at a label is the input's block there, lowered from some
names, declaring only declarations of the lowered blocks. -/
theorem lowerBlocks_lookup (Γ : UnorderedProgram) :
    ∀ (u : List String) (bs : List (Label × LBlock)) (t : Label) (blk : LBlock),
      bs.lookup t = some blk → ∃ u₀,
        (lowerBlocks Γ u bs).2.lookup t = some { blk with cmds := (lowerCmds Γ u₀ blk.cmds).2.1 } ∧
          ∀ c ∈ (lowerCmds Γ u₀ blk.cmds).1, c ∈ (lowerBlocks Γ u bs).1
  | u, [], t, blk, h => by simp at h
  | u, (l, b) :: bs, t, blk, h => by
    have h2 : (lowerBlocks Γ u ((l, b) :: bs)).2 =
        (l, { b with cmds := (lowerCmds Γ u b.cmds).2.1 }) ::
          (lowerBlocks Γ (lowerCmds Γ u b.cmds).2.2 bs).2 := rfl
    have h1 : (lowerBlocks Γ u ((l, b) :: bs)).1 =
        (lowerCmds Γ u b.cmds).1 ++ (lowerBlocks Γ (lowerCmds Γ u b.cmds).2.2 bs).1 := rfl
    rw [h2, h1]
    unfold List.lookup at h ⊢
    by_cases ht : (t == l) = true
    · simp only [ht] at h ⊢
      cases h
      exact ⟨u, rfl, fun c hc => List.mem_append_left _ hc⟩
    · simp only [ht] at h ⊢
      obtain ⟨u₀, hl, hd⟩ := lowerBlocks_lookup Γ _ bs t blk h
      exact ⟨u₀, hl, fun c hc => List.mem_append_right _ (hd c hc)⟩

/-! ## Lowered bodies -/

open CopyAssignedInputs (lookup_cons_ne mem_labels_of_lookup lookup_map_kv)

/-- The declarations placed at the entry keep the blocks at the targets of the transfers. -/
theorem withDecls_lookup {b : Body} {ds : List IRCmd} {t : Label} {blk : LBlock}
    (hT : ∃ lb ∈ b.cfg.blocks, t ∈ lb.2.transfer.targets) (hl : b.cfg.blocks.lookup t = some blk) :
    (withDecls b ds).cfg.blocks.lookup t = some blk := by
  unfold withDecls
  dsimp only
  split
  · have hne : t ≠ freshLabel "$inoutDecl" b.cfg.labels := fun he =>
      HeapExplicit.freshLabel_not_mem "$inoutDecl" b.cfg.labels (he ▸ mem_labels_of_lookup hl)
    exact (lookup_cons_ne hne).trans hl
  · rename_i hany
    have hte : t ≠ b.cfg.entry := by
      rintro rfl
      obtain ⟨⟨l, blk₀⟩, hlb, htg⟩ := hT
      exact hany (Bool.or_eq_true_iff.2 (.inl (List.any_eq_true.2
        ⟨(l, blk₀), hlb, by simpa using htg⟩)))
    refine (lookup_map_kv _ (fun a blk => if a == b.cfg.entry then
      { blk with cmds := ds ++ blk.cmds } else blk)
      (fun a blk => by by_cases hc : (a == b.cfg.entry) = true <;> simp [hc]) t).trans ?_
    have hte' : (t == b.cfg.entry) = false := by simpa using hte
    rw [hl]
    simp [hte']

/-- The entry of a body with declarations placed at its entry: the entry block with the
declarations in front, or a new block of the declarations that jumps to the entry block. -/
theorem withDecls_entry {b : Body} {ds : List IRCmd} {blk : LBlock}
    (hl : b.cfg.blocks.lookup b.cfg.entry = some blk) :
    ((withDecls b ds).cfg.entry = b.cfg.entry ∧
      (withDecls b ds).cfg.blocks.lookup b.cfg.entry = some { blk with cmds := ds ++ blk.cmds }) ∨
    ((withDecls b ds).cfg.blocks.lookup (withDecls b ds).cfg.entry =
        some { cmds := ds, transfer := .jump b.cfg.entry } ∧
      (withDecls b ds).cfg.blocks.lookup b.cfg.entry = some blk) := by
  unfold withDecls
  dsimp only
  split
  · have hne : b.cfg.entry ≠ freshLabel "$inoutDecl" b.cfg.labels := fun he =>
      HeapExplicit.freshLabel_not_mem "$inoutDecl" b.cfg.labels (he ▸ mem_labels_of_lookup hl)
    exact .inr ⟨List.lookup_cons_self, (lookup_cons_ne hne).trans hl⟩
  · refine .inl ⟨rfl, (lookup_map_kv _ (fun a blk => if a == b.cfg.entry then
      { blk with cmds := ds ++ blk.cmds } else blk)
      (fun a blk => by by_cases hc : (a == b.cfg.entry) = true <;> simp [hc]) _).trans ?_⟩
    rw [hl]
    simp only [beq_self_eq_true, ↓reduceIte]
    rfl

/-- A block of a body with declarations placed at its entry: a block of the body, the new block
of the declarations, or a block of the body with the declarations in front. -/
theorem mem_withDecls {b : Body} {ds : List IRCmd} {lb : Label × LBlock}
    (h : lb ∈ (withDecls b ds).cfg.blocks) :
    lb ∈ b.cfg.blocks ∨ lb.2 = { cmds := ds, transfer := .jump b.cfg.entry } ∨
      ∃ blk, (lb.1, blk) ∈ b.cfg.blocks ∧ lb.2 = { blk with cmds := ds ++ blk.cmds } := by
  unfold withDecls at h
  dsimp only at h
  split at h
  · rcases List.mem_cons.1 h with rfl | h
    · exact .inr (.inl rfl)
    · exact .inl h
  · obtain ⟨⟨l, blk⟩, hm, rfl⟩ := List.mem_map.1 h
    by_cases hc : (l == b.cfg.entry) = true
    · simp only [hc, ↓reduceIte]
      exact .inr (.inr ⟨blk, hm, rfl⟩)
    · simp only [hc]
      exact .inl hm

/-- The declarations at the entry keep the handlers. -/
theorem withDecls_handlers (b : Body) (ds : List IRCmd) :
    (withDecls b ds).handlers = b.handlers := by
  unfold withDecls; dsimp only; split <;> rfl

/-- Lowered blocks keep the labels and the transfers. -/
theorem lowerBlocks_transfers (Γ : UnorderedProgram) :
    ∀ (u : List String) (bs : List (Label × LBlock)),
      (lowerBlocks Γ u bs).2.map (fun lb => (lb.1, lb.2.transfer)) =
        bs.map fun lb => (lb.1, lb.2.transfer)
  | _, [] => rfl
  | u, (l, blk) :: bs => by
    show _ :: _ = _ :: _
    rw [lowerBlocks_transfers Γ _ bs]

/-- A target of a transfer of the body is one of the lowered blocks. -/
theorem lowerBlocks_target {Γ : UnorderedProgram} {u : List String} {bs : List (Label × LBlock)}
    {t : Label} (h : ∃ lb ∈ bs, t ∈ lb.2.transfer.targets) :
    ∃ lb ∈ (lowerBlocks Γ u bs).2, t ∈ lb.2.transfer.targets := by
  obtain ⟨lb, hlb, ht⟩ := h
  have hm : (lb.1, lb.2.transfer) ∈ (lowerBlocks Γ u bs).2.map fun lb => (lb.1, lb.2.transfer) := by
    rw [lowerBlocks_transfers]; exact List.mem_map_of_mem hlb
  obtain ⟨lb', hlb', he⟩ := List.mem_map.1 hm
  have he2 : lb'.2.transfer = lb.2.transfer := congrArg Prod.snd he
  exact ⟨lb', hlb', he2 ▸ ht⟩

/-- The body with its blocks lowered, without the declarations. -/
@[expose] def loweredBlocks (Γ : UnorderedProgram) (b : Body) : Body :=
  { b with cfg := { b.cfg with blocks := (lowerBlocks Γ [] b.cfg.blocks).2 } }

/-- A lowered body is the body with its blocks lowered and the declarations at its entry. -/
theorem lowerBody_eq (Γ : UnorderedProgram) (b : Body) :
    lowerBody Γ b = if (lowerBlocks Γ [] b.cfg.blocks).1.isEmpty then loweredBlocks Γ b
      else withDecls (loweredBlocks Γ b) (lowerBlocks Γ [] b.cfg.blocks).1 := (rfl)

/-- A lowered body keeps the handlers. -/
theorem lowerBody_handlers (Γ : UnorderedProgram) (b : Body) :
    (lowerBody Γ b).handlers = b.handlers := by
  rw [lowerBody_eq]; split
  · rfl
  · rw [withDecls_handlers]; rfl

/-- A lowered body keeps whether it is opaque. -/
theorem lowerBody_isOpaque (Γ : UnorderedProgram) (b : Body) :
    (lowerBody Γ b).isOpaque = b.isOpaque := by
  rw [lowerBody_eq]; split
  · rfl
  · unfold withDecls; dsimp only; split <;> rfl

/-- The pass keeps the name, the parameters, the contract and the `throws` clause of a procedure,
and whether it is abstract. -/
theorem lowerProc_same (Γ : UnorderedProgram) (p : Procedure) :
    (lowerProc Γ p).name = p.name ∧ (lowerProc Γ p).inputs = p.inputs ∧
      (lowerProc Γ p).outputs = p.outputs ∧ (lowerProc Γ p).requires = p.requires ∧
      (lowerProc Γ p).ensures = p.ensures ∧ (lowerProc Γ p).throws = p.throws ∧
      (lowerProc Γ p).modifies = p.modifies ∧ (lowerProc Γ p).md = p.md ∧
      (lowerProc Γ p).isAbstract = p.isAbstract := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  unfold lowerProc Procedure.isAbstract
  cases p.body <;> simp [lowerBody_isOpaque]

/-- The block of a lowered body at a target of a transfer of the body is the body's block there,
lowered from some names, declaring only declarations of the lowered blocks. -/
theorem lowerBody_lookup {Γ : UnorderedProgram} {b : Body} {t : Label}
    {blk : LBlock} (hT : ∃ lb ∈ b.cfg.blocks, t ∈ lb.2.transfer.targets)
    (hl : b.cfg.blocks.lookup t = some blk) : ∃ u₀,
      (lowerBody Γ b).cfg.blocks.lookup t =
        some { blk with cmds := (lowerCmds Γ u₀ blk.cmds).2.1 } ∧
      ∀ c ∈ (lowerCmds Γ u₀ blk.cmds).1, c ∈ (lowerBlocks Γ [] b.cfg.blocks).1 := by
  obtain ⟨u₀, hl', hd⟩ := lowerBlocks_lookup Γ [] b.cfg.blocks t blk hl
  refine ⟨u₀, ?_, hd⟩
  rw [lowerBody_eq]
  split
  · exact hl'
  · exact withDecls_lookup (lowerBlocks_target hT) hl'

/-- The entry of a lowered body, when the body has a block at its entry: the lowered entry block
with the declarations of the lowered blocks in front, or a new block of those declarations that
jumps to the lowered entry block. -/
theorem lowerBody_entry {Γ : UnorderedProgram} {b : Body} {blk : LBlock}
    (hl : b.cfg.blocks.lookup b.cfg.entry = some blk) : ∃ u₀,
      (∀ c ∈ (lowerCmds Γ u₀ blk.cmds).1, c ∈ (lowerBlocks Γ [] b.cfg.blocks).1) ∧
      (((lowerBody Γ b).cfg.entry = b.cfg.entry ∧
        (lowerBody Γ b).cfg.blocks.lookup b.cfg.entry =
          some { blk with cmds := (lowerBlocks Γ [] b.cfg.blocks).1 ++
            (lowerCmds Γ u₀ blk.cmds).2.1 }) ∨
      ((lowerBody Γ b).cfg.blocks.lookup (lowerBody Γ b).cfg.entry =
          some { cmds := (lowerBlocks Γ [] b.cfg.blocks).1, transfer := .jump b.cfg.entry } ∧
        (lowerBody Γ b).cfg.blocks.lookup b.cfg.entry =
          some { blk with cmds := (lowerCmds Γ u₀ blk.cmds).2.1 })) := by
  obtain ⟨u₀, hl', hd⟩ := lowerBlocks_lookup Γ [] b.cfg.blocks _ blk hl
  refine ⟨u₀, hd, ?_⟩
  rw [lowerBody_eq]
  split
  · rename_i he
    rw [List.isEmpty_iff.1 he]
    exact .inl ⟨rfl, hl'⟩
  · exact withDecls_entry (b := loweredBlocks Γ b) hl'

/-- A command of lowered commands is one of them, or a command of the group of a call among
them. -/
theorem mem_lowerCmds (Γ : UnorderedProgram) :
    ∀ (u : List String) (cs : List IRCmd), ∀ c ∈ (lowerCmds Γ u cs).2.1, c ∈ cs ∨
      ∃ lhs q args md p u₀, .call lhs q args md ∈ cs ∧ Γ.findProcedure? q = some p ∧
        c ∈ groupCmds (callTemps p u₀ lhs args) (copyPositions p lhs args) lhs q args md
  | u, [], c, hc => by simp [lowerCmds] at hc
  | u, c₀ :: cs, c, hc => by
    simp only [lowerCmds, List.mem_append] at hc
    rcases hc with hc | hc
    · rcases lowerCmd_cases (Γ := Γ) (u := u) (c := c₀) with h |
        ⟨lhs, q, args, md, p, rfl, hp, h⟩
      · rw [h] at hc
        exact .inl (List.mem_cons.2 (.inl (by simpa using hc)))
      · rw [h] at hc
        exact .inr ⟨lhs, q, args, md, p, u, .head _, hp, hc⟩
    · rcases mem_lowerCmds Γ _ cs c hc with h | ⟨lhs, q, args, md, p, u₀, hm, hp, h⟩
      · exact .inl (.tail _ h)
      · exact .inr ⟨lhs, q, args, md, p, u₀, .tail _ hm, hp, h⟩

/-- Lowering keeps a command that is no call. -/
theorem mem_lowerCmds_of (Γ : UnorderedProgram) :
    ∀ {u : List String} {cs : List IRCmd} {c : IRCmd}, c ∈ cs →
      (∀ lhs q args md, c ≠ .call lhs q args md) → c ∈ (lowerCmds Γ u cs).2.1
  | u, c₀ :: cs, c, hc, hn => by
    simp only [lowerCmds, List.mem_append]
    rcases List.mem_cons.1 hc with rfl | hc
    · rcases lowerCmd_cases (Γ := Γ) (u := u) (c := c) with h | ⟨lhs, q, args, md, p, rfl, -⟩
      · rw [h]; exact .inl (.head _)
      · exact absurd rfl (hn lhs q args md)
    · exact .inr (mem_lowerCmds_of Γ hc hn)

/-- A command of the group of a lowered call declares nothing. -/
theorem groupCmds_noInit {sts : List St} {pts : List Pt} {lhs : List Core.Expression.Ident}
    {q : ProcName} {args : List Expr} {md : MD} {c : IRCmd}
    (h : c ∈ groupCmds sts pts lhs q args md) : ∀ x t e md', c ≠ .cmd (.init x t e md') := by
  intro x t e md' he
  subst he
  simp only [groupCmds, snapPre, groupPre, List.mem_append, List.mem_map,
    List.mem_singleton] at h
  rcases h with (⟨_, -, h⟩ | ⟨_, -, h⟩) | h <;> cases h

/-- A block of a lowered body: a lowered block, the new block of the declarations, or a lowered
block with the declarations in front. -/
theorem mem_lowerBody {Γ : UnorderedProgram} {b : Body}
    {lb : Label × LBlock} (h : lb ∈ (lowerBody Γ b).cfg.blocks) :
    lb ∈ (lowerBlocks Γ [] b.cfg.blocks).2 ∨
      lb.2 = { cmds := (lowerBlocks Γ [] b.cfg.blocks).1, transfer := .jump b.cfg.entry } ∨
      ∃ blk, (lb.1, blk) ∈ (lowerBlocks Γ [] b.cfg.blocks).2 ∧
        lb.2 = { blk with cmds := (lowerBlocks Γ [] b.cfg.blocks).1 ++ blk.cmds } := by
  rw [lowerBody_eq] at h
  split at h
  · exact .inl h
  · exact mem_withDecls (b := loweredBlocks Γ b) h

end -- public section

end Cortex.InoutArgs
