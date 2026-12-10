/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.InoutArgs
public import Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.InoutArgs
import all Strata.Languages.Cortex.Module
import Strata.Languages.Cortex.HeapExplicitCallsFrame
import Strata.Languages.Cortex.CopyAssignedInputsProps
import all Init.Data.String.TakeDrop
import Init.Data.String.Lemmas.Pattern.TakeDrop.String

/-! # Properties of `InoutArgs`

The facts about the lowering that the simulation reads: a command is kept, or is a call whose
non-in-place in-out positions go through fresh temporaries (`lowerCall_eq`); the temporaries of a
body are distinct and have the prefix `$inoutArg` (`lowerBlocks_names`); a block of a body is the
lowered block in its lowering (`lowerBlocks_lookup`).

## Key definitions

- `tempPfx`, `IsTemp`: the prefix of the temporaries.
- `lowerProc`, `usedOf`: the pass on a procedure.
- `groupDecls`, `groupPre`, `groupArgs`, `groupLhs`, `groupPost`: the parts of a lowered call.

## Key theorems

- `run_eq`, `lowerCall_eq`, `freshTemps_spec`, `lowerBlocks_names`, `lowerBlocks_lookup`,
  `getElem?_foldl_set`.
-/

namespace Cortex.InoutArgs

open Imperative Lambda

public section

/-- The prefix of the temporaries of the pass. -/
@[expose] def tempPfx : String := "$inoutArg"

/-- The name `x` has the prefix of the temporaries. -/
@[expose] def IsTemp (x : Core.Expression.Ident) : Bool := tempPfx.isPrefixOf x.name

/-- The names the pass avoids in the body `b` of `p`. -/
@[expose] def usedOf (Γ : UnorderedProgram) (p : Procedure) (b : Body) : List String :=
  Γ.globals.map (·.1.name) ++ (p.inputs ++ p.outputs).map (·.1.name) ++ b.assignedNames

/-- The pass on a procedure. -/
@[expose] def lowerProc (Γ : UnorderedProgram) (p : Procedure) : Procedure :=
  { p with body := p.body.map fun b => lowerBody Γ (usedOf Γ p b) b }

/-- The pass lowers every procedure. -/
theorem run_eq {Γ Γ' : UnorderedProgram} (h : run Γ = .ok Γ') :
    Γ' = { Γ with procedures := Γ.procedures.map (lowerProc Γ) } := by
  simp only [run, Except.ok.injEq] at h
  rw [← h]
  rfl

/-- A position of a lowered call with its temporary. -/
abbrev Pt := (Nat × Nat × Expr × Core.Expression.Ident × LTy) × String

/-- The declarations of the temporaries of a lowered call. -/
@[expose] def groupDecls (pts : List Pt) : List IRCmd :=
  pts.map fun pt => IRCmd.cmd (.init (ident pt.2) pt.1.2.2.2.2 .nondet .empty)

/-- The writes of the arguments to the temporaries before a lowered call. -/
@[expose] def groupPre (pts : List Pt) (md : MD) : List IRCmd :=
  pts.map fun pt => IRCmd.cmd (.set (ident pt.2) (.det pt.1.2.2.1) md)

/-- The arguments of a lowered call. -/
@[expose] def groupArgs (args : List Expr) (pts : List Pt) : List Expr :=
  pts.foldl (fun as pt => as.set pt.1.1 (mkFvar pt.2)) args

/-- The targets of a lowered call. -/
@[expose] def groupLhs (lhs : List Core.Expression.Ident) (pts : List Pt) :
    List Core.Expression.Ident :=
  pts.foldl (fun ls pt => ls.set pt.1.2.1 (ident pt.2)) lhs

/-- The copies of the temporaries to the targets after a lowered call. -/
@[expose] def groupPost (pts : List Pt) (md : MD) : List IRCmd :=
  pts.map fun pt => copyBack pt.1.2.2.2.1 pt.2 md

/-- The commands of a lowered call. -/
@[expose] def groupCmds (pts : List Pt) (lhs : List Core.Expression.Ident) (q : ProcName)
    (args : List Expr) (md : MD) : List IRCmd :=
  groupPre pts md ++ [.call (groupLhs lhs pts) q (groupArgs args pts) md] ++ groupPost pts md

/-- A call with a position that needs a temporary is lowered to its group of commands. -/
theorem lowerCall_eq {p : Procedure} {used : List String} {lhs : List Core.Expression.Ident}
    {q : ProcName} {args : List Expr} {md : MD} (h : (tempPositions p lhs args).isEmpty = false) :
    lowerCall p used lhs q args md =
      (groupDecls ((tempPositions p lhs args).zip (freshTemps used (tempPositions p lhs args))),
        groupCmds ((tempPositions p lhs args).zip (freshTemps used (tempPositions p lhs args)))
          lhs q args md,
        used ++ freshTemps used (tempPositions p lhs args)) := by
  simp only [lowerCall, h, Bool.false_eq_true, ↓reduceIte, groupDecls, groupCmds, groupPre,
    groupArgs, groupLhs, groupPost]

/-! ## Fresh temporaries -/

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
theorem mem_tempPositions {p : Procedure} {lhs : List Core.Expression.Ident} {args : List Expr}
    {i j : Nat} {a : Expr} {x : Core.Expression.Ident} {ty : LTy}
    (h : (i, j, a, x, ty) ∈ tempPositions p lhs args) :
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
theorem tempPositions_nodup (p : Procedure) (lhs : List Core.Expression.Ident) (args : List Expr) :
    ((tempPositions p lhs args).map (·.2.1)).Nodup := by
  refine nodup_filterMap_key _ _ Prod.snd (fun a b h => ?_) _ (inoutPositions_nodup p)
  simp only at h
  split at h
  · split at h
    · cases h
    · cases h; rfl
  · cases h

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

/-- A command is kept, or is a call with a position that needs a temporary, lowered to its group
of commands with the temporaries `freshTemps` gives. -/
theorem lowerCmd_cases {Γ : UnorderedProgram} {u : List String} {c : IRCmd} :
    (lowerCmd Γ u c = ([], [c], u)) ∨ ∃ lhs q args md p, c = .call lhs q args md ∧
      Γ.findProcedure? q = some p ∧ (tempPositions p lhs args).isEmpty = false ∧
      lowerCmd Γ u c =
        (groupDecls ((tempPositions p lhs args).zip (freshTemps u (tempPositions p lhs args))),
          groupCmds ((tempPositions p lhs args).zip (freshTemps u (tempPositions p lhs args)))
            lhs q args md, u ++ freshTemps u (tempPositions p lhs args)) := by
  cases c with
  | call lhs q args md =>
    simp only [lowerCmd]
    split
    · rename_i p hp
      by_cases he : (tempPositions p lhs args).isEmpty
      · exact .inl (by simp [lowerCall, he])
      · exact .inr ⟨lhs, q, args, md, p, rfl, hp, by simpa using he,
          lowerCall_eq (by simpa using he)⟩
    · exact .inl rfl
  | _ => exact .inl rfl

/-- The declarations of a lowered call declare its temporaries. -/
theorem groupDecls_names (ps : List (Nat × Nat × Expr × Core.Expression.Ident × LTy))
    (u : List String) :
    (groupDecls (ps.zip (freshTemps u ps))).map declName = freshTemps u ps := by
  simp only [groupDecls, List.map_map]
  rw [show (declName ∘ fun pt : Pt => IRCmd.cmd (.init (ident pt.2) pt.1.2.2.2.2 .nondet .empty))
    = Prod.snd from rfl, List.map_snd_zip (by simp [(freshTemps_spec u ps).1])]

/-- A declaration of a lowered call declares a temporary at a type, nondeterministically. -/
theorem mem_groupDecls {pts : List Pt} {c : IRCmd} (h : c ∈ groupDecls pts) :
    ∃ pt ∈ pts, c = .cmd (.init (ident pt.2) pt.1.2.2.2.2 .nondet .empty) := by
  obtain ⟨pt, hpt, rfl⟩ := List.mem_map.1 h
  exact ⟨pt, hpt, rfl⟩

/-- The declarations of the temporaries of lowered commands: the names they add to `used`,
distinct, outside `used`, with the prefix of the temporaries. -/
@[expose] def DeclsFresh (u : List String) (d : List IRCmd) (u' : List String) : Prop :=
  u' = u ++ d.map declName ∧ (d.map declName).Nodup ∧
    ∀ n ∈ d.map declName, n ∉ u ∧ tempPfx.isPrefixOf n

/-- A lowered command declares fresh temporaries. -/
theorem lowerCmd_fresh (Γ : UnorderedProgram) (u : List String) (c : IRCmd) :
    DeclsFresh u (lowerCmd Γ u c).1 (lowerCmd Γ u c).2.2 := by
  rcases lowerCmd_cases (Γ := Γ) (u := u) (c := c) with h | ⟨lhs, q, args, md, p, -, -, -, h⟩
  · rw [h]; exact ⟨by simp, .nil, nofun⟩
  · rw [h]
    unfold DeclsFresh
    rw [groupDecls_names]
    obtain ⟨-, hnd, hn, hp⟩ := freshTemps_spec u (tempPositions p lhs args)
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

/-- The declaration of a temporary of a position of a call of `p` into `lhs` with arguments `args`,
for the temporaries `freshTemps` gives from some names. -/
@[expose] def TempDecl (Γ : UnorderedProgram) (cs : List IRCmd) (c : IRCmd) : Prop :=
  ∃ lhs q args md p u₀, .call lhs q args md ∈ cs ∧ Γ.findProcedure? q = some p ∧
    ∃ pt ∈ (tempPositions p lhs args).zip (freshTemps u₀ (tempPositions p lhs args)),
      c = .cmd (.init (ident pt.2) pt.1.2.2.2.2 .nondet .empty)

/-- Every declaration of lowered commands is the declaration of a temporary of a call among
them. -/
theorem lowerCmds_decls (Γ : UnorderedProgram) :
    ∀ (u : List String) (cs : List IRCmd), ∀ c ∈ (lowerCmds Γ u cs).1, TempDecl Γ cs c
  | u, [], c, hc => by simp [lowerCmds] at hc
  | u, c₀ :: cs, c, hc => by
    simp only [lowerCmds, List.mem_append] at hc
    rcases hc with hc | hc
    · rcases lowerCmd_cases (Γ := Γ) (u := u) (c := c₀) with h |
        ⟨lhs, q, args, md, p, rfl, hp, -, h⟩
      · rw [h] at hc; cases hc
      · rw [h] at hc
        obtain ⟨pt, hpt, rfl⟩ := mem_groupDecls hc
        exact ⟨lhs, q, args, md, p, u, .head _, hp, pt, hpt, rfl⟩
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
        some { cmds := ds, transfer := .goto b.cfg.entry } ∧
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
    lb ∈ b.cfg.blocks ∨ lb.2 = { cmds := ds, transfer := .goto b.cfg.entry } ∨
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
@[expose] def loweredBlocks (Γ : UnorderedProgram) (used : List String) (b : Body) : Body :=
  { b with cfg := { b.cfg with blocks := (lowerBlocks Γ used b.cfg.blocks).2 } }

/-- A lowered body is the body with its blocks lowered and the declarations at its entry. -/
theorem lowerBody_eq (Γ : UnorderedProgram) (used : List String) (b : Body) :
    lowerBody Γ used b = if (lowerBlocks Γ used b.cfg.blocks).1.isEmpty then loweredBlocks Γ used b
      else withDecls (loweredBlocks Γ used b) (lowerBlocks Γ used b.cfg.blocks).1 := (rfl)

/-- A lowered body keeps the handlers. -/
theorem lowerBody_handlers (Γ : UnorderedProgram) (used : List String) (b : Body) :
    (lowerBody Γ used b).handlers = b.handlers := by
  rw [lowerBody_eq]; split
  · rfl
  · rw [withDecls_handlers]; rfl

/-- A lowered body keeps whether it is opaque. -/
theorem lowerBody_isOpaque (Γ : UnorderedProgram) (used : List String) (b : Body) :
    (lowerBody Γ used b).isOpaque = b.isOpaque := by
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
theorem lowerBody_lookup {Γ : UnorderedProgram} {used : List String} {b : Body} {t : Label}
    {blk : LBlock} (hT : ∃ lb ∈ b.cfg.blocks, t ∈ lb.2.transfer.targets)
    (hl : b.cfg.blocks.lookup t = some blk) : ∃ u₀,
      (lowerBody Γ used b).cfg.blocks.lookup t =
        some { blk with cmds := (lowerCmds Γ u₀ blk.cmds).2.1 } ∧
      ∀ c ∈ (lowerCmds Γ u₀ blk.cmds).1, c ∈ (lowerBlocks Γ used b.cfg.blocks).1 := by
  obtain ⟨u₀, hl', hd⟩ := lowerBlocks_lookup Γ used b.cfg.blocks t blk hl
  refine ⟨u₀, ?_, hd⟩
  rw [lowerBody_eq]
  split
  · exact hl'
  · exact withDecls_lookup (lowerBlocks_target hT) hl'

/-- The entry of a lowered body, when the body has a block at its entry: the lowered entry block
with the declarations of the lowered blocks in front, or a new block of those declarations that
jumps to the lowered entry block. -/
theorem lowerBody_entry {Γ : UnorderedProgram} {used : List String} {b : Body} {blk : LBlock}
    (hl : b.cfg.blocks.lookup b.cfg.entry = some blk) : ∃ u₀,
      (∀ c ∈ (lowerCmds Γ u₀ blk.cmds).1, c ∈ (lowerBlocks Γ used b.cfg.blocks).1) ∧
      (((lowerBody Γ used b).cfg.entry = b.cfg.entry ∧
        (lowerBody Γ used b).cfg.blocks.lookup b.cfg.entry =
          some { blk with cmds := (lowerBlocks Γ used b.cfg.blocks).1 ++
            (lowerCmds Γ u₀ blk.cmds).2.1 }) ∨
      ((lowerBody Γ used b).cfg.blocks.lookup (lowerBody Γ used b).cfg.entry =
          some { cmds := (lowerBlocks Γ used b.cfg.blocks).1, transfer := .goto b.cfg.entry } ∧
        (lowerBody Γ used b).cfg.blocks.lookup b.cfg.entry =
          some { blk with cmds := (lowerCmds Γ u₀ blk.cmds).2.1 })) := by
  obtain ⟨u₀, hl', hd⟩ := lowerBlocks_lookup Γ used b.cfg.blocks _ blk hl
  refine ⟨u₀, hd, ?_⟩
  rw [lowerBody_eq]
  split
  · rename_i he
    rw [List.isEmpty_iff.1 he]
    exact .inl ⟨rfl, hl'⟩
  · exact withDecls_entry (b := loweredBlocks Γ used b) hl'

/-- A command of lowered commands is one of them, or a command of the group of a call among them
with a position that needs a temporary. -/
theorem mem_lowerCmds (Γ : UnorderedProgram) :
    ∀ (u : List String) (cs : List IRCmd), ∀ c ∈ (lowerCmds Γ u cs).2.1, c ∈ cs ∨
      ∃ lhs q args md p u₀, .call lhs q args md ∈ cs ∧ Γ.findProcedure? q = some p ∧
        c ∈ groupCmds ((tempPositions p lhs args).zip (freshTemps u₀ (tempPositions p lhs args)))
          lhs q args md
  | u, [], c, hc => by simp [lowerCmds] at hc
  | u, c₀ :: cs, c, hc => by
    simp only [lowerCmds, List.mem_append] at hc
    rcases hc with hc | hc
    · rcases lowerCmd_cases (Γ := Γ) (u := u) (c := c₀) with h |
        ⟨lhs, q, args, md, p, rfl, hp, -, h⟩
      · rw [h] at hc
        exact .inl (List.mem_cons.2 (.inl (by simpa using hc)))
      · rw [h] at hc
        exact .inr ⟨lhs, q, args, md, p, u, .head _, hp, hc⟩
    · rcases mem_lowerCmds Γ _ cs c hc with h | ⟨lhs, q, args, md, p, u₀, hm, hp, h⟩
      · exact .inl (.tail _ h)
      · exact .inr ⟨lhs, q, args, md, p, u₀, .tail _ hm, hp, h⟩

/-- A command of the group of a lowered call declares nothing. -/
theorem groupCmds_noInit {pts : List Pt} {lhs : List Core.Expression.Ident} {q : ProcName}
    {args : List Expr} {md : MD} {c : IRCmd} (h : c ∈ groupCmds pts lhs q args md) :
    ∀ x t e md', c ≠ .cmd (.init x t e md') := by
  intro x t e md' he
  subst he
  simp only [groupCmds, groupPre, groupPost, copyBack, List.mem_append, List.mem_map,
    List.mem_singleton] at h
  rcases h with (⟨_, -, h⟩ | h) | ⟨_, -, h⟩ <;> cases h

/-- A block of a lowered body: a lowered block, the new block of the declarations, or a lowered
block with the declarations in front. -/
theorem mem_lowerBody {Γ : UnorderedProgram} {used : List String} {b : Body}
    {lb : Label × LBlock} (h : lb ∈ (lowerBody Γ used b).cfg.blocks) :
    lb ∈ (lowerBlocks Γ used b.cfg.blocks).2 ∨
      lb.2 = { cmds := (lowerBlocks Γ used b.cfg.blocks).1, transfer := .goto b.cfg.entry } ∨
      ∃ blk, (lb.1, blk) ∈ (lowerBlocks Γ used b.cfg.blocks).2 ∧
        lb.2 = { blk with cmds := (lowerBlocks Γ used b.cfg.blocks).1 ++ blk.cmds } := by
  rw [lowerBody_eq] at h
  split at h
  · exact .inl h
  · exact mem_withDecls (b := loweredBlocks Γ used b) h

end -- public section

end Cortex.InoutArgs
