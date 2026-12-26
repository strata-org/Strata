/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.SplitBlocks
public import Strata.Util.ListUtils
public import Strata.Languages.Core.ProgramProps
import all Strata.Transform.SplitBlocks
import all Strata.Languages.Core.Program

/-! # Properties of splitting procedure blocks and recursive function blocks

Structural facts about `Program.splitProcBlocks` and `Program.splitFuncBlocks`.

Key definitions:
- `Lambda.LFuncG.Alike` — a function with another recursion mark and termination measure.
- `Core.SplitBlocks.ProcShuffle` — a list of declarations with adjacent procedures of different
  names swapped and procedures retagged.

Key theorems:
- `Core.SplitBlocks.ProcShuffle.splitProcBlocksIn` — splitting procedure blocks is a shuffle;
  a shuffle finds the same procedures (`ProcShuffle.findProc`), keeps the declarations other
  than procedures before every procedure (`ProcShuffle.declsBefore`) and keeps every
  declaration that is no procedure in its position (`ProcShuffle.rel₂`).
- `Core.SplitBlocks.splitFuncBlock_cases` — a split recursive function block is the block, or
  parts declaring a permutation of its functions up to recursion marks and measures.
- `Core.SplitBlocks.declsBeforeProcedure_splitFuncBlocks`,
  `Core.SplitBlocks.find?_go_splitFuncBlocksIn`,
  `Core.SplitBlocks.filter_isAx_flatMap_splitFuncDecl` — splitting recursive function blocks
  splits the declarations before every procedure, keeps every procedure and keeps the axioms. -/

public section

namespace Lambda

variable {T : LExprParams}

/-- **`g` is `f` with another recursion mark and termination measure**: neither a model nor
    evaluation reads them. -/
@[expose] def LFuncG.Alike (f g : LFunc T) : Prop :=
  ∃ b m, g = { f with isRecursive := b, measure := m }

/-- Every function is alike to itself. -/
theorem LFuncG.Alike.refl (f : LFunc T) : f.Alike f := ⟨f.isRecursive, f.measure, rfl⟩

/-- Alike functions are alike the other way round. -/
theorem LFuncG.Alike.symm {f g : LFunc T} (h : f.Alike g) : g.Alike f := by
  obtain ⟨_, _, rfl⟩ := h
  exact ⟨f.isRecursive, f.measure, rfl⟩

/-- Alike functions have one name. -/
theorem LFuncG.Alike.name {f g : LFunc T} (h : f.Alike g) : g.name = f.name := by
  obtain ⟨_, _, rfl⟩ := h
  rfl

end Lambda

namespace Core.SplitBlocks

/-! ## Components -/

/-- The members of `l` at the positions listed by `comps`, when `comps` lists every position of
    `l` once, are a permutation of `l`. -/
private theorem perm_flatMap_filterMap {α : Type _} (l : List α) {comps : List (List Nat)}
    (h : comps.flatten.Perm (List.range l.length)) :
    (comps.flatMap fun c => c.filterMap (l[·]?)).Perm l := by
  have hr : ∀ l : List α, (List.range l.length).filterMap (l[·]?) = l := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
      exact congrArg (x :: ·) ih
  rw [List.flatMap_def, ← List.filterMap_flatten]
  exact (h.filterMap _).trans (List.Perm.of_eq (hr l))

/-- The components `splitOrder?` returns list every node once. -/
private theorem splitOrder?_perm {n : Nat} {succ : Nat → List Nat} {comps : List (List Nat)}
    (h : splitOrder? n succ = some comps) : comps.flatten.Perm (List.range n) := by
  dsimp only [splitOrder?] at h
  split at h
  · rename_i hc
    cases h
    exact List.isPerm_iff.1 (Bool.and_eq_true_iff.1 hc).2
  · cases h

/-! ## Declarations before a procedure -/

/-- Whether a declaration is not a procedure named `n`: the declarations before the procedure
    named `n` are those up to the first one that is (`Program.declsBeforeProcedure`). -/
@[expose] def beforeProc (n : String) : Decl → Bool
  | .proc q _ => q.header.name.name != n
  | _ => true

/-- The declarations before a procedure are those up to the first procedure with its name. -/
theorem declsBeforeProcedure_eq (p : Program) (n : String) :
    p.declsBeforeProcedure n = p.decls.takeWhile (beforeProc n) := rfl

/-- Whether a declaration is an axiom or a `distinct` declaration: the declarations a procedure
    assumes (`AxiomsBeforeProcedureDecl`). -/
@[expose] def isAx : Decl → Bool
  | .ax .. | .distinct .. => true
  | _ => false

/-- Replacing each declaration by a list keeps the prefix before a declaration that fails `P`,
    when each declaration is kept or replaced by declarations satisfying `P` and satisfies `P`
    itself. -/
private theorem takeWhile_flatMap {P : Decl → Bool} {g : Decl → List Decl}
    (hg : ∀ d, g d = [d] ∨ (P d = true ∧ ∀ d' ∈ g d, P d' = true)) :
    ∀ ds : List Decl, (ds.flatMap g).takeWhile P = (ds.takeWhile P).flatMap g
  | [] => rfl
  | d :: ds => by
    rw [List.flatMap_cons, List.takeWhile_cons]
    rcases hg d with hd | ⟨hP, hP'⟩
    · rw [hd, List.singleton_append, List.takeWhile_cons]
      split
      · rw [List.flatMap_cons, hd, takeWhile_flatMap hg ds]
        rfl
      · rfl
    · rw [List.takeWhile_append_of_pos hP', ite_eq_left hP, List.flatMap_cons,
        takeWhile_flatMap hg ds]

/-! ## Recursive function blocks -/

/-- A part `funcPart` makes is a function or a recursive function block. -/
private theorem funcPart_kind (md : Imperative.MetaData Expression) (L : List Function) :
    (funcPart md L).kind = .func ∨ (funcPart md L).kind = .recFuncBlock := by
  unfold funcPart
  split
  · split
    · exact .inr rfl
    · exact .inl rfl
  · exact .inr rfl

/-- A part `funcPart` makes declares the functions of its component, in order, up to recursion
    marks and measures. -/
private theorem funcPart_funcs (md : Imperative.MetaData Expression) (L : List Function) :
    List.Rel₂ Lambda.LFuncG.Alike (L.map (·.toLFunc)) ((funcPart md L).funcs.map (·.toLFunc)) := by
  unfold funcPart
  split
  · split
    · exact List.Rel₂.refl Lambda.LFuncG.Alike.refl _
    · exact .cons ⟨false, none, rfl⟩ .nil
  · exact List.Rel₂.refl Lambda.LFuncG.Alike.refl _

/-- Lists built member by member from lists related one by one are related one by one. -/
private theorem rel₂_flatMap {α β γ : Type _} {R : β → γ → Prop} {f : α → List β}
    {g : α → List γ} (h : ∀ a, List.Rel₂ R (f a) (g a)) :
    ∀ l : List α, List.Rel₂ R (l.flatMap f) (l.flatMap g)
  | [] => .nil
  | a :: l => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h a).append (rel₂_flatMap h l)

/-- **A split recursive function block is the block itself, or parts that declare a permutation
    of its functions up to recursion marks and measures**: then the functions have distinct
    names, and each part is a function or a recursive function block. -/
theorem splitFuncBlock_cases (fs : List Function) (md : Imperative.MetaData Expression) :
    splitFuncBlock fs md = [.recFuncBlock fs md] ∨
      ((∀ d ∈ splitFuncBlock fs md, d.kind = .func ∨ d.kind = .recFuncBlock) ∧
        (fs.map (·.name.name)).Nodup ∧
        ∃ M, (fs.map (·.toLFunc)).Perm M ∧
          List.Rel₂ Lambda.LFuncG.Alike M
            ((splitFuncBlock fs md).flatMap fun d => d.funcs.map (·.toLFunc))) := by
  dsimp only [splitFuncBlock]
  split
  · rename_i hnd
    split
    · rename_i comps hc
      refine .inr ⟨fun d hd => ?_, hnd, ?_⟩
      · obtain ⟨c, _, rfl⟩ := List.mem_map.1 hd
        exact funcPart_kind _ _
      · refine ⟨(comps.flatMap fun c => c.filterMap (fs[·]?)).map (·.toLFunc),
          ((perm_flatMap_filterMap fs (splitOrder?_perm hc)).map _).symm, ?_⟩
        rw [List.flatMap_map, List.map_flatMap]
        exact rel₂_flatMap (fun c => funcPart_funcs md _) comps
    · exact .inl rfl
  · exact .inl rfl

/-- The declarations `splitFuncDecl` gives for a recursive function block are functions and
    recursive function blocks. -/
private theorem splitFuncDecl_kind {fs : List Function} {md : Imperative.MetaData Expression} {d : Decl}
    (h : d ∈ splitFuncDecl (.recFuncBlock fs md)) :
    d.kind = .func ∨ d.kind = .recFuncBlock := by
  rcases splitFuncBlock_cases fs md with he | ⟨hk, -⟩
  · rw [splitFuncDecl, he, List.mem_singleton] at h
    exact .inr (h ▸ rfl)
  · exact hk d h

/-- Every declaration `splitFuncDecl` gives is the declaration itself, or the declaration is a
    recursive function block. -/
theorem splitFuncDecl_eq (d : Decl) :
    splitFuncDecl d = [d] ∨ ∃ fs md, d = .recFuncBlock fs md := by
  cases d with
  | recFuncBlock fs md => exact .inr ⟨fs, md, rfl⟩
  | _ => exact .inl rfl

/-- Splitting recursive function blocks keeps the declarations before every procedure, each
    recursive function block split. -/
theorem declsBeforeProcedure_splitFuncBlocks (p : Program) (n : String) :
    p.splitFuncBlocks.declsBeforeProcedure n =
      (p.declsBeforeProcedure n).flatMap splitFuncDecl := by
  rw [declsBeforeProcedure_eq, declsBeforeProcedure_eq]
  refine takeWhile_flatMap (fun d => ?_) p.decls
  rcases splitFuncDecl_eq d with hd | ⟨fs, md, rfl⟩
  · exact .inl hd
  · refine .inr ⟨rfl, fun d' hd' => ?_⟩
    rcases splitFuncDecl_kind hd' with hk | hk <;> cases d' <;> first | rfl | cases hk

/-- The scan for a procedure finds the same declaration after a list of declarations none of
    which is a procedure. -/
private theorem find?_go_append_of_not_proc {x : Expression.Ident} :
    ∀ {l : List Decl} (r : List Decl), (∀ d ∈ l, d.kind ≠ .proc) →
      Program.find?.go .proc x (l ++ r) = Program.find?.go .proc x r
  | [], _, _ => rfl
  | d :: l, r, h => by
    rw [List.cons_append, Program.find?_go_cons, ite_eq_right (by simp [h d List.mem_cons_self]),
      find?_go_append_of_not_proc r fun d hd => h d (List.mem_cons_of_mem _ hd)]

/-- **Splitting recursive function blocks keeps every procedure**: the scan for a procedure finds
    the same declaration. -/
theorem find?_go_splitFuncBlocksIn (x : Expression.Ident) :
    ∀ ds : List Decl,
      Program.find?.go .proc x (splitFuncBlocksIn ds) = Program.find?.go .proc x ds
  | [] => rfl
  | d :: ds => by
    rw [splitFuncBlocksIn, List.flatMap_cons]
    rcases splitFuncDecl_eq d with hd | ⟨fs, md, rfl⟩
    · rw [hd, List.singleton_append, Program.find?_go_cons, Program.find?_go_cons]
      exact congrArg _ (find?_go_splitFuncBlocksIn x ds)
    · rw [find?_go_append_of_not_proc _ fun d hd => ?_, Program.find?_go_cons,
        ite_eq_right (by simp [Decl.kind])]
      · exact find?_go_splitFuncBlocksIn x ds
      · rcases splitFuncDecl_kind hd with hk | hk <;> rw [hk] <;> nofun

/-- **Splitting recursive function blocks keeps the axioms and `distinct` declarations**, in
    order. -/
theorem filter_isAx_flatMap_splitFuncDecl :
    ∀ ds : List Decl, (ds.flatMap splitFuncDecl).filter isAx = ds.filter isAx
  | [] => rfl
  | d :: ds => by
    rw [List.flatMap_cons, List.filter_append, filter_isAx_flatMap_splitFuncDecl ds]
    rcases splitFuncDecl_eq d with hd | ⟨fs, md, rfl⟩
    · rw [hd, List.filter_cons, List.filter_cons, List.filter_nil]
      split <;> rfl
    · rw [List.filter_cons_of_neg (by simp [isAx]), List.filter_eq_nil_iff.2 fun d hd => ?_,
        List.nil_append]
      rcases splitFuncDecl_kind hd with hk | hk <;> cases d <;>
        first | (cases hk; done) | simp [isAx]

/-! ## Procedure blocks -/

/-- **`ds'` is `ds` with procedures moved past each other and retagged**: two adjacent
    procedures with different names swap, and a procedure's metadata changes. -/
inductive ProcShuffle : List Decl → List Decl → Prop
  | refl (ds : List Decl) : ProcShuffle ds ds
  | cons (d : Decl) {ds ds' : List Decl} : ProcShuffle ds ds' → ProcShuffle (d :: ds) (d :: ds')
  | retag (q : Procedure) (md md' : Imperative.MetaData Expression) (ds : List Decl) :
      ProcShuffle (.proc q md :: ds) (.proc q md' :: ds)
  | swap {q₁ q₂ : Procedure} (md₁ md₂ : Imperative.MetaData Expression) (ds : List Decl) :
      q₁.header.name.name ≠ q₂.header.name.name →
      ProcShuffle (.proc q₁ md₁ :: .proc q₂ md₂ :: ds) (.proc q₂ md₂ :: .proc q₁ md₁ :: ds)
  | trans {a b c : List Decl} : ProcShuffle a b → ProcShuffle b c → ProcShuffle a c

/-- A shuffle of a prefix is a shuffle of the whole list. -/
private theorem ProcShuffle.append_right {a a' : List Decl} (h : ProcShuffle a a') (b : List Decl) :
    ProcShuffle (a ++ b) (a' ++ b) := by
  induction h with
  | refl => exact .refl _
  | cons d _ ih => exact .cons d ih
  | retag q md md' ds => exact .retag q md md' _
  | swap md₁ md₂ ds hne => exact .swap md₁ md₂ _ hne
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A shuffle of a suffix is a shuffle of the whole list. -/
private theorem ProcShuffle.append_left (a : List Decl) {b b' : List Decl} (h : ProcShuffle b b') :
    ProcShuffle (a ++ b) (a ++ b') := by
  induction a with
  | nil => exact h
  | cons d a ih => exact .cons d ih

/-- A declaration that is a procedure is one. -/
private theorem exists_proc {d : Decl} (h : d.kind = .proc) : ∃ q md, d = .proc q md := by
  cases d <;> first | (cases h; done) | exact ⟨_, _, rfl⟩

/-- **A permutation of procedures with distinct names is a shuffle.** -/
private theorem ProcShuffle.of_perm {l l' : List Decl} (h : l.Perm l') :
    (∀ d ∈ l, d.kind = .proc) → (l.map (·.name.name)).Nodup → ProcShuffle l l' := by
  induction h with
  | nil => exact fun _ _ => .refl _
  | cons x _ ih =>
    intro hp hn
    rw [List.map_cons, List.nodup_cons] at hn
    exact .cons x (ih (fun d hd => hp d (List.mem_cons_of_mem _ hd)) hn.2)
  | swap x y l =>
    intro hp hn
    obtain ⟨q₂, md₂, rfl⟩ := exists_proc (hp y List.mem_cons_self)
    obtain ⟨q₁, md₁, rfl⟩ := exists_proc (hp x (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [List.map_cons, List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn
    exact .swap md₂ md₁ l hn.1.1
  | trans h₁ _ ih₁ ih₂ =>
    intro hp hn
    exact (ih₁ hp hn).trans (ih₂ (fun d hd => hp d (h₁.mem_iff.2 hd)) ((h₁.map _).nodup_iff.1 hn))

/-- Procedures retagged one by one are a shuffle. -/
private theorem ProcShuffle.of_retag {l l' : List Decl}
    (h : List.Rel₂ (fun d d' => ∃ q md md', d = .proc q md ∧ d' = .proc q md') l l') :
    ProcShuffle l l' := by
  induction h with
  | nil => exact .refl _
  | cons hd _ ih =>
    obtain ⟨q, md, md', rfl, rfl⟩ := hd
    exact (ProcShuffle.retag q md md' _).trans (.cons _ ih)

/-- A procedure retagged is the procedure with other metadata. -/
private theorem retag_proc (t : Option String) {d : Decl} (h : d.kind = .proc) :
    ∃ q md md', d = .proc q md ∧ retag t d = .proc q md' := by
  obtain ⟨q, md, rfl⟩ := exists_proc h
  exact ⟨q, md, _, rfl, rfl⟩

/-- **A split procedure block is a shuffle of the block.** -/
private theorem ProcShuffle.splitProcRun {run : List Decl} (h : ∀ d ∈ run, d.kind = .proc) :
    ProcShuffle run (splitProcRun run) := by
  dsimp only [SplitBlocks.splitProcRun]
  split
  · rename_i hnd
    split
    · rename_i comps hc
      have hp := perm_flatMap_filterMap run (splitOrder?_perm hc)
      refine (ProcShuffle.of_perm hp.symm h hnd).trans (.of_retag ?_)
      refine rel₂_flatMap (fun c => ?_) comps
      exact List.Rel₂.self_map _ _ fun d hd => retag_proc _ (h d (List.mem_of_getElem?
        (List.mem_filterMap.1 hd).choose_spec.2))
    · exact .refl _
  · exact .refl _

/-- The tag of a procedure block is a procedure's. -/
private theorem kind_of_procBlockTag? {d : Decl} {t : String} (h : d.procBlockTag? = some t) :
    d.kind = .proc := by
  cases d <;> first | rfl | simp [Decl.procBlockTag?] at h

/-- **Splitting the procedure blocks of a list of declarations shuffles it.** -/
theorem ProcShuffle.splitProcBlocksIn (ds : List Decl) : ProcShuffle ds (splitProcBlocksIn ds) := by
  fun_induction SplitBlocks.splitProcBlocksIn ds with
  | case1 => exact .refl _
  | case2 d ds _ ih => exact .cons d ih
  | case3 d ds t ht ih =>
    have hrun : ∀ d' ∈ d :: ds.takeWhile (·.procBlockTag? == some t), d'.kind = .proc := by
      intro d' hd'
      rcases List.mem_cons.1 hd' with rfl | hd'
      · exact kind_of_procBlockTag? ht
      · exact kind_of_procBlockTag? (beq_iff_eq.1 (List.all_eq_true.1
          (List.all_takeWhile (p := (·.procBlockTag? == some t))) d' hd'))
    have he : d :: ds = (d :: ds.takeWhile (·.procBlockTag? == some t)) ++
        ds.dropWhile (·.procBlockTag? == some t) := by
      rw [List.cons_append, List.takeWhile_append_dropWhile]
    rw [he]
    exact ((ProcShuffle.splitProcRun hrun).append_right _).trans (.append_left _ ih)

/-- The procedure a name finds in a list headed by a procedure. -/
private theorem bind_find?_go_proc (x : Expression.Ident) (q : Procedure)
    (md : Imperative.MetaData Expression) (ds : List Decl) :
    (Program.find?.go .proc x (.proc q md :: ds)).bind Decl.getProc? =
      if q.header.name = x then some q else (Program.find?.go .proc x ds).bind Decl.getProc? := by
  rw [Program.find?_go_cons]
  by_cases h : q.header.name = x <;> simp [h, Decl.kind, Decl.name, Decl.getProc?]

/-- **A shuffle finds the same procedure under every name.** -/
theorem ProcShuffle.findProc {ds ds' : List Decl} (h : ProcShuffle ds ds')
    (x : Expression.Ident) :
    (Program.find?.go .proc x ds').bind Decl.getProc? =
      (Program.find?.go .proc x ds).bind Decl.getProc? := by
  induction h with
  | refl => rfl
  | cons d _ ih =>
    rw [Program.find?_go_cons, Program.find?_go_cons]
    cases (d.kind == .proc && d.name == x) <;> simp [ih]
  | retag q md md' ds => rw [bind_find?_go_proc, bind_find?_go_proc]
  | swap md₁ md₂ ds hne =>
    rename_i q₁ q₂
    rw [bind_find?_go_proc, bind_find?_go_proc, bind_find?_go_proc, bind_find?_go_proc]
    by_cases h₁ : q₁.header.name = x <;> by_cases h₂ : q₂.header.name = x
    · exact absurd (congrArg (·.name) (h₁.trans h₂.symm)) hne
    all_goals simp [h₁, h₂]
  | trans _ _ ih₁ ih₂ => exact ih₂.trans ih₁

/-- **A shuffle keeps the declarations other than procedures before every procedure.** -/
theorem ProcShuffle.declsBefore {ds ds' : List Decl} (h : ProcShuffle ds ds') (n : String) :
    (ds'.takeWhile (beforeProc n)).filter (!·.isProc) =
      (ds.takeWhile (beforeProc n)).filter (!·.isProc) := by
  induction h with
  | refl => rfl
  | cons d _ ih =>
    rw [List.takeWhile_cons, List.takeWhile_cons]
    split
    · rw [List.filter_cons, List.filter_cons, ih]
    · rfl
  | retag q md md' ds =>
    by_cases h : q.header.name.name = n <;>
      simp [h, List.takeWhile_cons, beforeProc, Decl.isProc, Decl.kind]
  | swap md₁ md₂ ds hne =>
    rename_i q₁ q₂
    simp only [List.takeWhile_cons, beforeProc]
    by_cases h₁ : q₁.header.name.name = n <;> by_cases h₂ : q₂.header.name.name = n <;>
      simp [h₁, h₂, Decl.isProc, Decl.kind]
  | trans _ _ ih₁ ih₂ => exact ih₂.trans ih₁

/-- **A shuffle keeps every declaration that is no procedure in its position.** -/
theorem ProcShuffle.rel₂ {ds ds' : List Decl} (h : ProcShuffle ds ds') :
    List.Rel₂ (fun d d' => d = d' ∨ (d.kind = .proc ∧ d'.kind = .proc)) ds ds' := by
  have htrans : ∀ {a b c : List Decl},
      List.Rel₂ (fun d d' => d = d' ∨ (d.kind = .proc ∧ d'.kind = .proc)) a b →
      List.Rel₂ (fun d d' => d = d' ∨ (d.kind = .proc ∧ d'.kind = .proc)) b c →
      List.Rel₂ (fun d d' => d = d' ∨ (d.kind = .proc ∧ d'.kind = .proc)) a c := by
    intro a b c hab hbc
    induction hab generalizing c with
    | nil => exact hbc
    | cons hxy _ ih =>
      cases hbc with
      | cons hyz hbc =>
        refine .cons ?_ (ih hbc)
        rcases hxy with rfl | ⟨hx, hy⟩
        · exact hyz
        · rcases hyz with rfl | ⟨_, hz⟩
          · exact .inr ⟨hx, hy⟩
          · exact .inr ⟨hx, hz⟩
  induction h with
  | refl => exact List.Rel₂.refl (fun _ => .inl rfl) _
  | cons d _ ih => exact .cons (.inl rfl) ih
  | retag q md md' ds => exact .cons (.inr ⟨rfl, rfl⟩) (List.Rel₂.refl (fun _ => .inl rfl) _)
  | swap md₁ md₂ ds hne =>
    exact .cons (.inr ⟨rfl, rfl⟩) (.cons (.inr ⟨rfl, rfl⟩) (List.Rel₂.refl (fun _ => .inl rfl) _))
  | trans _ _ ih₁ ih₂ => exact htrans ih₁ ih₂

end Core.SplitBlocks

end -- public section
