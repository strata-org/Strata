/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.DL.Imperative.PassiveVCGen
import all Strata.Transform.PassiveVCGenCoreProgram
import all Strata.Transform.PassiveVCGenCoreProgramProps
public import Strata.Transform.PassiveVC.SplitEdgesProps
public import Strata.Transform.PassiveVCGenCoreProgramProps
public import Strata.Transform.PassiveVCOverapproxSpec
import Strata.Util.ExceptProps

/-! # The target gate of the obligation body

The obligation procedure's body declares the obligation variables (`obligationVars`), then the
definitions, then one branch per obligation (`obStep`). This module proves that this body
satisfies the target's initial-environment conditions:

* `obligationVars_spec`: the obligation variables are distinct, avoid the defined names, cover
  every free variable of the expressions that is not defined, and each occurs in them annotated
  with the type it is declared at; `obligationVars_ok_of_annotated`: they are found when every
  free variable of the expressions is annotated; `lt_obNeeded`: an obligation needs only the
  shared definitions before `obNeeded`;
* `obligationBody_gate`: the body built from definitions closed in order over the obligation
  variables, with inhabited variable types and annotations agreeing with the declarations,
  satisfies `BlockInitEnvWF` from the source's factory and the empty store
  (`foldl_obStep_eq` describes the body as declarations then one segment per obligation).

Key definitions: `OVGood`, `extAll`, `GInv`, `Good`, `Ann`, `obSeg`. -/

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen
public section

/-- The state invariant of `obligationVars`' loops over the defined names `D` and the
    expressions `exprs`. -/
@[expose] def OVGood (D : List String) (exprs : List Expression.Expr)
    (s : Std.HashSet String × Array (Expression.Ident × Lambda.LMonoTy)) : Prop :=
  (∀ n, s.1.contains n = true ↔ n ∈ D ∨ n ∈ s.2.toList.map (·.1.name)) ∧
  (s.2.toList.map (·.1.name)).Nodup ∧ (∀ n ∈ s.2.toList.map (·.1.name), n ∉ D) ∧
  ∀ xt ∈ s.2.toList, ∃ e ∈ exprs, (xt.1, some xt.2) ∈ Lambda.LExpr.freeVars e

/-- A core identifier is its name. -/
private theorem ident_eq_of_name {x y : Expression.Ident} (h : x.name = y.name) : x = y := by
  cases x; cases y; cases h; rfl

/-- **What `obligationVars` returns**: distinct variables, none among `defined`, holding every
    free variable of `exprs` not in `defined`, each with the annotation of its first occurrence;
    every annotation of a variable is the type it is returned with when all annotations of one
    name in `exprs` agree. -/
theorem obligationVars_spec {name : String} {defined : List Expression.Ident}
    {exprs : List Expression.Expr} {vars : List (Expression.Ident × Lambda.LMonoTy)}
    (h : obligationVars name defined exprs = .ok vars) :
    (vars.map (·.1)).Nodup ∧ (∀ x ∈ vars.map (·.1), x ∉ defined) ∧
      (∀ e ∈ exprs, ∀ y ∈ HasFvars.getFvars (P := Expression) e, y ∈ defined ∨ y ∈ vars.map (·.1)) ∧
      (∀ xt ∈ vars, ∃ e ∈ exprs, (xt.1, some xt.2) ∈ Lambda.LExpr.freeVars e) := by
  unfold obligationVars at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  let D := defined.map (·.name)
  let I : List Expression.Expr → Std.HashSet String × Array (Expression.Ident × Lambda.LMonoTy) →
      Prop := fun pre s => OVGood D exprs s ∧
    ∀ e ∈ pre, ∀ q ∈ Lambda.LExpr.freeVars e, s.1.contains q.1.name = true
  rcases ho : forIn (m := Except String) exprs
      (Std.HashSet.ofList (List.map (fun x => x.name) defined),
        (#[] : Array (Expression.Ident × Lambda.LMonoTy))) _ with _ | r
  · rw [ho] at h; cases h
  rw [ho] at h
  cases h
  have hgf : ∀ {e : Expression.Expr} {y : Expression.Ident},
      y ∈ HasFvars.getFvars (P := Expression) e → ∃ ty, (y, ty) ∈ Lambda.LExpr.freeVars e :=
    fun {e y} hy => by
      have h' : y ∈ Lambda.LExpr.LExpr.getVars e := hy
      rw [Lambda.getVars_eq_freeVars_idents] at h'
      simpa using h'
  have hI := forIn_except_inv_pos _ I ?_ ?_ [] exprs _ r rfl ?_ ho
  · obtain ⟨⟨hc, hnd, hnD, hsrc⟩, hcov⟩ := hI
    have hmm : r.snd.toList.map (·.1.name) = (r.snd.toList.map (·.1)).map (·.name) := by
      simp [List.map_map]
    refine ⟨(List.pairwise_map.1 (hmm ▸ hnd)).imp fun h e => h (e ▸ rfl), fun x hx hd => ?_,
      fun e he y hy => ?_, hsrc⟩
    · exact hnD x.name (hmm ▸ List.mem_map_of_mem hx) (List.mem_map_of_mem hd)
    · obtain ⟨ty, hty⟩ := hgf hy
      rcases (hc _).1 (hcov e (by simpa using he) _ hty) with h1 | h1
      · obtain ⟨z, hz, hzn⟩ := List.mem_map.1 h1
        obtain rfl : z = y := ident_eq_of_name hzn
        exact .inl hz
      · rw [hmm] at h1
        obtain ⟨z, hz, hzn⟩ := List.mem_map.1 h1
        obtain rfl : z = y := ident_eq_of_name hzn
        exact .inr hz
  · intro pre a rest b b' hL hI hf
    have haE : a ∈ exprs := by rw [List.nil_append] at hL; rw [← hL]; simp
    split at hf
    · cases hf
    rename_i v hv
    cases hf
    let J : List (Lambda.IdentT Lambda.LMonoTy Unit) →
        Std.HashSet String × Array (Expression.Ident × Lambda.LMonoTy) → Prop :=
      fun preI s => OVGood D exprs s ∧
        (∀ e ∈ pre, ∀ q ∈ Lambda.LExpr.freeVars e, s.1.contains q.1.name = true) ∧
        ∀ q ∈ preI, s.1.contains q.1.name = true
    have hJ := forIn_except_inv_pos _ J ?_ ?_ [] _ _ v rfl ⟨hI.1, hI.2, by simp⟩ hv
    · refine ⟨hJ.1, fun e he q hq => ?_⟩
      rcases List.mem_append.1 he with he | he
      · exact hJ.2.1 e he q hq
      · rw [List.mem_singleton.1 he] at hq
        exact hJ.2.2 q (by simpa using hq)
    · intro preI q restI s s' hLI hJs hg
      have hqa : q ∈ Lambda.LExpr.freeVars a := by
        rw [List.nil_append] at hLI; rw [← hLI]; simp
      obtain ⟨⟨hc, hnd, hnD, hsrc⟩, hold, hpre⟩ := hJs
      split at hg
      · rename_i hcq
        cases hg
        refine ⟨⟨hc, hnd, hnD, hsrc⟩, hold, fun q' hq' => ?_⟩
        rcases List.mem_append.1 hq' with hq' | hq'
        · exact hpre q' hq'
        · rw [List.mem_singleton.1 hq']; exact hcq
      · rename_i hcq
        have hnin : q.1.name ∉ D ∧ q.1.name ∉ s.2.toList.map (·.1.name) :=
          not_or.1 fun h => hcq ((hc _).2 h)
        split at hg
        · rename_i ty hty
          cases hg
          refine ⟨⟨fun n => ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
          · simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, hc,
              Array.toList_push, List.map_append, List.mem_append, List.map_cons, List.map_nil,
              List.mem_singleton]
            grind
          · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
            exact List.nodup_append.2 ⟨hnd, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩,
              fun x hx y hy => by
              rw [List.mem_singleton.1 hy]; rintro rfl; exact hnin.2 hx⟩
          · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil,
              List.mem_append, List.mem_singleton]
            rintro n (hn | rfl)
            · exact hnD n hn
            · exact hnin.1
          · simp only [Array.toList_push, List.mem_append, List.mem_singleton]
            rintro xt (hx | rfl)
            · exact hsrc xt hx
            · refine ⟨a, haE, ?_⟩
              have hq : q = (q.1, some ty) := by rw [← hty]
              exact hq ▸ hqa
          · intro e he q' hq'
            simp [Std.HashSet.contains_insert, hold e he q' hq']
          · intro q' hq'
            rcases List.mem_append.1 hq' with hq' | hq'
            · simp [Std.HashSet.contains_insert, hpre q' hq']
            · rw [List.mem_singleton.1 hq']; simp [Std.HashSet.contains_insert]
        · simp [throw, throwThe, MonadExceptOf.throw] at hg
    · intro q s s' hg
      split at hg
      · simp at hg
      · split at hg
        · simp at hg
        · simp [throw, throwThe, MonadExceptOf.throw] at hg
  · intro a b b' hf
    split at hf <;> simp at hf
  · refine ⟨⟨fun n => ?_, by simp, by simp, by simp⟩, by simp⟩
    simp [D]

/-- **`obligationVars` succeeds when every free variable of `exprs` is annotated.** -/
theorem obligationVars_ok_of_annotated {name : String} {defined : List Expression.Ident}
    {exprs : List Expression.Expr}
    (hann : ∀ e ∈ exprs, ∀ p ∈ Lambda.LExpr.freeVars e, p.2.isSome = true) :
    ∃ vars, obligationVars name defined exprs = .ok vars := by
  unfold obligationVars
  simp only [bind, Except.bind, pure, Except.pure]
  split
  · rename_i err heq
    refine absurd heq (forIn_except_ne_error exprs (fun e he b => ?_) _ _)
    split
    · rename_i err' heq'
      refine absurd heq' (forIn_except_ne_error _ (fun q hq s => ?_) _ _)
      obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.1 (hann e he q hq)
      split
      · exact ⟨_, rfl⟩
      · split
        · exact ⟨_, rfl⟩
        · rename_i h; rw [hty] at h; cases h
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- One `obNeeded` step over a list of free variables: the maximum of `acc` and one past the
    position, in `M`, of each variable `M` holds. -/
private theorem obNeeded_inner (M : Std.HashMap String Nat) :
    ∀ (fv : List (Expression.Ident × Option Lambda.LMonoTy)) (acc : Nat),
      acc ≤ fv.foldl (fun acc (x, _) => match M.get? x.name with
        | some i => max acc (i + 1) | none => acc) acc ∧
      ∀ x t i, (x, t) ∈ fv → M.get? x.name = some i →
        i + 1 ≤ fv.foldl (fun acc (x, _) => match M.get? x.name with
          | some i => max acc (i + 1) | none => acc) acc
  | [], acc => ⟨Nat.le_refl _, fun _ _ _ h => nomatch h⟩
  | (y, ty) :: fv, acc => by
    have hstep : acc ≤ (match M.get? y.name with | some i => max acc (i + 1) | none => acc) := by
      split
      · exact Nat.le_max_left _ _
      · exact Nat.le_refl _
    obtain ⟨h1, h2⟩ := obNeeded_inner M fv
      (match M.get? y.name with | some i => max acc (i + 1) | none => acc)
    refine ⟨Nat.le_trans hstep h1, fun x t i hx hi => ?_⟩
    rcases List.mem_cons.1 hx with hx | hx
    · cases hx
      rw [List.foldl_cons]
      refine Nat.le_trans ?_ h1
      simp only [hi]
      exact Nat.le_max_right _ _
    · exact h2 x t i hx hi

/-- The `obNeeded` fold over a list of expressions bounds one past the position of every free
    variable `M` holds. -/
private theorem obNeeded_outer (M : Std.HashMap String Nat) :
    ∀ (es : List Expression.Expr) (acc : Nat),
      acc ≤ es.foldl (fun acc e => (Lambda.LExpr.freeVars e).foldl (fun acc (x, _) =>
        match M.get? x.name with | some i => max acc (i + 1) | none => acc) acc) acc ∧
      ∀ e ∈ es, ∀ x t i, (x, t) ∈ Lambda.LExpr.freeVars e → M.get? x.name = some i →
        i + 1 ≤ es.foldl (fun acc e => (Lambda.LExpr.freeVars e).foldl (fun acc (x, _) =>
          match M.get? x.name with | some i => max acc (i + 1) | none => acc) acc) acc
  | [], acc => ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | e :: es, acc => by
    obtain ⟨i1, i2⟩ := obNeeded_inner M (Lambda.LExpr.freeVars e) acc
    obtain ⟨o1, o2⟩ := obNeeded_outer M es _
    refine ⟨Nat.le_trans i1 o1, fun e' he' x t i hx hi => ?_⟩
    rcases List.mem_cons.1 he' with rfl | he'
    · exact Nat.le_trans (i2 x t i hx hi) o1
    · exact o2 e' he' x t i hx hi

/-- A shared definition read by an obligation (by its facts, precondition, goal or own
    definitions) lies before `obNeeded`, for distinct definition names. -/
theorem lt_obNeeded {defs : List (Expression.Ident × Expression.Expr)}
    (hnd : (defs.map (·.1)).Nodup) {o : DefObligation Expression} {e : Expression.Expr}
    (he : e ∈ o.facts :: o.pre :: o.goal :: o.goalDefs.map (·.2))
    {y : Expression.Ident} (hy : y ∈ HasFvars.getFvars (P := Expression) e)
    {i : Nat} (hi : (defs.map (·.1))[i]? = some y) : i < obNeeded defs o := by
  have hy' : y ∈ Lambda.LExpr.LExpr.getVars e := hy
  rw [Lambda.getVars_eq_freeVars_idents] at hy'
  obtain ⟨⟨y', ty⟩, hfv, rfl⟩ := List.mem_map.1 hy'
  let L := defs.zipIdx.map fun (p : (Expression.Ident × Expression.Expr) × Nat) => (p.1.1.name, p.2)
  have hM : defs.zipIdx.foldl (fun m ((x, _), i) => m.insert x.name i) (∅ : Std.HashMap String Nat)
      = L.foldl (fun m (x : String × Nat) => m.insert x.1 x.2) ∅ := by
    simp only [L, List.foldl_map]
  have hLnd : (L.map (·.1)).Nodup := by
    have hk : L.map (·.1) = (defs.map (·.1)).map (·.name) := by
      simp only [L, List.map_map]
      conv => rhs; rw [← List.zipIdx_map_fst 0 defs]
      rw [List.map_map]
      rfl
    rw [hk]
    exact (List.pairwise_map.2 (hnd.imp fun h e => h (ident_eq_of_name e)))
  obtain ⟨d, hd, rfl⟩ : ∃ d, defs[i]? = some d ∧ d.1 = y' := by
    rw [List.getElem?_map] at hi
    cases hd : defs[i]? with
    | none => rw [hd] at hi; cases hi
    | some d => rw [hd] at hi; exact ⟨d, rfl, Option.some.inj hi⟩
  have hmem : (d.1.name, i) ∈ L :=
    List.mem_map.2 ⟨(d, i), List.mk_mem_zipIdx_iff_getElem?.2 hd, rfl⟩
  have hget := foldl_insert_get_of_mem L ∅ _ _ hLnd hmem
  obtain ⟨-, h2⟩ := obNeeded_outer
    (defs.zipIdx.foldl (fun m ((x, _), i) => m.insert x.name i) ∅) _ 0
  have := h2 e he d.1 ty i hfv (hM ▸ hget)
  exact Nat.lt_of_succ_le this

end
end Core.PassiveVC

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen
public section

/-- The typing after the statements `L`: each statement's declarations added in order. -/
@[expose] def extAll (Γ : VarTyping Expression) (L : Statements) : VarTyping Expression :=
  L.foldl (fun Γ s => Γ.extend (Stmt.typedDefinedVars s)) Γ

/-- The annotation check of a concatenation: the first part, then the second under the
    typing extended by the first. -/
private theorem fvar_append (L1 L2 : Statements) : ∀ (Γ : VarTyping Expression),
    Block.fvarTypesWellAnnotated Γ (L1 ++ L2) ↔
      Block.fvarTypesWellAnnotated Γ L1 ∧ Block.fvarTypesWellAnnotated (extAll Γ L1) L2 := by
  induction L1 with
  | nil => intro Γ; simp [Block.fvarTypesWellAnnotated, extAll]
  | cons s rest ih =>
    intro Γ
    simp only [List.cons_append, Block.fvarTypesWellAnnotated, ih, extAll, List.foldl_cons,
      and_assoc]

/-- The read variables of a concatenation. -/
private theorem getVars_append (L1 L2 : Statements) :
    Block.getVars (L1 ++ L2) = Block.getVars L1 ++ Block.getVars L2 := by
  induction L1 with
  | nil => simp [Block.getVars]
  | cons s rest ih => simp [Block.getVars, ih]

/-- The top-level definitions of a list are among all its definitions. -/
private theorem defd_true_sub (L : Statements) :
    ∀ x ∈ Block.definedVars L true, x ∈ Block.definedVars L false := by
  induction L with
  | nil => simp [Block.definedVars]
  | cons s rest ih =>
    intro x hx
    simp only [Block.definedVars, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · left
      cases s <;> simp_all only [Stmt.definedVars, ↓reduceIte, List.not_mem_nil]
      exact hx
    · exact .inr (ih x hx)

section Gate
variable (vars : List (Expression.Ident × Lambda.LMonoTy)) (F : Expression.Factory)

/-- The typing `Γ` gives each obligation variable of `A` its type and every other name of `A`
    the Boolean type. -/
@[expose] def GInv (Γ : VarTyping Expression) (A : List Expression.Ident) : Prop :=
  (∀ y t, (y, t) ∈ vars → y ∈ A → Γ y = some (.forAll [] t)) ∧
  (∀ y ∈ A, y ∉ vars.map (·.1) → Γ y = some (.forAll [] .bool))

/-- The gate facts of the statements `L` run after the names `A` are defined, under the typing
    `Γ`. -/
@[expose] def Good (A : List Expression.Ident) (Γ : VarTyping Expression) (L : Statements) :
    Prop :=
  Block.defUseWellFormed (fun x => decide (x ∈ A)) (fun _ => true) L = true ∧
  Block.fvarTypesWellAnnotated Γ L ∧
  GInv vars (extAll Γ L) (A ++ Block.definedVars L true) ∧
  (∀ x ∈ Block.getVars L, x ∈ A ∨ x ∈ Block.definedVars L false) ∧
  Block.modifiedVars L = [] ∧
  (∀ x ∈ Block.definedVars L false, x ∉ A) ∧
  Block.labels L = [] ∧ Block.measures L = [] ∧
  (∀ ty ∈ Block.initTypes L, ∃ v, HasVal.valueOfTy F v ty)

variable {vars F}

/-- `GInv` for fewer names. -/
private theorem GInv.congr {Γ : VarTyping Expression} {A A' : List Expression.Ident}
    (h : GInv vars Γ A) (hA : ∀ x, x ∈ A' → x ∈ A) : GInv vars Γ A' :=
  ⟨fun y t hy hyA => h.1 y t hy (hA y hyA), fun y hy hn => h.2 y (hA y hy) hn⟩

/-- `Good` depends on the defined names only through membership. -/
private theorem Good.congr {A A' : List Expression.Ident} {Γ : VarTyping Expression}
    {L : Statements} (h : Good vars F A Γ L) (hA : ∀ x, x ∈ A ↔ x ∈ A') : Good vars F A' Γ L := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hf : (fun x => decide (x ∈ A')) = fun x => decide (x ∈ A) :=
    funext fun x => by simp [hA x]
  refine ⟨hf ▸ h1, h2, h3.congr fun x hx => ?_, fun x hx => (h4 x hx).imp_left (hA x).1, h5,
    fun x hx h => h6 x hx ((hA x).2 h), h7⟩
  simp only [List.mem_append] at hx ⊢
  exact hx.imp_left (hA x).2

/-- `Good` of a concatenation, the second part after the first part's definitions. -/
private theorem Good.append {A : List Expression.Ident} {Γ : VarTyping Expression}
    {L1 L2 : Statements} (h1 : Good vars F A Γ L1)
    (h2 : Good vars F (A ++ Block.definedVars L1 true) (extAll Γ L1) L2) :
    Good vars F A Γ (L1 ++ L2) := by
  obtain ⟨a1, b1, c1, d1, e1, f1, g1, i1, j1⟩ := h1
  obtain ⟨a2, b2, c2, d2, e2, f2, g2, i2, j2⟩ := h2
  have hf : (fun x => decide (x ∈ A) || decide (x ∈ Block.definedVars L1 true)) =
      fun x => decide (x ∈ A ++ Block.definedVars L1 true) := funext fun x => by simp
  refine ⟨?_, (fvar_append L1 L2 Γ).2 ⟨b1, b2⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Block.defUseWellFormed_append, a1, hf, a2]; rfl
  · rw [extAll, List.foldl_append, Block.definedVars_append, ← List.append_assoc]
    exact c2
  · intro x hx
    rw [getVars_append, List.mem_append] at hx
    rw [Block.definedVars_append, List.mem_append]
    rcases hx with hx | hx
    · exact (d1 x hx).imp_right .inl
    · rcases d2 x hx with hx | hx
      · rcases List.mem_append.1 hx with hx | hx
        · exact .inl hx
        · exact .inr (.inl (defd_true_sub L1 x hx))
      · exact .inr (.inr hx)
  · rw [Block.modifiedVars_append, e1, e2]; rfl
  · intro x hx
    rw [Block.definedVars_append, List.mem_append] at hx
    rcases hx with hx | hx
    · exact f1 x hx
    · exact fun h => f2 x hx (List.mem_append_left _ h)
  · rw [Block.labels_append, g1, g2]; rfl
  · rw [Block.measures_append, i1, i2]; rfl
  · intro ty hty
    rw [Block.initTypes_append, List.mem_append] at hty
    exact hty.elim (j1 ty) (j2 ty)

/-- The annotations of `e` give each obligation variable its type and every other name the
    Boolean type. -/
@[expose] def Ann (e : Expression.Expr) : Prop :=
  ∀ y t, (y, some t) ∈ Lambda.LExpr.freeVars e →
    (y, t) ∈ vars ∨ (y ∉ vars.map (·.1) ∧ t = .bool)

/-- The typing `Γ` (`GInv` over `A`) agrees with the annotations of an expression whose
    annotations follow the obligation variables (`Ann`) and that reads only names of `A`. -/
private theorem annotates_of {Γ : VarTyping Expression} {A : List Expression.Ident}
    (hG : GInv vars Γ A) {e : Expression.Expr} (he : Ann (vars := vars) e)
    (hfv : ∀ y ∈ HasFvars.getFvars (P := Expression) e, y ∈ A) :
    Γ.annotates (HasFvars.getTypedFvars (P := Expression) e) := by
  intro y ty hy
  simp only [HasFvars.getTypedFvars, Expression.typedFvars, List.mem_filterMap,
    Option.map_eq_some_iff, Prod.mk.injEq] at hy
  obtain ⟨⟨y', τ?⟩, hmem, τ, rfl, rfl, rfl⟩ := hy
  have hyA : y' ∈ A := hfv y' (by
    show y' ∈ Lambda.LExpr.LExpr.getVars e
    rw [Lambda.getVars_eq_freeVars_idents]
    exact List.mem_map.2 ⟨_, hmem, rfl⟩)
  rcases he y' τ hmem with h | ⟨hn, rfl⟩
  · exact hG.1 y' τ h hyA
  · exact hG.2 y' hyA hn

/-- Extending a typing by one declaration. -/
private theorem extend_one (Γ : VarTyping Expression) (x y : Expression.Ident)
    (T : Expression.Ty) : Γ.extend [(x, T)] y = if x = y then some T else Γ y := by
  by_cases h : x = y
  · simp [VarTyping.extend, List.find?, h]
  · have hb : (x == y) = false := beq_eq_false_iff_ne.2 h
    simp [VarTyping.extend, List.find?, hb, h]

/-- In a list with distinct keys, a key has one value. -/
private theorem snd_uniq {α β : Type} [DecidableEq α] :
    ∀ {l : List (α × β)}, (l.map (·.1)).Nodup → ∀ {a : α} {b c : β}, (a, b) ∈ l → (a, c) ∈ l →
      b = c
  | [], _, _, _, _, h, _ => nomatch h
  | p :: l, hnd, a, b, c, hb, hc => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hb with h1 | h1 <;> rcases List.mem_cons.1 hc with h2 | h2
    · exact (Prod.mk.inj (h1.trans h2.symm)).2
    · subst h1
      exact absurd (List.mem_map_of_mem (f := (·.1)) h2 : a ∈ l.map (·.1)) hnd.1
    · subst h2
      exact absurd (List.mem_map_of_mem (f := (·.1)) h1 : a ∈ l.map (·.1)) hnd.1
    · exact snd_uniq hnd.2 h1 h2

/-- Declaring an obligation variable at its type keeps `GInv`. -/
private theorem GInv.var {Γ : VarTyping Expression} {A : List Expression.Ident}
    (h : GInv vars Γ A) {xt : Expression.Ident × Lambda.LMonoTy} (hx : xt ∈ vars)
    (hnd : (vars.map (·.1)).Nodup) :
    GInv vars (Γ.extend [(xt.1, .forAll [] xt.2)]) (A ++ [xt.1]) := by
  refine ⟨fun y t hy hyA => ?_, fun y hyA hn => ?_⟩
  · rw [extend_one]
    split
    · rename_i he
      subst he
      rw [snd_uniq hnd hy hx]
    · rcases List.mem_append.1 hyA with h' | h'
      · exact h.1 y t hy h'
      · exact absurd (List.mem_singleton.1 h').symm ‹_›
  · rw [extend_one]
    split
    · rename_i he
      exact absurd (he ▸ List.mem_map_of_mem hx) hn
    · rcases List.mem_append.1 hyA with h' | h'
      · exact h.2 y h' hn
      · exact absurd (List.mem_singleton.1 h').symm ‹_›

/-- Declaring a name that is no obligation variable at `bool` keeps `GInv`. -/
private theorem GInv.bool {Γ : VarTyping Expression} {A : List Expression.Ident}
    (h : GInv vars Γ A) {x : Expression.Ident} (hx : x ∉ vars.map (·.1)) :
    GInv vars (Γ.extend [(x, .forAll [] .bool)]) (A ++ [x]) := by
  refine ⟨fun y t hy hyA => ?_, fun y hyA hn => ?_⟩
  · rw [extend_one]
    split
    · rename_i he
      exact absurd (he ▸ List.mem_map_of_mem (f := (·.1)) hy) hx
    · rcases List.mem_append.1 hyA with h' | h'
      · exact h.1 y t hy h'
      · exact absurd (List.mem_singleton.1 h').symm ‹_›
  · rw [extend_one]
    split
    · rfl
    · rcases List.mem_append.1 hyA with h' | h'
      · exact h.2 y h' hn
      · exact absurd (List.mem_singleton.1 h').symm ‹_›

/-- `Good` of an obligation variable's declaration. -/
private theorem good_decl {A : List Expression.Ident} {Γ : VarTyping Expression}
    (hG : GInv vars Γ A) {xt : Expression.Ident × Lambda.LMonoTy} (hx : xt ∈ vars)
    (hnd : (vars.map (·.1)).Nodup) (hA : xt.1 ∉ A)
    (hinh : ∃ v, HasVal.valueOfTy F v (.forAll [] xt.2)) :
    Good vars F A Γ [obVarDecl xt] := by
  simp only [obVarDecl, Good, Block.defUseWellFormed, Stmt.defUseWellFormed,
    Block.fvarTypesWellAnnotated, Stmt.fvarTypesWellAnnotated, Block.definedVars,
    Stmt.definedVars, Block.getVars, Stmt.getVars, Block.modifiedVars, Stmt.modifiedVars,
    Block.labels, Stmt.labels, Block.measures, Stmt.measures, Block.initTypes, Stmt.initTypes,
    HasVarsImp.readVars, HasVarsImp.modifiedVars, HasVarsImp.definedVars, CmdExt.readVars,
    CmdExt.modifiedVars, CmdExt.definedVars, Cmd.getVars, Cmd.modifiedVars, Cmd.definedVars,
    HasTypedVarsImp.typedReadVars, CmdExt.typedReadVars, Cmd.getTypedVars,
    ExprOrNondet.getTypedVars, ExprOrNondet.getVars, HasInitTypesImp.initTypes,
    CmdExt.initTypes, Cmd.initTypes, extAll, Stmt.typedDefinedVars,
    HasTypedVarsImp.typedDefinedVars, CmdExt.typedDefinedVars, Cmd.typedDefinedVars,
    HasOpsImp.getOps, CmdExt.getOps, Cmd.getOps, VarTyping.annotates, List.all_cons, List.all_nil,
    Bool.and_true, Bool.true_and]
  simp_all [hG.var hx hnd]

/-- Unfolds the gate facts of a single statement. -/
local macro "gate_simp" : tactic => `(tactic| simp only [Good, Block.defUseWellFormed,
  Stmt.defUseWellFormed, Block.fvarTypesWellAnnotated, Stmt.fvarTypesWellAnnotated,
  Block.definedVars, Stmt.definedVars, Block.getVars, Stmt.getVars, Block.modifiedVars,
  Stmt.modifiedVars, Block.labels, Stmt.labels, Block.measures, Stmt.measures, Block.initTypes,
  Stmt.initTypes, HasVarsImp.readVars, HasVarsImp.modifiedVars, HasVarsImp.definedVars,
  CmdExt.readVars, CmdExt.modifiedVars, CmdExt.definedVars, Cmd.getVars, Cmd.modifiedVars,
  Cmd.definedVars, HasTypedVarsImp.typedReadVars, CmdExt.typedReadVars, Cmd.getTypedVars,
  ExprOrNondet.getTypedVars, ExprOrNondet.getVars, HasInitTypesImp.initTypes, CmdExt.initTypes,
  Cmd.initTypes, extAll, Stmt.typedDefinedVars, HasTypedVarsImp.typedDefinedVars,
  CmdExt.typedDefinedVars, Cmd.typedDefinedVars, HasOpsImp.getOps, CmdExt.getOps, Cmd.getOps,
  VarTyping.annotates, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and])

/-- `Good` of a definition reading only defined names. -/
private theorem good_def {A : List Expression.Ident} {Γ : VarTyping Expression}
    (hG : GInv vars Γ A) {d : Expression.Ident × Expression.Expr}
    (hfv : ∀ y ∈ HasFvars.getFvars (P := Expression) d.2, y ∈ A) (hA : d.1 ∉ A)
    (hV : d.1 ∉ vars.map (·.1)) (hann : Ann (vars := vars) d.2) :
    Good vars F A Γ [obDefStmt d] := by
  have hann' := annotates_of hG hann hfv
  simp only [obDefStmt]
  gate_simp
  have hb := WP.bool_valueOfTy (P := Expression) (F := F) (v := HasBool.ttVal F) (.inl rfl)
  simp only [VarTyping.annotates] at hann'
  simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists,
    decide_false, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true,
    Bool.and_eq_true, List.all_eq_true, implies_true, and_self, and_true, List.foldl_cons,
    List.foldl_nil, List.append_nil, hG.bool hV, List.mem_cons, List.not_mem_nil, or_false,
    true_or, forall_eq, true_and]
  exact ⟨fun x ty h => hann' x ty h, ⟨_, hb⟩⟩

/-- `Good` of an assumption or check reading only defined names. -/
private theorem good_cmd {A : List Expression.Ident} {Γ : VarTyping Expression}
    (hG : GInv vars Γ A) {c : Cmd Expression} {e : Expression.Expr}
    (hc : ∃ l md, c = .assume l e md ∨ c = .assert l e md ∨ c = .cover l e md)
    (hfv : ∀ y ∈ HasFvars.getFvars (P := Expression) e, y ∈ A) (hann : Ann (vars := vars) e) :
    Good vars F A Γ [.cmd (.cmd c)] := by
  have hann' := annotates_of hG hann hfv
  obtain ⟨l, md, rfl | rfl | rfl⟩ := hc
  all_goals
    gate_simp
    simp only [VarTyping.annotates] at hann'
    simp_all only [Bool.and_eq_true, List.all_eq_true, decide_true, implies_true, and_self,
      and_true, List.foldl_cons, List.foldl_nil, List.append_nil, List.not_mem_nil, or_false,
      false_implies, true_and]
    exact ⟨fun x ty h => hann' x ty h, hG⟩

/-- `Good` of `if *` with an empty `else`, from `Good` of its `then` branch. -/
private theorem good_ite {A : List Expression.Ident} {Γ : VarTyping Expression}
    (hG : GInv vars Γ A) {t : Statements} (ht : Good vars F A Γ t)
    (md : MetaData Expression) :
    Good vars F A Γ [.ite .nondet t [] md] := by
  obtain ⟨a, b, c, d, e, f, g, i, j⟩ := ht
  gate_simp
  simp_all only [Bool.and_true, List.all_eq_true, implies_true, List.not_mem_nil, false_implies,
    and_self, List.foldl_cons, List.foldl_nil, ↓reduceIte, List.append_nil, List.nil_append,
    Bool.false_eq_true, not_false_eq_true, and_true, true_and]
  exact hG

/-- `Good` of the empty list. -/
private theorem good_nil {A : List Expression.Ident} {Γ : VarTyping Expression}
    (hG : GInv vars Γ A) : Good vars F A Γ [] := by
  refine ⟨rfl, trivial, ?_, by simp [Block.getVars], rfl, by simp [Block.definedVars], rfl,
    rfl, by simp [Block.initTypes]⟩
  simpa [extAll, Block.definedVars] using hG

/-- `Good` of a statement followed by a list, the list after the statement's definitions. -/
private theorem good_cons {A : List Expression.Ident} {Γ : VarTyping Expression}
    {s : Statement} {L : Statements} (h1 : Good vars F A Γ [s]) {A' : List Expression.Ident}
    (hA : ∀ x, x ∈ A ++ Block.definedVars [s] true ↔ x ∈ A')
    (h2 : GInv vars (extAll Γ [s]) A' → Good vars F A' (extAll Γ [s]) L) :
    Good vars F A Γ (s :: L) :=
  Good.append (L1 := [s]) h1 ((h2 (h1.2.2.1.congr fun x hx => (hA x).2 hx)).congr
    fun x => (hA x).symm)

/-- `Good` of the declarations of distinct fresh obligation variables. -/
private theorem good_decls (hnd : (vars.map (·.1)).Nodup) :
    ∀ (vs : List (Expression.Ident × Lambda.LMonoTy)) (A : List Expression.Ident)
      (Γ : VarTyping Expression), (∀ xt ∈ vs, xt ∈ vars) → (vs.map (·.1)).Nodup →
      (∀ x ∈ vs.map (·.1), x ∉ A) → (∀ xt ∈ vs, ∃ v, HasVal.valueOfTy F v (.forAll [] xt.2)) →
      GInv vars Γ A → Good vars F A Γ (vs.map obVarDecl)
  | [], _, _, _, _, _, _, hG => good_nil hG
  | xt :: vs, A, Γ, hsub, hnd', hA, hinh, hG => by
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hnd' hA ⊢
    refine good_cons (good_decl hG (hsub xt (by simp)) hnd hA.1 (hinh xt (by simp)))
      (A' := A ++ [xt.1]) (fun x => by simp [obVarDecl, Block.definedVars, Stmt.definedVars,
        HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars]) fun hG' =>
      good_decls hnd vs _ _ (fun y hy => hsub y (by simp [hy])) hnd'.2
        (fun x hx h => ?_) (fun y hy => hinh y (by simp [hy])) hG'
    rcases List.mem_append.1 h with h | h
    · exact hA.2 x hx h
    · rw [List.mem_singleton.1 h] at hx; exact hnd'.1 hx

/-- `Good` of definitions closed in order over the defined names. -/
private theorem good_defs :
    ∀ (ds : List (Expression.Ident × Expression.Expr)) (A : List Expression.Ident)
      (Γ : VarTyping Expression), DefsClosed A ds →
      (∀ d ∈ ds, d.1 ∉ vars.map (·.1) ∧ Ann (vars := vars) d.2) →
      GInv vars Γ A → Good vars F A Γ (ds.map obDefStmt)
  | [], _, _, _, _, hG => good_nil hG
  | d :: ds, A, Γ, ⟨hfv, hdA, hcl⟩, hds, hG => by
    have hd := hds d (by simp)
    refine good_cons (good_def hG hfv hdA hd.1 hd.2) (A' := A ++ [d.1])
      (fun x => by simp [obDefStmt, Block.definedVars, Stmt.definedVars,
        HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars]) fun hG' =>
      good_defs ds _ _ hcl (fun d' hd' => hds d' (by simp [hd'])) hG'

/-- `Good` of the `assume [l] true` marks. -/
private theorem good_marks {A : List Expression.Ident} :
    ∀ (ls : List String) (Γ : VarTyping Expression), GInv vars Γ A →
      Good vars F A Γ (ls.map fun l =>
        Statement.assume l (Lambda.LExpr.boolConst passiveVCLoc true) .empty)
  | [], _, hG => good_nil hG
  | l :: ls, Γ, hG => by
    have hfv : HasFvars.getFvars (P := Expression)
        (Lambda.LExpr.boolConst passiveVCLoc true : Expression.Expr) = [] := by
      simp [HasFvars.getFvars, Lambda.LExpr.boolConst]
    refine good_cons (good_cmd hG ⟨l, .empty, .inl rfl⟩ (by simp [hfv])
      (fun y t h => by simp [Lambda.LExpr.boolConst] at h)) (A' := A)
      (fun x => by simp [Block.definedVars, Stmt.definedVars, HasVarsImp.definedVars,
        CmdExt.definedVars, Cmd.definedVars]) fun hG' => good_marks ls _ hG'

/-- `Good` of a concatenation, the defined names after the first part given up to membership. -/
private theorem good_app {A : List Expression.Ident} {Γ : VarTyping Expression}
    {L1 L2 : Statements} (h1 : Good vars F A Γ L1) {A' : List Expression.Ident}
    (hA : ∀ x, x ∈ A ++ Block.definedVars L1 true ↔ x ∈ A')
    (h2 : GInv vars (extAll Γ L1) A' → Good vars F A' (extAll Γ L1) L2) :
    Good vars F A Γ (L1 ++ L2) :=
  Good.append h1 ((h2 (h1.2.2.1.congr fun x hx => (hA x).2 hx)).congr fun x => (hA x).symm)

/-- The marks define nothing. -/
private theorem defd_marks (ls : List String) :
    Block.definedVars (ls.map fun l =>
      Statement.assume l (Lambda.LExpr.boolConst passiveVCLoc true) .empty) true = [] := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons, Block.definedVars, ih]
    rfl

/-- The definitions of a definition list are its names. -/
private theorem defd_defs (ds : List (Expression.Ident × Expression.Expr)) :
    Block.definedVars (ds.map obDefStmt) true = ds.map (·.1) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, Block.definedVars, ih]
    rfl

/-- `Good` of an obligation's arm. -/
private theorem good_arm {A : List Expression.Ident} {Γ : VarTyping Expression}
    (hG : GInv vars Γ A) (name : String) {o : DefObligation Expression}
    (hcl : DefsClosed A o.goalDefs)
    (hgd : ∀ d ∈ o.goalDefs, d.1 ∉ vars.map (·.1) ∧ Ann (vars := vars) d.2)
    (hfv : ∀ e ∈ [o.facts, o.pre, o.goal], ∀ y ∈ HasFvars.getFvars (P := Expression) e,
      y ∈ A ++ o.goalDefs.map (·.1))
    (hann : ∀ e ∈ [o.facts, o.pre, o.goal], Ann (vars := vars) e) :
    Good vars F A Γ [obArm name o] := by
  simp only [obArm, List.append_assoc]
  refine good_ite hG (good_app (good_marks _ Γ hG) (A' := A) (by simp [defd_marks])
    fun hG1 => good_app (good_defs _ _ _ hcl hgd hG1) (A' := A ++ o.goalDefs.map (·.1))
      (fun x => by rw [defd_defs]) fun hG2 => ?_) .empty
  have hf := hfv o.facts (by simp)
  have hp := hfv o.pre (by simp)
  have hg := hfv o.goal (by simp)
  have hdn : ∀ L : Statements, ∀ x, x ∈ A ++ o.goalDefs.map (·.1) ++
      Block.definedVars (L.take 0) true ↔ x ∈ A ++ o.goalDefs.map (·.1) := by simp
  refine good_cons (good_cmd hG2 ⟨_, _, .inl rfl⟩ hf (hann _ (by simp))) (A' := _)
    (hdn [] ·) fun hG3 => good_cons (good_cmd hG3 ⟨_, _, .inl rfl⟩ hp (hann _ (by simp)))
      (A' := _) (hdn [] ·) fun hG4 => ?_
  split
  · exact good_cons (good_cmd hG4 ⟨_, _, .inr (.inr rfl)⟩ hg (hann _ (by simp))) (A' := _)
      (hdn [] ·) fun hG5 => good_nil hG5
  · exact good_cons (good_cmd hG4 ⟨_, _, .inr (.inl rfl)⟩ hg (hann _ (by simp))) (A' := _)
      (hdn [] ·) fun hG5 => good_nil hG5

end Gate

/-- The statements `obStep` appends for the obligations `obs`, the definitions up to `u` being
    emitted already. -/
@[expose] def obSeg (name : String) (defs : List (Expression.Ident × Expression.Expr)) :
    Nat → List (DefObligation Expression) → Statements
  | _, [] => []
  | u, o :: obs => ((defs.take (max u (obNeeded defs o))).drop u).map obDefStmt ++
      [obArm name o] ++ obSeg name defs (max u (obNeeded defs o)) obs

/-- The fold of `obStep` appends `obSeg`. -/
theorem foldl_obStep_eq (name : String) (defs : List (Expression.Ident × Expression.Expr)) :
    ∀ (obs : List (DefObligation Expression)) (b : Array Statement × Nat),
      (obs.foldl (obStep name defs) b).1.toList = b.1.toList ++ obSeg name defs b.2 obs
  | [], b => by simp [obSeg]
  | o :: obs, b => by
    rw [List.foldl_cons, foldl_obStep_eq name defs obs, obStep_fst]
    simp [obSeg, obStep, List.append_assoc]

section Gate2
variable {vars : List (Expression.Ident × Lambda.LMonoTy)} {F : Expression.Factory}

/-- `Good` of the statements `obStep` appends, from the obligation variables and the first `u`
    definitions. -/
private theorem good_seg (name : String) {defs : List (Expression.Ident × Expression.Expr)}
    (hcl : DefsClosed (vars.map (·.1)) defs)
    (hds : ∀ d ∈ defs, d.1 ∉ vars.map (·.1) ∧ Ann (vars := vars) d.2) :
    ∀ (obs : List (DefObligation Expression)) (u : Nat) (Γ : VarTyping Expression),
      (∀ o ∈ obs, (∀ u, obNeeded defs o ≤ u →
          DefsClosed (vars.map (·.1) ++ (defs.take u).map (·.1)) o.goalDefs) ∧
        (∀ u, obNeeded defs o ≤ u → ∀ e ∈ [o.facts, o.pre, o.goal],
          ∀ y ∈ HasFvars.getFvars (P := Expression) e,
            y ∈ vars.map (·.1) ++ (defs.take u).map (·.1) ++ o.goalDefs.map (·.1)) ∧
        (∀ d ∈ o.goalDefs, d.1 ∉ vars.map (·.1) ∧ Ann (vars := vars) d.2) ∧
        ∀ e ∈ [o.facts, o.pre, o.goal], Ann (vars := vars) e) →
      GInv vars Γ (vars.map (·.1) ++ (defs.take u).map (·.1)) →
      Good vars F (vars.map (·.1) ++ (defs.take u).map (·.1)) Γ (obSeg name defs u obs)
  | [], _, _, _, hG => good_nil hG
  | o :: obs, u, Γ, hobs, hG => by
    obtain ⟨hg1, hg2, hg3, hg4⟩ := hobs o (by simp)
    let up := max u (obNeeded defs o)
    have hup : u ≤ up := Nat.le_max_left _ _
    have h1 : (defs.take up).take u = defs.take u := by
      rw [List.take_take, Nat.min_eq_left hup]
    have hsplit : defs.take up = defs.take u ++ (defs.take up).drop u := by
      have h2 := List.take_append_drop u (defs.take up)
      rw [h1] at h2
      exact h2.symm
    have hA : DefsClosed (vars.map (·.1)) (defs.take up ++ defs.drop up) :=
      (List.take_append_drop up defs).symm ▸ hcl
    replace hA := ((defsClosed_append _ _ _).1 hA).1
    rw [hsplit] at hA
    have hch := ((defsClosed_append _ _ _).1 hA).2
    have hmem : ∀ x, x ∈ vars.map (·.1) ++ (defs.take u).map (·.1) ++
        Block.definedVars (((defs.take up).drop u).map obDefStmt) true ↔
        x ∈ vars.map (·.1) ++ (defs.take up).map (·.1) := fun x => by
      rw [defd_defs]
      conv => rhs; rw [hsplit, List.map_append, ← List.append_assoc]
    simp only [obSeg, List.append_assoc]
    refine good_app (good_defs _ _ _ hch (fun d hd => hds d
      (List.mem_of_mem_take (List.mem_of_mem_drop hd))) hG) hmem fun hG1 => ?_
    refine good_cons (good_arm hG1 name (hg1 up (Nat.le_max_right _ _)) hg3
      (fun e he y hy => by simpa using hg2 up (Nat.le_max_right _ _) e he y hy) hg4)
      (A' := vars.map (·.1) ++ (defs.take up).map (·.1)) (fun x => by
        simp [obArm, Block.definedVars, Stmt.definedVars]) fun hG2 =>
      good_seg name hcl hds obs up _ (fun o' ho' => hobs o' (by simp [ho'])) hG2

/-- The definitions of the variable declarations are the variables. -/
private theorem defd_decls (vs : List (Expression.Ident × Lambda.LMonoTy)) :
    Block.definedVars (vs.map obVarDecl) true = vs.map (·.1) := by
  induction vs with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, Block.definedVars, ih]
    rfl

/-- **The target gate**: the obligation body built from distinct definitions closed in order over
    the obligation variables, with inhabited variable types and annotations agreeing with the
    declared types, satisfies the target's initial-environment conditions from the source's
    factory and the empty store. -/
theorem obligationBody_gate {params : Core.Logic.InitEnvWFParams} {g : DetCFG}
    {ρ₀ : Imperative.Env Expression} (hwf : Core.Logic.CFGInitEnvWF params g ρ₀) {name : String}
    {defs : List (Expression.Ident × Expression.Expr)}
    {obs : List (DefObligation Expression)} {vars : List (Expression.Ident × Lambda.LMonoTy)}
    (hvars : obligationVars name (defs.map (·.1) ++ obs.flatMap (·.goalDefs.map (·.1)))
      (defs.map (·.2) ++ obs.flatMap fun o => o.goalDefs.map (·.2) ++ [o.facts, o.pre, o.goal]) =
        .ok vars)
    (hcl : DefsClosed (vars.map (·.1)) defs)
    (hgcl : ∀ o ∈ obs, ∀ u, obNeeded defs o ≤ u →
      DefsClosed (vars.map (·.1) ++ (defs.take u).map (·.1)) o.goalDefs)
    (hocl : ∀ o ∈ obs, ∀ u, obNeeded defs o ≤ u → ∀ e ∈ [o.facts, o.pre, o.goal],
      ∀ y ∈ HasFvars.getFvars (P := Expression) e,
        y ∈ vars.map (·.1) ++ (defs.take u).map (·.1) ++ o.goalDefs.map (·.1))
    (hinh : ∀ xt ∈ vars, ∃ v, HasVal.valueOfTy ρ₀.factory v (.forAll [] xt.2))
    (hann : ∀ e ∈ defs.map (·.2) ++
        obs.flatMap (fun o => o.goalDefs.map (·.2) ++ [o.facts, o.pre, o.goal]),
      ∀ y t, (y, some t) ∈ Lambda.LExpr.freeVars e →
        (y, t) ∈ vars ∨ (y ∈ defs.map (·.1) ++ obs.flatMap (·.goalDefs.map (·.1)) ∧ t = .bool)) :
    Core.Logic.BlockInitEnvWF (cfgTgtParams params)
      (obs.foldl (obStep name defs) ((vars.map obVarDecl).toArray, 0)).1.toList
      { ρ₀ with store := fun _ => none } := by
  obtain ⟨hVnd, hVdef, -, -⟩ := obligationVars_spec hvars
  have hA : ∀ e ∈ defs.map (·.2) ++
      obs.flatMap (fun o => o.goalDefs.map (·.2) ++ [o.facts, o.pre, o.goal]),
      Ann (vars := vars) e := fun e he y t hy =>
    (hann e he y t hy).imp_right fun ⟨hd, ht⟩ => ⟨fun hv => hVdef y hv hd, ht⟩
  have hds : ∀ d ∈ defs, d.1 ∉ vars.map (·.1) ∧ Ann (vars := vars) d.2 := fun d hd =>
    ⟨fun hv => hVdef _ hv (List.mem_append_left _ (List.mem_map_of_mem hd)),
      hA _ (List.mem_append_left _ (List.mem_map_of_mem hd))⟩
  have hgood : Good vars ρ₀.factory [] (fun _ => none)
      (vars.map obVarDecl ++ obSeg name defs 0 obs) :=
    good_app (good_decls hVnd vars [] _ (fun _ h => h) hVnd (by simp) hinh
        ⟨fun _ _ _ h => (nomatch h), fun _ h => (nomatch h)⟩)
      (A' := vars.map (·.1) ++ (defs.take 0).map (·.1)) (fun x => by rw [defd_decls]; simp)
      fun hG => good_seg name hcl hds obs 0 _ (fun o ho =>
    ⟨hgcl o ho, hocl o ho, fun d hd =>
      ⟨fun hv => hVdef _ hv (List.mem_append_right _
        (List.mem_flatMap.2 ⟨o, ho, List.mem_map_of_mem hd⟩)),
       hA _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨o, ho, List.mem_append_left _
        (List.mem_map_of_mem hd)⟩))⟩,
     fun e he => hA _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨o, ho,
        List.mem_append_right _ he⟩))⟩) hG
  rw [foldl_obStep_eq]
  obtain ⟨du, fv, -, gv, mv, -, lb, ms, it⟩ := hgood
  have hdv : (fun x => decide (x ∈ ([] : List Expression.Ident))) =
      fun x => (({ ρ₀ with store := fun _ => none } : Imperative.Env Expression).store x).isSome :=
    funext fun x => by simp
  exact {
    toWellFormedSemanticEval := hwf.toWellFormedSemanticEval
    storeWellDefined := fun _ _ h => nomatch h
    readWritesDefined := fun x hx hnd' => by
      simp only [Block.touchedVars, Block.modifiedOrDefinedVars, mv, List.nil_append,
        List.mem_append] at hx
      rcases hx with hx | hx
      · exact absurd (defd_true_sub _ x hx) hnd'
      · rcases gv x hx with h | h
        · exact nomatch h
        · exact absurd h hnd'
    defsUndefined := fun _ _ => rfl
    definedVarsNotReserved := fun _ _ _ _ _ h => nomatch h
    reservedFresh := fun _ h => by simp at h
    exitsNotReserved := by simp [lb]
    defUseOk := hdv ▸ du
    initTypesInhabited := it
    fvarTypesOk := ⟨fun _ => none, fun _ _ h => (nomatch h), fv⟩
    factoryDeclared := fun _ _ => rfl
    runtimeFactoryDeclared := fun _ _ => rfl
    measuresTyped := by simp [ms] }

end Gate2


end
end Core.PassiveVC
