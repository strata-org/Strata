/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.RecursiveAxioms
public import Strata.DL.Lambda.Denote.LExprSemanticsConsistent
public import Strata.DL.Lambda.ConcreteEvalSubstOpaque
public import Strata.DL.Lambda.LExprEval
public import Strata.DL.Lambda.Denote.Assumptions
import all Strata.DL.Lambda.RecursiveAxioms
import all Strata.Util.ListUtils
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.LState
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.Util.HList
import all Strata.DL.Lambda.Denote.CallOfLFuncDenote
import Strata.DL.Lambda.LExprEvalSound
import Strata.DL.Lambda.LExprWFProps
import Strata.DL.Lambda.LExprProps
import Strata.DL.Lambda.LExprCtorsInProps
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import all Strata.DL.Lambda.Denote.LExprSemanticsConsistent
import all Strata.DL.Lambda.Denote.Assumptions
import all Strata.DL.Lambda.Denote.LExprAnnotated
import all Strata.DL.Lambda.ConcreteEvalSubstOpaque
import Strata.DL.Lambda.LExprTProps
import Strata.Util.NameProofs
import Strata.Util.ExceptProps

/-! # The axioms of recursive functions hold in every model

`mkRecursiveAxioms` opens each quantified variable to a fresh nullary operator, evaluates the
opened left-hand side, and closes the result over the quantifiers again. This file proves that
each axiom it produces with `LExpr.eval` as the partial evaluator denotes `true`
(`mkRecursiveAxioms_holds`).

The proof reads the opened left-hand side in the model that interprets each fresh operator as
the value of its quantified variable (`extOps`). In that model the evaluator preserves
denotation (`eval_denote_soundAt`), and closing an expression whose fresh operators all carry
the type of their variable keeps its denotation (`denote_closeOps`). Evaluation keeps that
property of the fresh operators (`StepStar.opAnnots_good`), since a concrete evaluator commutes
with renaming them (`FactoryG.ConcreteEvalRenamesOps`).

Key theorem: `mkRecursiveAxioms_holds`. Key definitions: `closeOps`, `openOps`, `extOps`.
-/

namespace Lambda

public section

variable {T : LExprParams}

/-! ## Opening and closing chains -/

/-- `e` with the operator named `ns[i]` replaced by the bound variable `k + i`, for each `i`. -/
private def closeOps (k : Nat) : List String → LExprM T → LExprM T
  | [], e => e
  | x :: xs, e => closeOps (k + 1) xs (closeOp k x e)

/-- `e` with the bound variable `k + i` replaced by the operator named `ps[i].1` (identifier
`base` renamed), annotated `ps[i].2`, for each `i`. -/
private def openOps (base : Identifier T.IDMeta) (k : Nat) :
    List (String × LMonoTy) → LExprM T → LExprM T
  | [], e => e
  | (x, t) :: ps, e =>
    openOps base (k + 1) ps (LExpr.substK k (fun m => .op m { base with name := x } (some t)) e)

/-- The chain `mkRecursiveAxioms` closes its result with is `closeOps 0`. -/
private theorem foldlIdxVal_closeOp (ns : List String) (e : LExprM T) :
    ns.foldlIdxVal (fun e j n => closeOp j n e) e = closeOps 0 ns e := by
  suffices h : ∀ (ns : List String) k e,
      ((List.range' k ns.length).zip ns).foldl (fun acc (p : Nat × String) => closeOp p.1 p.2 acc)
        e = closeOps k ns e from by
    simpa only [List.foldlIdxVal, List.range_eq_range'] using h ns 0 e
  intro ns
  induction ns with
  | nil => intro _ _; rfl
  | cons x xs ih => intro k e; exact ih (k + 1) _

/-- The chain `mkRecursiveAxioms` opens its left-hand side with is `openOps 0`. -/
private theorem foldlIdxVal_substK (base : Identifier T.IDMeta) (ps : List (String × LMonoTy))
    (e : LExprM T) :
    ps.foldlIdxVal (fun e j x =>
      LExpr.substK j (fun m => .op m { name := x.1, metadata := base.metadata } (some x.2)) e) e =
      openOps base 0 ps e := by
  suffices h : ∀ (ps : List (String × LMonoTy)) k e,
      ((List.range' k ps.length).zip ps).foldl (fun acc (q : Nat × (String × LMonoTy)) =>
        LExpr.substK q.1 (fun m => .op m { base with name := q.2.1 } (some q.2.2)) acc) e =
        openOps base k ps e from by
    simpa only [List.foldlIdxVal, List.range_eq_range'] using h ps 0 e
  intro ps
  induction ps with
  | nil => intro _ _; rfl
  | cons p ps ih => intro k e; exact ih (k + 1) _

/-! ## Closing a fresh operator -/

/-- Closing keeps typing when every operator named `x` carries the type of bound variable `k`. -/
private theorem closeOp_hasType {x : String} :
    ∀ {Γ : List LMonoTy} {e : LExprM T} {τ : LMonoTy}, LExpr.HasTypeA Γ e τ → ∀ k,
      (∀ p ∈ e.opAnnots, p.1.name = x → Γ[k]? = some p.2) →
      LExpr.HasTypeA Γ (closeOp k x e) τ := by
  intro Γ e τ h
  induction h with
  | const hc => intro _ _; exact .const hc
  | @op Γ m o ty =>
    intro k hk
    simp only [closeOp]
    split
    · rename_i hx
      exact .bvar (hk (o, ty) (by simp) (beq_iff_eq.1 hx))
    · exact .op
  | read hc => intro _ _; exact .read hc
  | bvar hb => intro _ _; exact .bvar hb
  | abs _ ih =>
    intro k hk; exact .abs (ih (k + 1) fun p hp hx => by simpa using hk p (by simpa using hp) hx)
  | quant _ _ ih₁ ih₂ =>
    intro k hk
    exact .quant (ih₁ (k + 1) fun p hp hx => by simpa using hk p (by simp [hp]) hx)
      (ih₂ (k + 1) fun p hp hx => by simpa using hk p (by simp [hp]) hx)
  | app _ _ ih₁ ih₂ =>
    intro k hk
    exact .app (ih₁ k fun p hp => hk p (by simp [hp]))
      (ih₂ k fun p hp => hk p (by simp [hp]))
  | ite _ _ _ ih₁ ih₂ ih₃ =>
    intro k hk
    exact .ite (ih₁ k fun p hp => hk p (by simp [hp]))
      (ih₂ k fun p hp => hk p (by simp [hp]))
      (ih₃ k fun p hp => hk p (by simp [hp]))
  | eq _ _ ih₁ ih₂ =>
    intro k hk
    exact .eq (ih₁ k fun p hp => hk p (by simp [hp]))
      (ih₂ k fun p hp => hk p (by simp [hp]))

/-- The induction hypothesis of `Denotes_closeOp` at a subterm `e'` of `e`, typed in `Δ'` and
    closed at index `j`: the premises on `e`, typed in `Δ` and closed at index `k`, restrict to
    `e'` (`hshift` moves the type of `k` in `Δ` to that of `j` in `Δ'`). -/
private theorem closeOp_ih {x : String} {Δ Δ' : List LMonoTy} {e e' : LExprM T} {τ' : LMonoTy}
    {B : Nat → Prop} {Q : ∀ k, LExpr.HasTypeA Δ' (closeOp k x e') τ' → Prop} {k j : Nat}
    (ih : ∀ k, (∀ p ∈ e'.opAnnots, p.1.name = x → Δ'[k]? = some p.2) → B k →
      (∀ c ∈ e'.getConsts, ∀ p ∈ c.dataOps, p.1 ≠ x) → ∀ h', Q k h')
    (h : LExpr.HasTypeA Δ' e' τ')
    (hk : ∀ p ∈ e.opAnnots, p.1.name = x → Δ[k]? = some p.2) (hB : B j)
    (hc : ∀ c ∈ e.getConsts, ∀ p ∈ c.dataOps, p.1 ≠ x)
    (hshift : ∀ t, Δ[k]? = some t → Δ'[j]? = some t := by intro _ h; simpa using h)
    (ho : ∀ p ∈ e'.opAnnots, p ∈ e.opAnnots := by intro _ h; simp [h])
    (hcs : ∀ c ∈ e'.getConsts, c ∈ e.getConsts := by intro _ h; simp [h]) :
    Q j (closeOp_hasType h j fun p hp hx => hshift _ (hk p (ho p hp) hx)) :=
  ih j (fun p hp hx => hshift _ (hk p (ho p hp) hx)) hB (fun c hc' => hc c (hcs c hc')) _
/-- Closing the operator named `x` into bound variable `k` keeps a denotation, when `opB` reads
    `x` at the sort of `k` as the value of `k`, and reads every other name as `opA` does, and no
    constant names `x` among its data operators. -/
private theorem Denotes_closeOp {tc : TyConstrInterp} {opA opB : OpInterp tc}
    {fv : FreeVarVal T tc} {vt : TyVarVal} {x : String}
    (hag : ∀ y s, y ≠ x → opB y s = opA y s) :
    ∀ {Δ} {bv : BVarVal tc vt Δ} {e : LExprM T} {τ} {h : LExpr.HasTypeA Δ e τ} {v},
      Denotes tc opB fv vt bv e τ h v → ∀ k,
      (∀ p ∈ e.opAnnots, p.1.name = x → Δ[k]? = some p.2) →
      (∀ t (ht : Δ[k]? = some t), opB x (t.substTyVars vt) = bv.get k ht) →
      (∀ c ∈ e.getConsts, ∀ p ∈ c.dataOps, p.1 ≠ x) →
      ∀ h' : LExpr.HasTypeA Δ (closeOp k x e) τ,
        Denotes tc opA fv vt bv (closeOp k x e) τ h' v := by
  intro Δ bv e τ h v hd
  induction hd with
  | @const _ bv m c =>
    intro k _ _ hc _
    rw [denoteConst_congr_opInterp tc vt
      (fun p hp => hag p.1 p.2 (hc c (by simp) p hp))]
    exact .const bv
  | @op _ bv m o ty =>
    intro k hk hv _
    by_cases hx : o.name = x
    · have ht := hk (o, ty) (by simp) hx
      rw [show closeOp k x (.op m o (some ty)) = .bvar m k by simp [closeOp, hx], hx, hv ty ht]
      exact fun _ => .bvar bv
    · rw [show closeOp k x (.op m o (some ty)) = .op m o (some ty) by simp [closeOp, hx],
        hag o.name _ hx]
      exact fun _ => .op bv
  | read bv =>
    intro _ _ _ _ _; exact .read (hs := fun c hc => by simp at hc) bv fun c hc => by simp at hc
  | bvar bv => intro _ _ _ _ _; exact .bvar bv
  | @abs _ bv m name aty rty body h_body _ f _ ih =>
    intro k hk hv hc _
    exact .abs (h_body := closeOp_hasType h_body (k + 1) fun p hp hx => by
        simpa using hk p (by simpa using hp) hx) bv fun y =>
      closeOp_ih (j := k + 1) (ih y) h_body hk (fun t ht => hv t (by simpa using ht)) hc
  | @app _ bv m fn arg aty τ h_fn h_arg _ _ _ _ _ ih₁ ih₂ =>
    intro k hk hv hc _
    exact .app bv (closeOp_ih ih₁ h_fn hk hv hc) (closeOp_ih ih₂ h_arg hk hv hc)
  | @ite_true _ bv m c t e τ h_c h_t _ _ _ _ ih₁ ih₂ =>
    intro k hk hv hc _
    exact .ite_true bv (closeOp_ih ih₁ h_c hk hv hc) (closeOp_ih ih₂ h_t hk hv hc)
  | @ite_false _ bv m c t e τ h_c h_e _ _ _ _ ih₁ ih₂ =>
    intro k hk hv hc _
    exact .ite_false bv (closeOp_ih ih₁ h_c hk hv hc) (closeOp_ih ih₂ h_e hk hv hc)
  | @eq_true _ bv m e1 e2 τ' h1 h2 _ _ _ _ ih₁ ih₂ =>
    intro k hk hv hc _
    exact .eq_true bv (closeOp_ih ih₁ h1 hk hv hc) (closeOp_ih ih₂ h2 hk hv hc)
  | @eq_false _ bv m e1 e2 τ' h1 h2 _ _ _ _ _ hne ih₁ ih₂ =>
    intro k hk hv hc _
    exact .eq_false bv (closeOp_ih ih₁ h1 hk hv hc) (closeOp_ih ih₂ h2 hk hv hc) hne
  | @quant_all_true _ bv m name qty tr body h_body _ _ ih =>
    intro k hk hv hc _
    exact .quant_all_true (h_body := closeOp_hasType h_body (k + 1) fun p hp hx => by
        simpa using hk p (by simp [hp]) hx) bv fun y =>
      closeOp_ih (j := k + 1) (ih y) h_body hk (fun t ht => hv t (by simpa using ht)) hc
  | @quant_all_false _ bv m name qty tr body h_body _ w _ ih =>
    intro k hk hv hc _
    exact .quant_all_false bv w (closeOp_ih (j := k + 1) ih h_body hk
      (fun t ht => hv t (by simpa using ht)) hc)
  | @quant_exist_true _ bv m name qty tr body h_body _ w _ ih =>
    intro k hk hv hc _
    exact .quant_exist_true bv w (closeOp_ih (j := k + 1) ih h_body hk
      (fun t ht => hv t (by simpa using ht)) hc)
  | @quant_exist_false _ bv m name qty tr body h_body _ _ ih =>
    intro k hk hv hc _
    exact .quant_exist_false (h_body := closeOp_hasType h_body (k + 1) fun p hp hx => by
        simpa using hk p (by simp [hp]) hx) bv fun y =>
      closeOp_ih (j := k + 1) (ih y) h_body hk (fun t ht => hv t (by simpa using ht)) hc

/-- Closing an operator only removes operators: every operator annotation of the result is one
    of `e`. -/
private theorem opAnnots_closeOp {x : String} {p} :
    ∀ {e : LExprM T} {k : Nat}, p ∈ (closeOp k x e).opAnnots → p ∈ e.opAnnots := by
  intro e
  induction e with
  | op _ o ty => intro k h; simp only [closeOp] at h; split at h <;> simp_all
  | const | bvar | read => intro k h; exact h
  | _ => intro k h; simp only [closeOp, LExpr.opAnnots, List.mem_append] at h ⊢; grind

/-- Closing an operator keeps the constants. -/
private theorem getConsts_closeOp {k : Nat} {x : String} :
    ∀ e : LExprM T, (closeOp k x e).getConsts = e.getConsts
  | .op _ o ty => by simp only [closeOp]; split <;> simp
  | .abs _ _ _ e => by simp [closeOp, getConsts_closeOp e]
  | .quant _ _ _ _ tr e => by
    simp [closeOp, getConsts_closeOp tr, getConsts_closeOp e]
  | .app _ a b => by simp [closeOp, getConsts_closeOp a, getConsts_closeOp b]
  | .ite _ c t e => by
    simp [closeOp, getConsts_closeOp c, getConsts_closeOp t, getConsts_closeOp e]
  | .eq _ a b => by simp [closeOp, getConsts_closeOp a, getConsts_closeOp b]
  | .const .. | .bvar .. | .read .. => rfl

/-- The interpretation that reads the operator named `ns[i]`, at the sort of bound variable
    `k + i`, as the value `bv` gives that variable (the first such `i`), and every other name and
    sort as `op` does. -/
private def extOps {tc : TyConstrInterp} (op : OpInterp tc) {vt : TyVarVal} {Δ : List LMonoTy}
    (bv : BVarVal tc vt Δ) : Nat → List String → OpInterp tc
  | _, [] => op
  | k, n :: ns => fun y s =>
    match hk : Δ[k]? with
    | some t =>
      if h : y = n ∧ s = t.substTyVars vt then
        cast (congrArg (SortDenote tc) h.2.symm) (bv.get k hk)
      else extOps op bv (k + 1) ns y s
    | none => extOps op bv (k + 1) ns y s

/-- Closing the operators named `ns` into the bound variables from `k` on keeps the denotation
    of `e` read in `extOps`, when each operator so named carries the type of its variable and no
    constant names one of `ns` among its data operators. -/
private theorem denote_closeOps {tc : TyConstrInterp} {op : OpInterp tc} {fv : FreeVarVal T tc}
    {vt : TyVarVal} {Δ : List LMonoTy} (bv : BVarVal tc vt Δ) (ns : List String) :
    ∀ (k : Nat) {E : LExprM T} {τ} (h : LExpr.HasTypeA Δ E τ),
      (∀ p ∈ E.opAnnots, ∀ i, ns[i]? = some p.1.name → Δ[k + i]? = some p.2) →
      (∀ c ∈ E.getConsts, ∀ p ∈ c.dataOps, p.1 ∉ ns) →
      ∀ h' : LExpr.HasTypeA Δ (closeOps k ns E) τ,
        LExpr.denote tc op fv vt bv (closeOps k ns E) τ h' =
          LExpr.denote tc (extOps op bv k ns) fv vt bv E τ h := by
  induction ns with
  | nil => intro _ _ _ _ _ _ _; rfl
  | cons x xs ih =>
    intro k E τ h hk hc h'
    have hx : ∀ p ∈ E.opAnnots, p.1.name = x → Δ[k]? = some p.2 :=
      fun p hp hx => by simpa using hk p hp 0 (by simp [hx])
    have hE := closeOp_hasType h k hx
    refine (ih (k + 1) hE (fun p hp i hi => by
        simpa [Nat.add_right_comm k 1 i, Nat.add_assoc] using hk p (opAnnots_closeOp hp) (i + 1)
          (by simpa using hi))
      (fun c hc' p hp hm => hc c (by rwa [getConsts_closeOp] at hc') p hp (by simp [hm]))
      h').trans ?_
    refine (Denotes_denote (Denotes_closeOp (opA := extOps op bv (k + 1) xs) ?_
      (denote_Denotes tc _ fv vt bv E τ h) k hx ?_
      (fun c hc' p hp hm => hc c hc' p hp (by simp [hm])) hE)).symm
    · intro y s hy
      simp only [extOps]
      split <;> simp [hy]
    · intro t ht
      simp only [extOps]
      split
      · rename_i t' hk'
        obtain rfl : t' = t := Option.some.inj (hk'.symm.trans ht)
        simp
      · simp_all

/-! ## Opening the quantified variables -/

/-- Substitutions of operators for two different bound variables commute. -/
private theorem substK_op_comm (a b : Identifier T.IDMeta) (ta tb : LMonoTy) :
    ∀ (e : LExprM T) {i j : Nat}, i ≠ j →
      LExpr.substK i (fun m => .op m a (some ta)) (LExpr.substK j (fun m => .op m b (some tb)) e) =
        LExpr.substK j (fun m => .op m b (some tb))
          (LExpr.substK i (fun m => .op m a (some ta)) e) := by
  intro e
  induction e with
  | bvar m n =>
    intro i j hij
    by_cases hi : n = i <;> by_cases hj : n = j <;> simp_all
  | _ => intro i j hij; simp_all

/-- A substitution for bound variable `k` passes through opening the variables from `k' > k`. -/
private theorem openOps_substK (base : Identifier T.IDMeta) (x : String) (t : LMonoTy) :
    ∀ (ps : List (String × LMonoTy)) {k k' : Nat} (e : LExprM T), k < k' →
      openOps base k' ps (LExpr.substK k (fun m => .op m { base with name := x } (some t)) e) =
        LExpr.substK k (fun m => .op m { base with name := x } (some t)) (openOps base k' ps e)
  | [], _, _, _, _ => rfl
  | (y, u) :: ps, k, k', e, hk => by
    simp only [openOps]
    rw [substK_op_comm _ _ _ _ e (Nat.ne_of_gt hk), openOps_substK base x t ps _ (by omega)]

/-- Opening substitutes for the first variable last. -/
private theorem openOps_cons (base : Identifier T.IDMeta) (x : String) (t : LMonoTy)
    (ps : List (String × LMonoTy)) (k : Nat) (e : LExprM T) :
    openOps base k ((x, t) :: ps) e =
      LExpr.substK k (fun m => .op m { base with name := x } (some t))
        (openOps base (k + 1) ps e) :=
  openOps_substK base x t ps e (Nat.lt_succ_self k)

/-- Opening the bound variables from `|Γ|` on at the types `ps` gives the type `e` has with
    those types after `Γ`. -/
private theorem typeCheck_openOps (base : Identifier T.IDMeta) :
    ∀ (ps : List (String × LMonoTy)) (Γ : List LMonoTy) (e : LExprM T),
      LExpr.typeCheck Γ (openOps base Γ.length ps e) = LExpr.typeCheck (Γ ++ ps.map Prod.snd) e
  | [], Γ, e => by simp [openOps]
  | (x, t) :: ps, Γ, e => by
    rw [openOps_cons, substK_typeCheck (fun _ => .op)]
    have hΓ := typeCheck_openOps base ps (Γ ++ [t]) e
    simp only [List.length_append, List.length_singleton] at hΓ
    simp [hΓ]

/-- Closing the operator a substitution for bound variable `k` introduced gives back `e`, when
    `e` has no operator of that name. -/
private theorem closeOp_substK {x : String} {base : Identifier T.IDMeta} {t : LMonoTy} :
    ∀ (e : LExprM T) {k : Nat}, x ∉ e.getOps.map (·.name) →
      closeOp k x (LExpr.substK k (fun m => .op m { base with name := x } (some t)) e) = e := by
  intro e
  induction e with
  | bvar m n => intro k _; by_cases h : n = k <;> simp_all [closeOp]
  | op m o ty =>
    intro k h
    have ho : o.name ≠ x := fun e => h (by simp [e])
    simp [closeOp, ho]
  | _ => intro k h; simp_all [closeOp]

/-- An operator of `e` opened at `ps` is one of `e` or a renamed `base` named in `ps`. -/
private theorem getOps_openOps (base : Identifier T.IDMeta) :
    ∀ (ps : List (String × LMonoTy)) {k : Nat} {e : LExprM T} {o},
      o ∈ (openOps base k ps e).getOps → o ∈ e.getOps ∨ ∃ p ∈ ps, o = { base with name := p.1 }
  | [], _, _, _, h => .inl h
  | (x, t) :: ps, k, e, o, h => by
    have hsub : ∀ (e : LExprM T) {k}, o ∈ (LExpr.substK k
        (fun m => .op m { base with name := x } (some t)) e).getOps →
        o ∈ e.getOps ∨ o = { base with name := x } := by
      intro e
      induction e with
      | bvar m n => intro k h; simp only [LExpr.substK] at h; split at h <;> simp_all
      | _ => intro k h; simp only [LExpr.substK, LExpr.getOps, List.mem_append] at h ⊢; grind
    rcases getOps_openOps base ps h with h | ⟨p, hp, rfl⟩
    · rcases hsub e h with h | rfl
      · exact .inl h
      · exact .inr ⟨(x, t), by simp⟩
    · exact .inr ⟨p, by simp [hp]⟩

/-- Closing the operators opening introduced gives back `e`, when their names are distinct and
    not operators of `e`. -/
private theorem closeOps_openOps (base : Identifier T.IDMeta) :
    ∀ (ps : List (String × LMonoTy)) {k : Nat} (e : LExprM T), (ps.map Prod.fst).Nodup →
      (∀ o ∈ e.getOps, o.name ∉ ps.map Prod.fst) →
      closeOps k (ps.map Prod.fst) (openOps base k ps e) = e
  | [], _, _, _, _ => rfl
  | (x, t) :: ps, k, e, hnd, he => by
    rw [List.map_cons, openOps_cons]
    refine (congrArg (closeOps (k + 1) _) (closeOp_substK _ ?_)).trans
      (closeOps_openOps base ps e (List.nodup_cons.1 hnd).2
        fun o ho hm => he o ho (by simp [hm]))
    intro hx
    obtain ⟨o, ho, hox⟩ := List.mem_map.1 hx
    rcases getOps_openOps base ps ho with h | ⟨p, hp, rfl⟩
    · exact he o h (by simp [hox])
    · exact (List.nodup_cons.1 hnd).1 (List.mem_map.2 ⟨p, hp, by simpa using hox⟩)

/-! ## Evaluation keeps the annotations of the fresh operators -/

/-- The arguments of a call satisfy every property of expressions that holds of the call and
    passes from an application to its function and its argument. -/
private theorem callOfLFunc_args_of {P : LExprM T → Prop}
    (happ : ∀ {m f a}, P (.app m f a) → P f ∧ P a) {F : Factory T}
    {e callee : LExprM T} {args : List (LExprM T)} {fn : LFunc T}
    (hc : F.callOfLFunc e = some (callee, args, fn)) (he : P e) : ∀ a ∈ args, P a := by
  suffices h : ∀ (e : LExprM T) acc, P e → (∀ a ∈ acc, P a) →
      ∀ a ∈ (getLFuncCall.go e acc).2, P a by
    have hg := callOfLFunc_getLFuncCall hc
    unfold getLFuncCall at hg
    simpa [hg] using h e [] he (by simp)
  intro e acc
  fun_induction getLFuncCall.go e acc with
  | case1 _ _ _ _ _ _ ih =>
    intro he hacc
    refine ih (happ (happ he).1).1 fun a ha => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons] at ha
    rcases ha with rfl | rfl | ha
    · exact (happ (happ he).1).2
    · exact (happ he).2
    · exact hacc a ha
  | case2 =>
    intro he hacc a ha
    simp only [List.cons_append, List.nil_append, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact (happ he).2
    · exact hacc a ha
  | case3 => intro _ hacc; exact hacc

/-- `opAnnots` collects the leaves of an expression. -/
private theorem collectsLeaves_opAnnots : LExpr.CollectsLeaves (LExpr.opAnnots (T := T.mono)) :=
  ⟨fun _ _ => by simp, fun _ _ _ _ => by simp, fun _ _ _ _ _ _ => by simp, fun _ _ _ => by simp,
    fun _ _ _ _ => by simp, fun _ _ _ => by simp,
    fun _ e => by cases e <;> simp [LExpr.replaceMetadata1]⟩

/-- Lifting bound variables keeps the operator annotations. -/
private theorem opAnnots_liftBVars (d : Nat) :
    ∀ (e : LExprM T) (c : Nat), (LExpr.liftBVars d e c).opAnnots = e.opAnnots := by
  intro e
  induction e <;> intro c <;> simp only [LExpr.liftBVars] <;> (try split) <;> simp_all

/-- Every operator annotation of a substitution for free variables satisfies `P` when those of
    the body and of the substituted expressions do. -/
private theorem opAnnots_substFvarsLifting [DecidableEq T.IDMeta]
    {P : Identifier T.IDMeta × LMonoTy → Prop} {sm : Map T.Identifier (LExprM T)}
    (hsm : ∀ x r, sm.find? x = some r → ∀ p ∈ r.opAnnots, P p) {e : LExprM T}
    (he : ∀ p ∈ e.opAnnots, P p) : ∀ p ∈ (LExpr.substFvarsLifting e sm).opAnnots, P p := by
  unfold LExpr.substFvarsLifting
  split
  · exact he
  · suffices h : ∀ (e : LExprM T) d, (∀ p ∈ e.opAnnots, P p) →
        ∀ p ∈ (LExpr.substFvarsLifting.go sm e d).opAnnots, P p from h e 0 he
    intro e
    induction e with
    | const | op | bvar => intro d h; simpa only [LExpr.substFvarsLifting.go] using h
    | read m x ty =>
      intro d h
      simp only [LExpr.substFvarsLifting.go, LocShape.toVar?_identifier]
      split
      · rename_i r hr
        rw [collectsLeaves_opAnnots.replaceMetadata1, opAnnots_liftBVars]
        exact hsm x r hr
      · exact h
    | _ =>
      intro d h
      simp only [LExpr.substFvarsLifting.go, LExpr.opAnnots, List.mem_append] at h ⊢
      grind

/-- Substituting from the empty environment changes nothing. -/
private theorem substFvarsFromEnv_none :
    ∀ e : LExprM T, LExpr.substFvarsFromEnv (fun _ => none : Env T) e = e := by
  intro e
  induction e <;> simp_all

/-- Renaming operators maps their annotations. -/
private theorem opAnnots_renameOps [Inhabited T.IDMeta]
    (g : Identifier T.IDMeta → Option LMonoTy → Identifier T.IDMeta) :
    ∀ e : LExprM T,
      (e.renameOps g).opAnnots = e.opAnnots.map fun p => (g p.1 (some p.2), p.2) := by
  intro e
  induction e with
  | op m o ty => cases ty <;> simp [LExpr.renameOps]
  | _ => simp_all [LExpr.renameOps]

/-- Renaming operators leaves an expression unchanged when the renaming keeps every operator
    whose annotation satisfies `G`, every unannotated operator and every operator named as
    `keep` admits, every annotation of the expression satisfies `G`, and `keep` admits the
    operator of each datatype value in its constants. -/
private theorem renameOps_eq_self_of_annots [Inhabited T.IDMeta]
    {g : Identifier T.IDMeta → Option LMonoTy → Identifier T.IDMeta} {keep : String → Prop}
    {G : Identifier T.IDMeta × LMonoTy → Prop} (hg : ∀ o ty, keep o.name → g o ty = o)
    (hG : ∀ o t, G (o, t) → g o (some t) = o) (hn : ∀ o, g o none = o) :
    ∀ e : LExprM T, (∀ p ∈ e.opAnnots, G p) →
      (∀ c ∈ e.getConsts, ∀ n ∈ c.dataOps, keep n.1) → e.renameOps g = e := by
  intro e
  induction e with
  | const m c =>
    intro _ hc
    simp only [LExpr.renameOps, LConst.renameData_eq_self _ c fun n hn =>
      dataRen_of_keep hg (hc c (by simp) n hn) n.2]
  | op m o ty =>
    intro ho _
    cases ty with
    | none => simp [LExpr.renameOps, hn]
    | some t => simp [LExpr.renameOps, hG o t (ho (o, t) (by simp))]
  | bvar | read => intros; rfl
  | abs _ _ _ _ ih =>
    intro ho hc; simp only [LExpr.renameOps, ih (by simpa using ho) (by simpa using hc)]
  | quant _ _ _ _ _ _ ih₁ ih₂ | app _ _ _ ih₁ ih₂ | eq _ _ _ ih₁ ih₂ =>
    intro ho hc
    simp only [LExpr.opAnnots, LExpr.getConsts, List.mem_append, or_imp, forall_and] at ho hc
    simp only [LExpr.renameOps, ih₁ ho.1 hc.1, ih₂ ho.2 hc.2]
  | ite _ _ _ _ ih₁ ih₂ ih₃ =>
    intro ho hc
    simp only [LExpr.opAnnots, LExpr.getConsts, List.mem_append, or_imp, forall_and] at ho hc
    simp only [LExpr.renameOps, ih₁ ho.1.1 hc.1.1, ih₂ ho.1.2 hc.1.2, ih₃ ho.2 hc.2]

/-- The datatype values in the constants of an expression whose operators are consistent with
    `F` name functions of `F`, so none is named in a list of names outside `F`. -/
private theorem OpsConsistent.dataOps_not_mem [DecidableEq T.IDMeta] {F : Factory T}
    {fresh : List String} (hFn : ∀ n : String, n ∈ F → n ∉ fresh) {e : LExprM T}
    (he : OpsConsistent F e) : ∀ c ∈ e.getConsts, ∀ n ∈ c.dataOps, n.1 ∉ fresh := by
  intro c hc n hn
  obtain ⟨as, s, hgc⟩ := LConst.isGroundConstr_of_mem_dataOps c (he.ctorsIn c hc) n hn
  obtain ⟨f, hf, -⟩ := FactoryG.exists_of_isGroundConstr hgc
  exact hFn _ (FactoryG.getElem?_some_implies_mem hf)

/-- A reduction step in the empty environment keeps a property `G` of every operator
    annotation, when `G` holds of every annotation of an operator not named in `fresh`, no
    function of the factory, no constructor and no operator of a function body is named in
    `fresh`, and the concrete evaluators commute with renaming operators. Operators named in
    `fresh` reach the result only through the arguments of calls: a concrete evaluator that
    built one with another annotation would build a different result on arguments renamed to
    keep it, so it does not. -/
private theorem Step.opAnnots_good [DecidableEq T.IDMeta] [Inhabited T.IDMeta]
    {F : Factory T} {fresh : List String} {G : Identifier T.IDMeta × LMonoTy → Prop}
    (hG : ∀ p, p.1.name ∉ fresh → G p) (hFn : ∀ n : String, n ∈ F → n ∉ fresh)
    (hBody : ∀ f ∈ F.toArray, ∀ b, f.body = some b → ∀ o ∈ b.getOps, o.name ∉ fresh)
    (hRen : F.ConcreteEvalRenamesOps) (hBO : FactoryG.BodyOpsConsistentOn F)
    (hEO : FactoryG.EvalOpsConsistentOn F) {e e' : LExprM T}
    (hs : Step F (fun _ => none) e e') (hOps : OpsConsistent F e)
    (he : ∀ p ∈ e.opAnnots, G p) : ∀ p ∈ e'.opAnnots, G p := by
  have hsub : ∀ {m f a}, (∀ p ∈ (LExpr.app m f a : LExprM T).opAnnots, G p) →
      (∀ p ∈ f.opAnnots, G p) ∧ ∀ p ∈ a.opAnnots, G p := fun h =>
    ⟨fun p hp => h p (by simp [hp]), fun p hp => h p (by simp [hp])⟩
  induction hs with
  | expand_fvar _ _ hx => cases hx
  | beta e1 e2 eres h =>
    subst h
    exact collectsLeaves_opAnnots.betaReduceK_forall (e := e1) (fun _ => (hsub he).2)
      (fun p hp => (hsub he).1 p (by simpa using hp)) 0
  | reduce_2 _ _ _ _ ih =>
    simp only [OpsConsistent, LExpr.opAnnots, List.mem_append] at hOps he ⊢
    exact fun p hp => hp.elim (fun h => he p (.inl h))
      (ih hOps.2 (fun q hq => he q (.inr hq)) p)
  | reduce_1 _ _ _ _ ih =>
    simp only [OpsConsistent, LExpr.opAnnots, List.mem_append] at hOps he ⊢
    exact fun p hp => hp.elim (ih hOps.1 (fun q hq => he q (.inl hq)) p) (fun h => he p (.inr h))
  | ite_reduce_then | ite_reduce_else =>
    exact fun p hp => he p (by simp [hp])
  | ite_reduce_cond _ _ _ _ _ ih | ite_reduce_then_branch _ _ _ _ _ ih
  | ite_reduce_else_branch _ _ _ _ _ ih =>
    simp only [OpsConsistent, LExpr.opAnnots, List.mem_append] at hOps he ⊢
    grind
  | eq_reduce_true | eq_reduce_false => simp
  | eq_reduce_lhs _ _ _ _ ih | eq_reduce_rhs _ _ _ _ ih =>
    simp only [OpsConsistent, LExpr.opAnnots, List.mem_append] at hOps he ⊢
    grind
  | expand_fn e callee body nb args fn ts hc hb _ hnb =>
    subst hnb
    have hmem := callOfLFunc_func_mem F e callee args fn false hc
    have hargs := callOfLFunc_args_of (P := fun x => ∀ p ∈ x.opAnnots, G p) hsub hc he
    exact opAnnots_substFvarsLifting (fun _ r hr => hargs r (Map.find?_zip_mem _ _ _ r hr))
      fun p hp => hG p (hBody fn hmem body hb p.1
        (by rw [← LExpr.getOps_applyTypeSubst ts]; exact LExpr.mem_getOps_of_opAnnots hp))
  | eval_fn e callee e' args fn ceval hc hce hres =>
    classical
    have hmem := callOfLFunc_func_mem F e callee args fn false hc
    have hOps' : OpsConsistent F e' := Step.OpsConsistent_preservedOn (env := fun _ => none)
      (.eval_fn e callee e' args fn ceval hc hce hres) hOps (fun _ _ h => by simp at h) hBO hEO
    have hdata := fun x hx => OpsConsistent.dataOps_not_mem (fresh := fresh) hFn (e := x) hx
    let z := Strata.Name.freshName (Std.HashSet.ofList fresh) "x"
    have hz : z ∉ fresh := fun h =>
      Strata.Name.freshName_not_mem _ _ (Std.HashSet.mem_ofList.2 (List.contains_iff_mem.2 h))
    let g : Identifier T.IDMeta → Option LMonoTy → Identifier T.IDMeta := fun o ty =>
      match ty with
      | some t => if G (o, t) then o else { o with name := z }
      | none => o
    have hg : ∀ o ty, o.name ∉ fresh → g o ty = o := by
      intro o ty ho
      cases ty <;> simp [g, hG (o, _) ho]
    have hargs : args.map (LExpr.renameOps g) = args :=
      (List.map_congr_left (g := id) fun a ha =>
        renameOps_eq_self_of_annots (keep := (· ∉ fresh)) hg (fun o t h => by simp [g, h])
          (fun _ => rfl) a
          (callOfLFunc_args_of (P := fun x => ∀ p ∈ x.opAnnots, G p) hsub hc he a ha)
          (hdata a (OpsConsistent_callOfLFunc_args hOps hc a ha))).trans (List.map_id args)
    have hR := hRen fn hmem (· ∉ fresh)
      (fun c hc => hFn _ ((FactoryG.mem_iff_mem_names F _).2 (Array.mem_map_of_mem hc))) ceval hce
      g hg _ _ args e' (fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hdata x hOps'
        · exact hdata x (OpsConsistent_callOfLFunc_args hOps hc x hx)) hres.symm
    rw [hargs, ← hres] at hR
    have hmap := opAnnots_renameOps g e'
    rw [← Option.some.inj hR] at hmap
    have hfix : ∀ L : List (Identifier T.IDMeta × LMonoTy),
        L = L.map (fun p => (g p.1 (some p.2), p.2)) → ∀ q ∈ L, g q.1 (some q.2) = q.1 := by
      intro L
      induction L with
      | nil => simp
      | cons a l ih =>
        intro h
        simp only [List.map_cons, List.cons.injEq] at h
        simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨congrArg Prod.fst h.1.symm, ih h.2⟩
    intro ⟨o, t⟩ hp
    refine Classical.byContradiction fun hbad => ?_
    have hon : o.name ∈ fresh := Classical.byContradiction fun h => hbad (hG (o, t) h)
    have hq := congrArg Identifier.name (hfix _ hmap (o, t) hp)
    simp only [g, hbad, ite_false] at hq
    exact hz (hq ▸ hon)
  | abs_subst_fvars | quant_subst_fvars_body | quant_subst_fvars_trigger =>
    simpa only [substFvarsFromEnv_none, LExpr.opAnnots] using he

/-- A sequence of reduction steps in the empty environment keeps a property `G` of every
    operator annotation, under the conditions of `Step.opAnnots_good`: `G` holds of every
    annotation of an operator not named in `fresh`, no function of the factory and no operator
    of a function body is named in `fresh`, and the concrete evaluators commute with renaming
    operators. -/
private theorem StepStar.opAnnots_good [DecidableEq T.IDMeta] [Inhabited T.IDMeta]
    {F : Factory T} {fresh : List String} {G : Identifier T.IDMeta × LMonoTy → Prop}
    (hG : ∀ p, p.1.name ∉ fresh → G p) (hFn : ∀ n : String, n ∈ F → n ∉ fresh)
    (hBody : ∀ f ∈ F.toArray, ∀ b, f.body = some b → ∀ o ∈ b.getOps, o.name ∉ fresh)
    (hRen : F.ConcreteEvalRenamesOps) (hBO : FactoryG.BodyOpsConsistentOn F)
    (hEO : FactoryG.EvalOpsConsistentOn F) {e e' : LExprM T}
    (hs : StepStar F (fun _ => none) e e') (hOps : OpsConsistent F e)
    (he : ∀ p ∈ e.opAnnots, G p) : ∀ p ∈ e'.opAnnots, G p := by
  induction hs with
  | refl => exact he
  | step _ _ _ h _ ih =>
    exact ih (Step.OpsConsistent_preservedOn h hOps (fun _ _ h => by simp at h) hBO hEO)
      (Step.opAnnots_good hG hFn hBody hRen hBO hEO h hOps he)

/-! ## The model of the opened left-hand side -/

/-- A property of expressions closed under application holds of an application chain whose
    head and arguments have it. -/
private theorem foldlIdxVal_app {α : Type} {P : LExprM T → Prop} (m : T.Metadata)
    (happ : ∀ f a, P f → P a → P (.app m f a)) (g : Nat → LExprM T) (l : List α)
    (e : LExprM T) (he : P e) (hg : ∀ i < l.length, P (g i)) :
    P (l.foldlIdxVal (fun acc i _ => .app m acc (g i)) e) := by
  suffices h : ∀ (l : List α) k e, P e → (∀ i < l.length, P (g (k + i))) →
      P (((List.range' k l.length).zip l).foldl (fun acc q => .app m acc (g q.1)) e) by
    simpa only [List.foldlIdxVal, List.range_eq_range'] using h l 0 e he (by simpa using hg)
  intro l
  induction l with
  | nil => intro _ _ he _; exact he
  | cons x xs ih =>
    intro k e he hg
    exact ih (k + 1) _ (happ _ _ he (by simpa using hg 0 (by simp)))
      fun i hi => by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hg (i + 1) (by simp; omega)

/-- An operator annotation of `e` opened at `ps` is one of `e` or that of a renamed `base`
    named and annotated as in `ps`. -/
private theorem opAnnots_openOps (base : Identifier T.IDMeta) :
    ∀ (ps : List (String × LMonoTy)) {k : Nat} {e : LExprM T} {p},
      p ∈ (openOps base k ps e).opAnnots →
        p ∈ e.opAnnots ∨ ∃ q ∈ ps, p = ({ base with name := q.1 }, q.2)
  | [], _, _, _, h => .inl h
  | (x, t) :: ps, k, e, p, h => by
    have hsub : ∀ (e : LExprM T) {k}, p ∈ (LExpr.substK k
        (fun m => .op m { base with name := x } (some t)) e).opAnnots →
        p ∈ e.opAnnots ∨ p = ({ base with name := x }, t) := by
      intro e
      induction e with
      | bvar m n =>
        intro k h; simp only [LExpr.substK] at h; split at h <;> simp_all
      | _ => intro k h; simp only [LExpr.substK, LExpr.opAnnots, List.mem_append] at h ⊢; grind
    rcases opAnnots_openOps base ps h with h | ⟨q, hq, rfl⟩
    · rcases hsub e h with h | rfl
      · exact .inl h
      · exact .inr ⟨(x, t), by simp⟩
    · exact .inr ⟨q, by simp [hq]⟩

/-- A property every substitution of an operator for a bound variable keeps is kept by
    opening. -/
private theorem openOps_of {P : LExprM T → Prop} (base : Identifier T.IDMeta) :
    ∀ (ps : List (String × LMonoTy)),
      (∀ k, ∀ q ∈ ps, ∀ e, P e →
        P (LExpr.substK k (fun m => .op m { base with name := q.1 } (some q.2)) e)) →
      ∀ (k : Nat) (e : LExprM T), P e → P (openOps base k ps e)
  | [], _, _, _, h => h
  | (x, t) :: ps, hP, k, e, h =>
    openOps_of base ps (fun k q hq => hP k q (List.mem_cons_of_mem _ hq)) (k + 1) _
      (hP k (x, t) (by simp) e h)

/-- `extOps` reads a name outside `ns` as `op` does. -/
private theorem extOps_of_not_mem {tc : TyConstrInterp} {op : OpInterp tc} {vt : TyVarVal}
    {Δ : List LMonoTy} (bv : BVarVal tc vt Δ) {y : String} :
    ∀ (ns : List String) (k : Nat), y ∉ ns → extOps op bv k ns y = op y
  | [], _, _ => rfl
  | n :: ns, k, hy => by
    funext s
    have hyn : y ≠ n := fun h => hy (h ▸ List.mem_cons_self ..)
    have ih := congrFun (extOps_of_not_mem (op := op) bv ns (k + 1)
      fun h => hy (List.mem_cons_of_mem _ h)) s
    simp only [extOps]
    split <;> simp [hyn, ih]

/-- The datatype properties of an interpretation depend only on how it reads the functions of
    the factory. -/
private theorem ConstrInterpConsistent.of_agree {tc : TyConstrInterp} {op op' : OpInterp tc}
    {F : Factory T} (hag : ∀ f ∈ F.toArray, op' f.name.name = op f.name.name)
    (h : ConstrInterpConsistent tc op F) : ConstrInterpConsistent tc op' F where
  constr_disjoint f1 f2 h1 h2 := by rw [hag f1 h1, hag f2 h2]; exact h.constr_disjoint f1 f2 h1 h2
  constr_injective f hf := by rw [hag f hf]; exact h.constr_injective f hf
  constr_induction P hP := by
    have hc : ∀ f ∈ F.toArray, ∀ vt args,
        constrApp tc op' f vt args = constrApp tc op f vt args := by
      intro f hf vt args
      simp only [constrApp, hag f hf]
    exact h.constr_induction P fun f hf hcon vt args ha => hc f hf vt args ▸ hP f hf hcon vt args ha

/-- Replacing metadata keeps the operator annotations. -/
private theorem opAnnots_replaceMetadata {N : Type} (f : T.Metadata → N) :
    ∀ e : LExprM T, (LExpr.replaceMetadata e f).opAnnots = e.opAnnots := by
  intro e
  induction e <;> simp_all [LExpr.replaceMetadata]

/-- The empty environment meets the conditions of `Env.StepWF`, with the empty type map. -/
private def emptyEnvWF [DecidableEq T.IDMeta] (F : Factory T) : Env.StepWF F (fun _ => none) where
  typed := ⟨[], (fun _ _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  lc _ _ h := by cases h
  ops _ _ h := by cases h
  annot _ _ h := by cases h

/-! ## The equation of an axiom holds -/

/-- **Opening, evaluating and closing keeps the denotation.** Let `lhs` be well typed in the
    context `Δ` of the quantified variables, consistent with `F`, with every free variable
    annotated, and with no operator named in `names`: distinct names, one for each variable,
    naming no function of `F` and no operator of a function body. Opening each variable of
    `lhs` to the operator named after it, evaluating with `LExpr.eval` in the empty
    environment and closing the result gives an expression with the denotation of `lhs`, in
    every interpretation whose consistency with `F` survives reinterpreting the names outside
    `F`. -/
private theorem denote_closeOps_eval [DecidableEq T.Metadata] [DecidableEq T.IDMeta]
    [Inhabited T.IDMeta] [Std.ToFormat T.Metadata] [Std.ToFormat T.IDMeta]
    [Traceable LExpr.EvalProvenance T.Metadata]
    {F : Factory T} {tc : TyConstrInterp} {op : OpInterp tc} {fv : FreeVarVal T tc}
    {vt : TyVarVal} (hWF : FactoryG.EvalSoundWF F) (hRen : F.ConcreteEvalRenamesOps)
    (hInterp : ∀ op' : OpInterp tc, (∀ f ∈ F.toArray, op' f.name.name = op f.name.name) →
      FactoryG.InterpConsistent tc op' F)
    (hConstr : ConstrInterpConsistent tc op F)
    {names : List String} (hnd : names.Nodup) (hFn : ∀ n : String, n ∈ F → n ∉ names)
    (hBody : ∀ f ∈ F.toArray, ∀ b, f.body = some b → ∀ o ∈ b.getOps, o.name ∉ names)
    {Δ : List LMonoTy} (hlen : names.length = Δ.length) (bv : BVarVal tc vt Δ)
    (base : Identifier T.IDMeta) (n : Nat) {lhs : LExprM T} {τ : LMonoTy}
    (hlhs : LExpr.HasTypeA Δ lhs τ) (hOps : OpsConsistent F lhs)
    (hAnn : fvars_annotated_by [] lhs) (hNames : ∀ o ∈ lhs.getOps, o.name ∉ names)
    (hrhs : LExpr.HasTypeA Δ (closeOps 0 names
      (LExpr.eval n F (fun _ => none : Env T) (openOps base 0 (names.zip Δ) lhs)).fst) τ) :
    LExpr.denote tc op fv vt bv lhs τ hlhs =
      LExpr.denote tc op fv vt bv (closeOps 0 names
        (LExpr.eval n F (fun _ => none : Env T) (openOps base 0 (names.zip Δ) lhs)).fst) τ
        hrhs := by
  have hfst : (names.zip Δ).map Prod.fst = names := List.map_fst_zip (by omega)
  have hsnd : (names.zip Δ).map Prod.snd = Δ := List.map_snd_zip (by omega)
  generalize hps : names.zip Δ = ps at hfst hsnd hrhs ⊢
  generalize hlo : openOps base 0 ps lhs = lo at hrhs ⊢
  have hWF' : FactoryG.EvalSoundWFS F := hWF
  obtain ⟨tf, htf⟩ := hWF'.wf
  have hstep := hWF'.step (emptyEnvWF F).typed.tyMap
  have hFnone : ∀ q ∈ ps, F[q.1]? = none := fun q hq => FactoryG.getElem?_eq_none_of_not_mem
    fun h => hFn _ h (hfst ▸ List.mem_map_of_mem hq)
  -- `G`: an operator named after a variable carries the type of that variable
  let G : Identifier T.IDMeta × LMonoTy → Prop := fun p =>
    ∀ i : Nat, names[i]? = some p.1.name → Δ[i]? = some p.2
  have hG : ∀ p, p.1.name ∉ names → G p := fun p hp i hi => absurd (List.mem_of_getElem? hi) hp
  have hlo0 : LExpr.HasTypeA [] lo τ := by
    rw [LExpr.HasTypeA_iff_typeCheck] at hlhs ⊢
    have hc := typeCheck_openOps base ps [] lhs
    rw [List.length_nil, List.nil_append, hsnd, hlo] at hc
    rw [hc]; exact hlhs
  have hloc := HasTypeA_nil_lcAt hlo0
  have hloΔ : LExpr.HasTypeA Δ lo τ := HasTypeA_weaken hlo0 hloc
  have hloOps : OpsConsistent F lo := hlo ▸ openOps_of base ps
    (fun k q hq e h => OpsConsistent_substK h fun m => by
      simp only [OpsConsistent, hFnone q hq]) 0 lhs hOps
  have hloAnn : fvars_annotated_by [] lo := hlo ▸ openOps_of base ps
    (fun _ _ _ _ h => fvars_annotated_by.leafProp.substK (fun _ => by trivial) h) 0 lhs hAnn
  have hloG : ∀ p ∈ lo.opAnnots, G p := by
    intro p hp
    rw [← hlo] at hp
    rcases opAnnots_openOps base ps hp with hp | ⟨q, hq, rfl⟩
    · exact hG p (hNames p.1 (LExpr.mem_getOps_of_opAnnots hp))
    · intro i hi
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hq
      rw [← hps, List.getElem?_zip_eq_some] at hj
      have hij : i = j := (hnd.getElem?_inj (List.getElem?_eq_some_iff.1 hi).1).1
        (hi.trans hj.1.symm)
      exact hij ▸ hj.2
  have hag : ∀ f ∈ F.toArray, extOps op bv 0 names f.name.name = op f.name.name := fun f hf =>
    extOps_of_not_mem bv names 0
      (hFn _ ((FactoryG.mem_iff_mem_names F _).2 (Array.mem_map_of_mem hf)))
  obtain ⟨hro0, hsound⟩ := eval_denote_soundAt tc (extOps op bv 0 names) fv vt (n := n) hlo0
    (emptyEnvWF F) hstep htf (hInterp _ hag) (hConstr.of_agree hag) (fun _ _ _ h => by cases h)
    hloOps hloAnn
  obtain ⟨e', hsteps, herase⟩ := eval_StepStar F (fun _ => none) lo _ n htf.factoryWF rfl
  generalize (LExpr.eval n F (fun _ => none : Env T) lo).fst = ro at hro0 hsound hrhs herase ⊢
  have he'Ops := (StepStar.type_preservedOn hsteps hlo0 (emptyEnvWF F) hstep hloOps hloAnn).2.1
  have he'G := StepStar.opAnnots_good hG hFn hBody hRen hstep.bodyOps hstep.evalOps hsteps
    hloOps hloG
  have hroA : ro.opAnnots = e'.opAnnots := by
    have h := congrArg LExpr.opAnnots herase
    simp only [LExpr.eraseMetadata, opAnnots_replaceMetadata] at h
    exact h.symm
  have hroC : ro.getConsts = e'.getConsts := by
    have h := congrArg LExpr.getConsts herase
    simp only [LExpr.eraseMetadata] at h
    rw [LExpr.Proofs.getConsts_replaceMetadata, LExpr.Proofs.getConsts_replaceMetadata] at h
    exact h.symm
  have hroΔ : LExpr.HasTypeA Δ ro τ := HasTypeA_weaken hro0 (HasTypeA_nil_lcAt hro0)
  have hrt : closeOps 0 names lo = lhs := by
    rw [← hlo, ← hfst]
    exact closeOps_openOps base ps lhs (hfst ▸ hnd) fun o ho => hfst ▸ hNames o ho
  rw [denote_congr_expr tc op fv vt (bvarVal := bv) hrt.symm hlhs (hrt ▸ hlhs),
    denote_closeOps bv names 0 hloΔ (fun p hp i hi => by simpa using hloG p hp i hi)
      (OpsConsistent.dataOps_not_mem hFn hloOps),
    denote_irrel_of_lcAt tc _ fv vt hloc hloΔ hlo0 bv .nil, hsound,
    denote_irrel_of_lcAt tc _ fv vt (HasTypeA_nil_lcAt hro0) hro0 hroΔ .nil bv,
    denote_closeOps bv names 0 hroΔ (fun p hp i hi => by simpa using he'G p (hroA ▸ hp) i hi)
      (hroC ▸ OpsConsistent.dataOps_not_mem hFn he'Ops)]

/-- A formula wrapped in universal quantifiers over the types `L`, the first innermost, holds
    when it holds under every valuation of the quantified variables. -/
private theorem denote_foldl_all {tc : TyConstrInterp} {op : OpInterp tc}
    {fv : FreeVarVal T tc} {vt : TyVarVal} (m : T.Metadata) :
    ∀ (L : List LMonoTy) {Γ : List LMonoTy} (B : LExprM T),
      (∀ (bv : BVarVal tc vt (L ++ Γ)) (hB : LExpr.HasTypeA (L ++ Γ) B .bool),
        LExpr.denote tc op fv vt bv B .bool hB = true) →
      ∀ (bv : BVarVal tc vt Γ) (h : LExpr.HasTypeA Γ (L.foldl (fun body ty =>
        .quant m .all "" (some ty) (LExpr.noTrigger m) body) B) .bool),
        LExpr.denote tc op fv vt bv _ .bool h = true
  | [], _, _, hB, bv, h => hB bv h
  | r :: rs, _, B, hB, bv, h =>
    denote_foldl_all m rs (.quant m .all "" (some r) (LExpr.noTrigger m) B) (fun bv' hq =>
      denote_quant_all_true bv' (HasTypeA.quant_inv hq).2.2.2 hq fun x =>
        hB (.cons x bv') _) bv h

/-- **The equation of an axiom holds** under every valuation `bv` of its quantified variables,
    of types `allTys`: the equation `lhs = rhs` that `mkRecursiveAxioms` builds, with `rhs` the
    evaluated left-hand side opened at the fresh `names` and closed again, under the
    conditions of `denote_closeOps_eval`. -/
private theorem denote_axiom_eq [DecidableEq T.Metadata] [DecidableEq T.IDMeta]
    [Inhabited T.IDMeta] [Std.ToFormat T.Metadata] [Std.ToFormat T.IDMeta]
    [Traceable LExpr.EvalProvenance T.Metadata]
    {F : Factory T} {tc : TyConstrInterp} {op : OpInterp tc} {fv : FreeVarVal T tc}
    {vt : TyVarVal} (hWF : FactoryG.EvalSoundWF F) (hRen : F.ConcreteEvalRenamesOps)
    (hInterp : ∀ op' : OpInterp tc, (∀ f ∈ F.toArray, op' f.name.name = op f.name.name) →
      FactoryG.InterpConsistent tc op' F)
    (hConstr : ConstrInterpConsistent tc op F)
    {names : List String} (hnd : names.Nodup) (hFn : ∀ n : String, n ∈ F → n ∉ names)
    (hBody : ∀ f ∈ F.toArray, ∀ b, f.body = some b → ∀ o ∈ b.getOps, o.name ∉ names)
    {allTys Δ : List LMonoTy} (hΔ : Δ = allTys) (hlen : names.length = allTys.length)
    (bv : BVarVal tc vt Δ) (base : Identifier T.IDMeta) (n : Nat) (m : T.Metadata)
    {lhs : LExprM T}
    (hP : OpsConsistent F lhs ∧ fvars_annotated_by [] lhs ∧ ∀ o ∈ lhs.getOps, o.name ∉ names)
    (h : LExpr.HasTypeA Δ (.eq m lhs (names.foldlIdxVal (fun e j n => closeOp j n e)
      (LExpr.eval n F (fun _ => none : Env T) ((names.zip allTys).foldlIdxVal (fun e j x =>
        LExpr.substK j (fun m => .op m { name := x.1, metadata := base.metadata } (some x.2)) e)
        lhs)).fst)) .bool) :
    LExpr.denote tc op fv vt bv _ .bool h = true := by
  subst hΔ
  obtain ⟨τ, -, h₁, h₂⟩ := HasTypeA.eq_inv h
  have hr := foldlIdxVal_closeOp names (LExpr.eval n F (fun _ => none : Env T)
    (openOps base 0 (names.zip Δ) lhs)).fst
  rw [← foldlIdxVal_substK] at hr
  have h₂' : LExpr.HasTypeA Δ (closeOps 0 names (LExpr.eval n F (fun _ => none : Env T)
      (openOps base 0 (names.zip Δ) lhs)).fst) τ := by
    rw [← foldlIdxVal_substK, ← hr]; exact h₂
  refine denote_eq_true bv h₁ h₂ h ?_
  rw [denote_congr_expr (bvarVal := bv) _ _ _ _ (by rw [hr, foldlIdxVal_substK]) h₂ h₂']
  exact denote_closeOps_eval hWF hRen hInterp hConstr hnd hFn hBody hlen bv base n h₁ hP.1
    hP.2.1 hP.2.2 h₂'

/-- The names `freshNames` picks to avoid the names and the body operators of the functions
    `gs` are distinct, as many as `bases`, and avoid those names. -/
private theorem freshNames_avoid {A : List String} {gs : List (LFunc T)}
    {B : List String} {fr : List String × Std.HashSet String}
    (h : Strata.Name.freshNames (Std.HashSet.ofList (A ++ gs.flatMap fun g => g.name.name ::
      ((g.body.map fun b => (LExpr.freeVars b).map (·.1.name) ++
        (LExpr.getOps b).map (·.name)).getD []))) B = fr) :
    fr.1.Nodup ∧ fr.1.length = B.length ∧ (∀ g ∈ gs, g.name.name ∉ fr.1) ∧
      ∀ g ∈ gs, ∀ b, g.body = some b → ∀ o ∈ b.getOps, o.name ∉ fr.1 := by
  subst h
  have hn := Strata.Name.freshNames_not_mem (Std.HashSet.ofList (A ++ gs.flatMap fun g =>
    g.name.name :: ((g.body.map fun b => (LExpr.freeVars b).map (·.1.name) ++
      (LExpr.getOps b).map (·.name)).getD []))) B
  refine ⟨Strata.Name.freshNames_nodup _ _, Strata.Name.freshNames_length _ _,
    fun g hg hm => hn _ hm ?_, fun g hg b hb o ho hm => hn _ hm ?_⟩
  · exact Std.HashSet.mem_ofList.2 (List.contains_iff_mem.2
      (List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, List.mem_cons_self ..⟩)))
  · refine Std.HashSet.mem_ofList.2 (List.contains_iff_mem.2
      (List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, List.mem_cons_of_mem _ ?_⟩)))
    simp only [hb, Option.map_some, Option.getD_some, List.mem_append, List.mem_map]
    exact .inr ⟨o, ho, rfl⟩

/-- **Each axiom `mkRecursiveAxioms` generates holds in every model**, when it evaluates the
    opened left-hand side with `LExpr.eval` in the empty environment and its factory `F`. The
    premises are on `F`, the function and the model:
    - `hWF`: the conditions under which `LExpr.eval` preserves denotation
      (`FactoryG.EvalSoundWF`, the premise of `eval_denote_soundAt`);
    - `hRen`: the concrete evaluators commute with renaming operators
      (`FactoryG.ConcreteEvalRenamesOps`), so that evaluation keeps each fresh operator at the
      type of its variable;
    - `hFunc`, `hCtors`: the operator of the function and those of the constructors are
      annotated consistently with `F`, and the constructors are functions of `F`, so that the
      fresh names avoid them;
    - `hInterp`: the model stays consistent with `F` when the names outside `F` are read
      otherwise, as reading the fresh operators as the values of the variables does. It fails
      for a body that names an operator outside `F`. `FactoryG.InterpConsistent` reads the
      model only through the denotations of the bodies of `F` and of the results of its
      concrete evaluators, so `hInterp` should follow from the condition that every operator
      in them is named in `F`; that congruence is not proved here;
    - `hConstr`: the model satisfies the datatype properties of `F`.
    The axiom is assumed well typed, as a goal is before it is used. -/
theorem mkRecursiveAxioms_holds [DecidableEq T.Metadata] [Inhabited T.Metadata]
    [DecidableEq T.IDMeta] [Inhabited T.IDMeta] [Std.ToFormat T.Metadata]
    [Std.ToFormat T.IDMeta] [Traceable LExpr.EvalProvenance T.Metadata]
    {func : LFunc T} {recIdx : Nat} {dt : LDatatype T.IDMeta} {dtArgs : List LMonoTy}
    {F : Factory T} {n : Nat} {m : T.Metadata} {axs : List (LExprM T)}
    (hgen : mkRecursiveAxioms func recIdx dt dtArgs F
      (fun e => (LExpr.eval n F (fun _ => none : Env T) e).fst) m = .ok axs)
    (hWF : FactoryG.EvalSoundWF F) (hRen : F.ConcreteEvalRenamesOps)
    (hFunc : OpsConsistent F func.opExpr)
    (hCtors : ∀ c ∈ dt.constrs,
      c.name.name ∈ F ∧ OpsConsistent F (.op m c.name (some (c.instTy dt dtArgs))))
    {tc : TyConstrInterp} {op : OpInterp tc}
    (hInterp : ∀ op' : OpInterp tc, (∀ f ∈ F.toArray, op' f.name.name = op f.name.name) →
      FactoryG.InterpConsistent tc op' F)
    (hConstr : ConstrInterpConsistent tc op F) (fv : FreeVarVal T tc) (vt : TyVarVal)
    {ax : LExprM T} (hax : ax ∈ axs) (h : LExpr.HasTypeA [] ax .bool) :
    LExpr.denote tc op fv vt .nil ax .bool h = true := by
  unfold mkRecursiveAxioms at hgen
  obtain ⟨c, hc, hcx⟩ := mapM_except_mem_right _ _ _ hgen ax hax
  simp only [bind, Except.bind] at hcx
  split at hcx
  · cases hcx
  split at hcx
  · cases hcx
  generalize hL : List.foldlIdxVal _ func.opExpr func.inputs.keys = lhs at hcx
  generalize hfr : Strata.Name.freshNames _ _ = fr at hcx
  obtain ⟨hnd, hlen, hnm, hBody'⟩ := freshNames_avoid hfr
  simp only [List.length_map, List.length_range] at hlen
  have hFn : ∀ n : String, n ∈ F → n ∉ fr.1 := fun n hn => by
    obtain ⟨g, hg, rfl⟩ := Array.mem_map.1 ((FactoryG.mem_iff_mem_names F n).1 hn)
    exact hnm g (List.mem_cons_of_mem _ (Array.mem_toList_iff.2 hg))
  have hBody : ∀ f ∈ F.toArray, ∀ b, f.body = some b → ∀ o ∈ b.getOps, o.name ∉ fr.1 :=
    fun f hf => hBody' f (List.mem_cons_of_mem _ (Array.mem_toList_iff.2 hf))
  have hP : OpsConsistent F lhs ∧ fvars_annotated_by [] lhs ∧ ∀ o ∈ lhs.getOps, o.name ∉ fr.1 := by
    have happ : ∀ (f a : LExprM T), (OpsConsistent F f ∧ fvars_annotated_by [] f ∧
        ∀ o ∈ f.getOps, o.name ∉ fr.1) → (OpsConsistent F a ∧ fvars_annotated_by [] a ∧
        ∀ o ∈ a.getOps, o.name ∉ fr.1) → OpsConsistent F (.app m f a) ∧
        fvars_annotated_by [] (.app m f a) ∧ ∀ o ∈ (LExpr.app m f a).getOps, o.name ∉ fr.1 :=
      fun f a hf ha => ⟨⟨hf.1, ha.1⟩, ⟨hf.2.1, ha.2.1⟩, fun o ho =>
        (List.mem_append.1 (by simpa using ho)).elim (hf.2.2 o) (ha.2.2 o)⟩
    have hbv : ∀ i, OpsConsistent F (.bvar m i) ∧ fvars_annotated_by [] (.bvar m i) ∧
        ∀ o ∈ (LExpr.bvar m i : LExprM T).getOps, o.name ∉ fr.1 :=
      fun i => ⟨trivial, trivial, by simp⟩
    rw [← hL]
    refine foldlIdxVal_app m happ _ _ _ ⟨hFunc, by
        simp [LFuncG.opExpr, LFuncDefined.opExpr, fvars_annotated_by], fun o ho => ?_⟩ fun i _ => ?_
    · simp only [LFuncG.opExpr, LFuncDefined.opExpr, LExpr.getOps, List.mem_singleton] at ho
      exact ho ▸ hnm func List.mem_cons_self
    · split
      · refine foldlIdxVal_app m happ _ _ _ ⟨(hCtors c hc).2, trivial, fun o ho => ?_⟩
          fun i _ => hbv _
        simp only [LExpr.getOps, List.mem_singleton] at ho
        exact ho ▸ hFn _ (hCtors c hc).1
      · exact hbv _
  split at hcx
  · rename_i hnil
    cases hcx
    exact denote_axiom_eq hWF hRen hInterp hConstr hnd hFn hBody hnil.symm (hnil ▸ hlen) .nil _
      n m hP h
  · rename_i ty rest hcons
    cases hcx
    refine denote_foldl_all m rest _ (fun bv hB => denote_quant_all_true bv
      (HasTypeA.quant_inv hB).2.2.2 hB fun x => ?_) .nil h
    exact denote_axiom_eq hWF hRen hInterp hConstr hnd hFn hBody (by rw [hcons, List.append_nil])
      hlen (.cons x bv) _ n m hP _

end -- public section

end Lambda
