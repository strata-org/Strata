/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Std.Data.DTreeMap.Internal.Model
import Std.Data.DTreeMap.Internal.WF.Lemmas
import Std.Data.String.ToNat
import all Std.Data.DTreeMap.Basic
import all Std.Data.TreeMap.Basic
import all Strata.DL.Imperative.BigStep.Sem
import all Strata.DL.Imperative.PassiveVCGen
import all Strata.Util.ListMap
import Strata.Util.ListMapProps
public import Strata.Transform.Passive.CoreLang
public import Strata.Transform.PassiveVC.SplitEdgesProps

/-! # Passification simulates the source commands of a block

The passification of a block (`processCmds`) renames every variable to its current
incarnation (`incarnate`) and turns each write into a fresh incarnation. This module relates a
source run of a block's commands to the passive commands they become, in a store `σ` over
incarnations that agrees with the source store (`Agree`): the passive commands are the images
of the source commands (`CmdImg`), their assumptions hold, and a failing source check becomes a
failing passive check (`CheckImgOf`). It also proves that incarnation names determine their
variable and number, and describes the incarnation maps the fold keeps (`IncWF`, `keysFrom`).

Key definitions: `Agree`, `CmdImg`, `SimRun`, `pcStep`, `CheckImgOf`, `EventFails`,
`IncWF`.

Key theorems: `Agree.eval_rename`, `processCmd_sim`, `processCmds_eq`,
`SimRun.assumes`, `SimRun.claim`, `eval_substInlined`,
`incarnate_inj`, `keysFrom_eq`, `IncWF.incSet`, `IncWF.mem_keysFrom`. -/

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen
public section

/-- **Renaming reads the source values.**  When every free variable `x` of `e` has a value in
    the source store `σs` and its current incarnation (in `m`) holds that value in the passive
    store `σ`, the renamed expression evaluates in `σ` as `e` does in `σs`. -/
private theorem eval_renameExpr {F : Expression.Factory} {σ σs : SemanticStore Expression}
    (hV : WellFormedSemanticEvalVar (P := Expression) F) (hσ : WellFormedStore σ F)
    (hσs : WellFormedStore σs F) {nm : Naming} {tys : TyMap Expression} {m : IncMap Expression}
    {e : Expression.Expr}
    (h : ∀ x ∈ HasFvars.getFvars (P := Expression) e,
      (σs x).isSome ∧ σ (incarnate nm x (incGet m x)) = σs x) :
    Expression.eval F σ (renameExpr nm tys m e) = Expression.eval F σs e := by
  have hf := Map.find?_map_pair (fun x => incFvar nm tys x (incGet m x))
    (HasFvars.getFvars (P := Expression) e)
  refine WP.coreEvaluator_WellFormedSemanticEvalSubstExprs F hσ hσs _ e
    (fun k hk v hv => ?_) (fun x hx hn => absurd ((hf x).1 hx) (by simp [hn]))
  rw [(hf k).2 v hv]
  refine ⟨(h k hk).1, ?_⟩
  refine (hV _ _ σ hσ ?_).trans (h k hk).2
  unfold incFvar
  split <;> rfl

/-- The free variables of a renamed expression are the current incarnations of its own. -/
theorem fvars_renameExpr (nm : Naming) (tys : TyMap Expression) (m : IncMap Expression)
    (e : Expression.Expr) :
    ∀ z ∈ HasFvars.getFvars (P := Expression) (renameExpr nm tys m e),
      ∃ x, z = incarnate (P := Expression) nm x (incGet m x) := by
  have hmem : ∀ {e : Expression.Expr} {x}, x ∈ HasFvars.getFvars (P := Expression) e ↔
      ∃ ty, (x, ty) ∈ e.freeVars := fun {e x} => by
    show x ∈ Lambda.LExpr.LExpr.getVars e ↔ _
    rw [Lambda.getVars_eq_freeVars_idents]
    simp
  intro z hz
  obtain ⟨ty, hz⟩ := hmem.1 hz
  have hf := Map.find?_map_pair (fun x => incFvar nm tys x (incGet m x))
    (HasFvars.getFvars (P := Expression) e)
  have hs : ∀ (sm : Map Expression.Ident Expression.Expr),
      HasSubstFvar.substFvars (P := Expression) e sm = Lambda.LExpr.substFvarsBy e (Map.find? sm) :=
    Lambda.LExpr.substFvars_eq_substFvarsBy (T := CoreLParams) e
  unfold renameExpr at hz
  dsimp only at hz
  erw [hs] at hz
  rcases Lambda.LExpr.mem_freeVars_substFvarsBy hz with ⟨h1, h2⟩ | ⟨y, -, r, -, h2, h3⟩
  · exact absurd ((hf z).1 (hmem.2 ⟨ty, h1⟩)) (by simp [h2])
  · rw [(hf y).2 r h2] at h3
    refine ⟨y, ?_⟩
    unfold incFvar at h3
    split at h3 <;> simp only [HasFvar.mkTypedFvar, HasFvar.mkFvar,
      Lambda.LExpr.freeVars_read_identifier, List.mem_singleton, Prod.mk.injEq] at h3 <;> exact h3.1

/-- The incarnation of a key is the number of its entry, if any. -/
theorem incGetKey_of_byVar {m : IncMap Expression} {k : String} {y : Expression.Ident} {n : Nat}
    (h : m.byVar[k]? = some (y, n)) : incGetKey m k = n := by
  simp [incGetKey, Std.TreeMap.get?_eq_getElem?, h]

/-- A key without an entry is at incarnation 0. -/
theorem incGetKey_of_none {m : IncMap Expression} {k : String} (h : m.byVar[k]? = none) :
    incGetKey m k = 0 := by
  simp [incGetKey, Std.TreeMap.get?_eq_getElem?, h]

/-- The incarnation of `y` after setting `x`'s to `n`: `n` for `x`, unchanged for the others. -/
theorem incGet_incSet (m : IncMap Expression) (x y : Expression.Ident) (n : Nat) :
    incGet (incSet m x n) y = if x = y then n else incGet m y := by
  unfold incGet incGetKey incSet
  simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq]
  by_cases h : x = y
  · subst h; simp
  · have h' : toString x ≠ toString y := fun he => h (by
      cases x; cases y; simp only [toString] at he; subst he; rfl)
    simp [h, h']

/-- The incarnations of the variables satisfying `D` hold, in the passive store `σ`, the
    values the variables have in the source store `σs`, which defines them. -/
@[expose] def Agree (nm : Naming) (D : Expression.Ident → Prop) (σ σs : SemanticStore Expression)
    (m : IncMap Expression) : Prop :=
  ∀ x, D x → (σs x).isSome ∧ σ (incarnate nm x (incGet m x)) = σs x

/-- Writing `x` at a fresh incarnation `n` holding its new value keeps the agreement, extended
    to `x`. -/
theorem Agree.write {nm : Naming} {D : Expression.Ident → Prop}
    {σ σs σs' : SemanticStore Expression}
    {m : IncMap Expression} {x : Expression.Ident} {n : Nat} (hA : Agree nm D σ σs m)
    (hx : (σs' x).isSome) (hn : σ (incarnate nm x n) = σs' x)
    (hfr : ∀ y, x ≠ y → σs' y = σs y) :
    Agree nm (fun y => D y ∨ y = x) σ σs' (incSet m x n) := fun y hy => by
  rw [incGet_incSet]
  by_cases h : x = y
  · subst h; exact ⟨hx, by simpa using hn⟩
  · rw [ite_eq_right h, hfr y h]
    exact hA y (hy.resolve_right (Ne.symm h))

/-- Agreement on `D` gives agreement on any smaller set. -/
theorem Agree.mono {nm : Naming} {D D' : Expression.Ident → Prop} {σ σs : SemanticStore Expression}
    {m : IncMap Expression} (hA : Agree nm D σ σs m) (h : ∀ x, D' x → D x) :
    Agree nm D' σ σs m := fun x hx => hA x (h x hx)

/-- The incarnation variable of `x` at `n` evaluates to its value in the passive store. -/
theorem eval_incFvar {F : Expression.Factory} {σ : SemanticStore Expression}
    (hV : WellFormedSemanticEvalVar (P := Expression) F) (hσ : WellFormedStore σ F)
    (nm : Naming) (tys : TyMap Expression) (x : Expression.Ident) (n : Nat) :
    Expression.eval F σ (incFvar nm tys x n) = σ (incarnate nm x n) :=
  hV _ _ σ hσ (by unfold incFvar; split <;> rfl)

/-- Renaming under an agreement covering the expression's free variables reads the source
    values. -/
theorem Agree.eval_rename {F : Expression.Factory} {σ σs : SemanticStore Expression}
    (hV : WellFormedSemanticEvalVar (P := Expression) F) (hσ : WellFormedStore σ F)
    (hσs : WellFormedStore σs F) {nm : Naming} {D : Expression.Ident → Prop}
    {m : IncMap Expression} (hA : Agree nm D σ σs m) (tys : TyMap Expression)
    {e : Expression.Expr} (hr : ∀ x ∈ HasFvars.getFvars (P := Expression) e, D x) :
    Expression.eval F σ (renameExpr nm tys m e) = Expression.eval F σs e :=
  eval_renameExpr hV hσ hσs fun x hx => hA x (hr x hx)

/-- What the passive commands `out` of a source command `c` (`processCmd` at the map `m`) say
    in the passive store `σ`, against the source store `σs` before `c`: an assertion, a check, a
    cover or an assumption becomes the same command, the metadata of a check extended
    (`withVarsAt`), with a condition evaluating as the source's; a write becomes assumptions
    that hold. -/
@[expose] def CmdImg (F : Expression.Factory) (σ σs : SemanticStore Expression) (nm : Naming)
    (m : IncMap Expression) : Cmd Expression → List (Cmd Expression) → Prop
  | .assert l e md, out => ∃ e', out = [.assert l e' (withVarsAt nm m md)] ∧
      Expression.eval F σ e' = Expression.eval F σs e
  | .check l e md, out => ∃ e', out = [.check l e' (withVarsAt nm m md)] ∧
      Expression.eval F σ e' = Expression.eval F σs e
  | .cover l e md, out => ∃ e', out = [.cover l e' (withVarsAt nm m md)] ∧
      Expression.eval F σ e' = Expression.eval F σs e
  | .assume l e md, out => ∃ e', out = [.assume l e' md] ∧
      Expression.eval F σ e' = Expression.eval F σs e
  | _, out => ∀ c ∈ out, ∃ l e md, c = .assume l e md ∧ EvB F σ e true

section
variable {F : Expression.Factory} {σ σs σs' : SemanticStore Expression}
  (hV : WellFormedSemanticEvalVar (P := Expression) F) (hσ : WellFormedStore σ F)
  (hσs : WellFormedStore σs F) {nm : Naming} {tys : TyMap Expression}
  {inline : Expression.Ty → Bool} {D : Expression.Ident → Prop} {m : IncMap Expression}
include hV hσ hσs

/-- **A write simulated.**  `processWrite` of `x := rhs` at the counter `c` from a map agreeing
    on `D`, where `rhs` reads only `D` and the fresh incarnation `x@c` holds the value `v` the
    source writes (the value of `rhs` when deterministic): the counter advances by one, the map
    sets `x` to `c`, every emitted command is an assumption that holds, and every inlined
    definition evaluates to the value of its incarnation. -/
private theorem processWrite_sim {c : Nat} {x : Expression.Ident} {rhs : ExprOrNondet Expression}
    {md : MetaData Expression} {v : Expression.Val} (hA : Agree nm D σ σs m)
    (hrd : ∀ e, rhs = .det e → (∀ y ∈ HasFvars.getFvars (P := Expression) e, D y) ∧
      Expression.eval F σs e = some v)
    (hc : σ (incarnate nm x c) = some v) :
    ∃ cs ds, processWrite nm tys inline c m x rhs md = (c + 1, incSet m x c, cs, ds) ∧
      (∀ c' ∈ cs, ∃ l e md, c' = .assume l e md ∧ EvB F σ e true) ∧
      ∀ d ∈ ds.toList, σ d.1 = Expression.eval F σ d.2 := by
  unfold processWrite
  cases rhs with
  | nondet => exact ⟨_, _, rfl, nofun, nofun⟩
  | det e =>
    obtain ⟨hr, he⟩ := hrd e rfl
    have hev := (hA.eval_rename hV hσ hσs tys hr).trans he
    dsimp only
    split
    · refine ⟨_, _, rfl, nofun, ?_⟩
      simp only [List.mem_singleton]
      rintro d rfl
      exact hc.trans hev.symm
    · refine ⟨_, _, rfl, ?_, nofun⟩
      simp only [List.mem_singleton]
      rintro c' rfl
      refine ⟨_, _, _, rfl, ?_⟩
      exact Lambda.LExpr.denoteEval_eq_true ((eval_incFvar hV hσ nm tys x c).trans hc) hev

/-- **A command simulated.**  Let `processCmd` turn the source command `cmd`, at the counter
    `c0` and a map `m` agreeing on `D` with the source store `σs`, into the passive commands
    `out` and the inlined definitions `ds`, and let `cmd` run from `σs` to `σs'`. When `cmd`
    reads only `D`, and the incarnation `x@c0` of the variable `x` it writes holds `x`'s new
    value: the new map agrees with `σs'` on `D` and the written variable, `out` is the image of
    `cmd` (`CmdImg`), every inlined definition evaluates to the value of its incarnation, and
    the counter advances by one on a write and stays put otherwise. -/
theorem processCmd_sim {cmd : Cmd Expression} {tr : List (Imperative.Event Expression)}
    {c0 c1 : Nat} {m1 : IncMap Expression} {out : List (Cmd Expression)}
    {ds : Inlined Expression} (hp : processCmd nm tys inline c0 m cmd = (c1, m1, out, ds))
    (hr : EvalCmdE Expression F σs cmd σs' tr) (hA : Agree nm D σ σs m)
    (hrd : ∀ y ∈ Cmd.getVars cmd, D y)
    (hc : ∀ x ∈ Cmd.definedVars cmd ++ Cmd.modifiedVars cmd, σ (incarnate nm x c0) = σs' x) :
    Agree nm (fun y => D y ∨ y ∈ Cmd.definedVars cmd ++ Cmd.modifiedVars cmd) σ σs' m1 ∧
      CmdImg F σ σs nm m cmd out ∧ (∀ d ∈ ds.toList, σ d.1 = Expression.eval F σ d.2) ∧
      c1 = c0 + (Cmd.definedVars cmd ++ Cmd.modifiedVars cmd).length := by
  have hchk := hA.mono (D' := fun y => D y ∨ y ∈ ([] : List Expression.Ident))
    fun _ hy => hy.resolve_right List.not_mem_nil
  cases hr with
  | eval_assert | eval_check | eval_cover | eval_assume =>
    cases hp
    exact ⟨hchk, ⟨_, rfl, hA.eval_rename hV hσ hσs tys hrd⟩, nofun, rfl⟩
  | eval_init he hi _ _ | eval_set he hi _ _ =>
    obtain ⟨hn, hx, hfr⟩ := hi
    obtain ⟨cs, ds', hw, hcs, hds⟩ := processWrite_sim hV hσ hσs (tys := tys) (inline := inline)
      (md := ‹_›) (rhs := .det ‹_›) hA (fun _ h => by injection h with h; subst h; exact ⟨hrd, he⟩)
      ((hc _ (by simp [Cmd.definedVars, Cmd.modifiedVars])).trans hx)
    simp only [processCmd, hw, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
    exact ⟨(hA.write (by simp [hx]) (hc _ (by simp [Cmd.definedVars, Cmd.modifiedVars])) hfr).mono
      fun y hy => by simpa [Cmd.definedVars, Cmd.modifiedVars] using hy, hcs, hds, rfl⟩
  | eval_init_unconstrained hi _ _ | eval_set_nondet hi _ _ =>
    obtain ⟨hn, hx, hfr⟩ := hi
    obtain ⟨cs, ds', hw, hcs, hds⟩ := processWrite_sim hV hσ hσs (tys := tys) (inline := inline)
      (md := ‹_›) (rhs := .nondet) hA nofun
      ((hc _ (by simp [Cmd.definedVars, Cmd.modifiedVars])).trans hx)
    simp only [processCmd, hw, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
    exact ⟨(hA.write (by simp [hx]) (hc _ (by simp [Cmd.definedVars, Cmd.modifiedVars])) hfr).mono
      fun y hy => by simpa [Cmd.definedVars, Cmd.modifiedVars] using hy, hcs, hds, rfl⟩

end

/-- The variables a command writes: the one it declares or sets. -/
@[expose] def cmdWrites (c : Cmd Expression) : List Expression.Ident :=
  Cmd.definedVars c ++ Cmd.modifiedVars c

/-- The passive commands `out` are the images (`CmdImg`) of the source commands `cs` along
    their run from `σs` to `σs'` with the trace `tr`, the map before each command being the one
    passification has there. -/
inductive SimRun (F : Expression.Factory) (σ : SemanticStore Expression) (nm : Naming) :
    SemanticStore Expression → IncMap Expression → List (Cmd Expression) →
      SemanticStore Expression → List (Imperative.Event Expression) → List (Cmd Expression) →
      Prop
  | nil {σs m} : SimRun F σ nm σs m [] σs [] []
  | cons {σs m cmd σs1 t o m1 cs σs2 tr out} : EvalCmdE Expression F σs cmd σs1 t →
      CmdImg F σ σs nm m cmd o → SimRun F σ nm σs1 m1 cs σs2 tr out →
      SimRun F σ nm σs m (cmd :: cs) σs2 (t ++ tr) (o ++ out)

/-- A source command keeps the store well formed: what it writes is a value. -/
theorem EvalCmdE.wellFormed {F : Expression.Factory} {σs σs' : SemanticStore Expression}
    {cmd : Cmd Expression} {t : List (Imperative.Event Expression)}
    (h : EvalCmdE Expression F σs cmd σs' t) (hσs : WellFormedStore σs F) :
    WellFormedStore σs' F := by
  have hw : ∀ {x v}, HasVal.value F v → (∀ y, x ≠ y → σs' y = σs y) → σs' x = some v →
      WellFormedStore σs' F := fun {x _} hv hfr hx y w hy => by
    by_cases hxy : x = y
    · subst hxy; exact (Option.some.inj (hx.symm.trans hy)) ▸ hv
    · exact hσs y w ((hfr y hxy).symm.trans hy)
  cases h with
  | eval_init _ hi hty _ | eval_init_unconstrained hi hty _ =>
    obtain ⟨-, hx, hfr⟩ := hi
    exact hw (LawfulHasVal.valueOfTy_isVal _ _ _ hty) hfr hx
  | eval_set _ hu hty _ | eval_set_nondet hu hty _ =>
    obtain ⟨-, hx, hfr⟩ := hu
    obtain ⟨_, _, _, _, hty'⟩ := hty
    exact hw (LawfulHasVal.valueOfTy_isVal _ _ _ hty') hfr hx
  | eval_assert | eval_check | eval_cover | eval_assume => exact hσs

/-- One step of the fold of `processCmds`: passify the command `c` and append its output. -/
@[expose] def pcStep (nm : Naming) (tys : TyMap Expression) (inline : Expression.Ty → Bool)
    (acc : Nat × IncMap Expression × Array (Cmd Expression) × Inlined Expression)
    (c : Cmd Expression) : Nat × IncMap Expression × Array (Cmd Expression) × Inlined Expression :=
  let r := processCmd nm tys inline acc.1 acc.2.1 c
  (r.1, r.2.1, acc.2.2.1 ++ r.2.2.1.toArray, acc.2.2.2 ++ r.2.2.2)

/-- `processCmds` is the fold of `pcStep` from the empty output. -/
theorem processCmds_eq (nm : Naming) (tys : TyMap Expression) (inline : Expression.Ty → Bool)
    (c : Nat) (m : IncMap Expression) (cs : List (Cmd Expression)) :
    processCmds nm tys inline c m cs =
      let r := cs.foldl (pcStep nm tys inline) (c, m, #[], #[])
      (r.1, r.2.1, r.2.2.1.toList, r.2.2.2) := (rfl)

/-- The passive check `c'` is the image of the source check event `ev`: same kind and label,
    the metadata extended by the incarnation entries of the map `m` (`withVarsAt`). -/
@[expose] def CheckImgOf (nm : Naming) (m : IncMap Expression) :
    Imperative.Event Expression → Cmd Expression → Prop
  | .assert a, c' => ∃ e', c' = .assert a.label e' (withVarsAt nm m a.metadata)
  | .check a, c' => ∃ e', c' = .check a.label e' (withVarsAt nm m a.metadata)
  | .cover a, c' => ∃ e', c' = .cover a.label e' (withVarsAt nm m a.metadata)
  | .assume _, _ => False

/-- The event `ev` fails: an assertion or a check whose condition evaluates to false, or a cover
    whose condition evaluates to true, in the event's store. -/
@[expose] def EventFails : Imperative.Event Expression → Prop
  | .assert a | .check a =>
    Expression.eval a.factory a.store a.expr = some (HasBool.ffVal a.factory)
  | .cover a => Expression.eval a.factory a.store a.expr = some (HasBool.ttVal a.factory)
  | .assume _ => False

section
variable {F : Expression.Factory} {σ : SemanticStore Expression} {nm : Naming}

/-- Along a simulated run whose source assumptions all hold, the passive assumptions hold. -/
theorem SimRun.assumes {σs : SemanticStore Expression} {m : IncMap Expression}
    {cs : List (Cmd Expression)} {σs' : SemanticStore Expression}
    {tr : List (Imperative.Event Expression)} {out : List (Cmd Expression)}
    (h : SimRun F σ nm σs m cs σs' tr out)
    {w : (BigStep.evalInterp : ConditionInterp Expression).World}
    (ha : Trace.AssumptionsHold Expression BigStep.evalInterp w tr) : AssumesHold F σ out := by
  induction h with
  | nil => exact fun _ _ _ h => nomatch h
  | cons hc himg _ ih =>
    intro l e md hm
    have ha' : ∀ c, Event.assume c ∈ _ → _ := ha
    rcases List.mem_append.1 hm with hm | hm
    · have hw : ∀ (hi : ∀ c ∈ _, ∃ l e md, c = Cmd.assume l e md ∧ EvB F σ e true),
          EvB F σ e true := fun hi => (hi _ hm).elim fun _ ⟨_, _, he, h⟩ => by cases he; exact h
      cases hc with
      | eval_assert => obtain ⟨e', rfl, -⟩ := himg; simp at hm
      | eval_check => obtain ⟨e', rfl, -⟩ := himg; simp at hm
      | eval_cover => obtain ⟨e', rfl, -⟩ := himg; simp at hm
      | eval_assume =>
        obtain ⟨e', rfl, he⟩ := himg
        simp only [List.mem_singleton, Cmd.assume.injEq] at hm
        obtain ⟨rfl, rfl, rfl⟩ := hm
        have hh := ha' _ (List.mem_append_left _ (List.mem_singleton_self _))
        simp only [BigStep.evalInterp] at hh
        exact he.trans hh
      | eval_init => exact hw himg
      | eval_init_unconstrained => exact hw himg
      | eval_set => exact hw himg
      | eval_set_nondet => exact hw himg
    · exact ih (fun c hc => ha' c (List.mem_append_right _ hc)) l e md hm

/-- **The failing check of a simulated run.**  When the trace of a simulated run ends in a
    failing check event `ev` (`EventFails`), every assumption before it holding, the passive
    commands split around the image of that check (`CheckImgOf`, at the map passification
    has there): the assumptions before it hold, and it fails (`CheckFails`). -/
theorem SimRun.claim {σs : SemanticStore Expression} {m : IncMap Expression}
    {cs : List (Cmd Expression)} {σs' : SemanticStore Expression}
    {tr : List (Imperative.Event Expression)} {out : List (Cmd Expression)}
    (h : SimRun F σ nm σs m cs σs' tr out) :
    ∀ {evs ev} {w : (BigStep.evalInterp : ConditionInterp Expression).World}, tr = evs ++ [ev] →
    Trace.AssumptionsHold Expression BigStep.evalInterp w evs → EventFails ev →
    ∃ out1 c' out2 ma, out = out1 ++ c' :: out2 ∧ AssumesHold F σ out1 ∧ CheckFails F σ c' ∧
      CheckImgOf nm ma ev c' := by
  induction h with
  | nil => intro evs ev _ he; simp at he
  | @cons σs m cmd σs1 t o m1 cs σs2 tr out hc himg hrest ih =>
    intro evs ev w he ha hf
    rcases List.eq_nil_or_concat tr with rfl | ⟨evs', ev', rfl⟩
    · -- the failing event is the command's own
      simp only [List.append_nil] at he
      cases hc with
      | eval_assert =>
        obtain ⟨e', rfl, hev⟩ := himg
        rcases evs with _ | ⟨_, evs⟩
        rotate_left
        · simp at he
        simp only [List.nil_append, List.cons.injEq, and_true] at he
        subst he
        refine ⟨[], _, out, m, rfl, (fun _ _ _ h => nomatch h), ?_, ⟨e', rfl⟩⟩
        exact hev.trans hf
      | eval_check | eval_cover =>
        obtain ⟨e', rfl, hev⟩ := himg
        rcases evs with _ | ⟨_, evs⟩
        rotate_left
        · simp at he
        simp only [List.nil_append, List.cons.injEq, and_true] at he
        subst he
        refine ⟨[], _, out, m, rfl, (fun _ _ _ h => nomatch h), ?_, ⟨e', rfl⟩⟩
        exact hev.trans hf
      | eval_assume =>
        rcases evs with _ | ⟨_, evs⟩
        rotate_left
        · simp at he
        simp only [List.nil_append, List.cons.injEq, and_true] at he
        subst he
        exact hf.elim
      | eval_init => simp at he
      | eval_init_unconstrained => simp at he
      | eval_set => simp at he
      | eval_set_nondet => simp at he
    · have hev : evs = t ++ evs' ∧ ev = ev' := by
        simp only [List.concat_eq_append, ← List.append_assoc] at he
        have h2 := List.append_inj' he rfl
        exact ⟨h2.1.symm, by simpa using h2.2.symm⟩
      obtain ⟨rfl, rfl⟩ := hev
      obtain ⟨out1, c', out2, ma, rfl, ha1, hcf, hci⟩ :=
        ih (List.concat_eq_append ..) (w := w) (fun c hc => ha c (List.mem_append_right _ hc)) hf
      refine ⟨o ++ out1, c', out2, ma, by simp, ?_, hcf, hci⟩
      intro l e md hm
      rcases List.mem_append.1 hm with hm | hm
      · exact (SimRun.cons (m1 := m1) hc himg .nil).assumes (w := w)
          (fun c hc => ha c (List.mem_append_left _ (by simpa using hc))) l e md
          (by simpa using hm)
      · exact ha1 l e md hm

end

/-- Looking a variable up in the pairs `substInlined` builds gives its definition in `sm`. -/
theorem find?_inlinedPairs (sm : Std.HashMap String Expression.Expr) :
    ∀ (L : List Expression.Ident) (k : Expression.Ident) (v : Expression.Expr),
      Map.find? (L.filterMap fun x => (sm.get? (toString x)).map (x, ·)) k = some v →
      sm.get? (toString k) = some v
  | [], _, _, h => nomatch h
  | a :: L, k, v, h => by
    rw [List.filterMap_cons] at h
    cases ha : sm.get? (toString a) with
    | none => rw [ha] at h; exact find?_inlinedPairs sm L k v h
    | some w =>
      rw [ha] at h
      simp only [Option.map_some, Map.find?] at h
      split at h
      · subst ‹a = k›; cases h; exact ha
      · exact find?_inlinedPairs sm L k v h

/-- **Substituting inlined definitions keeps the value** of an expression in a store where
    every inlined variable of it holds the value of its definition. -/
theorem eval_substInlined {F : Expression.Factory} {σ : SemanticStore Expression}
    (hσ : WellFormedStore σ F) (sm : Std.HashMap String Expression.Expr) (e : Expression.Expr)
    (h : ∀ x ∈ HasFvars.getFvars (P := Expression) e, ∀ v, sm.get? (toString x) = some v →
      (σ x).isSome ∧ Expression.eval F σ v = σ x) :
    Expression.eval F σ (substInlined sm e) = Expression.eval F σ e := by
  unfold substInlined
  dsimp only
  split
  · rfl
  · refine WP.coreEvaluator_WellFormedSemanticEvalSubstExprs F hσ hσ _ e
      (fun k hk v hv => h k hk v (find?_inlinedPairs sm _ k v hv)) (fun _ _ _ => rfl)

/-- Distinct Core identifiers render distinctly. -/
theorem toString_ident_inj {x y : Expression.Ident} (h : toString x = toString y) : x = y := by
  cases x; cases y; simp only [toString] at h; subst h; rfl

/-- Setting the incarnations listed in `L` (key, variable, incarnation), in order: a variable
    whose key is not listed keeps its incarnation. -/
private theorem incGet_foldl_incSet_of_not_mem :
    ∀ (L : List (String × Expression.Ident × Nat)) (base : IncMap Expression)
      (y : Expression.Ident), (∀ e ∈ L, e.2.1 ≠ y) →
      incGet (L.foldl (fun m (e : String × Expression.Ident × Nat) => incSet m e.2.1 e.2.2) base)
        y = incGet base y
  | [], _, _, _ => rfl
  | e :: L, base, y, h => by
    rw [List.foldl_cons, incGet_foldl_incSet_of_not_mem L _ y fun e' he' => h e' (by simp [he']),
      incGet_incSet, ite_eq_right (h e (by simp))]

/-- Setting the incarnations listed in `L`, each variable listed once: a listed variable gets
    its listed incarnation. -/
private theorem incGet_foldl_incSet_of_mem :
    ∀ (L : List (String × Expression.Ident × Nat)) (base : IncMap Expression)
      (y : Expression.Ident) (n : Nat), (L.map (·.2.1)).Nodup → (∃ k, (k, y, n) ∈ L) →
      incGet (L.foldl (fun m (e : String × Expression.Ident × Nat) => incSet m e.2.1 e.2.2) base)
        y = n
  | [], _, _, _, _, ⟨_, h⟩ => nomatch h
  | e :: L, base, y, n, hnd, ⟨k, hk⟩ => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hk with rfl | hk
    · rw [incGet_foldl_incSet_of_not_mem L _ y fun e' he' hy => hnd.1 ⟨e', he', hy⟩,
        incGet_incSet, ite_eq_left rfl]
    · exact incGet_foldl_incSet_of_mem L _ y n hnd.2 ⟨k, hk⟩

end
end Core.PassiveVC

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen
public section

/-- In `P ++ '@' :: Q`, with no `'@'` in `P`, the first `'@'` splits the list: two such
    decompositions are equal. -/
private theorem append_at_cons_inj {Q Q' : List Char} : ∀ {P P' : List Char}, '@' ∉ P → '@' ∉ P' →
    P ++ '@' :: Q = P' ++ '@' :: Q' → P = P' ∧ Q = Q'
  | [], [], _, _, h => ⟨rfl, by simpa using h⟩
  | [], b :: P', _, h', h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) h'
  | a :: P, [], h, _, h' => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h'
    exact absurd (h'.1 ▸ List.mem_cons_self) h
  | a :: P, b :: P', h, h', he => by
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨hP, hQ⟩ := append_at_cons_inj (fun hm => h (List.mem_cons_of_mem _ hm))
      (fun hm => h' (List.mem_cons_of_mem _ hm)) he.2
    exact ⟨he.1 ▸ hP ▸ rfl, hQ⟩

/-- The rendering of a natural number has no `'@'`. -/
theorem at_not_mem_repr (n : Nat) : '@' ∉ (toString n).toList := fun h => by
  have hd := Nat.isDigit_of_mem_toDigits (by omega) (by omega)
    (Nat.toList_repr ▸ (show '@' ∈ (Nat.repr n).toList from h))
  simp [Char.isDigit] at hd

/-- A separator that is nonempty and ends in `'@'` keeps the incarnation names
    `x ++ sep ++ toString n` apart: the name determines `x` and `n`. -/
private theorem render_inj {sep : String} (hs : ∃ s', sep.toList = s' ++ ['@'])
    {x y : String} {n k : Nat} (h : x ++ sep ++ toString n = y ++ sep ++ toString k) :
    x = y ∧ n = k := by
  obtain ⟨s', hs'⟩ := hs
  have hl := congrArg String.toList h
  simp only [String.toList_append, hs', List.append_assoc, List.singleton_append] at hl
  have hr := congrArg List.reverse hl
  simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
    at hr
  obtain ⟨hn, hx⟩ := append_at_cons_inj (by simpa using at_not_mem_repr n)
    (by simpa using at_not_mem_repr k) hr
  refine ⟨?_, Nat.repr_injective (String.toList_inj.1 (List.reverse_inj.1 hn))⟩
  exact String.toList_inj.1 (List.reverse_inj.1 (List.append_cancel_left hx))

/-- `Naming.pick` keeps any property that holds of the base and is kept by prepending
    `grow`. -/
theorem pick_inv (P : String → Prop) (names : List String) (grow : String)
    (hg : ∀ c, P c → P (grow ++ c)) : ∀ (n : Nat) (c : String), P c → P (Naming.pick names grow n c)
  | 0, _, hc => hc
  | n + 1, c, hc => by
    simp only [Naming.pick]
    split
    · exact pick_inv P names grow hg n _ (hg c hc)
    · exact hc

/-- The separator `Naming.avoiding` picks is nonempty and ends in `'@'` (it is all `'@'`). -/
theorem avoiding_sep (names : List String) :
    ∃ s', (Naming.avoiding names).sep.toList = s' ++ ['@'] :=
  pick_inv (fun c => ∃ s', c.toList = s' ++ ['@']) names "@"
    (fun c ⟨s', h⟩ => ⟨'@' :: s', by simp [h]⟩) _ "@" ⟨[], rfl⟩

/-- **Incarnation names are injective** under the naming `Naming.avoiding` picks: the name of
    the `n`-th incarnation of `x` determines `x` and `n`. -/
theorem incarnate_inj (names : List String) {x y : Expression.Ident} {n k : Nat}
    (h : incarnate (P := Expression) (Naming.avoiding names) x n =
      incarnate (Naming.avoiding names) y k) : x = y ∧ n = k := by
  have h' := congrArg Lambda.Identifier.name h
  obtain ⟨hx, hn⟩ := render_inj (avoiding_sep names) h'
  exact ⟨toString_ident_inj hx, hn⟩

end
end Core.PassiveVC

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen
public section

/-- The entry with the smallest key at least `a` is the first such entry of the sorted list. -/
private theorem treeMap_getEntryGE?_eq (t : Std.TreeMap Nat String) (a : Nat) :
    t.getEntryGE? a = t.toList.find? (fun e => a ≤ e.1) := by
  show Std.DTreeMap.Internal.Impl.Const.getEntryGE? a t.inner.inner = _
  rw [Std.DTreeMap.Internal.Impl.Const.getEntryGE?_eq_map,
    Std.DTreeMap.Internal.Impl.getEntryGE?_eq_find? t.inner.wf.ordered]
  show _ = (Std.DTreeMap.Internal.Impl.Const.toList t.inner.inner).find? _
  rw [Std.DTreeMap.Internal.Impl.Const.toList_eq_toListModel_map, List.find?_map]
  congr 2
  funext e
  rw [Bool.eq_iff_iff, Ordering.isGE_iff_ne_lt, Nat.compare_eq_lt]
  simp

/-- The entry with the smallest key above `n` is the first such entry of the sorted list. -/
private theorem treeMap_getEntryGT?_eq (t : Std.TreeMap Nat String) (n : Nat) :
    t.getEntryGT? n = t.toList.find? (fun e => n + 1 ≤ e.1) := by
  show Std.DTreeMap.Internal.Impl.Const.getEntryGT? n t.inner.inner = _
  rw [Std.DTreeMap.Internal.Impl.Const.getEntryGT?_eq_map,
    Std.DTreeMap.Internal.Impl.getEntryGT?_eq_find? t.inner.wf.ordered]
  show _ = (Std.DTreeMap.Internal.Impl.Const.toList t.inner.inner).find? _
  rw [Std.DTreeMap.Internal.Impl.Const.toList_eq_toListModel_map, List.find?_map]
  congr 2
  funext e
  rw [Bool.eq_iff_iff, Ordering.isGT_iff_eq_gt, Nat.compare_eq_gt]
  simp [Nat.succ_le_iff]

/-- In a list sorted by strictly increasing keys, the entries with key at least `a` are the
    first of them followed by the entries with key above its key. -/
private theorem filter_ge_of_find? {β : Type} : ∀ {L : List (Nat × β)} {a : Nat} {e : Nat × β},
    L.Pairwise (fun x y => x.1 < y.1) → L.find? (fun x => a ≤ x.1) = some e →
    L.filter (fun x => a ≤ x.1) = e :: L.filter (fun x => e.1 + 1 ≤ x.1)
  | [], _, _, _, h => nomatch h
  | x :: L, a, e, hs, h => by
    rw [List.pairwise_cons] at hs
    by_cases hx : a ≤ x.1
    · rw [List.find?_cons_of_pos (by simpa using hx)] at h
      cases h
      rw [List.filter_cons_of_pos (by simpa using hx),
        List.filter_cons_of_neg (by simp), List.filter_eq_self.2 (fun y hy => by
          simpa using Nat.le_trans hx (Nat.le_of_lt (hs.1 y hy))),
        List.filter_eq_self.2 (fun y hy => by simpa using Nat.succ_le_of_lt (hs.1 y hy))]
    · rw [List.find?_cons_of_neg (by simpa using hx)] at h
      have he : x.1 < e.1 := Nat.lt_of_lt_of_le (Nat.lt_of_not_le hx)
        (by simpa using List.find?_some h)
      rw [List.filter_cons_of_neg (by simpa using hx), List.filter_cons_of_neg (by simp; omega),
        filter_ge_of_find? hs.2 h]

/-- The loop of `keysFrom` over a sorted list `S`, given enough iterations, appends the values
    of the entries of `S` with key at least `a`, in order. -/
private theorem keysFrom_loop (S : List (Nat × String)) (hs : S.Pairwise (fun x y => x.1 < y.1)) :
    ∀ (L : List Nat) (a : Nat) (out : Array String),
      (S.filter (fun e => a ≤ e.1)).length ≤ L.length →
      (Id.run (forIn L (out, S.find? (fun e => a ≤ e.1)) fun _ (st : Array String × _) =>
        match st.snd with
        | none => pure (ForInStep.done (st.fst, st.snd))
        | some (n, k) => pure (ForInStep.yield (st.fst.push k,
            S.find? (fun e => n + 1 ≤ e.1))))).fst.toList =
        out.toList ++ (S.filter (fun e => a ≤ e.1)).map (·.2)
  | [], a, out, hl => by
    simp [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hl), Id.run, pure]
  | _ :: L, a, out, hl => by
    rw [List.forIn_cons]
    cases hf : S.find? (fun e => a ≤ e.1) with
    | none =>
      have h0 : S.filter (fun e => a ≤ e.1) = [] :=
        List.filter_eq_nil_iff.2 fun x hx => by simpa using List.find?_eq_none.1 hf x hx
      rw [h0, List.map_nil, List.append_nil]
      rfl
    | some e =>
      have he := filter_ge_of_find? hs hf
      rw [he] at hl ⊢
      have ih := keysFrom_loop S hs L (e.1 + 1) (out.push e.2)
        (Nat.le_of_succ_le_succ (by simpa using hl))
      simpa [Id.run] using ih

/-- The keys `keysFrom` collects are the keys of the entries of `byInc` from `c` on, in
    increasing incarnation. -/
theorem keysFrom_eq {P : PureExpr} (m : IncMap P) (c : Nat) :
    keysFrom m c = (m.byInc.toList.filter (fun e => c ≤ e.1)).map (·.2) := by
  unfold keysFrom
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', treeMap_getEntryGT?_eq,
    treeMap_getEntryGE?_eq]
  have hs : m.byInc.toList.Pairwise (fun x y => x.1 < y.1) :=
    Std.TreeMap.ordered_keys_toList.imp fun h => Nat.compare_eq_lt.1 h
  have key := keysFrom_loop _ hs (List.range' 0 [:m.byInc.size].size) c #[] (by
    simpa [Std.Legacy.Range.size, Std.TreeMap.length_toList] using
      List.length_filter_le (fun e => decide (c ≤ e.fst)) m.byInc.toList)
  exact key

/-- **A well-formed incarnation map** under the ownership `own` (which variable key each
    allocated incarnation belongs to) and the bound `b` (the next incarnation to allocate): each
    variable is listed under its key at an allocated incarnation `0 < n < b` that it owns, and
    `byInc` is exactly the inverse of `byVar`. -/
@[expose] def IncWF (own : Nat → String) (b : Nat) (m : IncMap Expression) : Prop :=
  (∀ k x n, m.byVar[k]? = some (x, n) →
    toString x = k ∧ 0 < n ∧ n < b ∧ own n = k ∧ m.byInc[n]? = some k) ∧
  ∀ (n : Nat) (k : String), m.byInc[n]? = some k → ∃ x, m.byVar[k]? = some (x, n)

/-- The empty incarnation map is well formed under every ownership and bound. -/
theorem incWF_empty (own : Nat → String) (b : Nat) : IncWF own b ({} : IncMap Expression) :=
  ⟨fun _ _ _ h => by simp at h, fun _ _ h => by simp at h⟩

/-- A larger bound, and an ownership agreeing below the old bound, keep a map well formed. -/
theorem IncWF.mono {own own' : Nat → String} {b b' : Nat} {m : IncMap Expression}
    (h : IncWF own b m) (hb : b ≤ b') (ho : ∀ n, n < b → own' n = own n) : IncWF own' b' m :=
  ⟨fun k x n hk => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h.1 k x n hk
    exact ⟨h1, h2, Nat.lt_of_lt_of_le h3 hb, (ho n h3).trans h4, h5⟩, h.2⟩

/-- Setting `x` to an allocated incarnation it owns keeps a map well formed. -/
theorem IncWF.incSet {own : Nat → String} {b : Nat} {m : IncMap Expression}
    (h : IncWF own b m) {x : Expression.Ident} {n : Nat} (hn : 0 < n) (hb : n < b)
    (ho : own n = toString x) : IncWF own b (PassiveVCGen.incSet m x n) := by
  obtain ⟨hv, hi⟩ := h
  constructor
  · intro k y n' hk
    simp only [PassiveVCGen.incSet, Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq] at hk ⊢
    by_cases hkx : toString x = k
    · subst hkx
      simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      simp [hn, hb, ho]
    · rw [ite_eq_right hkx] at hk
      obtain ⟨h1, h2, h3, h4, h5⟩ := hv k y n' hk
      have hne : n ≠ n' := fun he => hkx (ho.symm.trans (he ▸ h4))
      refine ⟨h1, h2, h3, h4, ?_⟩
      rw [ite_eq_right hne]
      split
      · rename_i old _ hold
        rw [Std.TreeMap.getElem?_erase, ite_eq_right]
        · exact h5
        · intro he
          obtain ⟨-, -, -, ho', -⟩ := hv _ _ _ hold
          exact hkx (ho'.symm.trans ((Std.compare_eq_iff_eq.1 he) ▸ h4))
      · exact h5
  · intro n' k hk
    simp only [PassiveVCGen.incSet, Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq] at hk ⊢
    by_cases hnn : n = n'
    · subst hnn
      simp only [ite_true, Option.some.injEq] at hk
      subst hk
      simp
    · rw [ite_eq_right hnn] at hk
      have hk' : m.byInc[n']? = some k := by
        split at hk
        · rename_i old _ hold
          rw [Std.TreeMap.getElem?_erase] at hk
          split at hk
          · simp at hk
          · exact hk
        · exact hk
      obtain ⟨y, hy⟩ := hi n' k hk'
      refine ⟨y, ?_⟩
      have hkx : toString x ≠ k := by
        intro he
        subst he
        split at hk
        · rename_i old _ hold
          rw [Std.TreeMap.get?_eq_getElem?, hy] at hold
          cases hold
          simp at hk
        · rename_i hnone
          rw [Std.TreeMap.get?_eq_getElem?, hy] at hnone
          cases hnone
      rw [ite_eq_right hkx]
      exact hy

/-- In a well-formed map, `keysFrom m c` lists exactly the keys of the variables at an
    incarnation at least `c`. -/
theorem IncWF.mem_keysFrom {own : Nat → String} {b : Nat} {m : IncMap Expression}
    (h : IncWF own b m) (c : Nat) (k : String) :
    k ∈ keysFrom m c ↔ ∃ x n, m.byVar[k]? = some (x, n) ∧ c ≤ n := by
  rw [keysFrom_eq]
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨n, k'⟩, ⟨hm, hc⟩, rfl⟩
    obtain ⟨x, hx⟩ := h.2 n k' (Std.TreeMap.mem_toList_iff_getElem?_eq_some.1 hm)
    exact ⟨x, n, hx, hc⟩
  · rintro ⟨x, n, hx, hc⟩
    exact ⟨(n, k), ⟨Std.TreeMap.mem_toList_iff_getElem?_eq_some.2 (h.1 k x n hx).2.2.2.2, hc⟩, rfl⟩

end
end Core.PassiveVC
