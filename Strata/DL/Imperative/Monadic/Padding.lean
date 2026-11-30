/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Monadic.CompositionalEquiv
public import Strata.DL.Semantics.Monadic.VCGen.Stutter

/-! # Loop wrappers of the machine, for closing cut-point obligations

Every iteration of a structured loop wraps the loop's place in one more sequence with nothing
after it (`.seq _ []`): the loop rule continues a true guard as `.seq (.block …) [s]`, and
`.stmts [s] ρ` steps to `.seq (.stmt s ρ) []`. A loop head after `n` iterations sits under `n`
such wrappers (`padN n`). The wrappers are invisible to the run: under them a configuration steps
as without them (`MConfig.step_padN`), and a finished configuration leaves them in two steps per
wrapper.

`wpUntil_unpad` uses this to close a cut obligation stated at a configuration with any numbers of
wrappers (`plugCtx K c`, with `CfgFrame.pad` frames in the context `K`) from the obligation at the
same configuration without them (`strip K`), when the cut test and the invariant do not see the
wrappers. Its proof relates the machine with and without the wrappers at one place
(`PadRel`): at top level, or inside the caller configuration of the outermost call frame, and
steps both alike (`stepRel_top`, `stepRel_frame`) until a finished configuration leaves the
wrappers (`wpUntil_padN_terminal`, `wpUntil_padN_exiting`); `wpUntil_of_rel` transfers `wpUntil`
along that relation.

`wp_stepUntil_unpad` does the same for a cut obligation of the run up to the next cut, read with
divergence allowed (`stepUntil`, `untilPost`): the machine with and without the wrappers has equal
runs (`iter_padRel`), and `wp_iterUntil_of_rel` transfers the obligation along `PadRel`
(`wp_iterUntil_padRel`).

`erase` removes every wrapper of a configuration; it is the form in which a cut test can ignore
them.

Key definitions: `padN`, `CfgFrame`, `plugCtx`, `strip`, `erase`, `MConfig.leaf?`, `PadRel`.
Key theorems: `MConfig.step_padN`, `MConfig.step_plugCtx`, `stepRel_top`, `stepRel_frame`,
`wpUntil_padN_terminal`, `wpUntil_padN_exiting`, `wpUntil_unpad1`, `wpUntil_unpad`,
`iter_padRel`, `wp_iterUntil_padRel`, `wp_stepUntil_unpad`.
-/

namespace Imperative.Monadic

open Strata.Semantics.Monadic

public section

universe u v

section Generic
variable {P : PureExpr.{u}} {R : Runtime.{u, v} P}

/-- `c` wrapped in `n` sequences with nothing after it. -/
@[expose] def padN : Nat → MConfig P R (CmdExt P) → MConfig P R (CmdExt P)
  | 0, c => c
  | n + 1, c => padN n (.seq c [])

/-- A frame of a configuration context: a sequence with the statements after it, a block with its
    label and entry store, or `n` wrappers. -/
inductive CfgFrame (P : PureExpr.{u}) (R : Runtime.{u, v} P) : Type v where
  | seq (ss : List (Stmt P (CmdExt P)))
  | block (l : Option String) (σ : RStore P R)
  | pad (n : Nat)

/-- The configuration `c` in the context `K`, outermost frame first. -/
@[expose] def plugCtx : List (CfgFrame P R) → MConfig P R (CmdExt P) → MConfig P R (CmdExt P)
  | [], c => c
  | .seq ss :: K, c => .seq (plugCtx K c) ss
  | .block l σ :: K, c => .block l σ (plugCtx K c)
  | .pad n :: K, c => padN n (plugCtx K c)

/-- A context without its wrapper frames. -/
@[expose] def strip : List (CfgFrame P R) → List (CfgFrame P R)
  | [] => []
  | .pad _ :: K => strip K
  | f :: K => f :: strip K

/-- A configuration without its wrappers: every `.seq c []` is replaced by `c`. -/
@[expose] def erase : MConfig P R (CmdExt P) → MConfig P R (CmdExt P)
  | .seq c [] => erase c
  | .seq c (s :: ss) => .seq (erase c) (s :: ss)
  | .block l σ c => .block l σ (erase c)
  | c => c

/-- The statement and environment at the place of a structured configuration, through sequences
    and blocks. -/
@[expose] def MConfig.leaf? : MConfig P R (CmdExt P) → Option (Stmt P (CmdExt P) × REnv P R)
  | .stmt s ρ => some (s, ρ)
  | .seq c _ => c.leaf?
  | .block _ _ c => c.leaf?
  | _ => none

/-- One wrapper inside the others is one wrapper outside them. -/
theorem padN_succ' (n : Nat) (c : MConfig P R (CmdExt P)) :
    padN (n + 1) c = .seq (padN n c) [] := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact ih (.seq c [])

/-- A context of two parts plugs as the outer part around the inner one. -/
private theorem plugCtx_append (K₁ K₂ : List (CfgFrame P R)) (c : MConfig P R (CmdExt P)) :
    plugCtx (K₁ ++ K₂) c = plugCtx K₁ (plugCtx K₂ c) := by
  induction K₁ with
  | nil => rfl
  | cons f K ih => rcases f <;> simp only [List.cons_append, plugCtx, ih]

/-- An unfinished configuration under wrappers is unfinished. -/
private theorem nonFinal_padN (n : Nat) {c : MConfig P R (CmdExt P)} (h : c.NonFinal) :
    (padN n c).NonFinal := by
  cases n with
  | zero => exact h
  | succ n => rw [padN_succ']; exact MConfig.nonFinal_seq _ _

/-- An unfinished configuration in a context is unfinished. -/
private theorem nonFinal_plugCtx (K : List (CfgFrame P R)) {c : MConfig P R (CmdExt P)}
    (h : c.NonFinal) : (plugCtx K c).NonFinal := by
  induction K with
  | nil => exact h
  | cons f K ih =>
    rcases f with _ | _ | n
    · exact MConfig.nonFinal_seq _ _
    · exact MConfig.nonFinal_block _ _ _
    · exact nonFinal_padN n ih

/-- Wrappers keep the active command. -/
private theorem active_padN (n : Nat) (c : MConfig P R (CmdExt P)) :
    (padN n c).active = c.active := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact ih (.seq c [])

/-- Wrappers commute with completing the active command. -/
private theorem plug_padN (n : Nat) (c : MConfig P R (CmdExt P)) (ρ : REnv P R) :
    (padN n c).plug ρ = padN n (c.plug ρ) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact ih (.seq c [])

/-- A context keeps the active command. -/
private theorem active_plugCtx (K : List (CfgFrame P R)) (c : MConfig P R (CmdExt P)) :
    (plugCtx K c).active = c.active := by
  induction K with
  | nil => rfl
  | cons f K ih => rcases f with _ | _ | n <;> simp only [plugCtx, MConfig.active, active_padN, ih]

/-- A context commutes with completing the active command. -/
private theorem plug_plugCtx (K : List (CfgFrame P R)) (c : MConfig P R (CmdExt P)) (ρ : REnv P R) :
    (plugCtx K c).plug ρ = plugCtx K (c.plug ρ) := by
  induction K with
  | nil => rfl
  | cons f K ih => rcases f with _ | _ | n <;> simp only [plugCtx, MConfig.plug, plug_padN, ih]

/-- Wrappers keep the place of a configuration. -/
theorem leaf?_padN (n : Nat) (c : MConfig P R (CmdExt P)) : (padN n c).leaf? = c.leaf? := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact ih (.seq c [])

/-- A context keeps the place of a configuration. -/
theorem leaf?_plugCtx (K : List (CfgFrame P R)) (c : MConfig P R (CmdExt P)) :
    (plugCtx K c).leaf? = c.leaf? := by
  induction K with
  | nil => rfl
  | cons f K ih => rcases f with _ | _ | n <;> simp only [plugCtx, MConfig.leaf?, leaf?_padN, ih]

/-- Erasing the wrappers keeps the place of a configuration. -/
theorem leaf?_erase (c : MConfig P R (CmdExt P)) : (erase c).leaf? = c.leaf? := by
  induction c with
  | seq c ss ih => cases ss <;> simp only [erase, MConfig.leaf?, ih]
  | block l σ c ih => simp only [erase, MConfig.leaf?, ih]
  | _ => rfl

/-- Erasing removes the wrappers. -/
theorem erase_padN (n : Nat) (c : MConfig P R (CmdExt P)) : erase (padN n c) = erase c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact (ih (.seq c [])).trans rfl

/-- Erasing a configuration in a context reads the inner configuration only through its erasure. -/
theorem erase_plugCtx_congr (K : List (CfgFrame P R)) {c c' : MConfig P R (CmdExt P)}
    (h : erase c = erase c') : erase (plugCtx K c) = erase (plugCtx K c') := by
  induction K with
  | nil => exact h
  | cons f K ih =>
    rcases f with ss | _ | n
    · cases ss <;> simp only [plugCtx, erase, ih]
    · simp only [plugCtx, erase, ih]
    · simp only [plugCtx, erase_padN, ih]

/-- Mapping a step result by the identity leaves it. -/
private theorem CfgStep.map_id'' {C : Type v} (x : CfgStep P R C) :
    CfgStep.map R (fun c => c) x = x := by
  cases x <;> rfl

/-- The active command of a configuration of the place `K` under wrappers is that of the inner
    configuration. -/
private theorem active_stmt_plugCtx_padN (K : List (CfgFrame P R)) (n : Nat)
    (Y : MConfig P R (CmdExt P)) :
    MAnyConfig.active (.stmt (plugCtx K (padN n Y))) = Y.active :=
  (active_plugCtx K _).trans (active_padN n Y)

end Generic

variable {P : PureExpr.{u}} [HasOldIdent P] [HasFvar P] [HasFvars P] [DecidableEq P.Expr]
  [DecidableEq P.Ty] {Hdr : Type} [DecidableEq Hdr] [Inhabited Hdr] [ProcedureHeader P Hdr]
  [ProcedureTypeInstantiation P Hdr]

section Steps
variable (R : Runtime.{u, v} P) (π : String → Option (Procedure P (CmdExt P) Hdr))
  (mode : CallMode) (scope : String)

/-- An unfinished configuration steps under wrappers as without them. -/
theorem MConfig.step_padN (n : Nat) {c : MConfig P R (CmdExt P)} (h : c.NonFinal) :
    MConfig.step R π mode scope (padN n c) =
      CfgStep.map R (padN n) <$> MConfig.step R π mode scope c := by
  induction n generalizing c with
  | zero => exact (congrArg (· <$> _) (funext CfgStep.map_id'')).trans (id_map _) |>.symm
  | succ n ih =>
    rw [show padN (n + 1) c = padN n (.seq c []) from rfl, ih (MConfig.nonFinal_seq c []),
      MConfig.step_seq R π mode scope c [] h, Functor.map_map]
    exact congrArg (· <$> _) (funext fun x => by cases x <;> rfl)

/-- An unfinished configuration steps in a context as without it. -/
theorem MConfig.step_plugCtx (K : List (CfgFrame P R)) {c : MConfig P R (CmdExt P)}
    (h : c.NonFinal) :
    MConfig.step R π mode scope (plugCtx K c) =
      CfgStep.map R (plugCtx K) <$> MConfig.step R π mode scope c := by
  induction K with
  | nil => exact (congrArg (· <$> _) (funext CfgStep.map_id'')).trans (id_map _) |>.symm
  | cons f K ih =>
    rcases f with ss | ⟨l, σ⟩ | n
    · rw [plugCtx, MConfig.step_seq R π mode scope _ ss (nonFinal_plugCtx K h), ih,
        Functor.map_map]
      exact congrArg (· <$> _) (funext fun x => by cases x <;> rfl)
    · rw [plugCtx, MConfig.step_block R π mode scope l σ _ (nonFinal_plugCtx K h), ih,
        Functor.map_map]
      exact congrArg (· <$> _) (funext fun x => by cases x <;> rfl)
    · rw [plugCtx, MConfig.step_padN R π mode scope n (nonFinal_plugCtx K h), ih,
        Functor.map_map]
      exact congrArg (· <$> _) (funext fun x => by cases x <;> rfl)

end Steps


section Machine
variable (R : Runtime.{u, v} P) (π : String → Option (Procedure P (CmdExt P) Hdr))
  (mode : CallMode) (chk : R.Event → Bool)

/-- The machine with the wrappers `padN n` at the place `K`, and the machine without them: at top
    level, or inside the caller configuration of the outermost call frame. -/
inductive PadRel (K : List (CfgFrame P R)) (n : Nat) : Machine P R Hdr → Machine P R Hdr → Prop
  | top (sc : String) (Y : MConfig P R (CmdExt P)) :
      PadRel K n ⟨[], sc, .stmt (plugCtx K (padN n Y))⟩ ⟨[], sc, .stmt (plugCtx K Y)⟩
  | frame (frs : List (Frame P R Hdr)) (fr : Frame P R Hdr) (Y : MConfig P R (CmdExt P))
      (sc : String) (cur : MAnyConfig P R (CmdExt P)) (h : fr.caller = .stmt (plugCtx K Y)) :
      PadRel K n ⟨frs ++ [{ fr with caller := .stmt (plugCtx K (padN n Y)) }], sc, cur⟩
        ⟨frs ++ [fr], sc, cur⟩

omit [HasOldIdent P] [HasFvar P] [HasFvars P] [DecidableEq P.Expr] [DecidableEq P.Ty]
  [ProcedureHeader P Hdr] in
/-- Two runs of one computation followed by continuations that agree up to `Rel` agree up to
    `Rel`. -/
private theorem stepRel_bind {σ ε κ α β : Type v} {Rel : β → β → Prop} {γ : Type v}
    (x : M σ ε κ α) {k' k : α → M σ ε κ (β ⊕ γ)} (h : ∀ a s, StepRel Rel (k' a s) (k a s))
    (s : σ) : StepRel Rel ((x >>= k') s) ((x >>= k) s) := by
  rw [M.bind_apply, M.bind_apply]
  rcases x s with _ | ⟨_ | a, s'⟩
  · trivial
  · exact ⟨rfl, rfl⟩
  · exact h a s'

omit [HasOldIdent P] [HasFvar P] [HasFvars P] [DecidableEq P.Expr] [DecidableEq P.Ty]
  [ProcedureHeader P Hdr] [ProcedureTypeInstantiation P Hdr] in
/-- Replacing the pending events of a frame commutes with replacing its caller. -/
private theorem frame_pending_caller (fr : Frame P R Hdr) (c : MAnyConfig P R (CmdExt P))
    (p : List R.Event) :
    { ({ fr with caller := c } : Frame P R Hdr) with pending := p } =
      { ({ fr with pending := p } : Frame P R Hdr) with caller := c } := rfl

omit [HasOldIdent P] [HasFvar P] [HasFvars P] [DecidableEq P.Expr] [DecidableEq P.Ty]
  [ProcedureHeader P Hdr] [ProcedureTypeInstantiation P Hdr] in
/-- Delivering events to machines related inside their outermost frame keeps them related. -/
private theorem stepRel_deliver_frame {K : List (CfgFrame P R)} {n : Nat}
    (frs : List (Frame P R Hdr))
    (fr : Frame P R Hdr) (Y : MConfig P R (CmdExt P)) (sc : String)
    (c : MAnyConfig P R (CmdExt P)) (h : fr.caller = .stmt (plugCtx K Y)) (evs : List R.Event)
    (s : MState P R) :
    StepRel (PadRel R K n)
      ((Sum.inl <$> deliver R chk evs
        ⟨frs ++ [{ fr with caller := .stmt (plugCtx K (padN n Y)) }], sc, c⟩ :
          MachM R (Machine P R Hdr ⊕ Outcome P R)) s)
      ((Sum.inl <$> deliver R chk evs ⟨frs ++ [fr], sc, c⟩ :
          MachM R (Machine P R Hdr ⊕ Outcome P R)) s) := by
  cases frs with
  | nil =>
    refine ⟨?_, rfl⟩
    rw [frame_pending_caller]
    exact PadRel.frame [] _ Y sc c h
  | cons f frs => exact ⟨PadRel.frame ({ f with pending := f.pending ++ evs } :: frs) fr Y sc c h,
      rfl⟩

/-- **Related machines step alike at top level.** An unfinished configuration under the wrappers
    steps as without them. -/
theorem stepRel_top {K : List (CfgFrame P R)} {n : Nat} (sc : String)
    {Y : MConfig P R (CmdExt P)} (hY : Y.NonFinal) (s : MState P R) :
    StepRel (PadRel R K n)
      (Machine.step R π mode chk ⟨[], sc, .stmt (plugCtx K (padN n Y))⟩ s)
      (Machine.step R π mode chk ⟨[], sc, .stmt (plugCtx K Y)⟩ s) := by
  rw [Machine.step_nonFinal R π mode chk ⟨[], sc, .stmt (plugCtx K (padN n Y))⟩
      (nonFinal_plugCtx K (nonFinal_padN n hY)),
    Machine.step_nonFinal R π mode chk ⟨[], sc, .stmt (plugCtx K Y)⟩ (nonFinal_plugCtx K hY)]
  show StepRel _ ((CfgStep.map R MAnyConfig.stmt <$> MConfig.step R π mode sc
      (plugCtx K (padN n Y)) >>= _) s) ((CfgStep.map R MAnyConfig.stmt <$> MConfig.step R π mode sc
      (plugCtx K Y) >>= _) s)
  rw [MConfig.step_plugCtx R π mode sc K (nonFinal_padN n hY), MConfig.step_padN R π mode sc n hY,
    MConfig.step_plugCtx R π mode sc K hY]
  simp only [Functor.map_map, bind_map_left]
  refine stepRel_bind _ (fun r s₁ => ?_) s
  rcases r with ⟨c', evs⟩ | ⟨n₀, tyArgs, args, md, ρ⟩
  · show StepRel _ ((Sum.inl <$> (commit R chk evs >>= fun _ => pure _) :
        MachM R (Machine P R Hdr ⊕ Outcome P R)) s₁)
      ((Sum.inl <$> (commit R chk evs >>= fun _ => pure _) :
        MachM R (Machine P R Hdr ⊕ Outcome P R)) s₁)
    simp only [map_bind]
    refine stepRel_bind _ (fun _ _ => ?_) s₁
    exact ⟨PadRel.top sc c', rfl⟩
  · show StepRel _ (Machine.push R π _ n₀ tyArgs args md ρ s₁)
      (Machine.push R π _ n₀ tyArgs args md ρ s₁)
    unfold Machine.push
    cases Calls.typeInstantiatedCallee π n₀ tyArgs with
    | none => exact ⟨rfl, rfl⟩
    | some p =>
      refine stepRel_bind _ (fun σAO _ => ?_) s₁
      exact ⟨PadRel.frame (n := n) [] ⟨.stmt (plugCtx K Y), sc, p, args, σAO,
        preEvents R ρ.factory σAO md p⟩ Y n₀ (bodyStart R p.body ⟨σAO, ρ.factory⟩) rfl, rfl⟩


omit [HasOldIdent P] [HasFvar P] [HasFvars P] [DecidableEq P.Expr] [DecidableEq P.Ty]
  [ProcedureTypeInstantiation P Hdr] in
/-- Returning from the outermost call of related machines, or from a call above it. -/
private theorem stepRel_pop {K : List (CfgFrame P R)} {n : Nat} (frs : List (Frame P R Hdr))
    (fr : Frame P R Hdr) (Y : MConfig P R (CmdExt P)) (h : fr.caller = .stmt (plugCtx K Y))
    (σEnd : RStore P R) (s : MState P R) :
    match frs with
    | [] => StepRel (PadRel R K n)
        (Machine.pop R chk { fr with caller := .stmt (plugCtx K (padN n Y)) } [] σEnd s)
        (Machine.pop R chk fr [] σEnd s)
    | f :: frs' => StepRel (PadRel R K n)
        (Machine.pop R chk f (frs' ++ [{ fr with caller := .stmt (plugCtx K (padN n Y)) }]) σEnd s)
        (Machine.pop R chk f (frs' ++ [fr]) σEnd s) := by
  cases frs with
  | nil =>
    show StepRel _ ((M.ofOption (MAnyConfig.active (.stmt (plugCtx K (padN n Y)))) >>= _) s)
      ((M.ofOption fr.caller.active >>= _) s)
    rw [active_stmt_plugCtx_padN, h, show MAnyConfig.active (.stmt (plugCtx K Y)) = Y.active from
      active_stmt_plugCtx_padN K 0 Y]
    refine stepRel_bind _ (fun a s₁ => ?_) s
    obtain ⟨_, ρc⟩ := a
    refine stepRel_bind _ (fun σ' s₂ => ?_) s₁
    show StepRel _ ((Sum.inl <$> (commit R chk _ >>= fun _ => pure _) :
        MachM R (Machine P R Hdr ⊕ Outcome P R)) s₂)
      ((Sum.inl <$> (commit R chk _ >>= fun _ => pure _) :
        MachM R (Machine P R Hdr ⊕ Outcome P R)) s₂)
    simp only [map_bind]
    refine stepRel_bind _ (fun _ _ => ?_) s₂
    refine ⟨?_, rfl⟩
    show PadRel R K n ⟨[], fr.callerScope, .stmt ((plugCtx K (padN n Y)).plug _)⟩
      ⟨[], fr.callerScope, .stmt ((plugCtx K Y).plug _)⟩
    rw [plug_plugCtx, plug_padN, plug_plugCtx]
    exact PadRel.top _ _
  | cons f frs' =>
    refine stepRel_bind _ (fun a s₁ => ?_) s
    obtain ⟨_, ρc⟩ := a
    refine stepRel_bind _ (fun σ' s₂ => ?_) s₁
    exact stepRel_deliver_frame R chk frs' fr Y _ _ h _ s₂

/-- **Related machines step alike inside their outermost frame.** -/
theorem stepRel_frame {K : List (CfgFrame P R)} {n : Nat} (frs : List (Frame P R Hdr))
    (fr : Frame P R Hdr) (Y : MConfig P R (CmdExt P)) (sc : String)
    (cur : MAnyConfig P R (CmdExt P))
    (h : fr.caller = .stmt (plugCtx K Y)) (s : MState P R) :
    StepRel (PadRel R K n)
      (Machine.step R π mode chk
        ⟨frs ++ [{ fr with caller := .stmt (plugCtx K (padN n Y)) }], sc, cur⟩ s)
      (Machine.step R π mode chk ⟨frs ++ [fr], sc, cur⟩ s) := by
  have hnf : cur.NonFinal → StepRel (PadRel R K n)
      (Machine.step R π mode chk
        ⟨frs ++ [{ fr with caller := .stmt (plugCtx K (padN n Y)) }], sc, cur⟩ s)
      (Machine.step R π mode chk ⟨frs ++ [fr], sc, cur⟩ s) := fun hc => by
    rw [Machine.step_nonFinal R π mode chk
        ⟨frs ++ [({ fr with caller := .stmt (plugCtx K (padN n Y)) } : Frame P R Hdr)], sc, cur⟩
        hc, Machine.step_nonFinal R π mode chk (⟨frs ++ [fr], sc, cur⟩ : Machine P R Hdr) hc]
    refine stepRel_bind _ (fun r s₁ => ?_) s
    rcases r with ⟨c', evs⟩ | ⟨n₀, tyArgs, args, md, ρ⟩
    · exact stepRel_deliver_frame R chk frs fr Y sc c' h evs s₁
    · show StepRel _ (Machine.push R π _ n₀ tyArgs args md ρ s₁)
        (Machine.push R π _ n₀ tyArgs args md ρ s₁)
      unfold Machine.push
      cases Calls.typeInstantiatedCallee π n₀ tyArgs with
      | none => exact ⟨rfl, rfl⟩
      | some p =>
        refine stepRel_bind _ (fun σAO _ => ?_) s₁
        exact ⟨PadRel.frame (⟨cur, sc, p, args, σAO, preEvents R ρ.factory σAO md p⟩ :: frs) fr Y n₀
          (bodyStart R p.body ⟨σAO, ρ.factory⟩) h, rfl⟩
  rcases cur with c | c
  · rcases c with _ | _ | ρ' | ⟨l, ρ'⟩ | _ | _
    · exact hnf (MConfig.nonFinal_stmt _ _)
    · exact hnf (MConfig.nonFinal_stmts _ _)
    · have hp := stepRel_pop R chk (n := n) frs fr Y h ρ'.store s
      cases frs <;> exact hp
    · cases frs <;> exact ⟨rfl, rfl⟩
    · exact hnf (MConfig.nonFinal_block _ _ _)
    · exact hnf (MConfig.nonFinal_seq _ _)
  · rcases c with _ | _ | ρ'
    · exact hnf nofun
    · exact hnf nofun
    · cases frs with
      | nil => exact stepRel_pop R chk (n := n) [] fr Y h (fr.entry.project ρ'.store) s
      | cons f frs' =>
        exact stepRel_pop R chk (n := n) (f :: frs') fr Y h (f.entry.project ρ'.store) s


/-- Two machines related by the wrappers `padN n` at the place `K` step alike, except at the top
    level with a terminal or an exiting configuration at that place. -/
private theorem padRel_cases {K : List (CfgFrame P R)} {n : Nat} {m' m : Machine P R Hdr}
    (hr : PadRel R K n m' m) :
    (∀ s, StepRel (PadRel R K n) (Machine.step R π mode chk m' s)
      (Machine.step R π mode chk m s)) ∨
    (∃ sc ρ, m' = ⟨[], sc, .stmt (plugCtx K (padN n (.terminal ρ)))⟩ ∧
      m = ⟨[], sc, .stmt (plugCtx K (.terminal ρ))⟩) ∨
    (∃ sc l ρ, m' = ⟨[], sc, .stmt (plugCtx K (padN n (.exiting l ρ)))⟩ ∧
      m = ⟨[], sc, .stmt (plugCtx K (.exiting l ρ))⟩) := by
  rcases hr with ⟨sc, Y⟩ | ⟨frs, fr, Y, sc, cur, hfr⟩
  · rcases Y with _ | _ | ρ | ⟨l, ρ⟩ | _ | _
    · exact .inl (stepRel_top R π mode chk sc (MConfig.nonFinal_stmt _ _))
    · exact .inl (stepRel_top R π mode chk sc (MConfig.nonFinal_stmts _ _))
    · exact .inr (.inl ⟨sc, ρ, rfl, rfl⟩)
    · exact .inr (.inr ⟨sc, l, ρ, rfl, rfl⟩)
    · exact .inl (stepRel_top R π mode chk sc (MConfig.nonFinal_block _ _ _))
    · exact .inl (stepRel_top R π mode chk sc (MConfig.nonFinal_seq _ _))
  · exact .inl (stepRel_frame R π mode chk frs fr Y sc cur hfr)

section Unwind
variable {cut : Machine P R Hdr → Prop} {J : Machine P R Hdr → MState P R → Prop}
  {post : Outcome P R → MState P R → Prop} {E : EPost (MState P R) PEmpty.{v + 1} R.Event}

/-- One silent step at top level: an unfinished configuration that steps to `c'` with no events
    reaches the machine at `c'` in the same state. -/
private theorem wpUntil_of_step_pure (K : List (CfgFrame P R)) (sc : String)
    {c c' : MConfig P R (CmdExt P)}
    (hc : c.NonFinal) (hstep : MConfig.step R π mode sc c = pure (.next c' [])) {s : MState P R}
    (h : (cut ⟨[], sc, .stmt (plugCtx K c')⟩ ∧ J ⟨[], sc, .stmt (plugCtx K c')⟩ s) ∨
      (¬ cut ⟨[], sc, .stmt (plugCtx K c')⟩ ∧
        wpUntil (Machine.step R π mode chk) cut J post E ⟨[], sc, .stmt (plugCtx K c')⟩ s)) :
    wpUntil (Machine.step R π mode chk) cut J post E ⟨[], sc, .stmt (plugCtx K c)⟩ s := by
  rw [wpUntil_eq, Machine.step_nonFinal R π mode chk ⟨[], sc, .stmt (plugCtx K c)⟩
    (nonFinal_plugCtx K hc)]
  show wp (CfgStep.map R MAnyConfig.stmt <$> MConfig.step R π mode sc (plugCtx K c) >>= _) _ E s
  rw [MConfig.step_plugCtx R π mode sc K hc, hstep]
  exact h

/-- **Leaving the wrappers of a finished configuration.** From a finished configuration under
    wrappers at top level, the machine reaches it without the wrappers, through configurations
    that are not cuts. -/
theorem wpUntil_padN_terminal (K : List (CfgFrame P R)) (sc : String) (ρ : REnv P R)
    (hnc : ∀ k, ¬ cut ⟨[], sc, .stmt (plugCtx K (padN k (.stmts [] ρ)))⟩ ∧
      ¬ cut ⟨[], sc, .stmt (plugCtx K (padN k (.terminal ρ)))⟩) (n : Nat) {s : MState P R}
    (h : wpUntil (Machine.step R π mode chk) cut J post E ⟨[], sc, .stmt (plugCtx K (.terminal ρ))⟩
      s) :
    wpUntil (Machine.step R π mode chk) cut J post E
      ⟨[], sc, .stmt (plugCtx K (padN n (.terminal ρ)))⟩ s := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have e : ∀ c, plugCtx K (padN n c) = plugCtx (K ++ [.pad n]) c := fun c =>
      (plugCtx_append K [.pad n] c).symm
    rw [show padN (n + 1) (.terminal ρ) = padN n (.seq (.terminal ρ) []) from rfl, e]
    refine wpUntil_of_step_pure R π mode chk _ sc (MConfig.nonFinal_seq _ _) rfl (.inr ⟨?_, ?_⟩)
    · rw [← e]; exact (hnc n).1
    · refine wpUntil_of_step_pure R π mode chk _ sc (MConfig.nonFinal_stmts _ _) rfl (.inr ⟨?_, ?_⟩)
      · rw [← e]; exact (hnc n).2
      · rw [← e]; exact ih

/-- **Leaving the wrappers of an exiting configuration.** -/
theorem wpUntil_padN_exiting (K : List (CfgFrame P R)) (sc l : String) (ρ : REnv P R)
    (hnc : ∀ k, ¬ cut ⟨[], sc, .stmt (plugCtx K (padN k (.exiting l ρ)))⟩) (n : Nat)
    {s : MState P R}
    (h : wpUntil (Machine.step R π mode chk) cut J post E
      ⟨[], sc, .stmt (plugCtx K (.exiting l ρ))⟩ s) :
    wpUntil (Machine.step R π mode chk) cut J post E
      ⟨[], sc, .stmt (plugCtx K (padN n (.exiting l ρ)))⟩ s := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have e : ∀ c, plugCtx K (padN n c) = plugCtx (K ++ [.pad n]) c := fun c =>
      (plugCtx_append K [.pad n] c).symm
    rw [show padN (n + 1) (.exiting l ρ) = padN n (.seq (.exiting l ρ) []) from rfl, e]
    refine wpUntil_of_step_pure R π mode chk _ sc (MConfig.nonFinal_seq _ _) rfl (.inr ⟨?_, ?_⟩)
    · rw [← e]; exact hnc n
    · rw [← e]; exact ih

/-- **Removing the wrappers at one place.** When the cut test and the invariant do not see the
    wrappers `padN n` at the place `K`, and no finished configuration there is a cut, the
    obligation from the machine without the wrappers gives the obligation with them. -/
theorem wpUntil_unpad1 (K : List (CfgFrame P R)) (n : Nat)
    (hcut : ∀ m' m, PadRel R K n m' m → (cut m' ↔ cut m))
    (hJ : ∀ m' m s, PadRel R K n m' m → J m s → J m' s)
    (hnc : ∀ sc k ρ, ¬ cut ⟨[], sc, .stmt (plugCtx K (padN k (.stmts [] ρ)))⟩ ∧
      ¬ cut ⟨[], sc, .stmt (plugCtx K (padN k (.terminal ρ)))⟩ ∧
      ∀ l, ¬ cut ⟨[], sc, .stmt (plugCtx K (padN k (.exiting l ρ)))⟩)
    {sc : String} {Y : MConfig P R (CmdExt P)} {s : MState P R}
    (h : wpUntil (Machine.step R π mode chk) cut J post E ⟨[], sc, .stmt (plugCtx K Y)⟩ s) :
    wpUntil (Machine.step R π mode chk) cut J post E ⟨[], sc, .stmt (plugCtx K (padN n Y))⟩ s := by
  refine wpUntil_of_rel _ cut J post E (PadRel R K n) hcut hJ (fun m' m hr => ?_) h _
    (PadRel.top sc Y)
  rcases padRel_cases R π mode chk hr with h' | ⟨sc, ρ, rfl, rfl⟩ | ⟨sc, l, ρ, rfl, rfl⟩
  · exact .inl h'
  · exact .inr fun _ h => wpUntil_padN_terminal R π mode chk K sc ρ
      (fun k => ⟨(hnc sc k ρ).1, (hnc sc k ρ).2.1⟩) n h
  · exact .inr fun _ h => wpUntil_padN_exiting R π mode chk K sc l ρ
      (fun k => (hnc sc k ρ).2.2 l) n h

/-- **Removing every wrapper of a context.** When, at every place, the cut test and the invariant
    do not see wrappers and no finished configuration is a cut, the obligation from the machine
    at `plugCtx (K₁ ++ strip K) c` gives the obligation at `plugCtx (K₁ ++ K) c`. -/
theorem wpUntil_unpad
    (hcut : ∀ K n m' m, PadRel R K n m' m → (cut m' ↔ cut m))
    (hJ : ∀ K n m' m s, PadRel R K n m' m → J m s → J m' s)
    (hnc : ∀ K sc k ρ, ¬ cut ⟨[], sc, .stmt (plugCtx K (padN k (.stmts [] ρ)))⟩ ∧
      ¬ cut ⟨[], sc, .stmt (plugCtx K (padN k (.terminal ρ)))⟩ ∧
      ∀ l, ¬ cut ⟨[], sc, .stmt (plugCtx K (padN k (.exiting l ρ)))⟩)
    (K : List (CfgFrame P R)) :
    ∀ (K₁ : List (CfgFrame P R)) (sc : String) (c : MConfig P R (CmdExt P)) (s : MState P R),
      wpUntil (Machine.step R π mode chk) cut J post E
        ⟨[], sc, .stmt (plugCtx (K₁ ++ strip K) c)⟩ s →
      wpUntil (Machine.step R π mode chk) cut J post E ⟨[], sc, .stmt (plugCtx (K₁ ++ K) c)⟩ s := by
  induction K with
  | nil => exact fun _ _ _ _ h => h
  | cons f K ih =>
    intro K₁ sc c s h
    rcases f with ss | ⟨l, σ⟩ | n
    · have := ih (K₁ ++ [.seq ss]) sc c s (by simpa [strip, List.append_assoc] using h)
      simpa [List.append_assoc] using this
    · have := ih (K₁ ++ [.block l σ]) sc c s (by simpa [strip, List.append_assoc] using h)
      simpa [List.append_assoc] using this
    · rw [plugCtx_append, plugCtx]
      refine wpUntil_unpad1 R π mode chk K₁ n (hcut K₁ n) (hJ K₁ n) (hnc K₁) ?_
      rw [← plugCtx_append]
      exact ih K₁ sc c s h

end Unwind

section Until
variable {J : Machine P R Hdr → MState P R → Prop} {post : Outcome P R → MState P R → Prop}
  {E : EPost (MState P R) PEmpty.{v + 1} R.Event}

/-- A computation from the machine at `plugCtx K c` that satisfies the machine's one-step equation
    there is unchanged by a silent step of `c`. -/
private theorem run_of_step_pure {γ : Type v} (Kr : Machine P R Hdr → MachM R γ)
    (fin : Outcome P R → γ)
    (K : List (CfgFrame P R)) (sc : String) {c c' : MConfig P R (CmdExt P)} (hc : c.NonFinal)
    (hstep : MConfig.step R π mode sc c = pure (.next c' []))
    (hK : Kr ⟨[], sc, .stmt (plugCtx K c)⟩ =
      Machine.step R π mode chk ⟨[], sc, .stmt (plugCtx K c)⟩ >>= iterKr R Kr fin) :
    Kr ⟨[], sc, .stmt (plugCtx K c)⟩ = Kr ⟨[], sc, .stmt (plugCtx K c')⟩ := by
  rw [hK, Machine.step_nonFinal R π mode chk ⟨[], sc, .stmt (plugCtx K c)⟩
    (nonFinal_plugCtx K hc)]
  show CfgStep.map R MAnyConfig.stmt <$> MConfig.step R π mode sc (plugCtx K c) >>= _ >>= _ = _
  rw [MConfig.step_plugCtx R π mode sc K hc, hstep]
  simp only [map_pure, pure_bind, CfgStep.map, Machine.afterStep, deliver_nil]
  rfl

/-- **Leaving the wrappers of a finished configuration**, for a computation that satisfies the
    machine's one-step equation at the machine states `ok` accepts. -/
private theorem run_padN_terminal {γ : Type v} (Kr : Machine P R Hdr → MachM R γ)
    (fin : Outcome P R → γ)
    (ok : Machine P R Hdr → Prop)
    (hK : ∀ m, ok m → Kr m = Machine.step R π mode chk m >>= iterKr R Kr fin)
    (K : List (CfgFrame P R)) (sc : String) (ρ : REnv P R)
    (hnc : ∀ k, ok ⟨[], sc, .stmt (plugCtx K (padN k (.stmts [] ρ)))⟩ ∧
      ok ⟨[], sc, .stmt (plugCtx K (padN k (.terminal ρ)))⟩) (n : Nat) :
    Kr ⟨[], sc, .stmt (plugCtx K (padN n (.terminal ρ)))⟩ =
      Kr ⟨[], sc, .stmt (plugCtx K (.terminal ρ))⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : ∀ c, plugCtx K (padN n c) = plugCtx (K ++ [.pad n]) c := fun c =>
      (plugCtx_append K [.pad n] c).symm
    rw [show padN (n + 1) (.terminal ρ) = padN n (.seq (.terminal ρ) []) from rfl, e,
      run_of_step_pure R π mode chk Kr fin _ sc (MConfig.nonFinal_seq _ _) rfl
        (hK _ (by rw [← e]; exact (hnc (n + 1)).2)),
      run_of_step_pure R π mode chk Kr fin _ sc (MConfig.nonFinal_stmts _ _) rfl
        (hK _ (by rw [← e]; exact (hnc n).1)), ← e]
    exact ih

/-- **Leaving the wrappers of an exiting configuration**, for a computation that satisfies the
    machine's one-step equation at the machine states `ok` accepts. -/
private theorem run_padN_exiting {γ : Type v} (Kr : Machine P R Hdr → MachM R γ)
    (fin : Outcome P R → γ)
    (ok : Machine P R Hdr → Prop)
    (hK : ∀ m, ok m → Kr m = Machine.step R π mode chk m >>= iterKr R Kr fin)
    (K : List (CfgFrame P R)) (sc l : String) (ρ : REnv P R)
    (hnc : ∀ k, ok ⟨[], sc, .stmt (plugCtx K (padN k (.exiting l ρ)))⟩) (n : Nat) :
    Kr ⟨[], sc, .stmt (plugCtx K (padN n (.exiting l ρ)))⟩ =
      Kr ⟨[], sc, .stmt (plugCtx K (.exiting l ρ))⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : ∀ c, plugCtx K (padN n c) = plugCtx (K ++ [.pad n]) c := fun c =>
      (plugCtx_append K [.pad n] c).symm
    rw [show padN (n + 1) (.exiting l ρ) = padN n (.seq (.exiting l ρ) []) from rfl, e,
      run_of_step_pure R π mode chk Kr fin _ sc (MConfig.nonFinal_seq _ _) rfl
        (hK _ (by rw [← e]; exact hnc (n + 1))), ← e]
    exact ih

/-- The machine run up to a cut satisfies the machine's one-step equation at the machine states
    that are not cuts. -/
private theorem iterUntil_step_eq (cut : Machine P R Hdr → Bool) (m : Machine P R Hdr)
    (hc : cut m = false) :
    iterUntil (Machine.step R π mode chk) cut m =
      Machine.step R π mode chk m >>=
        iterKr R (iterUntil (Machine.step R π mode chk) cut) .inr := by
  rw [iterUntil_of_not_cut _ cut hc]
  congr 1
  funext x
  cases x <;> rfl

/-- The machine with the wrappers `padN n` at the place `K` and the machine without them have
    equal runs. -/
theorem iter_padRel (K : List (CfgFrame P R)) (n : Nat) {m' m : Machine P R Hdr}
    (hr : PadRel R K n m' m) (s : MState P R) :
    iter (Machine.step R π mode chk) m' s = iter (Machine.step R π mode chk) m s := by
  have hK : ∀ m, True → mrun R π mode chk m =
      Machine.step R π mode chk m >>= iterKr R (mrun R π mode chk) id :=
    fun m _ => by
      rw [mrun, iter.eq_1]
      congr 1
      funext x
      cases x <;> rfl
  refine iter_eq_of_rel _ (PadRel R K n) (fun m' m hr => ?_) hr s
  rcases padRel_cases R π mode chk hr with h' | ⟨sc, ρ, rfl, rfl⟩ | ⟨sc, l, ρ, rfl, rfl⟩
  · exact .inl h'
  · exact .inr fun s => congrFun (run_padN_terminal R π mode chk _ id _ hK K sc ρ
      (fun _ => ⟨trivial, trivial⟩) n) s
  · exact .inr fun s => congrFun (run_padN_exiting R π mode chk _ id _ hK K sc l ρ
      (fun _ => trivial) n) s

/-- **Removing the wrappers at one place, up to the next cut.** When the cut test and the
    invariant do not see the wrappers `padN n` at the place `K`, and no finished configuration
    there is a cut, `untilPost` of the run up to the next cut from the machine without the
    wrappers gives it from the machine with them; divergence must be allowed. -/
theorem wp_iterUntil_padRel (cut : Machine P R Hdr → Bool) (K : List (CfgFrame P R)) (n : Nat)
    (hcut : ∀ m' m, PadRel R K n m' m → cut m' = cut m)
    (hJ : ∀ m' m s, PadRel R K n m' m → J m s → J m' s)
    (hnc : ∀ sc k ρ, cut ⟨[], sc, .stmt (plugCtx K (padN k (.stmts [] ρ)))⟩ = false ∧
      cut ⟨[], sc, .stmt (plugCtx K (padN k (.terminal ρ)))⟩ = false ∧
      ∀ l, cut ⟨[], sc, .stmt (plugCtx K (padN k (.exiting l ρ)))⟩ = false)
    (hdv : E.2 ⟨⟩) {m' m : Machine P R Hdr} (hr : PadRel R K n m' m) {s : MState P R}
    (h : wp (iterUntil (Machine.step R π mode chk) cut m)
      (untilPost (Machine.step R π mode chk) J post) E s) :
    wp (iterUntil (Machine.step R π mode chk) cut m')
      (untilPost (Machine.step R π mode chk) J post) E s := by
  have hK : ∀ m, cut m = false → iterUntil (Machine.step R π mode chk) cut m =
      Machine.step R π mode chk m >>= iterKr R (iterUntil (Machine.step R π mode chk) cut) .inr :=
    iterUntil_step_eq R π mode chk cut
  refine wp_iterUntil_of_rel _ cut J post E hdv (PadRel R K n) hcut hJ
    (fun m' m s hr => iter_padRel R π mode chk K n hr s) (fun m' m hr _ => ?_) hr h
  rcases padRel_cases R π mode chk hr with h' | ⟨sc, ρ, rfl, rfl⟩ | ⟨sc, l, ρ, rfl, rfl⟩
  · exact .inl h'
  · exact .inr fun s => congrFun (run_padN_terminal R π mode chk _ _ _ hK K sc ρ
      (fun k => ⟨(hnc sc k ρ).1, (hnc sc k ρ).2.1⟩) n) s
  · exact .inr fun s => congrFun (run_padN_exiting R π mode chk _ _ _ hK K sc l ρ
      (fun k => (hnc sc k ρ).2.2 l) n) s

/-- **Removing every wrapper of a context, for a cut obligation.** When, at every place, the cut
    test and the invariant do not see wrappers and no finished configuration is a cut, the cut
    obligation from the machine at `plugCtx (K₁ ++ strip K) c`, for an unfinished `c`, gives the
    obligation at `plugCtx (K₁ ++ K) c`; divergence must be allowed. -/
theorem wp_stepUntil_unpad (cut : Machine P R Hdr → Bool)
    (hcut : ∀ K n m' m, PadRel R K n m' m → cut m' = cut m)
    (hJ : ∀ K n m' m s, PadRel R K n m' m → J m s → J m' s)
    (hnc : ∀ K sc k ρ, cut ⟨[], sc, .stmt (plugCtx K (padN k (.stmts [] ρ)))⟩ = false ∧
      cut ⟨[], sc, .stmt (plugCtx K (padN k (.terminal ρ)))⟩ = false ∧
      ∀ l, cut ⟨[], sc, .stmt (plugCtx K (padN k (.exiting l ρ)))⟩ = false)
    (hdv : E.2 ⟨⟩) (K : List (CfgFrame P R)) :
    ∀ (K₁ : List (CfgFrame P R)) (sc : String) (c : MConfig P R (CmdExt P)) (s : MState P R),
      c.NonFinal →
      wp (stepUntil (Machine.step R π mode chk) cut ⟨[], sc, .stmt (plugCtx (K₁ ++ strip K) c)⟩)
        (untilPost (Machine.step R π mode chk) J post) E s →
      wp (stepUntil (Machine.step R π mode chk) cut ⟨[], sc, .stmt (plugCtx (K₁ ++ K) c)⟩)
        (untilPost (Machine.step R π mode chk) J post) E s := by
  induction K with
  | nil => exact fun _ _ _ _ _ h => h
  | cons f K ih =>
    intro K₁ sc c s hc h
    rcases f with ss | ⟨l, σ⟩ | n
    · have := ih (K₁ ++ [.seq ss]) sc c s hc (by simpa [strip, List.append_assoc] using h)
      simpa [List.append_assoc] using this
    · have := ih (K₁ ++ [.block l σ]) sc c s hc (by simpa [strip, List.append_assoc] using h)
      simpa [List.append_assoc] using this
    · rw [plugCtx_append, plugCtx]
      refine wp_stepUntil_of_rel _ cut _ E (PadRel R K₁ n)
        (stepRel_top R π mode chk sc (nonFinal_plugCtx K hc))
        (fun _ _ _ hr h => wp_iterUntil_padRel R π mode chk cut K₁ n (hcut K₁ n) (hJ K₁ n)
          (hnc K₁) hdv hr h) ?_
      rw [← plugCtx_append]
      exact ih K₁ sc c s hc h

end Until

end Machine

end -- public section

end Imperative.Monadic
