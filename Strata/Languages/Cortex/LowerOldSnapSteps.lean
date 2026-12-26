/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.LowerOldSnapSim
import all Strata.Languages.Cortex.LowerOld
import all Strata.Languages.Cortex.LowerOldSnapProps
import all Strata.Languages.Cortex.LowerOldSnapSim
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.AST
import all Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.Location
import all Strata.Languages.Cortex.TypedRunProps
import all Strata.Languages.Cortex.CopyAssignedInputsSim
import Strata.Languages.Cortex.SemanticsProps
import Strata.Languages.Cortex.SafeRefsProps
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsCall
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsProc
import Strata.DL.Lambda.LExprWFProps
import Strata.DL.Util.Nodup
import all Strata.DL.Lambda.LExpr
import all Strata.Languages.Core.Identifiers

/-! # The steps of a body with snapshots and of its lowering

The commands that a body with snapshots runs as they are (`plainOK`) run in a state that agrees
off the ghosts; a snapshot is simulated by the writes of its ghosts and its flag, and the `init` of
a local read at a snapshot by the `init` and the declarations of its ghosts.

## Key theorems

- `plain_cmd`, `plain_throw`: the commands that run as they are.
- `snapSt_plain`: such a command keeps the simulation of the states (`SnapSt`).
-/

namespace Cortex.LowerOld

open Imperative Lambda Cortex.Sem
open CopyAssignedInputs (SameCond EvRel)
open Cortex.HeapExplicit (TypedStore declAnn GlobalsAnn CallArgsTyped evalCmdE_init evalCmdE_set
  initStates_bound initStates_keepBound initStates_keep
  written_only)

public section

/-! ## The commands that run as they are -/

section Plain

variable {Γ : UnorderedProgram} {f : Fac}

theorem nameOK_notGH {ls : List String} {y : Core.CoreIdent} (h : nameOK ls y = true) :
    ¬ GH y := by
  rw [not_GH]
  obtain ⟨hg, -⟩ := nameOK_iff.1 h
  cases hl : labelOf? y with
  | some r =>
    obtain ⟨l, x⟩ := r
    rw [labelOf?_sound hl, labelIdent_eq]; exact ghostStr_oldIdent _
  | none =>
    cases ho : oldOf? y with
    | some x => rw [oldOf?_sound ho]; exact ghostStr_oldIdent _
    | none => exact hg y (by simp [baseNames, hl, ho])

/-- Stores that agree off the ghosts bind a name that reads no ghost and no snapshot label alike
under the time stamps of agreeing states. -/
theorem bindAg_gen {ls : List String} {s t : CState} (h : SnapAg ls s t) {σs σt : Store}
    (hσ : ∀ z, ghostStr z.name = false → σt z = σs z) {y : Core.CoreIdent}
    (hy : nameOK ls y = true) : t.times.bind σt y = s.times.bind σs y := by
  obtain ⟨hg, hl⟩ := nameOK_iff.1 hy
  unfold Stamps.bind
  cases hlb : labelOf? y with
  | some r =>
    obtain ⟨l, x⟩ := r
    simp only [h.tsnap l, h.ssnap l (hl _ hlb)]
    exact hσ _ (hg _ (by simp [baseNames, hlb]))
  | none =>
    cases ho : oldOf? y with
    | some x =>
      simp only [EntryVals.read, h.entry]
      rw [hσ x (hg x (by simp [baseNames, hlb, ho]))]
    | none => exact hσ y (hg y (by simp [baseNames, hlb, ho]))

/-- An erasure whose names read no ghost and no snapshot label has the same value in the stores of
a check of agreeing states. -/
theorem eval_bindAg {ls : List String} {s t : CState} (h : SnapAg ls s t)
    {e : Core.Expression.Expr}
    (he : ∀ y ∈ HasFvars.getFvars (P := Core.Expression) e, nameOK ls y = true) :
    Core.Expression.eval f (BS t) e = Core.Expression.eval f (BS s) e :=
  LExpr.denoteEval_congr (T := Core.CoreLParams) (M := f) _ fun x _ hx => bindAg h (he x (by
    simp only [HasFvars.getFvars]; rw [Lambda.getVars_eq_freeVars_idents]
    exact List.mem_map.2 ⟨_, hx, rfl⟩))

/-- The facts of a base command that runs as is. -/
theorem plainOK_cmd {ls : List String} {ent : List Core.CoreIdent}
    {rs : List (String × Core.CoreIdent)} {k : Cmd CortexExpression}
    (h : plainOK Γ ls ent rs (.cmd k) = true) :
    cmdHasRead k Γ.sfReads = false ∧
    ((checkCond? (.cmd k)).isSome = true ∨ (eraseCmd Γ k).readsHeap = false) ∧
    (∀ e ∈ IRCmd.exprs (.cmd k), ∀ y ∈ cfvs Γ e, nameOK ls y = true) ∧
    (∀ x ∈ IRCmd.updated (.cmd k), ¬ GH x) ∧ (∀ x ∈ IRCmd.declared (.cmd k), ¬ GH x) ∧
    ∀ l e md, k = .set l e md → (CortexExpression.toIdent? l).isSome = true := by
  simp only [plainOK, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true]
    at h
  obtain ⟨⟨⟨hs, hr, hc⟩, he⟩, ha⟩ := h
  refine ⟨hr, hc, he, fun x hx => ?_, fun x hx => ?_, fun l e md hk => ?_⟩
  · cases k with
    | set l e md =>
      cases l <;> simp_all [IRCmd.updated, Location.assigned, assignedNames, not_GH]
    | _ => simp [IRCmd.updated] at hx
  · cases k with
    | init y t e md => simp_all [IRCmd.declared, assignedNames, not_GH]
    | _ => simp [IRCmd.declared] at hx
  · subst hk; exact hs

/-- **A base command that runs as is runs in an agreeing state**, to an agreeing state, with
events whose conditions have the same values; it keeps the ghosts of the second state and the time
stamps. -/
theorem plain_cmd {ls : List String} {ent : List Core.CoreIdent}
    {rs : List (String × Core.CoreIdent)} {s t : CState} (hag : SnapAg ls s t)
    {k : Cmd CortexExpression} (hp : plainOK Γ ls ent rs (.cmd k) = true) {s₁ : CState}
    {evs : Trace Core.Expression} (h : EvalIRCmd Γ s (.cmd k) s₁ evs) :
    ∃ t₁ evs', EvalIRCmd (withS Γ) t (.cmd k) t₁ evs' ∧ EvRel evs evs' ∧ SnapAg ls s₁ t₁ ∧
      (∀ y, GH y → t₁.env.store y = t.env.store y) ∧ s₁.times = s.times ∧
      t₁.times = t.times := by
  obtain ⟨hrd, hck, hex, hup, hde, hset⟩ := plainOK_cmd hp
  have hexG : ∀ e ∈ IRCmd.exprs (.cmd k), ∀ y ∈ cfvs Γ e, ¬ GH y :=
    fun e he y hy => nameOK_notGH (hex e he y hy)
  have hrd' : cmdHasRead k (withS Γ).sfReads = false := by
    rw [UnorderedProgram.sfReads_congr (Γ₁ := withS Γ) (Γ₂ := Γ) rfl
      (binderTags_congr eraseMono_procs rfl) (quantRange_congr eraseMono_procs rfl rfl rfl)]
    exact hrd
  cases h with
  | baseState hev hw hr hn _ =>
    obtain ⟨σ₁, hb, rfl⟩ := evalCState_iff.1 hev
    obtain ⟨σ₁', evs', hb', hrel, hσ⟩ := baseCmd_off eraseCmd_procs hb hag.store hexG hup hde
    have hb'' : EvalCmdE Core.Expression t.env.factory t.env.store (eraseCmd (withS Γ) k) σ₁'
        evs' := by rw [hag.factory]; exact hb'
    have hag' : SnapAg ls { s with env := { s.env with store := σ₁ } }
        { t with env := { t.env with store := σ₁' } } ∧ ∀ y, GH y → σ₁' y = t.env.store y := by
      rcases hσ with ⟨rfl, rfl⟩ | ⟨x, v, hx, rfl, rfl⟩
      · exact ⟨hag, fun _ _ => rfl⟩
      · have hne : ∀ y, GH y → y ≠ x := fun y hy he => hx (he ▸ hy)
        refine ⟨⟨hag.factory, hag.heap, hag.exn, hag.store.update x v, hag.entry, hag.tsnap,
          hag.ssnap, fun y hy => ?_⟩, fun y hy => ?_⟩
        · simp only [SemanticStore.update, hne y hy, ↓reduceIte]; exact hag.sfree y hy
        · simp [SemanticStore.update, hne y hy]
    refine ⟨{ t with env := { t.env with store := σ₁' } }, evs',
      EvalIRCmd.baseState (evalCState_iff.2 ⟨_, hb'', rfl⟩) (fun z v hz hzn => ?_)
        (by rw [eraseCmd_procs]; exact hr) hn (.inl hrd'), hrel, hag'.1, hag'.2, rfl, rfl⟩
    rcases hσ with ⟨rfl, rfl⟩ | ⟨x, w, hx, rfl, rfl⟩
    · exact absurd hz hzn
    · by_cases hzx : z = x
      · subst hzx
        have hsz : s.env.store z ≠ some v := by rwa [← hag.store z hx]
        rw [hag.factory, hag.heap]
        exact hw z v (by simp only [SemanticStore.update, ↓reduceIte] at hz ⊢; exact hz) hsz
      · simp only [SemanticStore.update, hzx, ↓reduceIte] at hz; exact absurd hz hzn
  | check hr hev =>
    have hc : (checkCond? (.cmd k)).isSome = true := by
      rcases hck with h | h
      · exact h
      · rw [h] at hr; cases hr
    obtain ⟨kd, l, e, md, rfl⟩ : ∃ kd l e md, k = .event kd l e md := by
      rcases k with _ | _ | ⟨kd, l, e, md⟩
      · simp [checkCond?] at hc
      · simp [checkCond?] at hc
      · exact ⟨kd, l, e, md, rfl⟩
    rw [eraseCmd_event] at hev
    obtain ⟨-, rfl⟩ := evalCmdE_event_inv hev
    refine ⟨t, _, .check (by rw [eraseCmd_procs]; exact hr)
      (by rw [eraseCmd_procs, eraseCmd_event]; exact evalCmdE_event _ _ _ _ _), ?_, hag,
      fun _ _ => rfl, rfl, rfl⟩
    rw [hag.factory]
    refine evRel_event kd l _ ?_
    exact eval_bindAg hag fun y hy => hex e (by cases kd <;> simp [IRCmd.exprs]) y hy
  | baseHeap hr => rw [hrd] at hr; cases hr
  | setLoc hn => have := hset _ _ _ rfl; rw [hn] at this; cases this

/-- **A `throw` that runs as is runs in an agreeing state**, to an agreeing state. -/
theorem plain_throw {ls : List String} {s t : CState} (hag : SnapAg ls s t) {e : Expr} {md : MD}
    {v : SemValue} (hv : ceval Γ s.env.factory s.env.store e = some v)
    (hs : SafeRef s.env.factory s.heap v) (he : ∀ y ∈ cfvs Γ e, nameOK ls y = true) :
    EvalIRCmd (withS Γ) t (.throw e md) { t with exn := some v } [] ∧
      SnapAg ls { s with exn := some v } { t with exn := some v } := by
  refine ⟨.throw ?_ (by rw [hag.factory, hag.heap]; exact hs), ⟨hag.factory, hag.heap, rfl,
    hag.store, hag.entry, hag.tsnap, hag.ssnap, hag.sfree⟩⟩
  simp only [ceval, eraseExpr_procs, hag.factory] at hv ⊢
  rw [← hv]
  exact eval_off hag.store fun y hy => nameOK_notGH (he y hy)

/-- **A command that keeps the time stamps, the ghosts of the second state and the bindings of the
variables read at snapshots keeps the simulation of the states.** -/
theorem snapSt_plain {p : Procedure} {b : Body} {s t s₁ t₁ : CState} (hst : SnapSt Γ p b s t)
    (hag : SnapAg (snapLabels b) s₁ t₁) (hts : s₁.times = s.times)
    (hg : ∀ y, GH y → t₁.env.store y = t.env.store y) (hf : s₁.env.factory = s.env.factory)
    (hb : ∀ r ∈ snapReads Γ b (snapLabels b),
      (s₁.env.store r.2).isSome = (s.env.store r.2).isSome) :
    SnapSt Γ p b s₁ t₁ where
  toSnapAg := hag
  flag r hr := by rw [hg _ (ghostStr_flag r.1), hst.flag r hr, hf, hts]
  gbound r hr := by rw [hg _ (ghostStr_ghost r.1 r.2), hst.gbound r hr, hb r hr]
  gty r hr v hv := by
    rw [hf]; exact hst.gty r hr v (by rw [← hg _ (ghostStr_ghost r.1 r.2)]; exact hv)
  taken r hr E hE := by
    rw [hts] at hE
    obtain ⟨h1, h2⟩ := hst.taken r hr E hE
    exact ⟨by rw [hg _ (ghostStr_ghost r.1 r.2)]; exact h1, by rw [hb r hr]; exact h2⟩
  entb r hr hx := by rw [hb r hr]; exact hst.entb r hr hx

/-- A command that runs as is keeps the bindings of the variables read at snapshots. -/
theorem plain_isSome {p : Procedure} {b : Body} (hok : SnapOK Γ p b) {s t : CState}
    (hst : SnapSt Γ p b s t) {c : IRCmd}
    (hp : plainOK Γ (snapLabels b) (entryVars Γ p) (snapReads Γ b (snapLabels b)) c = true)
    {Γ' : UnorderedProgram} {s₁ : CState} {evs : Trace Core.Expression}
    (h : EvalIRCmd Γ' s c s₁ evs) :
    ∀ r ∈ snapReads Γ b (snapLabels b), (s₁.env.store r.2).isSome = (s.env.store r.2).isSome := by
  intro r hr
  have hx := (readOK_spec (hok.reads r hr)).2.1
  by_cases hi : ∃ t e md, c = .cmd (.init r.2 t e md)
  · obtain ⟨ty, e, md, rfl⟩ := hi
    have he : r.2 ∈ entryVars Γ p := by
      simp only [plainOK, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem,
        Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hp
      rcases hp.1.1.1 with h | h
      · exact h
      · exact absurd rfl (h r hr)
    have hb := hst.entb r hr he
    rw [hb, evalIRCmd_isSome_mono h hx hb]
  · simp only [not_exists] at hi
    exact evalIRCmd_isSome h hx hi

end Plain

/-! ## Calls -/

section Calls

variable {Γ : UnorderedProgram} {f : Fac}

/-- The globals copied back from callee stores that agree on them, into caller stores that agree
off `G`, for globals off `G`: the caller stores agree off `G`, and the second keeps the names
that are no global the call passes. -/
theorem globalsBack_on {G : Core.CoreIdent → Prop} {Γ₁ Γ₂ : UnorderedProgram}
    {p p' : Procedure} (hcg : callGlobals Γ₂ p' = callGlobals Γ₁ p)
    (hg : ∀ y ∈ callGlobals Γ₁ p, ¬ G y) {σ σ' σE σE' σG : Store} (hσ : Off G σ σ')
    (hE : ∀ y ∈ callGlobals Γ₁ p, σE' y = σE y) (h : GlobalsBack Γ₁ f p σ σE σG) :
    ∃ σG', GlobalsBack Γ₂ f p' σ' σE' σG' ∧ Off G σG σG' ∧
      ∀ y, y ∉ callGlobals Γ₁ p → σG' y = σ' y := by
  obtain ⟨gvals, hr, hu⟩ := h
  obtain ⟨σG', hu', hag, hk⟩ := updateStates_off hσ hu hg
  refine ⟨σG', ⟨gvals, ?_, by rw [hcg]; exact hu'⟩, hag, hk⟩
  rw [hcg]
  exact readValues_off (G := fun y => y ∉ callGlobals Γ₁ p)
    (fun y hy => hE y (Classical.not_not.1 hy)) hr fun y hy hn => hn hy

/-- A call keeps the names it neither writes as a target nor copies back as a global. -/
theorem globalsBack_keep {Γ' : UnorderedProgram} {p : Procedure} {σ σE σG : Store}
    (h : GlobalsBack Γ' f p σ σE σG) : ∀ y, y ∉ callGlobals Γ' p → σG y = σ y := by
  obtain ⟨_, -, hu⟩ := h
  exact updateStates_keep hu

theorem callGlobals_body {Γ' : UnorderedProgram} {q : Procedure} {b : Body}
    (hb : q.body = some b) : callGlobals Γ' q = Γ'.globals.map (·.1) := by
  simp [callGlobals, hb]

/-- **The entry store of a call of a procedure with a body** binds exactly the globals and the
parameters. -/
theorem callFrame_entry {q : Procedure} {b : Body} (hb : q.body = some b) {σ σ₀ : Store}
    {args : List Expr} {lhs : List Core.Expression.Ident}
    (h : CallFrame Γ f σ q args lhs σ₀) :
    (∀ y ∈ entryVars Γ q, (σ₀ y).isSome) ∧ ∀ y, y ∉ entryVars Γ q → σ₀ y = none := by
  obtain ⟨gvals, ins, outs, σG, σI, -, hig, -, hii, -, hio⟩ := h
  rw [callGlobals_body hb] at hig
  have hG := initStates_bound hig
  have hI := initStates_bound hii
  have hO := initStates_bound hio
  have hIO : ∀ y, (σI y).isSome → (σ₀ y).isSome := fun y hy => by
    rw [initStates_keepBound hio hy]; exact hy
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · simp only [entryVars, List.map_append, List.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · exact hIO y (by rw [initStates_keepBound hii (hG y hy).1]; exact (hG y hy).1)
    · exact hIO y (hI y hy).1
    · by_cases hc : y ∈ (chosenOutputs q).map Prod.fst
      · exact (hO y hc).1
      · refine hIO y (hI y ?_).1
        obtain ⟨yt, hyt, rfl⟩ := List.mem_map.1 hy
        simp only [chosenOutputs, List.mem_map, List.mem_filter, not_exists, not_and,
          Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hc
        obtain ⟨xt, hxt, he⟩ : ∃ xt ∈ q.inputs, xt.1 = yt.1 := Classical.byContradiction fun hn =>
          hc yt ⟨hyt, fun xt hxt he => hn ⟨xt, hxt, he⟩⟩ rfl
        exact List.mem_map.2 ⟨xt, hxt, he⟩
  · simp only [entryVars, List.map_append, List.mem_append, not_or] at hy
    rw [initStates_keep hio fun hc => ?_, initStates_keep hii hy.1.2, initStates_keep hig hy.1.1]
    · rfl
    · obtain ⟨yt, hyt, rfl⟩ := List.mem_map.1 hc
      exact hy.2 (List.mem_map.2 ⟨yt, (List.mem_filter.1 hyt).1, rfl⟩)

/-- **The entry state of a call of a procedure with snapshots declares its ghosts and flags**
(`EntryOK`). -/
theorem entryOK_callFrame {q : Procedure} {b : Body} (hok : SnapOK Γ q b) (hb : q.body = some b)
    {σ σ₀ : Store} {args : List Expr} {lhs : List Core.Expression.Ident}
    (hcf : CallFrame Γ f σ q args lhs σ₀) (h : SemValue) :
    EntryOK Γ q b (.init ⟨σ₀, f⟩ h) where
  exn := rfl
  snaps _ := rfl
  entb _ _ hx := (callFrame_entry hb hcf).1 _ hx
  loc _ _ hx := (callFrame_entry hb hcf).2 _ hx
  free y hy := (callFrame_entry hb hcf).2 y fun hx => (not_GH.2 (hok.ent y hx)) hy

/-- Postcondition events at stores in which the conditions have the same values are related. -/
theorem evRel_postEventsAt {Γ₁ Γ₂ : UnorderedProgram} (he : eraseExpr Γ₂ = eraseExpr Γ₁)
    {σ σ' : Store} :
    ∀ {L : List Postcondition}, (∀ post ∈ L, Core.Expression.eval f σ' (eraseExpr Γ₁ post.cond) =
      Core.Expression.eval f σ (eraseExpr Γ₁ post.cond)) →
    EvRel (postEventsAt Event.check Γ₁ f σ L) (postEventsAt Event.check Γ₂ f σ' L)
  | [], _ => .nil
  | post :: L, h => by
    simp only [postEventsAt, List.map_cons]
    exact .cons ⟨rfl, rfl, rfl, by rw [he]; exact h post (.head _)⟩
      (evRel_postEventsAt he fun q hq => h q (.tail _ hq))

/-- **The postcondition events of agreeing states are related**, for postconditions that read no
ghost and no variable at a snapshot label. -/
theorem ensuresEvents_rel {ls : List String} {s t : CState} (hag : SnapAg ls s t)
    {ens : List Postcondition} (hn : ∀ post ∈ ens, ∀ y ∈ cfvs Γ post.cond, nameOK ls y = true)
    (ins outs : List Core.Expression.Ident) (σ₀ : Store) :
    EvRel (ensuresEvents Γ ens ins outs σ₀ s) (ensuresEvents (withS Γ) ens ins outs σ₀ t) := by
  simp only [ensuresEvents, hag.factory, show entryOld (withS Γ) = entryOld Γ from rfl]
  refine evRel_postEventsAt eraseExpr_procs fun post hp => ?_
  refine LExpr.denoteEval_congr (T := Core.CoreLParams) (M := s.env.factory) _ fun x _ hx => ?_
  have hx' : x ∈ cfvs Γ post.cond := mem_cfvs hx
  simp only [postStore]
  rw [bindAg_gen hag (σs := bindHeap s.env.store s.heap) (fun z hz => by
    simp only [bindHeap, hag.store z (not_GH.2 hz), hag.heap])
    (hn post (List.mem_filter.1 hp).1 x hx')]

end Calls

/-! ## The writes of a snapshot -/

section Snap

variable {Γ : UnorderedProgram} {p : Procedure} {b : Body} {f : Fac}

theorem hasRead_set_xread (y x : Core.CoreIdent) (md : MD) (rd : ReadsOf) :
    cmdHasRead (.set (.var y) (.det (xread x)) md) rd = false := by
  simp [cmdHasRead, rhsHasRead, xread, LocExpr.hasRead, Location.hasRead]

theorem hasRead_set_boolE (y : Core.CoreIdent) (v : Bool) (md : MD) (rd : ReadsOf) :
    cmdHasRead (.set (.var y) (.det (boolE v)) md) rd = false := by
  simp [cmdHasRead, rhsHasRead, boolE, LocExpr.hasRead]

theorem hasRead_init_xread (y x : Core.CoreIdent) (t : LTy) (md : MD) (rd : ReadsOf) :
    cmdHasRead (.init y t (.det (xread x)) md) rd = false := by
  simp [cmdHasRead, rhsHasRead, xread, LocExpr.hasRead, Location.hasRead]

theorem hasRead_init_boolE (y : Core.CoreIdent) (t : LTy) (v : Bool) (md : MD) (rd : ReadsOf) :
    cmdHasRead (.init y t (.det (boolE v)) md) rd = false := by
  simp [cmdHasRead, rhsHasRead, boolE, LocExpr.hasRead]

/-- A write of a ghost or a flag is its own checked command. -/
theorem ck_set (hok : SnapOK Γ p b) (hb : p.body = some b) {y : Core.CoreIdent} (hy : GH y)
    {e : Expr} (he : (∃ x, e = xread x) ∨ ∃ v, e = boolE v) (md : MD) :
    ck Γ p (.cmd (.set (.var y) (.det e) md)) = [.cmd (.set (.var y) (.det e) md)] := by
  rcases he with ⟨x, rfl⟩ | ⟨v, rfl⟩ <;>
    simp [ck, checkedCmd, checkedBaseCmd, checkVar, xread, boolE, procVars_ghost hok hb hy]

/-- A declaration of a ghost or a flag is its own checked command. -/
theorem ck_init (hok : SnapOK Γ p b) (hb : p.body = some b) {y : Core.CoreIdent} (hy : GH y)
    (t : LTy) (e : Expr) (md : MD) :
    ck Γ p (.cmd (.init y t (.det e) md)) = [.cmd (.init y t (.det e) md)] := by
  simp [ck, checkedCmd, checkedBaseCmd, checkVar, procVars_ghost hok hb hy]

/-- **The writes of the ghosts of a snapshot `l`** from their variables, of distinct ghosts each
bound to a value of the type of its variable's value: the store after them holds at each ghost the
value of its variable, and keeps every other name. -/
theorem ghostSets_run (hvar : WellFormedSemanticEvalVar (P := Core.Expression) f)
    {Γ' : UnorderedProgram} {g : CFG Label IBlock} {lab : Label} {rest : List IRCmd}
    {tr : TransferCmd Label CortexExpression} {l : String} {md : MD}
    {ty : Core.CoreIdent → LMonoTy} :
    ∀ (L : List Core.CoreIdent) (t : CState), t.env.factory = f → t.exn = none →
      (L.map (ghost l)).Nodup → (∀ x ∈ L, ghostStr x.name = false) →
      (∀ x ∈ L, ∃ w, t.env.store (ghost l x) = some w ∧ IsOfTy f w (ty x)) →
      (∀ x ∈ L, ∃ v, t.env.store x = some v ∧ IsOfTy f v (ty x) ∧ SafeRef f t.heap v) →
      ∃ σ' : Store, ReflTransTrace (StepCortex Γ' (EvalIRCmd Γ'))
        (.inBlock g lab (L.map (fun x => .cmd (.set (.var (ghost l x)) (.det (xread x)) md)) ++
          rest) tr t) []
        (.inBlock g lab rest tr { t with env := { t.env with store := σ' } }) ∧
        (∀ y, y ∉ L.map (ghost l) → σ' y = t.env.store y) ∧
        ∀ x ∈ L, σ' (ghost l x) = t.env.store x
  | [], t, _, _, _, _, _, _ => ⟨t.env.store, .refl _, fun _ _ => rfl, nofun⟩
  | x :: L, t, hf, hn, hnd, hng, hw, hv => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    obtain ⟨w, hgw, hwt⟩ := hw x (.head _)
    obtain ⟨v, hxv, hvt, hvs⟩ := hv x (.head _)
    have hgx : ∀ z, ghostStr z.name = false → z ≠ ghost l x := fun z hz => ne_ghost hz l x
    have h₁ := set_step (Γ' := Γ') (md := md) hvar hf (y := ghost l x) (e := xread x)
      ⟨w, _, hgw, hwt, hvt⟩ (eval_xread hxv (hf ▸ hvt.1)) hvs (hasRead_set_xread _ _ _ _)
    let t₁ : CState := { t with env := { t.env with store := t.env.store.update (ghost l x) v } }
    have hne : ∀ z ∈ L, ghost l z ≠ ghost l x := fun z hz he => hnd.1 z hz he
    obtain ⟨σ', htr, hk, hs⟩ := ghostSets_run hvar (g := g) (lab := lab) (rest := rest)
      (tr := tr) (md := md) L t₁ hf hn hnd.2 (fun z hz => hng z (.tail _ hz))
      (fun z hz => by
        obtain ⟨w', h', ht'⟩ := hw z (.tail _ hz)
        exact ⟨w', by simp [t₁, SemanticStore.update, hne z hz, h'], ht'⟩)
      (fun z hz => by
        obtain ⟨v', h', ht', hs'⟩ := hv z (.tail _ hz)
        exact ⟨v', by simp [t₁, SemanticStore.update, hgx z (hng z (.tail _ hz)), h'], ht', hs'⟩)
    refine ⟨σ', .step _ _ _ _ _ (stepCmd h₁ rfl hn) htr, fun y hy => ?_, fun z hz => ?_⟩
    · simp only [List.map_cons, List.mem_cons, not_or, List.mem_map, not_exists, not_and] at hy
      rw [hk y fun hm => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hm; exact hy.2 z hz rfl]
      simp [t₁, SemanticStore.update, hy.1]
    · rcases List.mem_cons.1 hz with rfl | hz
      · rw [hk _ fun hm => by obtain ⟨z', hz', he⟩ := List.mem_map.1 hm; exact hnd.1 z' hz' he]
        simp [t₁, SemanticStore.update, hxv]
      · rw [hs z hz]
        simp [t₁, SemanticStore.update, hgx z (hng z (.tail _ hz))]

theorem flatMap_ck_single {α : Type} (g : α → IRCmd) :
    ∀ (L : List α), (∀ a ∈ L, ck Γ p (g a) = [g a]) → (L.map g).flatMap (ck Γ p) = L.map g
  | [], _ => rfl
  | a :: L, h => by
    simp only [List.map_cons, List.flatMap_cons, h a (.head _), List.singleton_append,
      flatMap_ck_single g L fun a' ha => h a' (.tail _ ha)]

/-- The value of a variable read at a snapshot has the variable's ghost type and is safe. -/
theorem read_val (hok : SnapOK Γ p b) {σ : Store} (ht : TypedStore f (declAnn Γ p b) σ)
    {r : String × Core.CoreIdent} (hr : r ∈ snapReads Γ b (snapLabels b)) {v : SemValue}
    (hv : σ r.2 = some v) (h : SemValue) :
    IsOfTy f v (ghostMono Γ p b r.2) ∧ SafeRef f h v := by
  obtain ⟨-, -, -, ⟨m, hm, hrf, -, -⟩, -⟩ := readOK_spec (hok.reads r hr)
  have := ht _ v m hv hm
  rw [ghostMono_eq hm]; exact ⟨this, safe_of_refFree this hrf⟩

/-- The writes of a snapshot `l`: the writes of its ghosts, then the write of its flag. -/
theorem K_snapshot (hok : SnapOK Γ p b) (hb : p.body = some b) (l : String) (md : MD) :
    K Γ p b (.snapshot l md) =
      (((snapReads Γ b (snapLabels b)).filter (·.1 == l)).map (·.2)).map
        (fun x => IRCmd.cmd (.set (.var (ghost l x)) (.det (xread x)) md)) ++
      (if (snapReads Γ b (snapLabels b)).any (·.1 == l) then
        [.cmd (.set (.var (flag l)) (.det (boolE true)) md)] else []) := by
  simp only [K, snapCmds, List.flatMap_append, List.map_map]
  rw [flatMap_ck_single _ _ fun r _ => ck_set hok hb (ghostStr_ghost _ _) (.inl ⟨_, rfl⟩) md]
  congr 1
  split
  · simp [ck_set hok hb (ghostStr_flag l) (.inr ⟨true, rfl⟩) md]
  · rfl

/-- **A snapshot is simulated by the writes of its ghosts and its flag**, from a state that binds
the variables read at it. -/
theorem snap_step (hvar : WellFormedSemanticEvalVar (P := Core.Expression) f)
    (hok : SnapOK Γ p b) (hb : p.body = some b) {s t : CState} (hst : SnapSt Γ p b s t)
    (ht : TypedStore f (declAnn Γ p b) s.env.store) (hf : s.env.factory = f) (hsn : s.exn = none)
    {l : String} (hl : l ∈ snapLabels b) (md : MD)
    (hx : ∀ r ∈ snapReads Γ b (snapLabels b), r.1 = l → (s.env.store r.2).isSome)
    {g : CFG Label IBlock} {lab : Label} {rest : List IRCmd}
    {tr : TransferCmd Label CortexExpression} :
    ∃ t₁, ReflTransTrace (StepCortex (withS Γ) (EvalIRCmd (withS Γ)))
      (.inBlock g lab (K Γ p b (.snapshot l md) ++ rest) tr t) []
      (.inBlock g lab rest tr t₁) ∧
      SnapSt Γ p b { s with times := s.times.record l s.env.store s.heap } t₁ := by
  have hl' : '$' ∉ l.toList := hok.labels l hl
  have hlab : ∀ r ∈ snapReads Γ b (snapLabels b), '$' ∉ r.1.toList :=
    fun r hr => hok.labels _ (snapReads_label hr)
  have hng : ∀ r ∈ snapReads Γ b (snapLabels b), ghostStr r.2.name = false :=
    fun r hr => (readOK_spec (hok.reads r hr)).2.2.1
  have hnm : ∀ r ∈ snapReads Γ b (snapLabels b), r.2.name ≠ "" :=
    fun r hr => (readOK_spec (hok.reads r hr)).1
  have hmemL : ∀ x, x ∈ ((snapReads Γ b (snapLabels b)).filter (·.1 == l)).map (·.2) ↔
      ∃ r ∈ snapReads Γ b (snapLabels b), r.1 = l ∧ r.2 = x := fun x => by
    simp only [List.mem_map, List.mem_filter, beq_iff_eq]
    exact ⟨fun ⟨r, ⟨h1, h2⟩, h3⟩ => ⟨r, h1, h2, h3⟩, fun ⟨r, h1, h2, h3⟩ => ⟨r, ⟨h1, h2⟩, h3⟩⟩
  have hfac : t.env.factory = f := hst.factory.trans hf
  have hsv : ∀ r ∈ snapReads Γ b (snapLabels b), r.1 = l → ∃ v, s.env.store r.2 = some v :=
    fun r hr he => Option.isSome_iff_exists.1 (hx r hr he)
  have hnd : ((((snapReads Γ b (snapLabels b)).filter (·.1 == l)).map (·.2)).map
      (ghost l)).Nodup := by
    rw [List.map_map]
    refine List.pairwise_map.2 (((eraseDups_Nodup _).filter _).imp_of_mem
      fun {r r'} hr hr' hne he => hne ?_)
    have h1 := List.mem_filter.1 hr
    have h2 := List.mem_filter.1 hr'
    have := (ghost_inj hl' hl' he).2
    exact Prod.ext ((beq_iff_eq.1 h1.2).trans (beq_iff_eq.1 h2.2).symm) this
  obtain ⟨σ', htr, hk, hs⟩ := ghostSets_run (Γ' := withS Γ) (g := g) (lab := lab)
    (rest := (if (snapReads Γ b (snapLabels b)).any (·.1 == l) then
        [.cmd (.set (.var (flag l)) (.det (boolE true)) md)] else []) ++ rest) (tr := tr)
    (md := md) (ty := ghostMono Γ p b) hvar _ t hfac (hst.exn.trans hsn) hnd
    (fun x hx' => by obtain ⟨r, hr, -, rfl⟩ := (hmemL x).1 hx'; exact hng r hr)
    (fun x hx' => by
      obtain ⟨r, hr, hrl, rfl⟩ := (hmemL x).1 hx'
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 ((hst.gbound r hr).trans (hx r hr hrl))
      exact ⟨w, by rw [← hrl]; exact hw, hf ▸ hst.gty r hr w hw⟩)
    (fun x hx' => by
      obtain ⟨r, hr, hrl, rfl⟩ := (hmemL x).1 hx'
      obtain ⟨v, hv⟩ := hsv r hr hrl
      exact ⟨v, (hst.store r.2 (not_GH.2 (hng r hr))).trans hv,
        (read_val hok ht hr hv t.heap)⟩)
  rw [K_snapshot hok hb, List.append_assoc]
  have hfl : ∀ x ∈ ((snapReads Γ b (snapLabels b)).filter (·.1 == l)).map (·.2),
      flag l ≠ ghost l x := fun x hx' he => by
    obtain ⟨r, hr, -, rfl⟩ := (hmemL x).1 hx'
    exact ghost_ne_flag hl' hl' (hnm r hr) he.symm
  obtain ⟨σ₁, htr₁, hA, hB, hC⟩ : ∃ σ₁ : Store,
      ReflTransTrace (StepCortex (withS Γ) (EvalIRCmd (withS Γ)))
        (.inBlock g lab ((((snapReads Γ b (snapLabels b)).filter (·.1 == l)).map (·.2)).map
          (fun x => IRCmd.cmd (.set (.var (ghost l x)) (.det (xread x)) md)) ++
          ((if (snapReads Γ b (snapLabels b)).any (·.1 == l) then
            [.cmd (.set (.var (flag l)) (.det (boolE true)) md)] else []) ++ rest)) tr t) []
        (.inBlock g lab rest tr { t with env := { t.env with store := σ₁ } }) ∧
      (∀ y, (∀ x ∈ ((snapReads Γ b (snapLabels b)).filter (·.1 == l)).map (·.2),
        y ≠ ghost l x) → y ≠ flag l → σ₁ y = t.env.store y) ∧
      (∀ x ∈ ((snapReads Γ b (snapLabels b)).filter (·.1 == l)).map (·.2),
        σ₁ (ghost l x) = t.env.store x) ∧
      ((∃ r ∈ snapReads Γ b (snapLabels b), r.1 = l) →
        σ₁ (flag l) = some (SemValue.ofBool f.model.tcInterp true)) := by
    have hkG : ∀ y, (∀ x ∈ ((snapReads Γ b (snapLabels b)).filter (·.1 == l)).map (·.2),
        y ≠ ghost l x) → σ' y = t.env.store y := fun y hy => hk y fun hm => by
      obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hm; exact hy x hx' rfl
    split
    · next hany =>
      obtain ⟨r₀, hr₀, hr₀l⟩ := List.any_eq_true.1 hany
      have hr₀l' := beq_iff_eq.1 hr₀l
      have hfl₀ : σ' (flag l) = some (SemValue.ofBool f.model.tcInterp
          (s.times.snapshots l).isSome) := by
        rw [hkG _ hfl, ← hr₀l', hst.flag r₀ hr₀, hf]
      have h₁ := set_step (Γ' := withS Γ) (md := md) (t := { t with env := { t.env with
        store := σ' } }) hvar hfac (y := flag l) (e := boolE true)
        ⟨_, .forAll [] .bool, hfl₀, isOfTy_ofBool _, isOfTy_ofBool true⟩ (eval_boolE true)
        (safe_of_refFree (isOfTy_ofBool true) (by decide)) (hasRead_set_boolE _ _ _ _)
      simp only [hany, ↓reduceIte] at htr
      have htr' := ReflTransTrace.trans _ htr (.step _ _ _ _ _
        (stepCmd (cs := rest) (cfg := g) (t := lab) (tr := tr) h₁ rfl (hst.exn.trans hsn))
        (.refl _))
      rw [List.nil_append, List.append_nil] at htr'
      refine ⟨σ'.update (flag l) (SemValue.ofBool f.model.tcInterp true), htr',
        fun y hy hyf => ?_, fun x hx' => ?_, fun _ => ?_⟩
      · simp only [SemanticStore.update, hyf, ↓reduceIte]; exact hkG y hy
      · simp only [SemanticStore.update, (hfl x hx').symm, ↓reduceIte]; exact hs x hx'
      · simp [SemanticStore.update]
    · next hany =>
      simp only [hany, Bool.false_eq_true, ↓reduceIte, List.nil_append] at htr
      refine ⟨σ', htr, fun y hy _ => hkG y hy, hs, fun ⟨r, hr, hrl⟩ => ?_⟩
      exact absurd (List.any_eq_true.2 ⟨r, hr, by simp [hrl]⟩) hany
  refine ⟨_, htr₁, ?_⟩
  have hlbl : ∀ r ∈ snapReads Γ b (snapLabels b), r.1 ≠ l →
      (∀ x ∈ ((snapReads Γ b (snapLabels b)).filter (·.1 == l)).map (·.2),
        ghost r.1 r.2 ≠ ghost l x) ∧ ghost r.1 r.2 ≠ flag l ∧
      (∀ x ∈ ((snapReads Γ b (snapLabels b)).filter (·.1 == l)).map (·.2),
        flag r.1 ≠ ghost l x) ∧ flag r.1 ≠ flag l := fun r hr hne =>
    ⟨fun x _ he => hne (ghost_inj (hlab r hr) hl' he).1,
      ghost_ne_flag (hlab r hr) hl' (hnm r hr),
      fun x hx' he => by
        obtain ⟨r', hr', -, rfl⟩ := (hmemL x).1 hx'
        exact ghost_ne_flag hl' (hlab r hr) (hnm r' hr') he.symm,
      fun he => hne (flag_inj (hlab r hr) hl' he)⟩
  have hrec : ∀ l', (s.times.record l s.env.store s.heap).snapshots l' =
      if l' = l then some ⟨s.env.store, s.heap⟩ else s.times.snapshots l' := fun _ => rfl
  have hoff : Off GH s.env.store σ₁ := fun y hy => by
    rw [hA y (fun x _ => ne_ghost (not_GH.1 hy) l x) (ne_flag (not_GH.1 hy) l)]
    exact hst.store y hy
  refine ⟨⟨hst.factory, hst.heap, hst.exn, hoff, hst.entry, hst.tsnap, fun l' hl'' => ?_,
    hst.sfree⟩, fun r hr => ?_, fun r hr => ?_, fun r hr v hv => ?_, fun r hr E hE => ?_,
    hst.entb⟩
  · rw [hrec]
    simp only [show l' ≠ l from fun he => hl'' (by rw [he]; exact hl), ↓reduceIte]
    exact hst.ssnap l' hl''
  · by_cases hrl : r.1 = l
    · simp only [hrec, hrl, ↓reduceIte, Option.isSome_some]
      rw [hC ⟨r, hr, hrl⟩, hf]
    · simp only [hrec, hrl, ↓reduceIte]
      obtain ⟨-, -, h3, h4⟩ := hlbl r hr hrl
      rw [hA _ h3 h4]; exact hst.flag r hr
  · by_cases hrl : r.1 = l
    · have hxL := (hmemL r.2).2 ⟨r, hr, hrl, rfl⟩
      show (σ₁ (ghost r.1 r.2)).isSome = _
      rw [hrl, hB _ hxL, hst.store r.2 (not_GH.2 (hng r hr))]
    · obtain ⟨h1, h2, -, -⟩ := hlbl r hr hrl
      show (σ₁ (ghost r.1 r.2)).isSome = _
      rw [hA _ h1 h2]; exact hst.gbound r hr
  · by_cases hrl : r.1 = l
    · have hxL := (hmemL r.2).2 ⟨r, hr, hrl, rfl⟩
      change σ₁ (ghost r.1 r.2) = some v at hv
      rw [hrl, hB _ hxL, hst.store r.2 (not_GH.2 (hng r hr))] at hv
      exact hf ▸ (read_val hok ht hr hv s.heap).1
    · obtain ⟨h1, h2, -, -⟩ := hlbl r hr hrl
      change σ₁ (ghost r.1 r.2) = some v at hv
      rw [hA _ h1 h2] at hv; exact hst.gty r hr v hv
  · by_cases hrl : r.1 = l
    · have hxL := (hmemL r.2).2 ⟨r, hr, hrl, rfl⟩
      rw [hrec] at hE
      simp only [hrl, ↓reduceIte, Option.some.injEq] at hE
      subst hE
      show σ₁ (ghost r.1 r.2) = _ ∧ _
      rw [hrl, hB _ hxL, hst.store r.2 (not_GH.2 (hng r hr))]
      exact ⟨rfl, hx r hr hrl⟩
    · obtain ⟨h1, h2, -, -⟩ := hlbl r hr hrl
      rw [hrec] at hE
      simp only [hrl, ↓reduceIte] at hE
      show σ₁ (ghost r.1 r.2) = _ ∧ _
      rw [hA _ h1 h2]; exact hst.taken r hr E hE

/-- **The declarations of distinct ghosts from their variables**, each unbound, of a variable bound
to a value of its ghost type: the store after them holds at each ghost the value of its variable,
and keeps every other name. -/
theorem ghostInits_run (hvar : WellFormedSemanticEvalVar (P := Core.Expression) f)
    {Γ' : UnorderedProgram} {g : CFG Label IBlock} {lab : Label} {rest : List IRCmd}
    {tr : TransferCmd Label CortexExpression} {md : MD} {ty : Core.CoreIdent → LMonoTy} :
    ∀ (P : List (String × Core.CoreIdent)) (t : CState), t.env.factory = f → t.exn = none →
      (P.map fun r => ghost r.1 r.2).Nodup →
      (∀ r ∈ P, ghostStr r.2.name = false ∧ eraseMono Γ' (ty r.2) = ty r.2 ∧
        t.env.store (ghost r.1 r.2) = none ∧
        ∃ v, t.env.store r.2 = some v ∧ IsOfTy f v (ty r.2) ∧ SafeRef f t.heap v) →
      ∃ σ' : Store, ReflTransTrace (StepCortex Γ' (EvalIRCmd Γ'))
        (.inBlock g lab (P.map (fun r => IRCmd.cmd (.init (ghost r.1 r.2) (.forAll [] (ty r.2))
          (.det (xread r.2)) md)) ++ rest) tr t) []
        (.inBlock g lab rest tr { t with env := { t.env with store := σ' } }) ∧
        (∀ y, y ∉ P.map (fun r => ghost r.1 r.2) → σ' y = t.env.store y) ∧
        ∀ r ∈ P, σ' (ghost r.1 r.2) = t.env.store r.2
  | [], t, _, _, _, _ => ⟨t.env.store, .refl _, fun _ _ => rfl, nofun⟩
  | r :: P, t, hf, hn, hnd, hP => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    obtain ⟨hng, hm, hgu, v, hxv, hvt, hvs⟩ := hP r (.head _)
    have h₁ := init_step (Γ' := Γ') (md := md) hvar hf (y := ghost r.1 r.2) (e := xread r.2)
      hgu (eval_xread hxv (hf ▸ hvt.1)) hvt hm hvs (hasRead_init_xread _ _ _ _ _)
    let t₁ : CState := { t with env := { t.env with
      store := t.env.store.update (ghost r.1 r.2) v } }
    have hne : ∀ q ∈ P, ghost q.1 q.2 ≠ ghost r.1 r.2 := fun q hq he => hnd.1 q hq he
    have hgx : ∀ z, ghostStr z.name = false → z ≠ ghost r.1 r.2 := fun z hz => ne_ghost hz _ _
    obtain ⟨σ', htr, hk, hs⟩ := ghostInits_run hvar (g := g) (lab := lab) (rest := rest)
      (tr := tr) (md := md) (ty := ty) P t₁ hf hn hnd.2 (fun q hq => by
        obtain ⟨h1, h2, h3, v', h4, h5, h6⟩ := hP q (.tail _ hq)
        exact ⟨h1, h2, by simp [t₁, SemanticStore.update, hne q hq, h3], v',
          by simp [t₁, SemanticStore.update, hgx q.2 h1, h4], h5, h6⟩)
    refine ⟨σ', .step _ _ _ _ _ (stepCmd h₁ rfl hn) htr, fun y hy => ?_, fun q hq => ?_⟩
    · simp only [List.map_cons, List.mem_cons, not_or, List.mem_map, not_exists, not_and] at hy
      rw [hk y fun hm' => by obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm'; exact hy.2 q hq rfl]
      simp [t₁, SemanticStore.update, hy.1]
    · rcases List.mem_cons.1 hq with rfl | hq
      · rw [hk _ fun hm' => by obtain ⟨q', hq', he⟩ := List.mem_map.1 hm'; exact hnd.1 q' hq' he]
        simp [t₁, SemanticStore.update, hxv]
      · rw [hs q hq]
        simp [t₁, SemanticStore.update, hgx q.2 (hP q (.tail _ hq)).1]

/-- **The declarations of distinct flags as `false`**, each unbound. -/
theorem flagInits_run (hvar : WellFormedSemanticEvalVar (P := Core.Expression) f)
    {Γ' : UnorderedProgram} {g : CFG Label IBlock} {lab : Label} {rest : List IRCmd}
    {tr : TransferCmd Label CortexExpression} {md : MD} :
    ∀ (Ls : List String) (t : CState), (Ls ≠ [] → eraseMono Γ' .bool = .bool) →
      t.env.factory = f → t.exn = none → (Ls.map flag).Nodup →
      (∀ l ∈ Ls, t.env.store (flag l) = none) →
      ∃ σ' : Store, ReflTransTrace (StepCortex Γ' (EvalIRCmd Γ'))
        (.inBlock g lab (Ls.map (fun l => IRCmd.cmd (.init (flag l) (.forAll [] .bool)
          (.det (boolE false)) md)) ++ rest) tr t) []
        (.inBlock g lab rest tr { t with env := { t.env with store := σ' } }) ∧
        (∀ y, y ∉ Ls.map flag → σ' y = t.env.store y) ∧
        ∀ l ∈ Ls, σ' (flag l) = some (SemValue.ofBool f.model.tcInterp false)
  | [], t, _, _, _, _, _ => ⟨t.env.store, .refl _, fun _ _ => rfl, nofun⟩
  | l :: Ls, t, hm₀, hf, hn, hnd, hu => by
    have hm := hm₀ (List.cons_ne_nil _ _)
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    have h₁ := init_step (Γ' := Γ') (md := md) hvar hf (y := flag l) (e := boolE false)
      (hu l (.head _)) (eval_boolE false) (isOfTy_ofBool false) hm
      (safe_of_refFree (isOfTy_ofBool false) (by decide)) (hasRead_init_boolE _ _ _ _ _)
    let t₁ : CState := { t with env := { t.env with
      store := t.env.store.update (flag l) (SemValue.ofBool f.model.tcInterp false) } }
    have hne : ∀ q ∈ Ls, flag q ≠ flag l := fun q hq he => hnd.1 q hq he
    obtain ⟨σ', htr, hk, hs⟩ := flagInits_run hvar (g := g) (lab := lab) (rest := rest)
      (tr := tr) (md := md) Ls t₁ (fun _ => hm) hf hn hnd.2 (fun q hq => by
        simp [t₁, SemanticStore.update, hne q hq, hu q (.tail _ hq)])
    refine ⟨σ', .step _ _ _ _ _ (stepCmd h₁ rfl hn) htr, fun y hy => ?_, fun q hq => ?_⟩
    · simp only [List.map_cons, List.mem_cons, not_or, List.mem_map, not_exists, not_and] at hy
      rw [hk y fun hm' => by obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm'; exact hy.2 q hq rfl]
      simp [t₁, SemanticStore.update, hy.1]
    · rcases List.mem_cons.1 hq with rfl | hq
      · rw [hk _ fun hm' => by obtain ⟨q', hq', he⟩ := List.mem_map.1 hm'; exact hnd.1 q' hq' he]
        simp [t₁, SemanticStore.update]
      · exact hs q hq

theorem ghostMono_erase (hok : SnapOK Γ p b) {r : String × Core.CoreIdent}
    (hr : r ∈ snapReads Γ b (snapLabels b)) :
    eraseMono (withS Γ) (ghostMono Γ p b r.2) = ghostMono Γ p b r.2 := by
  obtain ⟨-, -, -, ⟨m, hm, -, hty, -⟩, -⟩ := readOK_spec (hok.reads r hr)
  rw [ghostMono_eq hm, eraseMono_procs]
  simp only [ghostTyOK, Bool.and_eq_true, beq_iff_eq] at hty
  exact hty.1

theorem bool_erase (hok : SnapOK Γ p b) (hne : snapReads Γ b (snapLabels b) ≠ []) :
    eraseMono (withS Γ) .bool = .bool := by
  have hty := hok.bool hne
  rw [eraseMono_procs]
  simp only [ghostTyOK, Bool.and_eq_true, beq_iff_eq] at hty
  exact hty.1

/-- An `init` that runs as is declares an unbound name. -/
theorem init_facts {ls : List String} {ent : List Core.CoreIdent}
    {rs : List (String × Core.CoreIdent)} {x : Core.CoreIdent} {ty : LTy}
    {e : ExprOrNondet CortexExpression} {md : MD}
    (hp : plainOK Γ ls ent rs (.cmd (.init x ty e md)) = true) {s s₁ : CState}
    {evs : Trace Core.Expression} (h : EvalIRCmd Γ s (.cmd (.init x ty e md)) s₁ evs) :
    s.env.store x = none ∧ (s₁.env.store x).isSome := by
  obtain ⟨hrd, hck, -⟩ := plainOK_cmd hp
  cases h with
  | baseState hev =>
    obtain ⟨σ', hb, rfl⟩ := evalCState_iff.1 hev
    obtain ⟨v, hi, -⟩ := evalCmdE_init hb
    obtain ⟨hn, rfl⟩ := CopyAssignedInputs.initState_eq hi
    exact ⟨hn, by simp [SemanticStore.update]⟩
  | check hr =>
    rcases hck with h | h
    · simp [checkCond?] at h
    · rw [h] at hr; cases hr
  | baseHeap hr => rw [hrd] at hr; cases hr

/-- The lowering of an `init` of a local read at a snapshot: the `init`, then the declarations of
its ghosts from it. -/
theorem K_init (hok : SnapOK Γ p b) (hb : p.body = some b) {x : Core.CoreIdent} {ty : LTy}
    {e : ExprOrNondet CortexExpression} {md : MD} (hxe : x ∉ entryVars Γ p)
    (hck : ck Γ p (.cmd (.init x ty e md)) = [.cmd (.init x ty e md)]) :
    K Γ p b (.cmd (.init x ty e md)) = .cmd (.init x ty e md) ::
      ((snapReads Γ b (snapLabels b)).filter (·.2 == x)).map (fun r => IRCmd.cmd (.init
        (ghost r.1 r.2) (.forAll [] (ghostMono Γ p b r.2)) (.det (xread r.2)) md)) := by
  have hxe' : (entryVars Γ p).contains x = false := by simpa using hxe
  simp only [K, snapCmds, hxe', Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, hck,
    List.singleton_append]
  rw [flatMap_ck_single _ _ fun r _ => ck_init hok hb (ghostStr_ghost _ _) _ _ md]
  congr 1
  refine List.map_congr_left fun r hr => ?_
  rw [show r.2 = x from beq_iff_eq.1 (List.mem_filter.1 hr).2]

/-- **The `init` of a local read at a snapshot is simulated by the `init` and the declarations of
its ghosts from it.** -/
theorem rinit_step (hvar : WellFormedSemanticEvalVar (P := Core.Expression) f)
    (hok : SnapOK Γ p b) (hb : p.body = some b) {s t : CState} (hst : SnapSt Γ p b s t)
    (hf : s.env.factory = f) (hsn : s.exn = none) {x : Core.CoreIdent} {ty : LTy}
    {e : ExprOrNondet CortexExpression} {md : MD} (hxe : x ∉ entryVars Γ p)
    (hck : ck Γ p (.cmd (.init x ty e md)) = [.cmd (.init x ty e md)])
    (hpl : plainOK Γ (snapLabels b) (x :: entryVars Γ p) (snapReads Γ b (snapLabels b))
      (.cmd (.init x ty e md)) = true)
    {s₁ : CState} {evs : Trace Core.Expression} (h : EvalIRCmd Γ s (.cmd (.init x ty e md)) s₁ evs)
    (ht₁ : TypedStore f (declAnn Γ p b) s₁.env.store)
    {g : CFG Label IBlock} {lab : Label} {rest : List IRCmd}
    {tr : TransferCmd Label CortexExpression} :
    ∃ t₁ evs', ReflTransTrace (StepCortex (withS Γ) (EvalIRCmd (withS Γ)))
      (.inBlock g lab (K Γ p b (.cmd (.init x ty e md)) ++ rest) tr t) evs'
      (.inBlock g lab rest tr t₁) ∧ EvRel evs evs' ∧ SnapSt Γ p b s₁ t₁ := by
  have hng : ∀ r ∈ snapReads Γ b (snapLabels b), ghostStr r.2.name = false :=
    fun r hr => (readOK_spec (hok.reads r hr)).2.2.1
  have hnm : ∀ r ∈ snapReads Γ b (snapLabels b), r.2.name ≠ "" :=
    fun r hr => (readOK_spec (hok.reads r hr)).1
  have hlab : ∀ r ∈ snapReads Γ b (snapLabels b), '$' ∉ r.1.toList :=
    fun r hr => hok.labels _ (snapReads_label hr)
  obtain ⟨hx0, hx1⟩ := init_facts hpl h
  obtain ⟨t', evs', h', hrel, hag, hgk, hts, htt⟩ := plain_cmd hst.toSnapAg hpl h
  have hxg : ghostStr x.name = false := by
    simp only [plainOK, Bool.and_eq_true, List.all_eq_true, assignedNames, List.mem_singleton,
      Bool.not_eq_true', forall_eq] at hpl
    exact hpl.2
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hx1
  have hf₁ : s₁.env.factory = f := (EvalIRCmd.factory_eq h).trans hf
  have htv : t'.env.store x = some v := (hag.store x (not_GH.2 hxg)).trans hv
  have hP : ∀ r ∈ (snapReads Γ b (snapLabels b)).filter (·.2 == x), r ∈ snapReads Γ b
      (snapLabels b) ∧ r.2 = x := fun r hr =>
    ⟨(List.mem_filter.1 hr).1, beq_iff_eq.1 (List.mem_filter.1 hr).2⟩
  have hnd : (((snapReads Γ b (snapLabels b)).filter (·.2 == x)).map
      fun r => ghost r.1 r.2).Nodup := by
    refine List.pairwise_map.2 (((eraseDups_Nodup _).filter _).imp_of_mem
      fun {r r'} hr hr' hne he => hne ?_)
    obtain ⟨hr1, hr2⟩ := hP r hr
    obtain ⟨hr1', hr2'⟩ := hP r' hr'
    exact Prod.ext (ghost_inj (hlab r hr1) (hlab r' hr1') he).1 (hr2.trans hr2'.symm)
  have hn' : t'.exn = none := hag.exn.trans ((evalIRCmd_exn_cmd h).trans hsn)
  obtain ⟨σ', htr, hk, hs⟩ := ghostInits_run (Γ' := withS Γ) (g := g) (lab := lab)
    (rest := rest) (tr := tr) (md := md) (ty := ghostMono Γ p b) hvar _ t'
    (hag.factory.trans hf₁) hn' hnd fun r hr => by
      obtain ⟨hr1, rfl⟩ := hP r hr
      refine ⟨hng r hr1, ghostMono_erase hok hr1, ?_, v, htv, read_val hok ht₁ hr1 hv _⟩
      rw [hgk _ (ghostStr_ghost _ _)]
      have := hst.gbound r hr1
      rw [hx0] at this
      exact Option.not_isSome_iff_eq_none.1 (by rw [this]; exact Bool.false_ne_true)
  refine ⟨{ t' with env := { t'.env with store := σ' } }, evs' ++ [], ?_,
    by rw [List.append_nil]; exact hrel, ?_⟩
  · rw [K_init hok hb hxe hck, List.cons_append]
    exact .step _ _ _ _ _ (stepCmd h' (hag.exn.trans ((evalIRCmd_exn_cmd h).trans
      hst.exn.symm)) (hst.exn.trans hsn)) htr
  have hA : ∀ r ∈ snapReads Γ b (snapLabels b), r.2 ≠ x → ∀ y, y = ghost r.1 r.2 ∨ y = flag r.1 →
      σ' y = t.env.store y := fun r hr hrx y hy => by
    have hyG : GH y := by
      rcases hy with rfl | rfl
      · exact ghostStr_ghost _ _
      · exact ghostStr_flag _
    rw [hk y fun hm => ?_, hgk y hyG]
    obtain ⟨q, hq, he⟩ := List.mem_map.1 hm
    obtain ⟨hq1, hq2⟩ := hP q hq
    rcases hy with rfl | rfl
    · exact hrx ((ghost_inj (hlab q hq1) (hlab r hr) he).2.symm.trans hq2)
    · exact ghost_ne_flag (hlab q hq1) (hlab r hr) (hnm q hq1) he
  have hB : ∀ r ∈ snapReads Γ b (snapLabels b), (s₁.env.store r.2).isSome =
      (s.env.store r.2).isSome ∨ r.2 = x := fun r hr => by
    by_cases hrx : r.2 = x
    · exact .inr hrx
    · refine .inl (evalIRCmd_isSome h (readOK_spec (hok.reads r hr)).2.1 fun _ _ _ he => ?_)
      cases he; exact hrx rfl
  have hfl : ∀ r ∈ snapReads Γ b (snapLabels b), σ' (flag r.1) = t.env.store (flag r.1) :=
    fun r hr => by
      rw [hk _ fun hm => ?_, hgk _ (ghostStr_flag _)]
      obtain ⟨q, hq, he⟩ := List.mem_map.1 hm
      obtain ⟨hq1, -⟩ := hP q hq
      exact ghost_ne_flag (hlab q hq1) (hlab r hr) (hnm q hq1) he
  have hoff : Off GH s₁.env.store σ' := fun y hy => by
    rw [hk y fun hm => ?_]
    · exact hag.store y hy
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hm; exact hy (ghostStr_ghost _ _)
  refine ⟨⟨hag.factory, hag.heap, hag.exn, hoff, hag.entry, by rw [show ({ t' with env :=
    { t'.env with store := σ' } } : CState).times = t'.times from rfl]; exact hag.tsnap,
    hag.ssnap, hag.sfree⟩, fun r hr => ?_, fun r hr => ?_, fun r hr w hw => ?_,
    fun r hr E hE => ?_, fun r hr hre => ?_⟩
  · show σ' (flag r.1) = _
    rw [hfl r hr, hst.flag r hr, hts, EvalIRCmd.factory_eq h]
  · show (σ' (ghost r.1 r.2)).isSome = _
    by_cases hrx : r.2 = x
    · have hmem : r ∈ (snapReads Γ b (snapLabels b)).filter (·.2 == x) :=
        List.mem_filter.2 ⟨hr, beq_iff_eq.2 hrx⟩
      rw [hs r hmem, ← hrx] at *
      rw [(hag.store r.2 (not_GH.2 (hng r hr)))]
    · rw [hA r hr hrx _ (.inl rfl), hst.gbound r hr]
      rcases hB r hr with h1 | h1
      · exact h1.symm
      · exact absurd h1 hrx
  · change σ' (ghost r.1 r.2) = some w at hw
    rw [hf₁]
    by_cases hrx : r.2 = x
    · have hmem : r ∈ (snapReads Γ b (snapLabels b)).filter (·.2 == x) :=
        List.mem_filter.2 ⟨hr, beq_iff_eq.2 hrx⟩
      rw [hs r hmem, hag.store r.2 (not_GH.2 (hng r hr))] at hw
      exact (read_val hok ht₁ hr hw s₁.heap).1
    · rw [hA r hr hrx _ (.inl rfl)] at hw
      exact hf ▸ hst.gty r hr w hw
  · rw [hts] at hE
    obtain ⟨h1, h2⟩ := hst.taken r hr E hE
    by_cases hrx : r.2 = x
    · rw [hrx, hx0] at h2; cases h2
    · show σ' (ghost r.1 r.2) = _ ∧ _
      rw [hA r hr hrx _ (.inl rfl)]
      rcases hB r hr with h3 | h3
      · exact ⟨h1, by rw [h3]; exact h2⟩
      · exact absurd h3 hrx
  · rcases hB r hr with h3 | h3
    · rw [h3]; exact hst.entb r hr hre
    · exact absurd (h3 ▸ hre) hxe

/-- The block of the declarations of the ghosts and the flags runs them as they are. -/
theorem decls_cmds (hok : SnapOK Γ p b) (hb : p.body = some b) {fr : Fr} (hfr : FrOK Γ p b fr) :
    (frS Γ p b fr).blockCmds Γ { cmds := (snapDecls (snapReads Γ b (snapLabels b))
      (entryVars Γ p) (ghostMono Γ p b)), transfer := .jump b.cfg.entry } =
      snapDecls (snapReads Γ b (snapLabels b)) (entryVars Γ p) (ghostMono Γ p b) := by
  simp only [Fr.blockCmds, TransferCmd.jump_eq_condGoto, List.append_nil]
  rw [hfr.vars]
  show (snapDecls _ _ _).flatMap (ck Γ p) = _
  simp only [snapDecls, List.flatMap_append]
  rw [flatMap_ck_single _ _ fun r _ => ck_init hok hb (ghostStr_ghost _ _) _ _ _,
    flatMap_ck_single _ _ fun l _ => ck_init hok hb (ghostStr_flag _) _ _ _]

/-- **The entry block of the lowering of `b` declares the ghosts of the entry variables and the
flags**, and jumps to the entry of `b`, in a state that simulates the entry state. -/
theorem decls_run (hvar : WellFormedSemanticEvalVar (P := Core.Expression) f)
    (hok : SnapOK Γ p b) (hb : p.body = some b) {fr : Fr} (hfr : FrOK Γ p b fr) {s : CState}
    (he : EntryOK Γ p b s) (hf : s.env.factory = f) (ht : TypedStore f (declAnn Γ p b) s.env.store) :
    ∃ t, ReflTransTrace (StepCortex (withS Γ) (EvalIRCmd (withS Γ)))
      (.atBlock ((frS Γ p b fr).cfg Γ) snapEntry s) []
      (.atBlock ((frS Γ p b fr).cfg Γ) b.cfg.entry t) ∧ SnapSt Γ p b s t := by
  have hng : ∀ r ∈ snapReads Γ b (snapLabels b), ghostStr r.2.name = false :=
    fun r hr => (readOK_spec (hok.reads r hr)).2.2.1
  have hnm : ∀ r ∈ snapReads Γ b (snapLabels b), r.2.name ≠ "" :=
    fun r hr => (readOK_spec (hok.reads r hr)).1
  have hlab : ∀ r ∈ snapReads Γ b (snapLabels b), '$' ∉ r.1.toList :=
    fun r hr => hok.labels _ (snapReads_label hr)
  have hP : ∀ r ∈ (snapReads Γ b (snapLabels b)).filter ((entryVars Γ p).contains ·.2),
      r ∈ snapReads Γ b (snapLabels b) ∧ r.2 ∈ entryVars Γ p := fun r hr =>
    ⟨(List.mem_filter.1 hr).1, by simpa using (List.mem_filter.1 hr).2⟩
  have hLs : ∀ l ∈ ((snapReads Γ b (snapLabels b)).map (·.1)).eraseDups,
      ∃ r ∈ snapReads Γ b (snapLabels b), r.1 = l := fun l hl => by
    simpa [List.mem_eraseDups] using hl
  have hlk : List.lookup snapEntry ((frS Γ p b fr).cfg Γ).blocks = some
      { cmds := (frS Γ p b fr).blockCmds Γ { cmds := (snapDecls (snapReads Γ b (snapLabels b))
          (entryVars Γ p) (ghostMono Γ p b)), transfer := .jump b.cfg.entry },
        transfer := .jump b.cfg.entry,
        handlers := (frS Γ p b fr).body.handlers.filter (·.covered.contains snapEntry),
        throws := (frS Γ p b fr).throws } :=
    lookup_frCfg.2 ⟨_, by simp [snapBody], rfl⟩
  have hsn := he.exn
  have h₁ := stepFetch (Γ := withS Γ) (E := EvalIRCmd (withS Γ)) hlk hsn
  rw [decls_cmds hok hb hfr] at h₁
  have hnd : (((snapReads Γ b (snapLabels b)).filter ((entryVars Γ p).contains ·.2)).map
      fun r => ghost r.1 r.2).Nodup := by
    refine List.pairwise_map.2 (((eraseDups_Nodup _).filter _).imp_of_mem
      fun {r r'} hr hr' hne he => hne ?_)
    have h1 := (ghost_inj (hlab r (hP r hr).1) (hlab r' (hP r' hr').1) he)
    exact Prod.ext h1.1 h1.2
  obtain ⟨σ', htr, hk, hs⟩ := ghostInits_run (Γ' := withS Γ)
    (g := (frS Γ p b fr).cfg Γ) (lab := snapEntry) (tr := .jump b.cfg.entry) (md := .empty)
    (ty := ghostMono Γ p b) (rest := ((snapReads Γ b (snapLabels b)).map (·.1)).eraseDups.map
      fun l => IRCmd.cmd (.init (flag l) (.forAll [] .bool) (.det (boolE false)) .empty))
    hvar _ s hf hsn hnd fun r hr => by
      obtain ⟨hr1, hr2⟩ := hP r hr
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (he.entb r hr1 hr2)
      exact ⟨hng r hr1, ghostMono_erase hok hr1, he.free _ (ghostStr_ghost _ _), v, hv,
        read_val hok ht hr1 hv _⟩
  have hflg : ∀ l ∈ ((snapReads Γ b (snapLabels b)).map (·.1)).eraseDups,
      flag l ∉ ((snapReads Γ b (snapLabels b)).filter ((entryVars Γ p).contains ·.2)).map
        (fun r => ghost r.1 r.2) := fun l hl hm => by
    obtain ⟨q, hq, he'⟩ := List.mem_map.1 hm
    obtain ⟨r, hr, rfl⟩ := hLs l hl
    exact ghost_ne_flag (hlab q (hP q hq).1) (hlab r hr) (hnm q (hP q hq).1) he'
  obtain ⟨σ'', htr', hk', hs'⟩ := flagInits_run (Γ' := withS Γ)
    (g := (frS Γ p b fr).cfg Γ) (lab := snapEntry) (tr := .jump b.cfg.entry) (md := .empty)
    (rest := []) hvar (((snapReads Γ b (snapLabels b)).map (·.1)).eraseDups) { s with env := { s.env with store := σ' } }
    (fun hne => bool_erase hok fun h => hne (by rw [h]; rfl)) hf hsn
    (List.pairwise_map.2 ((eraseDups_Nodup _).imp_of_mem fun {l l'} hl hl' hne he' => hne (by
      obtain ⟨r, hr, rfl⟩ := hLs l hl
      obtain ⟨r', hr', rfl⟩ := hLs l' hl'
      exact flag_inj (hlab r hr) (hlab r' hr') he')))
    fun l hl => by
      show σ' (flag l) = none
      rw [hk _ (hflg l hl)]; exact he.free _ (ghostStr_flag _)
  rw [List.append_nil] at htr'
  have hj : StepCortex (withS Γ) (EvalIRCmd (withS Γ)) (.inBlock ((frS Γ p b fr).cfg Γ) snapEntry []
      (.jump b.cfg.entry) { s with env := { s.env with store := σ'' } }) []
      (.atBlock ((frS Γ p b fr).cfg Γ) b.cfg.entry { s with env := { s.env with store := σ'' } }) :=
    stepGoto (b := true) ((Core.coreEvaluator_WellFormedSemanticEvalVal _).eval_tt _) hsn
  refine ⟨{ s with env := { s.env with store := σ'' } }, .step _ _ _ _ _ h₁
    (ReflTransTrace.trans _ htr (ReflTransTrace.trans _ htr' (.step _ _ _ _ _ hj (.refl _)))),
    ?_⟩
  have hA : ∀ y, ¬ GH y → σ'' y = s.env.store y := fun y hy =>
    (hk' y fun hm => by obtain ⟨q, -, rfl⟩ := List.mem_map.1 hm; exact hy (ghostStr_flag _)).trans
      (hk y fun hm => by obtain ⟨q, -, rfl⟩ := List.mem_map.1 hm; exact hy (ghostStr_ghost _ _))
  have hG : ∀ r ∈ snapReads Γ b (snapLabels b), σ'' (ghost r.1 r.2) = σ' (ghost r.1 r.2) :=
    fun r hr => hk' _ fun hm => by
      obtain ⟨l, hl, he'⟩ := List.mem_map.1 hm
      obtain ⟨r', hr', rfl⟩ := hLs l hl
      exact ghost_ne_flag (hlab r hr) (hlab r' hr') (hnm r hr) he'.symm
  have hGn : ∀ r ∈ snapReads Γ b (snapLabels b), r.2 ∉ entryVars Γ p →
      σ' (ghost r.1 r.2) = none := fun r hr hre => by
    rw [hk _ fun hm => ?_]
    · exact he.free _ (ghostStr_ghost _ _)
    · obtain ⟨q, hq, he'⟩ := List.mem_map.1 hm
      have := ghost_inj (hlab q (hP q hq).1) (hlab r hr) he'
      exact hre (this.2 ▸ (hP q hq).2)
  refine ⟨⟨rfl, rfl, rfl, fun y hy => hA y hy, rfl, he.snaps, fun l _ => he.snaps l, he.free⟩,
    fun r hr => ?_, fun r hr => ?_, fun r hr v hv => ?_, fun r hr E hE => ?_, he.entb⟩
  · show σ'' (flag r.1) = _
    rw [hs' r.1 (by simpa [List.mem_eraseDups] using ⟨r.2, hr⟩), he.snaps, hf]; rfl
  · show (σ'' (ghost r.1 r.2)).isSome = _
    rw [hG r hr]
    by_cases hre : r.2 ∈ entryVars Γ p
    · rw [hs r (List.mem_filter.2 ⟨hr, by simpa using hre⟩)]
    · rw [hGn r hr hre, he.loc r hr hre]
  · change σ'' (ghost r.1 r.2) = some v at hv
    rw [hG r hr] at hv
    by_cases hre : r.2 ∈ entryVars Γ p
    · rw [hs r (List.mem_filter.2 ⟨hr, by simpa using hre⟩)] at hv
      exact hf ▸ (read_val hok ht hr hv s.heap).1
    · rw [hGn r hr hre] at hv; cases hv
  · rw [he.snaps] at hE; cases hE

end Snap

/-! ## The positions in a block of a body with snapshots -/

section Pos

variable {Γ : UnorderedProgram} {p : Procedure} {b : Body}

theorem checkedBaseCmd_ne_nil (vars : List (String × String)) (c : Cmd CortexExpression) :
    checkedBaseCmd Γ vars c ≠ [] := by
  unfold checkedBaseCmd; split <;> simp

/-- Every command has a checked command. -/
theorem ck_ne_nil (c : IRCmd) : ck Γ p c ≠ [] := by
  unfold ck checkedCmd
  split
  all_goals first
    | (split <;> simp)
    | simp [checkedBaseCmd_ne_nil]
    | simp

/-- The checked commands of an `init` start with it. -/
theorem ck_init_head (y : Core.CoreIdent) (t : LTy) (e : ExprOrNondet CortexExpression)
    (md : MD) : ∃ cs, ck Γ p (.cmd (.init y t e md)) = .cmd (.init y t e md) :: cs := by
  cases e <;> exact ⟨_, rfl⟩

theorem initBefore_other {l : String} {x : Core.CoreIdent} {seen : Bool} {c : IRCmd}
    {cs : List IRCmd} (hi : ∀ y t e md, c ≠ .cmd (.init y t e md))
    (hs : ∀ l' md, c ≠ .snapshot l' md) :
    initBefore l x seen (c :: cs) = initBefore l x seen cs := by
  cases c with
  | cmd k =>
    cases k with
    | init y t e md => exact absurd rfl (hi y t e md)
    | _ => rfl
  | snapshot l' md => exact absurd rfl (hs l' md)
  | _ => rfl

/-- An `init` of `x` before each snapshot `l` comes before a snapshot `l` in the same block. -/
theorem initBefore_snap {l : String} {x : Core.CoreIdent} {md : MD} {rest : List IRCmd} :
    ∀ (done : List IRCmd) (seen : Bool),
      initBefore l x seen (done ++ .snapshot l md :: rest) = true →
      seen = true ∨ ∃ t e md', IRCmd.cmd (.init x t e md') ∈ done
  | [], seen, h => by
    simp only [List.nil_append, initBefore, bne_self_eq_false, Bool.false_or,
      Bool.and_eq_true] at h
    exact .inl h.1
  | c :: done, seen, h => by
    rw [List.cons_append] at h
    by_cases hi : ∃ y t e md', c = .cmd (.init y t e md')
    · obtain ⟨y, t, e, md', rfl⟩ := hi
      rcases initBefore_snap done _ h with h' | ⟨t', e', md'', h'⟩
      · by_cases hyx : y = x
        · subst hyx; exact .inr ⟨t, e, md', .head _⟩
        · simp only [Bool.or_eq_true, beq_iff_eq, hyx, or_false] at h'
          exact .inl h'
      · exact .inr ⟨t', e', md'', .tail _ h'⟩
    · simp only [not_exists] at hi
      by_cases hs : ∃ l' md', c = .snapshot l' md'
      · obtain ⟨l', md', rfl⟩ := hs
        simp only [initBefore, Bool.and_eq_true] at h
        rcases initBefore_snap done _ h.2 with h' | ⟨t', e', md'', h'⟩
        · exact .inl h'
        · exact .inr ⟨t', e', md'', .tail _ h'⟩
      · simp only [not_exists] at hs
        rw [initBefore_other hi hs] at h
        rcases initBefore_snap done _ h with h' | ⟨t', e', md'', h'⟩
        · exact .inl h'
        · exact .inr ⟨t', e', md'', .tail _ h'⟩

/-- A position in a block with no command left is at the block's end, in both runs. -/
theorem inB_nil {lab : Label} {ds : List IRCmd} {tr : TransferCmd Label CortexExpression}
    {s : CState} (h : InB Γ p b lab [] ds tr s) :
    ds = [] ∧ ∃ blk, b.cfg.blocks.lookup lab = some blk ∧ blk.transfer = tr := by
  obtain ⟨blk, done, rest, pre, X, hl, -, htr, hcs, hds, -, -⟩ := h
  obtain ⟨⟨rfl, hr⟩, rfl⟩ := List.append_eq_nil_iff.1 hcs.symm |>.imp_left List.append_eq_nil_iff.1
  have hr' : rest = [] := by
    cases rest with
    | nil => rfl
    | cons r rest' =>
      rw [List.flatMap_cons] at hr
      exact absurd (List.append_eq_nil_iff.1 hr).1 (ck_ne_nil r)
  subst hr'
  exact ⟨by simpa using hds, blk, hl, htr⟩

/-- **The head of the remaining commands of a position in a block**: a command that runs as is,
the same in both runs; or a snapshot, a check or an `init` of a local read at a snapshot, its own
checked command, which the output runs as its lowering (`K`). After it, the runs are at a position
of the same block. -/
theorem inB_head (hok : SnapOK Γ p b) {lab : Label} {c : IRCmd} {cs' ds : List IRCmd}
    {tr : TransferCmd Label CortexExpression} {s : CState}
    (h : InB Γ p b lab (c :: cs') ds tr s) :
    (plainOK Γ (snapLabels b) (entryVars Γ p) (snapReads Γ b (snapLabels b)) c = true ∧
      ∃ ds', ds = c :: ds' ∧ ∀ s₁ : CState,
        (∀ y, y ≠ heapIdent → (s.env.store y).isSome → (s₁.env.store y).isSome) →
        (∀ y t e md, c = .cmd (.init y t e md) → (s₁.env.store y).isSome) →
        InB Γ p b lab cs' ds' tr s₁) ∨
    (∃ lb ∈ b.cfg.blocks, c ∈ lb.2.cmds ∧ ck Γ p c = [c] ∧ ∃ ds', ds = K Γ p b c ++ ds' ∧
      (∀ l md, c = .snapshot l md → ∀ q ∈ snapReads Γ b (snapLabels b), q.1 = l →
        q.2 ∉ entryVars Γ p → (s.env.store q.2).isSome) ∧
      ((∃ l md, c = .snapshot l md) ∨ (∃ e, checkCond? c = some e) ∨
        ∃ x t e md, c = .cmd (.init x t e md) ∧ x ∉ entryVars Γ p ∧
          (∃ q ∈ snapReads Γ b (snapLabels b), q.2 = x) ∧ (procVars Γ p).lookup x.name = none ∧
          plainOK Γ (snapLabels b) (x :: entryVars Γ p) (snapReads Γ b (snapLabels b)) c) ∧
      ∀ s₁ : CState,
        (∀ y, y ≠ heapIdent → (s.env.store y).isSome → (s₁.env.store y).isSome) →
        (∀ y t e md, c = .cmd (.init y t e md) → (s₁.env.store y).isSome) →
        InB Γ p b lab cs' ds' tr s₁) := by
  obtain ⟨blk, done, rest, pre, X, hl, hcmds, htr, hcs, hds, hpx, hdone⟩ := h
  have hmono : ∀ s₁ : CState,
      (∀ y, y ≠ heapIdent → (s.env.store y).isSome → (s₁.env.store y).isSome) →
      ∀ y ty e md, IRCmd.cmd (.init y ty e md) ∈ done → y ≠ heapIdent →
        (s₁.env.store y).isSome := fun s₁ hm y ty e md hy hh => hm y hh (hdone y ty e md hy hh)
  cases pre with
  | cons c' pre' =>
    simp only [List.cons_append, List.cons.injEq] at hcs
    obtain ⟨rfl, rfl⟩ := hcs
    refine .inl ⟨hpx c (.head _), _, by rw [hds]; rfl, fun s₁ hm _ => ⟨blk, done, rest, pre', X,
      hl, hcmds, htr, rfl, rfl, fun c hc => hpx c (.tail _ hc), hmono s₁ hm⟩⟩
  | nil =>
    cases rest with
    | nil =>
      simp only [List.flatMap_nil, List.nil_append] at hcs hds
      subst hcs hds
      refine .inl ⟨hpx c (by simp), _, rfl, fun s₁ hm _ => ⟨blk, done, [], [], cs', hl, hcmds,
        htr, by simp, by simp, fun c hc => hpx c (by simp_all), hmono s₁ hm⟩⟩
    | cons r rest' =>
      have hlb : (lab, blk) ∈ b.cfg.blocks := CopyAssignedInputs.mem_of_lookup hl
      have hr : r ∈ (lab, blk).2.cmds := by rw [hcmds]; simp
      obtain ⟨c₀, cs₀, hck⟩ : ∃ c₀ cs₀, ck Γ p r = c₀ :: cs₀ := by
        cases h' : ck Γ p r with
        | nil => exact absurd h' (ck_ne_nil r)
        | cons c₀ cs₀ => exact ⟨c₀, cs₀, rfl⟩
      simp only [List.nil_append, List.flatMap_cons, hck, List.cons_append,
        List.cons.injEq] at hcs
      obtain ⟨rfl, rfl⟩ := hcs
      have hcmds' : blk.cmds = (done ++ [r]) ++ rest' := by rw [hcmds]; simp
      have hdone' : ∀ s₁ : CState,
          (∀ y, y ≠ heapIdent → (s.env.store y).isSome → (s₁.env.store y).isSome) →
          (∀ y t e md, r = .cmd (.init y t e md) → (s₁.env.store y).isSome) →
          ∀ y ty e md, IRCmd.cmd (.init y ty e md) ∈ done ++ [r] → y ≠ heapIdent →
            (s₁.env.store y).isSome := fun s₁ hm hi y ty e md hy hh => by
        rcases List.mem_append.1 hy with hy | hy
        · exact hmono s₁ hm y ty e md hy hh
        · exact hi y ty e md (List.mem_singleton.1 hy).symm
      have hcr : ∀ y t e md, r = .cmd (.init y t e md) → c = r := fun y t e md he => by
        subst he
        obtain ⟨cs, hcs⟩ := ck_init_head (Γ := Γ) (p := p) y t e md
        rw [hck] at hcs
        exact (List.cons.inj hcs).1
      rcases cmd_class hok hlb hr with ⟨hK, hpl⟩ | ⟨hck1, hcl⟩
      · refine .inl ⟨hpl c (by rw [hck]; exact .head _), cs₀ ++ rest'.flatMap (K Γ p b) ++ X,
          by rw [hds]; simp [hK, hck], fun s₁ hm hi => ⟨blk, done ++ [r], rest', cs₀, X, hl,
            hcmds', htr, by simp, by simp, fun c' hc' => ?_, hdone' s₁ hm fun y t e md he =>
              hi y t e md ((hcr y t e md he).trans he)⟩⟩
        rcases List.mem_append.1 hc' with hc' | hc'
        · exact hpl c' (by rw [hck]; exact .tail _ hc')
        · exact hpx c' (by simp [hc'])
      · rw [hck1, List.cons.injEq] at hck
        obtain ⟨rfl, rfl⟩ := hck
        refine .inr ⟨(lab, blk), hlb, hr, hck1, rest'.flatMap (K Γ p b) ++ X,
          by rw [hds]; simp, fun l md hc q hq hql hqe => ?_, hcl,
          fun s₁ hm hi => ⟨blk, done ++ [r], rest', [], X, hl, hcmds', htr, by simp, by simp,
            fun c' hc' => hpx c' (by simpa using hc'), hdone' s₁ hm hi⟩⟩
        subst hc
        obtain ⟨-, hh, -, -, -, hloc⟩ := readOK_spec (hok.reads q hq)
        have hib := (hloc hqe).2 (lab, blk) hlb
        rw [hcmds, ← hql] at hib
        rcases initBefore_snap done false hib with h' | ⟨t', e', md', h'⟩
        · cases h'
        · exact hdone q.2 t' e' md' h' hh

/-- The lookup of a block among blocks with their commands mapped. -/
theorem lookup_mapCmds (S : IRCmd → List IRCmd) :
    ∀ (l : List (Label × LBlock)) {lab : Label} {blk : LBlock}, l.lookup lab = some blk →
      (l.map fun (t, blk) => (t, { blk with cmds := blk.cmds.flatMap S })).lookup lab =
        some { blk with cmds := blk.cmds.flatMap S }
  | [], _, _, h => nomatch h
  | (a, v) :: l, lab, blk, h => by
    by_cases hk : lab = a
    · subst hk
      simp only [List.lookup_cons_self, Option.some.injEq] at h
      subst h
      simp
    · have hk' : (lab == a) = false := by simpa using hk
      simp only [List.lookup, hk'] at h
      simp only [List.map_cons, List.lookup, hk']
      exact lookup_mapCmds S l h

/-- **The fetch of a block of a body with snapshots** is the fetch of its lowering, at a position
with no command run. -/
theorem fetch_snap (hok : SnapOK Γ p b) {fr : Fr} (hfr : FrOK Γ p b fr) {lab : Label}
    {B : IBlock} (hl : List.lookup lab (fr.cfg Γ).blocks = some B) (s : CState) :
    ∃ B', List.lookup lab ((frS Γ p b fr).cfg Γ).blocks = some B' ∧ B'.transfer = B.transfer ∧
      B.handlers = [] ∧ B'.handlers = [] ∧ B'.throws = B.throws ∧
      InB Γ p b lab B.cmds B'.cmds B.transfer s := by
  obtain ⟨blk, hlk, rfl⟩ := lookup_frCfg.1 hl
  have hb : fr.body = b := hfr.body
  rw [hb] at hlk
  have hne : (lab == snapEntry) = false := by
    simp only [beq_eq_false_iff_ne]
    intro he
    exact hok.noEntry (by rw [← he]; exact List.mem_map.2 ⟨_,
      CopyAssignedInputs.mem_of_lookup hlk, rfl⟩)
  have hlk' : List.lookup lab (frS Γ p b fr).body.cfg.blocks = some
      { blk with cmds := blk.cmds.flatMap (snapCmds (snapReads Γ b (snapLabels b))
        (entryVars Γ p) (ghostMono Γ p b)) } := by
    simp only [snapBody, List.lookup, hne]
    exact lookup_mapCmds _ _ hlk
  have hh : fr.body.handlers = [] := hb ▸ hok.handlers
  obtain ⟨X, h1, h2, hX⟩ : ∃ X, fr.blockCmds Γ blk = blk.cmds.flatMap (ck Γ p) ++ X ∧
      (frS Γ p b fr).blockCmds Γ { blk with cmds := blk.cmds.flatMap (snapCmds
        (snapReads Γ b (snapLabels b)) (entryVars Γ p) (ghostMono Γ p b)) } =
        blk.cmds.flatMap (K Γ p b) ++ X ∧ ∀ c ∈ X, ∃ c' ∈ fr.exits, c = .cmd c' := by
    simp only [Fr.blockCmds, hfr.vars, List.flatMap_assoc]
    split
    · refine ⟨_, rfl, ?_, fun c hc => by simpa [eq_comm] using hc⟩
      rename_i h; simp only [h]
    · refine ⟨[], rfl, ?_, nofun⟩
      rename_i h; simp only [h]
  refine ⟨_, lookup_frCfg.2 ⟨_, hlk', rfl⟩, rfl, by simp [hh], by simp [snapBody,
    hok.handlers], rfl, blk, [], blk.cmds, [], X, hlk, rfl, rfl, by rw [h1]; rfl,
    by rw [h2]; rfl, fun c hc => ?_, nofun⟩
  obtain ⟨c', hc', rfl⟩ := hX c (by simpa using hc)
  exact hok.exits c' (hfr.exits ▸ hc')

end Pos

end -- public section

end Cortex.LowerOld
