/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.TypeCheckSim
public import Strata.Languages.Cortex.TypeCheckRun
public import Strata.Transform.Specification
import all Strata.Languages.Cortex.TypeCheckRel
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.AST
import Strata.Languages.Cortex.LangDefProps
import Strata.Languages.Cortex.SemanticsProps
import Strata.Util.ListUtilsProps

/-! # Correctness of the type checker

The type checker (`TypeCheck.run .source`) annotates the expressions of a program; its output
differs from its input only in the free-variable annotations of the expressions of the
constrained types and the procedures (`ProgRel`, `run_progRel`). Every run of the input from an
entry is simulated in lockstep by a run of the output from the entry with the annotated body and
postconditions (`tcFrame`), with events whose conditions have the same values (`trace_sim`,
`ensuresEvents_rel`).

## Key definitions

- `tcFrame`, `FramePre`: the entries.

## Key theorems

- `typeCheck_overapproximates`.
-/

namespace Cortex.TypeCheck

open Lambda Imperative Strata.Logic Imperative.Specification.Transform Cortex.Sem
open CopyAssignedInputs (SameCond)

public section

/-- The entry of the output `Γ'` for the entry `st` of the input: `st` with the body and the
postconditions of `Γ'`'s procedure of its frame's name. -/
@[expose] def tcFrame (Γ' : UnorderedProgram) (st : Entry) : Option Entry :=
  (Γ'.findProcedure? st.frame.proc).bind fun p' => p'.body.map fun b' =>
    { frame := { st.frame with body := b' }, ensures := p'.ensures }

/-- The entries of `typeCheck_overapproximates`: the frame of a procedure of `Γ`, with its body,
and its postconditions. -/
@[expose] def FramePre (Γ : UnorderedProgram) (st : Entry) : Prop :=
  ∃ p, Γ.findProcedure? st.frame.proc = some p ∧ p.body = some st.frame.body ∧
    p.ensures = st.ensures

/-- The expressions of related commands are related one by one. -/
private theorem cmdRel_exprs {Γ : UnorderedProgram} {c c' : IRCmd} (h : CmdRel Γ c c') :
    List.Rel₂ (ExprRel Γ) c.exprs c'.exprs := by
  cases c <;> cases c' <;> simp only [CmdRel] at h <;> (try exact h.elim)
  case cmd.cmd b b' =>
    cases b <;> cases b' <;> simp only [BaseRel] at h <;> (try exact h.elim)
    case init.init _ _ e _ _ _ e' _ =>
      cases e <;> cases e' <;> simp only [RhsRel, and_false] at h <;> first | exact .nil |
        exact .cons h.2.2.2 .nil
    case set.set l e _ l' e' _ =>
      obtain ⟨hl, -, he⟩ := h
      have hx : List.Rel₂ (ExprRel Γ) l.exprs l'.exprs := by
        cases l <;> cases l' <;> simp only [LocRel] at hl <;> (try exact hl.elim)
        · exact .nil
        · exact .cons hl.2 .nil
        · obtain ⟨rfl, rfl⟩ := hl
          exact .cons (ExprRel.refl _ _) (.cons (ExprRel.refl _ _) .nil)
        · obtain ⟨rfl, rfl⟩ := hl
          exact .cons (ExprRel.refl _ _) .nil
      cases e <;> cases e' <;> simp only [RhsRel] at he <;> (try exact he.elim)
      · exact hx.append (.cons he .nil)
      · exact hx
    all_goals exact .cons h.2.2 .nil
  all_goals repeat (have := h.1; replace h := h.2)
  all_goals simp only [IRCmd.exprs]
  all_goals first
    | exact rel₂_map (fun _ _ h => And.right h) h
    | repeat' (first | assumption | exact .nil | exact ⟨by assumption, by assumption⟩ |
        apply List.Rel₂.cons)

/-- Related commands update and declare the same variables. -/
private theorem cmdRel_vars {Γ : UnorderedProgram} {c c' : IRCmd} (h : CmdRel Γ c c') :
    c'.updated = c.updated ∧ c'.declared = c.declared := by
  cases c <;> cases c' <;> simp only [CmdRel] at h <;> (try exact h.elim)
  case cmd.cmd b b' =>
    cases b <;> cases b' <;> simp only [BaseRel] at h <;> (try exact h.elim)
    case set.set l _ _ l' _ _ =>
      cases l <;> cases l' <;> simp only [LocRel, false_and] at h
      · obtain ⟨rfl, -⟩ := h
        exact ⟨rfl, rfl⟩
      all_goals exact ⟨rfl, rfl⟩
    all_goals (obtain ⟨rfl, -⟩ := h; exact ⟨rfl, rfl⟩)
  all_goals repeat (have := h.1; replace h := h.2)
  all_goals subst_vars; exact ⟨rfl, rfl⟩

mutual
/-- Dropping the type annotations keeps the variables the erasure of an expression reads at a
stamp. -/
private theorem hfvs_stripTys : ∀ (e : Expr) (s : StateLabel := .current),
    LocExpr.hfvs (stripTys e) s = LocExpr.hfvs e s
  | .const .., _ | .op .., _ | .bvar .., _ => rfl
  | .read _ l _, s => hfvs_stripLocTys l s
  | .abs _ _ _ e, s => by simp only [stripTys, LocExpr.hfvs]; exact hfvs_stripTys e s
  | .quant _ _ _ _ x y, s | .app _ x y, s | .eq _ x y, s => by
    simp only [stripTys, LocExpr.hfvs, hfvs_stripTys x s, hfvs_stripTys y s, Cortex.noReads_apply,
        List.map_nil, List.append_nil]
  | .ite _ c x y, s => by
    simp only [stripTys, LocExpr.hfvs, hfvs_stripTys c s, hfvs_stripTys x s, hfvs_stripTys y s]
/-- Dropping the type annotations of a location keeps the variables the erasure of its read
reads at a stamp. -/
private theorem hfvs_stripLocTys : ∀ (l : Location) (s : StateLabel := .current),
    Location.hfvs (stripLocTys l) s = Location.hfvs l s
  | .var _, _ => rfl
  | .field r _, s => by simp only [stripLocTys, Location.hfvs, hfvs_stripTys r s]
  | .elem a i, s => by simp only [stripLocTys, Location.hfvs, hfvs_stripTys a s, hfvs_stripTys i s]
  | .stateAt e t, _ => hfvs_stripTys e t
end

/-- The erasures of related expressions read the same variables. -/
private theorem ExprRel.hfvs {Γ : UnorderedProgram} {e e' : Expr} (h : ExprRel Γ e e') :
    LocExpr.hfvs e' = LocExpr.hfvs e := by
  rw [← hfvs_stripTys e', h.2, hfvs_stripTys]

/-- Related commands read the same variables. -/
private theorem cmdRel_usedVars {Γ : UnorderedProgram} {c c' : IRCmd} (h : CmdRel Γ c c') :
    c'.usedVars = c.usedVars := by
  have hf : c'.exprs.flatMap LocExpr.fvs = c.exprs.flatMap LocExpr.fvs :=
    ((cmdRel_exprs h).flatMap_eq fun _ _ h => h.fvs.symm).symm
  have hh : c'.exprs.flatMap LocExpr.hfvs = c.exprs.flatMap LocExpr.hfvs :=
    ((cmdRel_exprs h).flatMap_eq fun a b h => (ExprRel.hfvs (e := a) (e' := b) h).symm).symm
  cases c <;> cases c' <;> simp only [CmdRel] at h <;> (try exact h.elim)
  case cmd.cmd b b' =>
    cases b <;> cases b' <;> simp only [BaseRel] at h <;> (try exact h.elim)
    case set.set l _ _ l' _ _ =>
      cases l <;> cases l' <;> simp only [LocRel, false_and] at h
      all_goals first | exact hf | exact hh
    all_goals exact hf
  all_goals exact hh

/-- Related bodies use and declare the same variables. -/
private theorem bodyRel_vars {Γ : UnorderedProgram} {b b' : Body} (h : BodyRel Γ b b') :
    b'.used = b.used ∧ b'.declared = b.declared := by
  refine ⟨(h.2.1.flatMap_eq fun ⟨_, blk⟩ ⟨_, blk'⟩ hb => ?_).symm,
    (h.2.1.flatMap_eq fun _ _ hb => hb.2.1.flatMap_eq fun _ _ hc => (cmdRel_vars hc).2.symm).symm⟩
  obtain ⟨-, hc, ht⟩ := hb
  dsimp only at hc ht ⊢
  congr 1
  · exact hc.flatMap_eq fun c c' hcc => by rw [cmdRel_usedVars hcc, (cmdRel_vars hcc).1]
  generalize blk.transfer = t at ht ⊢
  generalize blk'.transfer = t' at ht ⊢
  cases t <;> cases t' <;> simp only [TransRel] at ht <;> (try exact ht.elim)
  · exact (ExprRel.hfvs ht.2.2.2).symm
  · rfl
  · rfl

/-- Related bodies of related programs check their handlers alike. -/
private theorem checkHandlers_rel {Γ Γ' : UnorderedProgram} (hc : ProgRel Γ Γ') {b b' : Body}
    (h : BodyRel Γ b b') : b'.checkHandlers Γ' = b.checkHandlers Γ := by
  have hl : b'.cfg.labels = b.cfg.labels := (h.2.1.map_eq fun _ _ h => h.1.symm).symm
  simp only [Body.checkHandlers, hl, h.same.2.1, hc.findComposite_eq]

/-- The context the semantics reads of the unordered program `Γ`. -/
private abbrev cx (Γ : UnorderedProgram) : UnorderedProgram := (Program.unordered Γ).ctx

section congr

variable {Γ₁ Γ₂ : UnorderedProgram} (he : Sem.eraseExpr Γ₁ = Sem.eraseExpr Γ₂)
include he

/-- Programs that erase expressions alike relate expressions alike. -/
private theorem exprRel_congr : ExprRel Γ₁ = ExprRel Γ₂ := by
  funext e e'; simp only [ExprRel, he]

/-- Programs that erase expressions alike relate commands alike. -/
private theorem cmdRel_congr : CmdRel Γ₁ = CmdRel Γ₂ := by
  have hx := exprRel_congr he
  have hr : RhsRel Γ₁ = RhsRel Γ₂ := by
    funext a b; cases a <;> cases b <;> simp only [RhsRel, hx]
  have hl : LocRel Γ₁ = LocRel Γ₂ := by
    funext a b; cases a <;> cases b <;> simp only [LocRel, hx]
  have hb : BaseRel Γ₁ = BaseRel Γ₂ := by
    funext a b; cases a <;> cases b <;> simp only [BaseRel, hr, hx, hl]
  funext a b; cases a <;> cases b <;> simp only [CmdRel, hb, hx]

/-- Programs that erase expressions alike relate procedures alike. -/
private theorem procRel_congr : ProcRel Γ₁ = ProcRel Γ₂ := by
  have hx := exprRel_congr he
  have ht : TransRel Γ₁ = TransRel Γ₂ := by
    funext a b; cases a <;> cases b <;> simp only [TransRel, hx]
  have hl : BlockRel Γ₁ = BlockRel Γ₂ := by
    funext a b; simp only [BlockRel, ht, cmdRel_congr he]
  have hb : BodyOptRel Γ₁ = BodyOptRel Γ₂ := by
    have hi : InvRel Γ₁ = InvRel Γ₂ := by funext a b; simp only [InvRel, hx]
    have hb : BodyRel Γ₁ = BodyRel Γ₂ := by funext a b; simp only [BodyRel, hl, hi]
    funext a b; simp only [BodyOptRel, hb]
  have h1 : PreRel Γ₁ = PreRel Γ₂ := by funext a b; simp only [PreRel, hx]
  have h2 : PostRel Γ₁ = PostRel Γ₂ := by funext a b; simp only [PostRel, hx]
  funext p p'
  exact propext ⟨fun h => ⟨h.1, h1 ▸ h.2, h2 ▸ h.3, hb ▸ h.4⟩,
    fun h => ⟨h.1, h1 ▸ h.2, h2 ▸ h.3, hb ▸ h.4⟩⟩

/-- Programs that erase expressions alike relate constrained types alike. -/
private theorem consRel_congr : ConsRel Γ₁ = ConsRel Γ₂ := by
  funext a b; simp only [ConsRel, exprRel_congr he]

end congr

/-- The contexts of related programs are related. -/
private theorem progRel_cx {Γ Γ' : UnorderedProgram} (hc : ProgRel Γ Γ') :
    ProgRel (cx Γ) (cx Γ') := by
  have he : Sem.eraseExpr (cx Γ) = Sem.eraseExpr Γ := by
    funext e
    exact LocExpr.lower_congr (Γ := Γ) (Γ' := cx Γ) (HeapExplicit.eraseMono_congr rfl rfl)
      (fun _ => rfl) rfl rfl (Sem.quantRange_congr (HeapExplicit.eraseMono_congr rfl rfl) rfl rfl
        rfl)
      e
  refine ⟨?_, consRel_congr he ▸ hc.cons, procRel_congr he ▸ hc.procs⟩
  simp only [cx, Program.ctx, hc.composites_eq, hc.globals_eq,
    show Γ'.stateFunctions = Γ.stateFunctions from congrArg (·.stateFunctions) hc.eq]

/-- **The type checker over-approximates its input.** For a program `Γ` whose constrained types
the checker covers (`constrainedOk`), whose annotations are ground (`programAnnotsGround`) and
whose variable types, constant sorts and function signatures the checker reads as the relation
does (`inputsOk`), and that the checker turns into `Γ'`: from the same initial environment, every
run of `Γ` from an entry (`FramePre`) has a run of `Γ'` from the entry with the annotated body
and postconditions (`tcFrame`), event by event with conditions of the same values, and a run that
ends has one that ends in the same environment; the initial environment is well formed for
`Γ'`. -/
theorem typeCheck_overapproximates {Γ Γ' : UnorderedProgram} (hrun : run .source Γ = .ok Γ')
    (hok : constrainedOk Γ = true) (hg : programAnnotsGround Γ = true)
    (hin : inputsOk Γ = true) (params : Core.Logic.InitEnvWFParams) :
    OverapproximatesTracesUptoWhen (List.Rel₂ SameCond) (· = ·) (· = ·)
      (EventLang.cortex (.unordered Γ)) (EventLang.cortex (.unordered Γ'))
      (tcFrame Γ') (FramePre Γ) params params := by
  have hc := progRel_cx (run_progRel hrun hok hg hin)
  intro st st' hT ⟨p, hfp, hpb, hpe⟩ ρ₀ ρ₀' hρ hwf
  subst hρ
  replace hfp : (cx Γ).findProcedure? st.frame.proc = some p := hfp
  obtain ⟨p', hfp', hp⟩ := OptRel.exists_of_some (hfp ▸ hc.findProcedure_rel st.frame.proc)
  obtain ⟨b', hpb', hb⟩ := OptRel.exists_of_some (hpb ▸ hp.body)
  simp only [tcFrame, show Γ'.findProcedure? st.frame.proc = some p' from hfp', hpb',
    Option.bind_some, Option.map_some] at hT
  obtain rfl := Option.some.inj hT
  have hpo : st.frame.procOf (cx Γ) = p := Frame.procOf_eq hfp hpb
  have hpo' : ({ st.frame with body := b' } : Frame).procOf (cx Γ') = p' :=
    Frame.procOf_eq hfp' hpb'
  have hfr : FrRel (cx Γ) (st.frame.toFr (cx Γ))
      (({ st.frame with body := b' } : Frame).toFr (cx Γ')) :=
    ⟨hb, rfl, by simp only [Frame.toFr, hpo, hpo', hc.procVars_rel hp],
      by simp only [Frame.toFr, hpo, hpo']; exact hc.exitChecks_rel hp⟩
  have h0 : CfgRel (cx Γ) (cx Γ') (st.frame.toFr (cx Γ))
      (({ st.frame with body := b' } : Frame).toFr (cx Γ')) (st.frame.entryCfg (cx Γ) ρ₀)
      (({ st.frame with body := b' } : Frame).entryCfg (cx Γ') ρ₀) := by
    unfold Frame.entryCfg
    rw [hpo, hpo', show b'.cfg.entry = st.frame.body.cfg.entry from hb.same.1]
    exact entry_cfgRel (hc.entryChecks_rel hp) _
  have hrun : ∀ {τ d}, (EventLang.cortex (.unordered Γ)).traceStar
      ((EventLang.cortex (.unordered Γ)).stmtCfg st ρ₀) τ d →
      ∃ d' τ', (EventLang.cortex (.unordered Γ')).traceStar
        ((EventLang.cortex (.unordered Γ')).stmtCfg
          { frame := { st.frame with body := b' }, ensures := p'.ensures } ρ₀) τ' d' ∧
        List.Rel₂ SameCond τ τ' ∧ ∀ ρ, d = .done ρ → d' = .done ρ := by
    intro τ d htr
    rcases StepProc.run_cases htr with ⟨c, rfl, h'⟩ | ⟨s, evs₁, rfl, h', rfl⟩
    · obtain ⟨c', τ', htr', hrel, -⟩ := trace_sim hc h' _ _ hfr _ h0
      exact ⟨_, τ', StepProc.run_running htr', hrel, fun _ h => nomatch h⟩
    · obtain ⟨c', τ', htr', hrel, hcfg⟩ := trace_sim hc h' _ _ hfr _ h0
      cases c' <;> simp only [CfgRel] at hcfg
      subst hcfg
      refine ⟨_, _, StepProc.run_done htr', hrel.append ?_, fun _ h => h⟩
      exact hc.ensuresEvents_rel (hpe ▸ hp.ensures) _ _ _ _
  have hterm : ∀ ρ' τ, (EventLang.cortex (.unordered Γ)).traceStar
      ((EventLang.cortex (.unordered Γ)).stmtCfg st ρ₀) τ (.done ρ') →
      ∃ ρ'' τ', (EventLang.cortex (.unordered Γ')).traceStar
        ((EventLang.cortex (.unordered Γ')).stmtCfg
          { frame := { st.frame with body := b' }, ensures := p'.ensures } ρ₀) τ' (.done ρ'') ∧
        ρ' = ρ'' ∧ List.Rel₂ SameCond τ τ' := by
    intro ρ' τ htr
    obtain ⟨d', τ', htr', hrel, hd⟩ := hrun htr
    exact ⟨ρ', τ', hd ρ' rfl ▸ htr', rfl, hrel⟩
  refine ⟨fun cfg τ htr => (hrun htr).elim fun d' ⟨τ', h1, h2, _⟩ => ⟨d', τ', h1, h2⟩, hterm,
    fun _ ρ' τ htr => hterm ρ' τ htr, ?_⟩
  obtain ⟨hU, hD⟩ := bodyRel_vars hb
  have hrt := hwf.refTag
  have hha := hwf.heapApi
  exact
    { toWellFormedSemanticEval := hwf.toWellFormedSemanticEval
      storeWellDefined := hwf.storeWellDefined
      refTag := by
        obtain ⟨h1, h2, h3, h4⟩ := hrt
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          (try simp only [refTagNames, hc.composites_eq, hc.arrayTys_eq]) <;> assumption
      heapApi := by
        cases hha
        constructor <;> (try simp only [hc.heapApiNames_eq, hc.programFields_eq,
          hc.fieldMonoTy_eq, hc.elemTys_eq, hc.heapClosed_eq]) <;> assumption
      procsWF := fun p₂' hp₂' b₂' hb₂' => by
        obtain ⟨p₂, hp₂, hr⟩ := hc.procs.exists_of_mem_right hp₂'
        have hbr := hr.body
        cases hb₂ : p₂.body with
        | none => simp only [BodyOptRel, OptRel, hb₂, hb₂'] at hbr
        | some b₂ =>
          simp only [BodyOptRel, OptRel, hb₂, hb₂'] at hbr
          obtain ⟨h1, h2, h3⟩ := hwf.procsWF p₂ hp₂ b₂ hb₂
          exact ⟨hr.same.2.1 ▸ h1, hr.same.2.2.1 ▸ h2, checkHandlers_rel hc hbr ▸ h3⟩
      entryHandlers := checkHandlers_rel hc hb ▸ hwf.entryHandlers
      entryReadsDefined := fun x hx hxd => hwf.entryReadsDefined x (hU ▸ hx) (hD ▸ hxd)
      entryDeclaredUndefined := fun x hx => hwf.entryDeclaredUndefined x (hD ▸ hx)
      globalsTyped := fun xt hxt v hv => by
        rw [hc.eraseTy_eq]; exact hwf.globalsTyped xt (hc.globals_eq ▸ hxt) v hv
      paramsTyped := fun p₂ hp₂ xt hxt v hv => by
        obtain rfl := Option.some.inj (hp₂.symm.trans hfp')
        rw [hc.eraseTy_eq]
        rw [hp.same.2.1, hp.same.2.2.1] at hxt
        exact hwf.paramsTyped p hfp xt hxt v hv
      inputsBound := by
        rw [hpo', hp.same.2.1, ← hpo]; exact hwf.inputsBound
      entryHeap := by rw [hc.wellTagged_eq]; exact hwf.entryHeap
      entryRefsBound := fun p₂ hp₂ hin₂ x hx => by
        obtain rfl := Option.some.inj (hp₂.symm.trans hfp')
        have hr : refInputs (cx Γ') p₂ = refInputs (cx Γ) p := by
          simp only [refInputs, safeMono?, hp.same.2.1, hc.eraseTy_eq]
        rw [hr] at hx
        exact hwf.entryRefsBound p hfp (hp.same.2.1 ▸ hin₂) x hx
      reservedFresh := hwf.reservedFresh }

end -- public section

end Cortex.TypeCheck
