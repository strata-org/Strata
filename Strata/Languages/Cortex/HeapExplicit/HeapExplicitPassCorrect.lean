/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCorrect
public import Strata.Languages.Cortex.HeapExplicit.HeapExplicitPassSim
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicit
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitPassSim
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.LangDef
import Strata.Languages.Cortex.LowerDynamicProps
import Strata.Transform.SpecificationProps

/-! # `HeapExplicit.pass` over-approximates its input

`HeapExplicit.pass` runs `HeapExplicit.run` and then rewrites the expressions of its output: the
reads of fields and of elements become explicit heap reads, and the calls of state-reading
functions become calls of their Core functions (`passMap`). It refuses an output whose commands,
guards and contracts do not erase as before the rewrite (`ctxAgrees`), whose entry frames do not
(`entryFramesAgree`), or whose Core functions of state-reading functions have types that do not
erase to themselves (`heapFnTysStable`). The rewrite then runs as the output of `run`
(`runs_entry`): the frame of every entry that `run` lowers from an entry of `EntryPre` agrees
with its rewrite (`frameAgrees_of_check`), and the rewrite of the calls of state-reading
functions in postconditions keeps their erasure (`LocExpr.lower_sfCalls`). The pass
over-approximates its input as the composition of `run` (`heapExplicit_overapproximates`) with
the rewrite.

## Key theorems

- `passMap_overapproximates`: the rewrite over-approximates the output of `run`.
- `heapExplicitPass_overapproximates`: the pass over-approximates its input.

## Key definitions

- `LocExpr.sfCalls`: the rewrite of the calls of state-reading functions in postconditions.
- `sfGlobals`, `passExtra`, `passEntry`: the entry of the output for an entry of the output of
  `run`.
-/

namespace Cortex.HeapExplicit

open Imperative Lambda Strata.Logic Imperative.Specification.Transform Cortex.Sem

public section

/-- The globals that the state-reading functions of `Γ'` read. -/
@[expose] def sfGlobals (Γ' : UnorderedProgram) : List Core.Expression.Ident :=
  Γ'.stateFunctions.flatMap (·.globals.map (·.1))

/-- The variables that the rewrite of an entry may read where the entry does not: the heap
variable and the globals that the state-reading functions read. -/
@[expose] def passExtra (Γ' : UnorderedProgram) : List Core.Expression.Ident :=
  heapIdent :: sfGlobals Γ'

mutual
/-- `e` with each call of a state-reading function of `Γ` replaced by the call of its Core
function at the current stamp (`StateFunc.callT`), also under a time binder: its erasure at a
stamp reads the heap and the globals at that stamp. -/
@[expose] def LocExpr.sfCalls (Γ : UnorderedProgram) : LocExpr → LocExpr
  | .const m c => .const m c
  | .op m o ty => match Γ.findStateFunc? o.name with
    | some f => LocExpr.ofCore (f.callT Γ .current)
    | none => .op m o ty
  | .bvar m i => .bvar m i
  | .read m l ty => .read m (Location.sfCalls Γ l) ty
  | .abs m n ty e => .abs m n ty (LocExpr.sfCalls Γ e)
  | .quant m k n ty tr e => .quant m k n ty (LocExpr.sfCalls Γ tr) (LocExpr.sfCalls Γ e)
  | .app m f e => .app m (LocExpr.sfCalls Γ f) (LocExpr.sfCalls Γ e)
  | .ite m c t e => .ite m (LocExpr.sfCalls Γ c) (LocExpr.sfCalls Γ t) (LocExpr.sfCalls Γ e)
  | .eq m a b => .eq m (LocExpr.sfCalls Γ a) (LocExpr.sfCalls Γ b)
/-- `LocExpr.sfCalls` on the expressions of a location. -/
@[expose] def Location.sfCalls (Γ : UnorderedProgram) : Location → Location
  | .var x => .var x
  | .field r f => .field (LocExpr.sfCalls Γ r) f
  | .elem a i => .elem (LocExpr.sfCalls Γ a) (LocExpr.sfCalls Γ i)
  | .stateAt e t => .stateAt (LocExpr.sfCalls Γ e) t
end

/-- The entry of the output of `pass` for the entry `e` of the output `Γ'` of `run`: its body
rewritten by `passMap`, and the calls of the state-reading functions in its postconditions
rewritten into the calls of their Core functions (`LocExpr.sfCalls`). -/
@[expose] def passEntry (Γ' : UnorderedProgram) (e : Entry) : Entry :=
  mapEntry (passMap Γ') e (LocExpr.sfCalls (Program.unordered Γ').ctx)

end -- public section

/-- Rewriting the expressions of a procedure twice is rewriting them once by the composition. -/
private theorem exprProcMap_comp (f g : Expr → Expr) (p : Procedure) :
    exprProcMap g (exprProcMap f p) = exprProcMap (g ∘ f) p := by
  have hb : ∀ b, mapBody (fun c => [mapCmdExprs g id c]) g
      (mapBody (fun c => [mapCmdExprs f id c]) f b) =
        mapBody (fun c => [mapCmdExprs (g ∘ f) id c]) (g ∘ f) b := fun _ =>
    LowerDynamic.mapBody_mapBody_congr (fun _ _ c _ => by
      simp only [mapCmdExprs, LowerDynamic.mapCmd_mapCmd]; rfl)
      fun _ _ => rfl
  cases hp : p.body <;> simp only [exprProcMap, List.map_map, hp, Option.map_none,
    Option.map_some, hb] <;> rfl

/-- Constrained types whose constraints a map keeps, and nothing else, are kept. -/
private theorem map_constrained_eq {F : ConstrainedDecl → ConstrainedDecl}
    (hF : ∀ c, F c = { c with constraint := (F c).constraint }) :
    ∀ {cs : List ConstrainedDecl}, cs.map ((·.constraint) ∘ F) = cs.map (·.constraint) →
      cs.map F = cs
  | [], _ => rfl
  | c :: cs, he => by
    simp only [List.map_cons, List.cons.injEq, Function.comp_apply] at he ⊢
    exact ⟨(hF c).trans (by rw [he.1]), map_constrained_eq hF he.2⟩

/-- The erasure of an application of Core terms embedded in a Cortex expression applies the
erasures of the embedded function and arguments. -/
private theorem lower_ofCore_mkApp {Γ : UnorderedProgram} (s : StateLabel)
    (m : Core.ExpressionMetadata) : ∀ (args : List Core.CoreExpr) (fn : Core.CoreExpr),
    LocExpr.lower Γ (LocExpr.ofCore (LExpr.mkApp m fn args)) s =
      LExpr.mkApp m (LocExpr.lower Γ (LocExpr.ofCore fn) s)
        (args.map fun a => LocExpr.lower Γ (LocExpr.ofCore a) s)
  | [], _ => rfl
  | a :: as, fn => by
    simp only [LExpr.mkApp, List.map_cons]
    rw [lower_ofCore_mkApp s m as]; rfl

/-- The call of the Core function of the state-reading function `f` at the current stamp, embedded
in an expression of a context without state-reading functions, erases at the stamp `s` to the
call at `s`, when the type of the Core function erases to itself. -/
private theorem lower_callT {Γ Γb : UnorderedProgram} (hm : eraseMono Γb = eraseMono Γ)
    (hs : Γb.stateFunctions = []) {f : StateFunc}
    (hT : eraseMono Γ (f.heapFnTy Γ) = f.heapFnTy Γ) (s : StateLabel) :
    LocExpr.lower Γb (LocExpr.ofCore (f.callT Γ .current)) s = f.callT Γ s := by
  simp only [StateFunc.callT, lower_ofCore_mkApp, List.map_map]
  simp [LocExpr.ofCore, LocExpr.lower, Location.lower, UnorderedProgram.findStateFunc?_eq_none hs,
    hm, hT, StateLabel.ident, Function.comp_def]

mutual
/-- **The rewrite of the calls of the state-reading functions keeps the erasure**, at every
stamp, in a context without state-reading functions that erases types and finds fields as `Γ`,
when the type of the Core function of each state-reading function of `Γ` erases to itself
(`heapFnTysStable`). -/
private theorem LocExpr.lower_sfCalls {Γ Γb : UnorderedProgram}
    (hm : eraseMono Γb = eraseMono Γ) (hf : ∀ r, Γb.findField? r = Γ.findField? r)
    (hs : Γb.stateFunctions = []) (hc : Γb.composites = Γ.composites)
    (hq : quantRange Γb = quantRange Γ)
    (hT : heapFnTysStable Γ = true) :
    ∀ (e : LocExpr) (s : StateLabel),
    LocExpr.lower Γb (LocExpr.sfCalls Γ e) s = LocExpr.lower Γ e s
  | .const _ _, _ => rfl
  | .op m o ty, s => by
    simp only [LocExpr.sfCalls]
    cases h : Γ.findStateFunc? o.name with
    | none => simp [LocExpr.lower, h, UnorderedProgram.findStateFunc?_eq_none hs, hm]
    | some f =>
      simp only [LocExpr.lower, h]
      simp only [heapFnTysStable, List.all_eq_true, decide_eq_true_eq] at hT
      exact lower_callT hm hs (hT f (List.mem_of_find?_eq_some h)) s
  | .bvar _ _, _ => rfl
  | .read m l ty, s => by
    simp only [LocExpr.sfCalls, LocExpr.lower]
    exact Location.lower_sfCalls hm hf hs hc hq hT m ty l s
  | .abs _ _ _ e, s => by
    simp [LocExpr.sfCalls, LocExpr.lower, hm, LocExpr.lower_sfCalls hm hf hs hc hq hT e s]
  | .quant _ _ _ _ tr e, s => by
    simp [LocExpr.sfCalls, LocExpr.lower, hm, guardObj, binderTags_congr hm hc, guardRange, hq,
      LocExpr.lower_sfCalls hm hf hs hc hq hT tr s, LocExpr.lower_sfCalls hm hf hs hc hq hT e s]
  | .app _ f e, s => by
    simp [LocExpr.sfCalls, LocExpr.lower, LocExpr.lower_sfCalls hm hf hs hc hq hT f s,
      LocExpr.lower_sfCalls hm hf hs hc hq hT e s]
  | .ite _ c t e, s => by
    simp [LocExpr.sfCalls, LocExpr.lower, LocExpr.lower_sfCalls hm hf hs hc hq hT c s,
      LocExpr.lower_sfCalls hm hf hs hc hq hT t s, LocExpr.lower_sfCalls hm hf hs hc hq hT e s]
  | .eq _ a b, s => by
    simp [LocExpr.sfCalls, LocExpr.lower, LocExpr.lower_sfCalls hm hf hs hc hq hT a s,
      LocExpr.lower_sfCalls hm hf hs hc hq hT b s]
/-- `LocExpr.lower_sfCalls` on the read of a location. -/
private theorem Location.lower_sfCalls {Γ Γb : UnorderedProgram}
    (hm : eraseMono Γb = eraseMono Γ) (hf : ∀ r, Γb.findField? r = Γ.findField? r)
    (hs : Γb.stateFunctions = []) (hc : Γb.composites = Γ.composites)
    (hq : quantRange Γb = quantRange Γ)
    (hT : heapFnTysStable Γ = true) (m : Core.ExpressionMetadata) (ty : Option LMonoTy) :
    ∀ (l : Location) (s : StateLabel),
    Location.lower Γb m ty (Location.sfCalls Γ l) s = Location.lower Γ m ty l s
  | .var _, _ => by simp [Location.sfCalls, Location.lower, hm]
  | .field r f, s => by
    simp only [Location.sfCalls, Location.lower, hf f, LocExpr.lower_sfCalls hm hf hs hc hq hT r s]
    cases Γ.findField? f with
    | none => rfl
    | some d => simp [fieldMonoTy, hm]
  | .elem a i, s => by
    simp only [Location.sfCalls, Location.lower, LocExpr.lower_sfCalls hm hf hs hc hq hT a s,
      LocExpr.lower_sfCalls hm hf hs hc hq hT i s, hm]
  | .stateAt e t, _ => by
    simp only [Location.sfCalls, Location.lower, LocExpr.lower_sfCalls hm hf hs hc hq hT e t]
end

/-- The frame check reads a frame only through its body and the name of its procedure. -/
private theorem frameAgrees_canon {Γa Γb : UnorderedProgram} {extra : List Core.Expression.Ident}
    (fr : Frame) (B : Body) :
    frameAgrees Γa Γb extra fr { fr with body := B } =
      frameAgrees Γa Γb extra
        { body := fr.body, throws := none, inputs := [], outputs := [], proc := fr.proc }
        { body := B, throws := none, inputs := [], outputs := [], proc := fr.proc } := by
  simp only [frameAgrees, Frame.toFr, Frame.procOf]
  cases Γa.findProcedure? fr.proc <;> cases Γb.findProcedure? fr.proc <;> rfl

/-- The frame of an entry that `run` lowers from an entry of `EntryPre` agrees with its rewrite
(`frameAgrees`) when `pass`'s check of the entry frames (`entryFramesAgree`) holds: the lowered
body is the body of the entry's procedure lowered with one of the two pairs of reference inputs
and parameters that the check tries. -/
private theorem frameAgrees_of_check {Γ Γ' Γo : UnorderedProgram}
    (hE : entryFramesAgree Γ Γ' Γo = true) {st st' : Entry} (hpre : EntryPre Γ st)
    (hl : lowerEntry Γ st = some st') :
    frameAgrees (Program.unordered Γ').ctx (Program.unordered Γo).ctx (passExtra Γ') st'.frame
      (passEntry Γ' st').frame = true := by
  obtain ⟨p, hp, hb⟩ := hpre.2
  obtain ⟨fr', hfr, rfl⟩ := lowerEntry_eq hl
  simp only [lowerFrame, Option.map_eq_some_iff] at hfr
  obtain ⟨b', hb', rfl⟩ := hfr
  have hname : p.name = st.frame.proc := by simpa using List.find?_some hp
  have hlb : lowerBody Γ (frameRefInputs Γ st.frame) (frameRefParams Γ st.frame)
      st.frame.body = .ok b' := by
    revert hb'
    cases lowerBody Γ (frameRefInputs Γ st.frame) (frameRefParams Γ st.frame) st.frame.body <;>
      simp [Except.toOption]
  simp only [entryFramesAgree, List.all_eq_true] at hE
  have hE' := hE p (List.mem_of_find?_eq_some hp)
  rw [hb] at hE'
  simp only [Option.all_some, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hE'
  simp only [passEntry, mapEntry]
  rw [frameAgrees_canon, ← hname]
  simp only [frameRefInputs, frameRefParams, frameProc, hp] at hlb
  by_cases hin : p.inputs.map Prod.fst = st.frame.inputs
  · simp only [Option.filter, hin, decide_true, ↓reduceIte, Option.map_some, Option.getD_some]
      at hlb
    have h1 := hE'.1
    rw [hlb] at h1
    exact h1
  · simp only [Option.filter, hin, decide_false, Bool.false_eq_true, ↓reduceIte, Option.map_none,
      Option.getD_none] at hlb
    have h2 := hE'.2
    rw [hlb] at h2
    exact h2

public section

mutual
/-- An expression mapped by `f` calls no operator `rd` lists variables for when the expression
calls none and no replacement `f` produces calls one. -/
private theorem noCalls_mapExpr {rd : ReadsOf} (f : Expr → Option Expr)
    (hf : ∀ e r, f e = some r → r.noCalls rd = true) :
    ∀ e : Expr, e.noCalls rd = true → (mapExpr f e).noCalls rd = true
  | .read m l ty, h => by
    cases hfe : f (.read m l ty) with
    | some r => simpa [mapExpr, hfe] using hf _ r hfe
    | none =>
      simp only [LocExpr.noCalls] at h
      simpa [mapExpr, hfe, LocExpr.noCalls] using noCalls_mapLocExprsIn f hf l h
  | .abs m n ty b, h => by
    cases hfe : f (.abs m n ty b) with
    | some r => simpa [mapExpr, hfe] using hf _ r hfe
    | none =>
      simp only [LocExpr.noCalls] at h
      simpa [mapExpr, hfe, LocExpr.noCalls] using noCalls_mapExpr f hf b h
  | .quant m k n ty tr b, h => by
    simp only [LocExpr.noCalls, Bool.and_eq_true] at h
    cases hfe : f (.quant m k n ty tr b) with
    | some r => simpa [mapExpr, hfe] using hf _ r hfe
    | none =>
      simp [mapExpr, hfe, LocExpr.noCalls, noCalls_mapExpr f hf tr h.1.1, h.1.2,
        noCalls_mapExpr f hf b h.2]
  | .app m a b, h => by
    simp only [LocExpr.noCalls, Bool.and_eq_true] at h
    cases hfe : f (.app m a b) with
    | some r => simpa [mapExpr, hfe] using hf _ r hfe
    | none => simp [mapExpr, hfe, LocExpr.noCalls, noCalls_mapExpr f hf a h.1,
        noCalls_mapExpr f hf b h.2]
  | .ite m c t e, h => by
    simp only [LocExpr.noCalls, Bool.and_eq_true] at h
    cases hfe : f (.ite m c t e) with
    | some r => simpa [mapExpr, hfe] using hf _ r hfe
    | none => simp [mapExpr, hfe, LocExpr.noCalls, noCalls_mapExpr f hf c h.1.1,
        noCalls_mapExpr f hf t h.1.2, noCalls_mapExpr f hf e h.2]
  | .eq m a b, h => by
    simp only [LocExpr.noCalls, Bool.and_eq_true] at h
    cases hfe : f (.eq m a b) with
    | some r => simpa [mapExpr, hfe] using hf _ r hfe
    | none => simp [mapExpr, hfe, LocExpr.noCalls, noCalls_mapExpr f hf a h.1,
        noCalls_mapExpr f hf b h.2]
  | .const m c, h => by
    cases hfe : f (.const m c) with
    | some r => simpa [mapExpr, hfe] using hf _ r hfe
    | none => simpa [mapExpr, hfe] using h
  | .op m o ty, h => by
    cases hfe : f (.op m o ty) with
    | some r => simpa [mapExpr, hfe] using hf _ r hfe
    | none => simpa [mapExpr, hfe] using h
  | .bvar m i, h => by
    cases hfe : f (.bvar m i) with
    | some r => simpa [mapExpr, hfe] using hf _ r hfe
    | none => simpa [mapExpr, hfe] using h
/-- `noCalls_mapExpr` for the expressions of a location. -/
private theorem noCalls_mapLocExprsIn {rd : ReadsOf} (f : Expr → Option Expr)
    (hf : ∀ e r, f e = some r → r.noCalls rd = true) :
    ∀ l : Location, l.noCalls rd = true → (mapLocExprsIn f l).noCalls rd = true
  | .var _, _ => rfl
  | .field r _, h => by
    simp only [Location.noCalls] at h
    simpa [mapLocExprsIn, Location.noCalls] using noCalls_mapExpr f hf r h
  | .elem a i, h => by
    simp only [Location.noCalls, Bool.and_eq_true] at h
    simp [mapLocExprsIn, Location.noCalls, noCalls_mapExpr f hf a h.1,
      noCalls_mapExpr f hf i h.2]
  | .stateAt _ _, h => by simpa [mapLocExprsIn] using h
end

/-- The constraints of the ranges of a program that `run` accepts (`rangeAtoms`) call no
state-reading function (`LocExpr.noCalls` of `opReads`): no constraint calls one
(`constraintsClosed`). -/
private theorem run_rangeAtoms_heapFree {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') (c : String)
    (p : Expr) (hp : p ∈ rangeAtoms Γ c) :
    LocExpr.noCalls (opReads Γ.sfReads) p = true := by
  obtain ⟨⟨fr, ae⟩, ha', rfl⟩ := List.mem_map.mp hp
  obtain ⟨k, hk, hae⟩ := atomsFuel_mem Γ.constrained _ _ c _ ha'
  simp only at hae
  subst hae
  refine noCalls_mapExpr _ (fun e r hr => ?_) _ (run_constraintsNoCalls hrun k hk)
  split at hr
  · simp only [List.lookup] at hr
    split at hr
    · cases hr; rfl
    · cases hr
  · cases hr

/-- The rewrite of the output of `run` keeps the ranges of quantifier binders, though it drops
the state-reading functions: no constraint calls one (`run_rangeAtoms_heapFree`). -/
private theorem quantRange_ctxMap {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') (g : Expr → Expr) :
    quantRange (ctxMap g (Program.unordered Γ').ctx) = quantRange (Program.unordered Γ').ctx := by
  refine quantRange_of_heapFree (eraseMono_congr rfl rfl) rfl rfl rfl fun c p hp => ?_
  have hk : (Program.unordered Γ').ctx.constrained = Γ.constrained := by
    obtain ⟨_, -, rfl⟩ := run_ok hrun; rfl
  have ha : rangeAtoms (Program.unordered Γ').ctx c = rangeAtoms Γ c := by
    simp only [rangeAtoms, hk]
  rw [ha] at hp
  rw [ctx_sfReads, run_sfReads hrun]
  exact run_rangeAtoms_heapFree hrun c p hp

/-- **The rewrite of the output of `run` over-approximates it**, with equal traces and equal
environments, from an initial environment whose store binds the variables that the rewrite may
read where the entry does not (`passExtra`): when the program contexts agree (`ctxAgrees`) and the
type of the Core function of each state-reading function erases to itself (`heapFnTysStable`),
and the ranges of the quantifier binders are those of `Γ'`, every run of `Γ'` from an entry whose
frame agrees with its rewrite (`frameAgrees`) has a run of
the output from its rewrite (`passEntry`) with the same events, a run that ends has one that ends
in the same environment, and the initial environment is well formed for the output. -/
theorem passMap_overapproximates {Γ' Γo : UnorderedProgram}
    (hctx : (Program.unordered Γo).ctx = ctxMap (passMap Γ') (Program.unordered Γ').ctx)
    (hA : ctxAgrees (Program.unordered Γ').ctx
      (ctxMap (passMap Γ') (Program.unordered Γ').ctx) = true)
    (hT : heapFnTysStable (Program.unordered Γ').ctx = true)
    (hq : quantRange (ctxMap (passMap Γ') (Program.unordered Γ').ctx) =
      quantRange (Program.unordered Γ').ctx)
    (params : Core.Logic.InitEnvWFParams) :
    OverapproximatesTracesUptoWhen (· = ·)
      (fun ρ ρ' => ρ = ρ' ∧ ∀ x ∈ passExtra Γ', (ρ.store x).isSome = true) (· = ·)
      (EventLang.cortex (.unordered Γ')) (EventLang.cortex (.unordered Γo))
      (fun e => some (passEntry Γ' e))
      (fun e => frameAgrees (Program.unordered Γ').ctx (Program.unordered Γo).ctx (passExtra Γ')
        e.frame (passEntry Γ' e).frame = true) params params := by
  intro st st' hT' hF ρ₀ ρ₀' ⟨hρ, hx⟩ hwf
  subst hρ
  obtain rfl := Option.some.inj hT'
  rw [hctx] at hF
  have hens : ∀ post ∈ st.ensures, eraseExpr (ctxMap (passMap Γ') (Program.unordered Γ').ctx)
      (LocExpr.sfCalls (Program.unordered Γ').ctx post.cond) =
        eraseExpr (Program.unordered Γ').ctx post.cond := fun post _ =>
    LocExpr.lower_sfCalls (Γ := (Program.unordered Γ').ctx)
      (Γb := ctxMap (passMap Γ') (Program.unordered Γ').ctx)
      (eraseMono_congr rfl rfl) (findField_congr rfl) rfl rfl
      hq hT post.cond .current
  have hrun : ∀ {τ d}, (EventLang.cortex (.unordered Γ')).traceStar
      ((EventLang.cortex (.unordered Γ')).stmtCfg st ρ₀) τ d →
      ∃ d', (EventLang.cortex (.unordered Γo)).traceStar
        ((EventLang.cortex (.unordered Γo)).stmtCfg (passEntry Γ' st) ρ₀) τ d' ∧
        ∀ ρ, d = .done ρ → d' = .done ρ := fun htr => by
    obtain ⟨d', h', hd⟩ := runs_entry hA hF hens (hx heapIdent List.mem_cons_self) htr
    refine ⟨d', ?_, hd⟩
    show ReflTransTrace (StepProc (Program.unordered Γo).ctx
      (EvalIRCmd (Program.unordered Γo).ctx)) (.running _ _ _ _
        ((passEntry Γ' st).frame.entryCfg (Program.unordered Γo).ctx ρ₀)) _ _
    rw [hctx]; exact h'
  refine ⟨fun cfg τ htr => ?_, fun ρ' τ htr => ?_, fun _ ρ' τ htr => ?_, ?_⟩
  · obtain ⟨d', htr', -⟩ := hrun htr
    exact ⟨d', τ, htr', rfl⟩
  · obtain ⟨d', htr', hd'⟩ := hrun htr
    obtain rfl := hd' ρ' rfl
    exact ⟨ρ', τ, htr', rfl, rfl⟩
  · obtain ⟨d', htr', hd'⟩ := hrun htr
    obtain rfl := hd' ρ' rfl
    exact ⟨ρ', τ, htr', rfl, rfl⟩
  · show CortexInitEnvWF (Program.unordered Γo).ctx params _ ρ₀
    rw [hctx]; exact initEnvWF_m hA hF hx hwf

/-- **`HeapExplicit.pass` over-approximates its input.** The input's runs avoid the names with the
prefix `$heap` (its gate is `params` extended with that prefix); `$heap` itself avoids the
reserved prefixes of `params`. The input's initial environment starts safe (`heapRinSafe`), and
its store binds the globals that the state-reading functions of the output `Γ'` of `run` read
(`sfGlobals`), which the calls of their Core functions read; its entry's frame is a procedure's
body, names nothing with the prefix `$heap` and has no input `old $heap`, and its postconditions
read, once erased, only names the stamped stores of both programs read alike (`EntryPre`). Every
finite prefix of a run of the input, also one that stops at an `opaque` command, has a prefix of a
run of the output with traces related by `heapTraceRel`, so a failing check before an `opaque`
command is matched; a run that ends or exits has one that ends or exits in an environment whose
store agrees (`EnvStoreAgree`). The entry of the output is the rewrite (`passEntry`) of the entry
that `run` gives (`lowerEntry`). The semantics has no step for an `opaque` command, so no run of
the input goes past one, and the clauses on runs that end or exit say nothing about such a run. No
lemma here shows that the initial environment and the entries the route's verification uses meet
`heapRinSafe`, the `sfGlobals` bound and `EntryPre`. -/
theorem heapExplicitPass_overapproximates {Γ Γ' : UnorderedProgram} {q : Program}
    (hrun : run Γ = .ok Γ') (h : pass.run (.unordered Γ) = .ok q)
    (params : Core.Logic.InitEnvWFParams)
    (hheap : ∀ p ∈ params.prefixIdents, ¬ p.toList.isPrefixOf heapVar.toList) :
    OverapproximatesTracesUptoWhen (RComp heapTraceRel (· = ·))
      (fun ρ ρ' => heapRinSafe Γ ρ ρ' ∧ ∀ x ∈ sfGlobals Γ', (ρ.store x).isSome = true)
      (RComp EnvStoreAgree (· = ·))
      (EventLang.cortex (.unordered Γ)) (EventLang.cortex q)
      (fun s => (lowerEntry Γ s).map (passEntry Γ')) (EntryPre Γ) (params.extend [pfx])
      params := by
  simp only [pass, Pass.onUnordered, Bind.bind, Except.bind] at h
  rw [hrun] at h
  dsimp only at h
  obtain ⟨Γo, hΓo⟩ : ∃ Γo, Γo = lowerStateFuncs ((lowerReads Γ').mapExprs
      (LocExpr.lowerElems Γ')) := ⟨_, rfl⟩
  rw [← hΓo] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hA0
  split at h
  · cases h
  rename_i hE0
  split at h
  · cases h
  rename_i hT0
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hA0 hE0 hT0
  cases h
  have hcon := hA0
  simp only [ctxAgrees, Bool.and_eq_true, decide_eq_true_eq] at hcon
  have hcs : Γo.constrained = Γ'.constrained := by
    have he := hcon.1.2
    subst hΓo
    simp only [Program.ctx, lowerStateFuncs, lowerReads, UnorderedProgram.mapExprs,
      List.map_map] at he ⊢
    exact map_constrained_eq (fun _ => rfl) he
  have hps : Γo.procedures = Γ'.procedures.map (exprProcMap (passMap Γ')) := by
    subst hΓo
    show ((Γ'.procedures.map (exprProcMap _)).map (exprProcMap _)).map (exprProcMap _) = _
    simp only [List.map_map]
    exact List.map_congr_left fun p _ => by
      simp only [Function.comp_apply, exprProcMap_comp]; rfl
  have hctx : (Program.unordered Γo).ctx = ctxMap (passMap Γ') (Program.unordered Γ').ctx := by
    simp only [Program.ctx, ctxMap, hcs, hps]
    subst hΓo; rfl
  have hA : ctxAgrees (Program.unordered Γ').ctx
      (ctxMap (passMap Γ') (Program.unordered Γ').ctx) = true := hctx ▸ hA0
  have hT : (fun s => (lowerEntry Γ s).map (passEntry Γ')) =
      fun s => lowerEntry Γ s >>= fun e => some (passEntry Γ' e) :=
    funext fun s => by cases lowerEntry Γ s <;> rfl
  erw [hT]
  refine OverapproximatesTracesUptoWhen.comp_eqOn_right (Q := fun ρ =>
      ∀ x ∈ passExtra Γ', (ρ.store x).isSome = true) ?_
    (fun _ _ hl hpre => frameAgrees_of_check hE0 hpre hl)
    ((heapExplicit_overapproximates hrun params hheap).mono_in fun _ _ h => h.1)
    (passMap_overapproximates hctx hA hT0 (quantRange_ctxMap hrun _) params)
  rintro ρ ρ' ⟨⟨⟨-, hst⟩, -⟩, hsf⟩ x hx
  rw [hst]
  simp only [SemanticStore.update]
  by_cases hxh : x = ident heapVar
  · rw [ite_eq_left hxh]; rfl
  · rw [ite_eq_right hxh]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact absurd rfl hxh
    · exact hsf x hx

end -- public section

end Cortex.HeapExplicit
