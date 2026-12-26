/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsCmd
public import Strata.Languages.Cortex.ProgTyped
import all Strata.Languages.Cortex.ProgTyped
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.SafeRefsProps
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicit
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitProps
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsStep
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitSim
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsCall
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsEntry
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsAbstract
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsFrameOK
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsMain
import Strata.Languages.Cortex.LangDefProps
import Strata.Util.ListUtilsProps

/-! # Every variable of a Cortex run holds a value of its declared type

A Cortex program is *typed* (`ProgTyped`) when every procedure body declares each name at one
type once erased (`HeapExplicit.namesTyped`) and makes only well-typed calls
(`HeapExplicit.callsTyped`). Both are Boolean checks. In a run of a typed program, every
variable that the running body declares holds a value of its declared type, read through
`eraseMono` (`HeapExplicit.declAnn`), at every configuration: the relation's writes keep the
type of the value they overwrite (`valueOfStoredTy`), an `init` writes a value of its type, and
a call enters its callee with arguments of the callee's input types.

## Key definitions

- `ProgTyped`: the static check.
- `CmdTyped`, `FrTyped`, `CfgTyped`: a command, a frame and the CFG of a run whose declarations
  and calls agree with a typing.
- `CConfig.Typed`, `ProcConfig.Typed`: the invariant of a configuration of a body run and of a
  procedure execution.

## Key theorems

- `evalIRCmd_typed`, `runBody_typed`, `trace_typed`: the relation keeps the invariant.
- `callFrame_inputs_typed`: a well-typed call enters its callee with arguments of the types of
  the callee's inputs.
- `cortex_reachable_typed`: every configuration a run of a typed program reaches is typed.
- `safeValues_of_nullary`: in a factory whose constructors are constants and that has a null at
  each nullable type, every ground type but `$Composite` has a value safe
  in every heap (`SafeValues`).
-/

namespace Cortex.Sem

open Imperative Lambda Cortex.HeapExplicit

public section

/-- The command `c` agrees with the typing `ann`: an `init` declares its name at the type `ann`
gives the name, a call or a virtual call is well typed (`CallCmdTyped`), and a `throw` throws an
expression that names only variables `ann` types and type-checks at `$Composite` with them. -/
@[expose] def CmdTyped (Γ : UnorderedProgram) (ann : Core.Expression.Ident → Option LMonoTy)
    (c : IRCmd) : Prop :=
  (∀ x t e md, c = .cmd (.init x t e md) → ann x = (eraseTy Γ t).toMonoType?) ∧
    CallCmdTyped Γ ann c ∧
    ∀ e md, c = .throw e md →
      (∀ x ∈ HasFvars.getFvars (P := Core.Expression) (eraseExpr Γ e), (ann x).isSome) ∧
        LExpr.typeCheck [] ((eraseExpr Γ e).annotateFvars ann) = some compositeTy

/-- The frame `fr` agrees with the typing `ann`: so does every command of its body, no check of
a normal return is an `init`, a handler's binder that `ann` types has the type `$Composite` of an
exception, and `ann` gives each global its erased type. -/
structure FrTyped (Γ : UnorderedProgram) (ann : Core.Expression.Ident → Option LMonoTy) (fr : Fr) :
    Prop where
  cmds : ∀ lb ∈ fr.body.cfg.blocks, ∀ c ∈ lb.2.cmds, CmdTyped Γ ann c
  exits : ∀ c ∈ fr.exits, ∀ x t e md, c ≠ .init x t e md
  binders : ∀ h ∈ fr.body.handlers, ∀ m, ann h.binder = some m → m = compositeTy
  globals : GlobalsAnn Γ ann

/-- The CFG `cfg` of a run agrees with the typing `ann`: so does every command of its blocks, a
handler's binder that `ann` types has the type `$Composite` of an exception, and `ann` gives each
global its erased type. The CFG of a frame that agrees with `ann` does (`frTyped_cfg`). -/
structure CfgTyped (Γ : UnorderedProgram) (ann : Core.Expression.Ident → Option LMonoTy)
    (cfg : CFG Label IBlock) : Prop where
  cmds : ∀ lb ∈ cfg.blocks, ∀ c ∈ lb.2.cmds, CmdTyped Γ ann c
  binders : ∀ lb ∈ cfg.blocks, ∀ h ∈ lb.2.handlers, ∀ m, ann h.binder = some m → m = compositeTy
  globals : GlobalsAnn Γ ann

/-- The configuration `c` is typed by `ann` in the factory `f`: its state has the factory `f`
and a store whose variables hold values of the types `ann` gives them (`TypedStore`); a running
configuration's CFG agrees with `ann` (`CfgTyped`), and so do the remaining commands of a
block; the exception of a raised configuration is a `$Composite`. -/
@[expose] def CConfig.Typed (Γ : UnorderedProgram) (f : Fac)
    (ann : Core.Expression.Ident → Option LMonoTy) : CConfig → Prop
  | .atBlock cfg _ s => CfgTyped Γ ann cfg ∧ s.env.factory = f ∧ TypedStore f ann s.env.store
  | .inBlock cfg _ cs _ s => CfgTyped Γ ann cfg ∧ (∀ c ∈ cs, CmdTyped Γ ann c) ∧
      s.env.factory = f ∧ TypedStore f ann s.env.store
  | .returned s => s.env.factory = f ∧ TypedStore f ann s.env.store
  | .raised s v => s.env.factory = f ∧ TypedStore f ann s.env.store ∧ IsOfTy f v compositeTy

/-- The configuration `c` of a procedure execution is typed by `ann` in the factory `f`: a
running body's configuration is (`CConfig.Typed`), and the environment of a procedure that
returned has the factory `f` and a store typed by `ann`. -/
@[expose] def ProcConfig.Typed (Γ : UnorderedProgram) (f : Fac)
    (ann : Core.Expression.Ident → Option LMonoTy) : ProcConfig → Prop
  | .running _ _ _ _ c => c.Typed Γ f ann
  | .done ρ => ρ.factory = f ∧ TypedStore f ann ρ.store

/-! ## Helpers -/

/-- The context of a program is its own context as an unordered program. -/
private theorem ctx_ctx (prog : Program) : (Program.unordered prog.ctx).ctx = prog.ctx := by
  cases prog <;> simp only [Program.ctx]

/-- A body of a procedure of a typed program passes `namesTyped` and `callsTyped`. -/
private theorem body_checks {Γ : UnorderedProgram} (hty : ProgTyped Γ = true) {p : Procedure}
    (hp : p ∈ Γ.procedures) {b : Body} (hb : p.body = some b) :
    (namesTyped Γ p b = true ∧ callsTyped Γ p b = true) ∧ throwsTyped Γ p b = true := by
  have h := List.all_eq_true.mp hty p hp
  rw [hb] at h
  simpa only [Option.all_some, Bool.and_eq_true] using h

/-- In a body of a procedure of a typed program, a parameter or a global has the declared type
of its name, once erased. -/
private theorem declAnn_params {Γ : UnorderedProgram} (hty : ProgTyped Γ = true) {p : Procedure}
    (hp : p ∈ Γ.procedures) {b : Body} (hb : p.body = some b) :
    ∀ xt ∈ p.inputs ++ p.outputs ++ Γ.globals,
      declAnn Γ p b xt.1 = (eraseTy Γ xt.2).toMonoType? := by
  intro xt hxt
  have h := (body_checks hty hp hb).1.1
  simp only [namesTyped, Bool.and_eq_true, List.all_eq_true] at h
  have hd : (declTyOf Γ p b xt.1.name).isSome := by
    simp only [declTyOf]
    split
    · rfl
    · rename_i hn
      exact absurd (List.find?_eq_none.mp hn xt hxt) (by simp)
  exact declAnn_of_agrees hd (h.1.1 xt hxt)

/-- A store that agrees with a typed store but at `x`, and binds `x` only to a value of the type
`ann` gives `x`, is typed. -/
private theorem typed_write {f : Fac} {ann : Core.Expression.Ident → Option LMonoTy}
    {σ σ' : Store} {x : Core.Expression.Ident} (ht : TypedStore f ann σ)
    (hr : ∀ y, y ≠ x → σ' y = σ y) (hx : ∀ u m, σ' x = some u → ann x = some m → IsOfTy f u m) :
    TypedStore f ann σ' := by
  intro y v m hv hm
  by_cases hyx : y = x
  · subst hyx
    exact hx v m hv hm
  · exact ht y v m ((hr y hyx).symm.trans hv) hm

/-- An update of a typed store by a value of the type `ann` gives the variable keeps it typed. -/
private theorem typed_update {f : Fac} {ann : Core.Expression.Ident → Option LMonoTy}
    {σ σ' : Store} {x : Core.Expression.Ident} {v : SemValue} (ht : TypedStore f ann σ)
    (hu : UpdateState Core.Expression σ x v σ') (hv : ∀ m, ann x = some m → IsOfTy f v m) :
    TypedStore f ann σ' :=
  have ⟨hs, hr⟩ := written_only (.inr hu)
  typed_write ht hr fun _ m hu' hm => Option.some.inj (hs.symm.trans hu') ▸ hv m hm

/-- A value of the type of the value a typed store holds at `y` has the type `ann` gives `y`. -/
private theorem typed_stored {f : Fac} {ann : Core.Expression.Ident → Option LMonoTy}
    {σ : Store} {y : Core.Expression.Ident} {v : SemValue} {m : LMonoTy}
    (ht : TypedStore f ann σ) (hst : HasVal.valueOfStoredTy (P := Core.Expression) f σ y v)
    (hm : ann y = some m) : IsOfTy f v m := by
  obtain ⟨prev, ty, hp, h1, h2⟩ := hst
  obtain rfl := Core.valueOfTy_unique h1 (ht y prev m hp hm)
  exact h2

/-- An update of names of a typed store, each to a value related by `R` that has the type `ann`
gives the name, keeps it typed. -/
private theorem typed_updates {f : Fac} {ann : Core.Expression.Ident → Option LMonoTy}
    {σ σ' : Store} {xs : List Core.Expression.Ident} {vs : List SemValue}
    {R : Core.Expression.Ident → SemValue → Prop} (ht : TypedStore f ann σ)
    (hu : UpdateStates σ xs vs σ') (hr : List.Rel₂ R xs vs)
    (hv : ∀ y ∈ xs, ∀ v m, R y v → ann y = some m → IsOfTy f v m) : TypedStore f ann σ' :=
  fun y v m hy hm =>
    (updateStates_read hr hu y v hy).elim (ht y v m · hm) fun ⟨hx, hR⟩ => hv y hx v m hR hm

/-- Copying back the globals of a call, from a store whose passed globals hold values of the
types `ann` gives them, keeps a typed store typed. -/
private theorem typed_globalsBack {Γ : UnorderedProgram} {f : Fac}
    {ann : Core.Expression.Ident → Option LMonoTy} {p : Procedure} {σ σE σ' : Store}
    (ht : TypedStore f ann σ) (hg : GlobalsBack Γ f p σ σE σ')
    (hE : ∀ y ∈ callGlobals Γ p, ∀ v m, σE y = some v → ann y = some m → IsOfTy f v m) :
    TypedStore f ann σ' :=
  have ⟨_, hr, hu⟩ := hg
  typed_updates ht hu (readValues_rel₂ hr) hE

/-- A havoc at the stored types keeps a typed store typed. -/
private theorem typed_havoc {f : Fac} {ann : Core.Expression.Ident → Option LMonoTy}
    {σ σ' : Store} {xs : List Core.Expression.Ident} (ht : TypedStore f ann σ)
    (h : Calls.HavocVars (P := Core.Expression) f σ xs σ') : TypedStore f ann σ' := by
  induction h with
  | update_none => exact ht
  | update_some hu hst _ ih => exact ih (typed_update ht hu fun _ hm => typed_stored ht hst hm)

/-- Two typings that give each global its erased type agree on the globals a call passes. -/
private theorem callGlobals_ann {Γ : UnorderedProgram}
    {ann ann' : Core.Expression.Ident → Option LMonoTy} (h : GlobalsAnn Γ ann)
    (h' : GlobalsAnn Γ ann') {p : Procedure} {y : Core.Expression.Ident}
    (hy : y ∈ callGlobals (Program.unordered Γ).ctx p) : ann y = ann' y := by
  obtain ⟨g, hg, rfl⟩ : ∃ g ∈ Γ.globals, g.1 = y := by
    unfold callGlobals at hy
    split at hy <;> obtain ⟨g, hg, he⟩ := List.mem_map.mp hy
    · exact ⟨g, (List.mem_filter.mp hg).1, he⟩
    · exact ⟨g, hg, he⟩
  exact (h g hg).trans (h' g hg).symm

/-- A procedure that is not abstract has a body. -/
private theorem body_of_concrete {p : Procedure} (h : p.isAbstract = false) :
    ∃ b, p.body = some b :=
  Option.ne_none_iff_exists'.1 fun hn => by simp [Procedure.isAbstract, hn] at h

/-- A base command that is not an `init` agrees with every typing. -/
private theorem noInit_typed {Γ : UnorderedProgram} {ann : Core.Expression.Ident → Option LMonoTy}
    {c : Cmd CortexExpression} (h : ∀ x t e md, c ≠ .init x t e md) : CmdTyped Γ ann (.cmd c) :=
  ⟨fun x t e md he => absurd (IRCmd.cmd.inj he) (h x t e md), trivial, nofun⟩

/-- No check of a constraint is an `init`. -/
private theorem checkOf_noInit {Γ : UnorderedProgram} {a : Bool} {t : String} {e : Expr} {md : MD} :
    ∀ c ∈ checkOf Γ a t e md, ∀ x ty e' md', c ≠ .init x ty e' md' := by
  intro c hc
  simp only [checkOf] at hc
  split at hc
  · cases hc
  · split at hc <;> simp only [List.mem_singleton] at hc <;> subst hc <;> nofun

/-- No assumption at a read is an `init`. -/
private theorem readCheckOf_noInit {Γ : UnorderedProgram} {t : String} {e : Expr} {md : MD} :
    ∀ c ∈ readCheckOf Γ t e md, ∀ x ty e' md', c ≠ .init x ty e' md' := by
  intro c hc
  obtain ⟨u, -, hc⟩ := mem_readCheckOf hc
  exact checkOf_noInit c hc

/-- No check of a cast is an `init`. -/
private theorem castCheckOf_noInit {Γ : UnorderedProgram} {m : CastMode} {t : String} {e : Expr}
    {md : MD} : ∀ c ∈ castCheckOf Γ m t e md, ∀ x ty e' md', c ≠ .init x ty e' md' := by
  cases m
  · exact checkOf_noInit
  · exact readCheckOf_noInit

/-- No check of a variable's constraint is an `init`. -/
private theorem checkVar_noInit {Γ : UnorderedProgram} {vars : List (String × String)} {a : Bool}
    {x : Core.Expression.Ident} {md : MD} :
    ∀ c ∈ checkVar Γ vars a x md, ∀ y ty e' md', c ≠ .init y ty e' md' := by
  intro c hc
  simp only [checkVar] at hc
  split at hc
  · exact checkOf_noInit c hc
  · cases hc

/-- No assumption after a nondeterministic write is an `init`. -/
private theorem havocCheck_noInit {Γ : UnorderedProgram} {vars : List (String × String)}
    {x : Core.Expression.Ident} {md : MD} :
    ∀ c ∈ havocCheck Γ vars x md, ∀ y ty e' md', c ≠ .init y ty e' md' := by
  intro c hc
  obtain ⟨_, u, -, -, hc⟩ := mem_havocCheck hc
  exact checkOf_noInit c hc

/-- A guarded check is an `init` only when the check is. -/
private theorem guard_noInit {v : String} {c : Cmd CortexExpression}
    (h : ∀ x t e md, c ≠ .init x t e md) : ∀ x t e md, guardCheck v c ≠ .init x t e md := by
  cases c <;> first | exact h | nofun

/-- No check before a call is an `init`. -/
private theorem callPreChecks_noInit {Γ : UnorderedProgram} {q : ProcName} {args : List Expr}
    {md : MD} : ∀ c ∈ callPreChecks Γ q args md, ∀ x t e md', c ≠ .init x t e md' := by
  intro c hc
  simp only [callPreChecks, List.mem_flatMap] at hc
  obtain ⟨_, -, hc⟩ := hc
  split at hc
  · exact checkOf_noInit c hc
  · cases hc

/-- No check after a call is an `init`. -/
private theorem callPostChecks_noInit {Γ : UnorderedProgram} {vars : List (String × String)}
    {lhs : List Core.Expression.Ident} {q : ProcName} {md : MD} :
    ∀ c ∈ callPostChecks Γ vars lhs q md, ∀ x t e md', c ≠ .init x t e md' := by
  have hpost : ∀ c ∈ ((procConstrained Γ q).2.zip lhs).flatMap (fun (t?, x) =>
        (match t? with
        | some t => checkOf Γ false t (mkFvar x.name) md
        | none => []) ++
        if vars.lookup x.name == t? then [] else checkVar Γ vars true x md),
      ∀ x t e md', c ≠ .init x t e md' := by
    intro c hc
    obtain ⟨⟨t?, x⟩, -, hc⟩ := List.mem_flatMap.1 hc
    rcases List.mem_append.1 hc with hc | hc
    · cases t? with
      | some t => exact checkOf_noInit c hc
      | none => cases hc
    · by_cases h : (vars.lookup x.name == t?) = true
      · simp [h] at hc
      · exact checkVar_noInit c (by simpa [h] using hc)
  intro c hc
  simp only [callPostChecks] at hc
  split at hc
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
    exact guard_noInit (hpost c₀ hc₀)
  · exact hpost c hc

/-- No check of a normal return is an `init`. -/
private theorem exitChecks_noInit {Γ : UnorderedProgram} {p : Procedure} :
    ∀ c ∈ exitChecks Γ p, ∀ x t e md, c ≠ .init x t e md := by
  intro c hc
  simp only [exitChecks, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨_, -, c₀, hc₀, rfl⟩ := hc
  split
  · exact guard_noInit (checkVar_noInit c₀ hc₀)
  · exact checkVar_noInit c₀ hc₀

/-- The commands of the checked form of a command that agrees with a typing agree with it. -/
private theorem checked_typed {Γ Γ' : UnorderedProgram}
    {ann : Core.Expression.Ident → Option LMonoTy} {vars : List (String × String)} {c : IRCmd}
    (hc : CmdTyped Γ ann c) : ∀ c' ∈ checkedCmd Γ' vars c, CmdTyped Γ ann c' := by
  intro c' hc'
  have hl : ∀ {l : List (Cmd CortexExpression)}, (∀ b ∈ l, ∀ x t e md, b ≠ .init x t e md) →
      c' ∈ l.map .cmd → CmdTyped Γ ann c' := fun hl h => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
    exact noInit_typed (hl b hb)
  cases c with
  | cmd b =>
    generalize hcb : IRCmd.cmd b = cb at hc hc'
    unfold checkedCmd at hc'
    split at hc' <;> try (cases hcb; done)
    · split at hc'
      · rcases List.mem_cons.1 hc' with rfl | h
        · exact hc
        · refine hl (fun b hb => ?_) h
          rcases List.mem_append.1 hb with hb | hb
          · exact readCheckOf_noInit b hb
          · split at hb
            · cases hb
            · exact checkVar_noInit b hb
      · exact (List.mem_singleton.1 hc') ▸ hc
    · split at hc'
      · rcases List.mem_append.1 hc' with h | h
        · exact hl checkOf_noInit h
        · exact (List.mem_singleton.1 h) ▸ hc
      · exact (List.mem_singleton.1 hc') ▸ hc
    · obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hc'
      unfold checkedBaseCmd at hb'
      split at hb' <;> first
        | exact (List.mem_singleton.1 hb') ▸ hc
        | (rcases List.mem_cons.1 hb' with rfl | h
           · exact hc
           · first
             | exact noInit_typed (checkVar_noInit _ h)
             | exact noInit_typed (havocCheck_noInit _ h))
    · exact ((by assumption : ∀ c, cb = IRCmd.cmd c → False) b hcb.symm).elim
  | instanceOf x o t md =>
    simp only [checkedCmd] at hc'
    split at hc'
    · rcases List.mem_cons.1 hc' with rfl | h
      · exact noInit_typed nofun
      · exact hl checkVar_noInit h
    · exact (List.mem_singleton.1 hc') ▸ hc
  | call =>
    simp only [checkedCmd, List.mem_append, List.mem_singleton] at hc'
    rcases hc' with (h | rfl) | h
    · exact hl callPreChecks_noInit h
    · exact hc
    · exact hl callPostChecks_noInit h
  | virtualCall =>
    simp only [checkedCmd, List.mem_cons] at hc'
    rcases hc' with rfl | h
    · exact hc
    · exact hl callPostChecks_noInit h
  | cast x t e m md =>
    simp only [checkedCmd, List.mem_cons] at hc'
    rcases hc' with rfl | h
    · exact noInit_typed nofun
    · refine hl (fun b hb => ?_) h
      rcases List.mem_append.1 hb with hb | hb
      · exact castCheckOf_noInit b hb
      · split at hb
        · cases hb
        · exact checkVar_noInit b hb
  | new x k inits md =>
    simp only [checkedCmd] at hc'
    rcases List.mem_append.1 hc' with h | h
    · refine hl (fun b hb => ?_) h
      obtain ⟨⟨r, d⟩, -, hb⟩ := List.mem_flatMap.1 hb
      cases hl : inits.lookup r with
      | none => simp [hl] at hb
      | some e => simp only [hl] at hb; exact checkOf_noInit b hb
    · exact (List.mem_singleton.1 h) ▸ hc
  | readElem x a i ety md =>
    obtain ⟨vs, m⟩ := ety
    simp only [checkedCmd, List.mem_cons] at hc'
    rcases hc' with rfl | h
    · exact hc
    · refine hl (fun b hb => ?_) h
      rcases List.mem_append.1 hb with hb | hb
      · exact readCheckOf_noInit b hb
      · split at hb
        · cases hb
        · exact checkVar_noInit b hb
  | arrayLength | instanceOfComponent =>
    simp only [checkedCmd, List.mem_cons] at hc'
    rcases hc' with rfl | h
    · exact hc
    · exact hl checkVar_noInit h
  | _ =>
    simp only [checkedCmd, List.mem_singleton] at hc'
    exact hc' ▸ hc

/-- The CFG that runs a frame that agrees with a typing agrees with it: its blocks run the
frame's commands with their checks, and the normal-return checks, which are no `init`, and are
covered by handlers of the frame. -/
theorem frTyped_cfg {Γ Γ' : UnorderedProgram} {ann : Core.Expression.Ident → Option LMonoTy}
    {fr : Fr} (hfr : FrTyped Γ ann fr) : CfgTyped Γ ann (fr.cfg Γ') := by
  refine ⟨fun lb hlb c hc => ?_, fun lb hlb h hh m hm => ?_, hfr.globals⟩ <;>
    obtain ⟨⟨t, b⟩, hmem, rfl⟩ := List.mem_map.1 hlb
  · simp only [Fr.blockCmds, List.mem_append, List.mem_flatMap] at hc
    rcases hc with ⟨c₀, hc₀, hc⟩ | hc
    · exact checked_typed (hfr.cmds _ hmem c₀ hc₀) c hc
    · split at hc
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
        exact noInit_typed (hfr.exits c' hc')
      · cases hc
  · exact hfr.binders h (List.mem_filter.1 hh).1 m hm

/-- The frame of a body of a procedure of a typed program, whose normal-return checks are no
`init`, agrees with the declared types of the body. -/
private theorem frTyped_of {Γ : UnorderedProgram} (hty : ProgTyped Γ = true) {p : Procedure}
    (hp : p ∈ Γ.procedures) {b : Body} (hb : p.body = some b) {fr : Fr} (hfb : fr.body = b)
    (hex : ∀ c ∈ fr.exits, ∀ x t e md, c ≠ .init x t e md) : FrTyped Γ (declAnn Γ p b) fr := by
  obtain ⟨⟨hn, hc⟩, hth⟩ := body_checks hty hp hb
  simp only [namesTyped, Bool.and_eq_true, List.all_eq_true] at hn
  simp only [callsTyped, List.all_eq_true] at hc
  simp only [throwsTyped, List.all_eq_true] at hth
  obtain ⟨⟨-, hinit⟩, hhd⟩ := hn
  subst hfb
  refine ⟨fun lb hlb c hc' => ⟨fun x t e md he => ?_, ?_, fun e md he => ?_⟩, hex,
    fun h hh m hm => ?_, fun g hg => declAnn_params hty hp hb g (List.mem_append_right _ hg)⟩
  · subst he
    have hd : (declTyOf Γ p fr.body x.name).isSome := by
      simp only [declTyOf]
      split
      · rfl
      · refine List.isSome_head?.mpr (List.ne_nil_of_mem (a := t) ?_)
        refine List.mem_flatMap.mpr ⟨lb, hlb, List.mem_filterMap.mpr ⟨_, hc', ?_⟩⟩
        simp
    exact declAnn_of_agrees hd (hinit lb hlb _ hc')
  · have hcl := hc lb hlb c hc'
    cases c
    all_goals first
      | trivial
      | exact callTyped_spec hcl
      | exact fun q hq => callTyped_spec (List.all_eq_true.mp hcl q
          (virtualTargets_congr (p := (Program.unordered Γ).ctx) (q := Γ) rfl rfl ▸ hq))
  · subst he
    have h := hth lb hlb _ hc'
    simp only [refTyped, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact h
  · have hr := hhd h hh
    simp only [declAnn, Option.bind_eq_some_iff] at hm
    obtain ⟨t, ht, hm⟩ := hm
    rw [ht, Option.all_some] at hr
    simp only [isObjTy, beq_iff_eq] at hr
    rw [hr] at hm
    exact (Option.some.inj hm).symm

/-- The entry store of a well-typed call of a typed program holds values of their declared types
in the callee's body, from a caller's store that holds values of the caller's declared types. -/
private theorem callFrame_typed' {Γ : UnorderedProgram} (hty : ProgTyped Γ = true) {n : ProcName}
    {p : Procedure} (hfp : (Program.unordered Γ).ctx.findProcedure? n = some p)
    {b : Body} (hb : p.body = some b) {f : Fac} {σ σ₀ : Store} {args : List Expr}
    {lhs : List Core.Expression.Ident}
    (hcf : CallFrame (Program.unordered Γ).ctx f σ p args lhs σ₀)
    {ann : Core.Expression.Ident → Option LMonoTy} (ht : TypedStore f ann σ)
    (hga : GlobalsAnn Γ ann) (hca : CallArgsTyped Γ ann lhs n args) :
    TypedStore f (declAnn Γ p b) σ₀ := by
  have hp : p ∈ Γ.procedures := List.mem_of_find?_eq_some hfp
  obtain ⟨htyi, htyo⟩ := hca p hfp
  have hce : eraseExpr (Program.unordered Γ).ctx = eraseExpr Γ := by
    exact ctx_eraseExpr Γ
  obtain ⟨-, -, -, ins, outs, hev, hro, hval⟩ := callFrame_facts hcf
  intro y v m hv hm
  rcases hval y v hv with ⟨hg, hσ⟩ | ⟨xt, hxt, rfl⟩ | ⟨xt, hxt, rfl⟩
  · rw [← callGlobals_ann hga (fun g hg => declAnn_params hty hp hb g
      (List.mem_append_right _ hg)) hg] at hm
    exact ht _ v m hσ hm
  · have hxi := (List.of_mem_zip hxt).1
    rw [declAnn_params hty hp hb xt (List.mem_append_left _ (List.mem_append_left _ hxi))] at hm
    obtain ⟨e', he', hev'⟩ := evalExpressions_align hev xt v hxt
    rw [List.zip_map_left, List.mem_map] at he'
    obtain ⟨⟨e, xt'⟩, he, hee⟩ := he'
    simp only [Prod.map, id, Prod.mk.injEq] at hee
    obtain ⟨rfl, rfl⟩ := hee
    obtain ⟨τ, hτ, -, hfv, htc⟩ := htyi e _ he
    rw [hm] at hτ
    cases hτ
    rw [hce] at hev'
    exact eval_annTyped hfv htc ht hev'
  · have hxo : xt ∈ p.outputs := (List.mem_filter.mp (List.of_mem_zip hxt).1).1
    rw [declAnn_params hty hp hb xt (List.mem_append_left _ (List.mem_append_right _ hxo))] at hm
    obtain ⟨x, hx, hxv⟩ := outOnly_align p.inputs lhs p.outputs outs hro xt v hxt
    exact ht x v m hxv ((htyo x xt hx).trans hm)

/-- A run from a block's start to a configuration that is no block start starts with a state
that records no exception: its first step fetches the block, which steps only from such a
state. -/
private theorem atBlock_run_noExn {Γ : UnorderedProgram}
    {E : CState → IRCmd → CState → Trace Core.Expression → Prop} {cfg : CFG Label IBlock}
    {t : Label} {s s' : CState} {evs : Trace Core.Expression} {r : CConfig}
    (h : ReflTransTrace (StepCortex Γ E) (.atBlock cfg t s) evs r)
    (hr : r = .returned s' ∨ ∃ v, r = .raised s' v) : s.exn = none := by
  cases h with
  | refl => rcases hr with h | ⟨_, h⟩ <;> cases h
  | step _ _ _ _ _ hs _ => cases hs with | base hs => cases hs; rfl

/-- A base command whose erasure binds in `σ'` a variable `σ` does not bind is an `init` of it,
to a value of the `init`'s type. -/
private theorem evalCmdE_new {Γ : UnorderedProgram} {b : Cmd CortexExpression} {f : Fac}
    {σ σ' : Store} {evs : Trace Core.Expression}
    (h : EvalCmdE Core.Expression f σ (eraseCmd Γ b) σ' evs) {y : Core.Expression.Ident}
    {u : SemValue} (hn : σ y = none) (hy : σ' y = some u) :
    ∃ t e md, b = .init y t e md ∧ HasVal.valueOfTy (P := Core.Expression) f u (eraseTy Γ t) := by
  cases b with
  | init x t e md =>
    simp only [eraseCmd] at h
    obtain ⟨v, hi, hty⟩ := evalCmdE_init h
    obtain ⟨hs, hrest⟩ := written_only (.inl hi)
    by_cases hyx : y = x
    · subst hyx
      exact ⟨t, e, md, rfl, Option.some.inj (hs.symm.trans hy) ▸ hty⟩
    · rw [hrest y hyx, hn] at hy
      cases hy
  | set l e md =>
    cases l with
    | var x =>
      simp only [eraseCmd] at h
      obtain ⟨v, hu, -⟩ := evalCmdE_set h
      obtain ⟨-, hrest⟩ := written_only (.inr hu)
      by_cases hyx : y = x
      · subst hyx
        cases hu with | update hold _ _ => rw [hn] at hold; cases hold
      · rw [hrest y hyx, hn] at hy
        cases hy
    | _ =>
      simp only [eraseCmd] at h
      cases h <;> exact absurd hy (by rw [hn]; exact nofun)
  | _ =>
    simp only [eraseCmd] at h
    cases h <;> exact absurd hy (by rw [hn]; exact nofun)

/-- The relation keeps the invariant: a command that agrees with a typing `ann` giving each
global its erased type, run from a state of the factory `f` typed by `ann`, ends in such a state,
and an exception it throws from a state that records none is a `$Composite`; and every
configuration a run reaches from a configuration typed by `ann` that records no exception is typed
by `ann`. -/
private theorem typed_all {Γ : UnorderedProgram} (hty : ProgTyped Γ = true) {f : Fac} :
    (∀ s c s' evs, EvalIRCmd (Program.unordered Γ).ctx s c s' evs →
      ∀ ann, CmdTyped Γ ann c → GlobalsAnn Γ ann → s.env.factory = f →
        TypedStore f ann s.env.store → s'.env.factory = f ∧ TypedStore f ann s'.env.store ∧
          (s.exn = none → ∀ v, s'.exn = some v → IsOfTy f v compositeTy)) ∧
    ∀ c evs c', ReflTransTrace (StepCortex (Program.unordered Γ).ctx
        (EvalIRCmd (Program.unordered Γ).ctx)) c evs c' →
      ∀ ann, c.NoExn → c.Typed Γ f ann → c'.Typed Γ f ann := by
  have hce : eraseExpr (Program.unordered Γ).ctx = eraseExpr Γ := by
    exact ctx_eraseExpr Γ
  have hkeep : ∀ {s : CState}, s.exn = none → ∀ v, s.exn = some v → IsOfTy f v compositeTy :=
    fun hn _ hv => nomatch hn.symm.trans hv
  refine ⟨@EvalIRCmd.rec _
    (motive_1 := fun s c s' _ _ => ∀ ann, CmdTyped Γ ann c → GlobalsAnn Γ ann →
      s.env.factory = f → TypedStore f ann s.env.store → s'.env.factory = f ∧
        TypedStore f ann s'.env.store ∧
          (s.exn = none → ∀ v, s'.exn = some v → IsOfTy f v compositeTy))
    (motive_2 := fun s lhs n args _ s' _ _ => ∀ ann, CallArgsTyped Γ ann lhs n args →
      GlobalsAnn Γ ann → s.env.factory = f → TypedStore f ann s.env.store →
        s'.env.factory = f ∧ TypedStore f ann s'.env.store ∧
          (s.exn = none → ∀ v, s'.exn = some v → IsOfTy f v compositeTy))
    (motive_3 := fun p s₀ _ r _ => ∀ b, p.body = some b → p ∈ Γ.procedures →
      s₀.env.factory = f → TypedStore f (declAnn Γ p b) s₀.env.store → match r with
        | .returned s => s.env.factory = f ∧ TypedStore f (declAnn Γ p b) s.env.store
        | .raised s v => s.env.factory = f ∧ TypedStore f (declAnn Γ p b) s.env.store ∧
            IsOfTy f v compositeTy)
    (motive_4 := fun c _ c' _ => ∀ ann, c.NoExn → c.Typed Γ f ann → c'.Typed Γ f ann)
    (motive_5 := fun c _ c' _ => ∀ ann, c.NoExn → c.Typed Γ f ann → c'.Typed Γ f ann)
    (motive_6 := fun c _ c' _ => ∀ ann, c.NoExn → c.Typed Γ f ann → c'.Typed Γ f ann)
    ?c1 ?c2 ?c3 ?c4 ?c5 ?c6 ?c7 ?c8 ?c9 ?c10 ?c11 ?c12 ?c13 ?c14 ?c15 ?c16 ?c17 ?c18 ?c19 ?c20
    ?c21 ?c22 ?c23 ?c24 ?c25 ?c26 ?c27 ?c28 ?c29 ?c30 ?c31 ?c32 ?c33 ?c34, @EvalIRCmd.rec_1 _
    (motive_1 := fun s c s' _ _ => ∀ ann, CmdTyped Γ ann c → GlobalsAnn Γ ann →
      s.env.factory = f → TypedStore f ann s.env.store → s'.env.factory = f ∧
        TypedStore f ann s'.env.store ∧
          (s.exn = none → ∀ v, s'.exn = some v → IsOfTy f v compositeTy))
    (motive_2 := fun s lhs n args _ s' _ _ => ∀ ann, CallArgsTyped Γ ann lhs n args →
      GlobalsAnn Γ ann → s.env.factory = f → TypedStore f ann s.env.store →
        s'.env.factory = f ∧ TypedStore f ann s'.env.store ∧
          (s.exn = none → ∀ v, s'.exn = some v → IsOfTy f v compositeTy))
    (motive_3 := fun p s₀ _ r _ => ∀ b, p.body = some b → p ∈ Γ.procedures →
      s₀.env.factory = f → TypedStore f (declAnn Γ p b) s₀.env.store → match r with
        | .returned s => s.env.factory = f ∧ TypedStore f (declAnn Γ p b) s.env.store
        | .raised s v => s.env.factory = f ∧ TypedStore f (declAnn Γ p b) s.env.store ∧
            IsOfTy f v compositeTy)
    _ _ _
    ?c1 ?c2 ?c3 ?c4 ?c5 ?c6 ?c7 ?c8 ?c9 ?c10 ?c11 ?c12 ?c13 ?c14 ?c15 ?c16 ?c17 ?c18 ?c19 ?c20
    ?c21 ?c22 ?c23 ?c24 ?c25 ?c26 ?c27 ?c28 ?c29 ?c30 ?c31 ?c32 ?c33 ?c34⟩
  · rintro s c s' evs hev - - - - ann ⟨hi, -⟩ - rfl ht
    obtain ⟨σ', hb, rfl⟩ := evalCState_iff.1 hev
    refine ⟨rfl, ht.keeps (fun y u t hy hut => evalCmdE_keepsTy hb hy hut)
      fun y v m hn hv hm => ?_, hkeep⟩
    obtain ⟨t, e, md, rfl, hvt⟩ := evalCmdE_new hb hn hv
    exact valueOfTy_mono hvt (by rw [ctx_eraseTy, ← hi y t e md rfl, hm])
  · rintro s c σ evs - - ann - - hf ht
    exact ⟨hf, ht, hkeep⟩
  · rintro s c σ' evs - hnone hb - - - ann ⟨hi, -⟩ - rfl ht
    refine ⟨rfl, ht.keeps (keepsTy_unview fun y u t hy hut => evalCmdE_keepsTy hb hy hut)
      fun y v m hn hv hm => ?_, hkeep⟩
    have hyh : y ≠ heapIdent := fun he => by simp [CState.unview, he, hnone] at hv
    obtain ⟨t, e, md, rfl, hvt⟩ := evalCmdE_new (y := y) hb (by simpa [CState.view, hyh] using hn)
      (by simpa [CState.unview, hyh] using hv)
    exact valueOfTy_mono hvt (by rw [ctx_eraseTy, ← hi y t e md rfl, hm])
  · rintro s loc rhs md s' - hl ann - - rfl ht
    rcases EvalCLoc.state_eq hl with rfl | ⟨_, rfl⟩ <;> exact ⟨rfl, ht, hkeep⟩
  · rintro s x ty inits md cd v h₁ h' σ' - - - hst hu - ann - - rfl ht
    exact ⟨rfl, typed_update ht hu fun _ hm => typed_stored ht hst hm, hkeep⟩
  · rintro s x obj ty md v mty b σ' - - - hst hu ann - - rfl ht
    exact ⟨rfl, typed_update ht hu fun _ hm => typed_stored ht hst hm, hkeep⟩
  · rintro s x ety len md t n v h' σ' - - - - - - hst hu ann - - rfl ht
    exact ⟨rfl, typed_update ht hu fun _ hm => typed_stored ht hst hm, hkeep⟩
  · rintro s x arr idx ety md a i t w σ' - - - - - - - hst hu ann - - rfl ht
    exact ⟨rfl, typed_update ht hu fun _ hm => typed_stored ht hst hm, hkeep⟩
  · rintro s arr idx rhs ety md a i w t h' - - - - - - - - - - ann - - hf ht
    exact ⟨hf, ht, hkeep⟩
  · rintro s x arr md a n σ' - - - hst hu ann - - rfl ht
    exact ⟨rfl, typed_update ht hu fun _ hm => typed_stored ht hst hm, hkeep⟩
  · rintro s x obj arr md v a b σ' - - - hst hu ann - - rfl ht
    exact ⟨rfl, typed_update ht hu fun _ hm => typed_stored ht hst hm, hkeep⟩
  · rintro s e md v hv - ann ⟨-, -, hte⟩ - rfl ht
    refine ⟨rfl, ht, fun _ v' hv' => ?_⟩
    cases hv'
    obtain ⟨hfv, htc⟩ := hte e md rfl
    exact eval_annTyped hfv htc ht (hce ▸ hv)
  · rintro s l md ann - - rfl ht
    exact ⟨rfl, ht, hkeep⟩
  · exact fun _ ih ann hc => ih ann hc.2.1
  · rintro s lhs owner meth r rs md v t s' evs - - - ih ann hc
    exact ih ann (hc.2.1 _ (dispatch_mem _ _ _ _))
  · rintro s lhs n args md p σ₀ evs sE outs σG σ' hfp habs hcf - - _ - - hgb hst hup ih ann hca hg
      rfl ht
    obtain ⟨b, hb⟩ := body_of_concrete habs
    have hp : p ∈ Γ.procedures := List.mem_of_find?_eq_some hfp
    have hgd : GlobalsAnn Γ (declAnn Γ p b) := fun g hg =>
      declAnn_params hty hp hb g (List.mem_append_right _ hg)
    obtain ⟨-, htE⟩ := ih b hb hp rfl (callFrame_typed' hty hfp hb hcf ht hg hca)
    have htG := typed_globalsBack ht hgb fun y hy v m hv hm =>
      htE y v m hv (callGlobals_ann hg hgd hy ▸ hm)
    exact ⟨rfl, typed_updates htG hup hst fun _ _ _ _ h hm => typed_stored htG h hm, hkeep⟩
  · rintro s lhs n args md p σ₀ evs sE v σG hfp habs hcf - - _ - hgb ih ann hca hg rfl ht
    obtain ⟨b, hb⟩ := body_of_concrete habs
    have hp : p ∈ Γ.procedures := List.mem_of_find?_eq_some hfp
    have hgd : GlobalsAnn Γ (declAnn Γ p b) := fun g hg =>
      declAnn_params hty hp hb g (List.mem_append_right _ hg)
    obtain ⟨-, htE, hvr⟩ := ih b hb hp rfl (callFrame_typed' hty hfp hb hcf ht hg hca)
    refine ⟨rfl, typed_globalsBack ht hgb fun y hy v m hv hm =>
      htE y v m hv (callGlobals_ann hg hgd hy ▸ hm), fun _ v' hv' => ?_⟩
    cases hv'
    exact hvr
  · rintro s lhs n args md p σ₀ σ₁ outs σG σ' h' - - hcf - hhv - - - - - hgb hst hup ann - -
      rfl ht
    have ht₀ : TypedStore s.env.factory
        (fun y => if y ∈ callGlobals (Program.unordered Γ).ctx p then ann y else none) σ₀ :=
      fun y v m hv hm => if hy : y ∈ callGlobals (Program.unordered Γ).ctx p then
        ht y v m (((callFrame_facts hcf).1 y hy).symm.trans hv) ((ite_eq_left hy).symm.trans hm)
      else nomatch (ite_eq_right hy).symm.trans hm
    have ht₁ := typed_havoc ht₀ hhv
    have htG := typed_globalsBack ht hgb fun y hy v m hv hm =>
      ht₁ y v m hv ((ite_eq_left hy).trans hm)
    exact ⟨rfl, typed_updates htG hup hst fun _ _ _ _ h hm => typed_stored htG h hm, hkeep⟩
  · rintro p b' s₀ evs sE hb' htr ih b hb hp rfl ht
    cases hb.symm.trans hb'
    exact ih _ (atBlock_run_noExn htr (.inl rfl))
      ⟨frTyped_cfg (frTyped_of hty hp hb rfl exitChecks_noInit), rfl, ht⟩
  · rintro p b' s₀ evs sE v hb' htr ih b hb hp rfl ht
    cases hb.symm.trans hb'
    exact ih _ (atBlock_run_noExn htr (.inr ⟨_, rfl⟩))
      ⟨frTyped_cfg (frTyped_of hty hp hb rfl exitChecks_noInit), rfl, ht⟩
  · exact fun _ _ _ hc => hc
  · intro _ _ _ _ _ hs _ ih ih' ann hn hc
    exact ih' ann hs.noExn (ih ann hn hc)
  · exact fun _ ih => ih
  · rintro cfg t c cs tr s s' v evs ty h blk - hx - hl hh - ih ann hn ⟨hcf, hcs, rfl, ht⟩
    obtain ⟨hf', ht', hvr⟩ := ih ann (hcs c (.head _)) hcf.globals rfl ht
    refine ⟨hcf, hf', typed_write ht' (fun y hy => ite_eq_right hy) fun u m hu hm => ?_⟩
    have hvu : v = u := by simpa [SemanticStore.update] using hu
    subst hvu
    obtain rfl := hcf.binders _ (List.mem_of_lookup_eq_some hl) h (List.mem_of_find?_eq_some hh)
      m hm
    exact hvr hn v hx
  · rintro cfg t c cs tr s s' v evs ty th blk - hx - - - - ih ann hn ⟨hcf, hcs, hf, ht⟩
    obtain ⟨hf', ht', hvr⟩ := ih ann (hcs c (.head _)) hcf.globals hf ht
    exact ⟨hf', ht', hvr hn v hx⟩
  · rintro cfg t c cs tr s s' v evs ty blk - - - - - - ih ann hn ⟨hcf, hcs, hf, ht⟩
    obtain ⟨hf', ht', -⟩ := ih ann (hcs c (.head _)) hcf.globals hf ht
    exact ⟨hf', ht'⟩
  · rintro cfg t lhs args md cs tr s p a n x ty pre y w σ' - - - - - - - hst - hu ann -
      ⟨hcf, hcs, rfl, ht⟩
    exact ⟨hcf, fun c hc => hcs c (.tail _ hc), rfl,
      typed_update ht hu fun _ hm => typed_stored ht hst hm⟩
  · rintro cfg t f₀ m b hl ann - ⟨hcf, hf, ht⟩
    exact ⟨hcf, hcf.cmds _ (List.mem_of_lookup_eq_some hl), hf, ht⟩
  · rintro cfg t c cs tr f₀ m m' evs - ih ann - ⟨hcf, hcs, hf, ht⟩
    obtain ⟨hf', ht', -⟩ := ih ann (hcs c (.head _)) hcf.globals hf ht
    exact ⟨hcf, fun c' h => hcs c' (.tail _ h), hf', ht'⟩
  · rintro cfg t c lt lf md f₀ m - ann - ⟨hcf, -, hf, ht⟩
    exact ⟨hcf, hf, ht⟩
  · rintro cfg t c lt lf md f₀ m - ann - ⟨hcf, -, hf, ht⟩
    exact ⟨hcf, hf, ht⟩
  · rintro cfg t lt lf md f₀ m ann - ⟨hcf, -, hf, ht⟩
    exact ⟨hcf, hf, ht⟩
  · rintro cfg t lt lf md f₀ m ann - ⟨hcf, -, hf, ht⟩
    exact ⟨hcf, hf, ht⟩
  · rintro cfg t md f₀ m ann - ⟨-, -, hf, ht⟩
    exact ⟨hf, ht⟩

/-- The names of an initialization are distinct. -/
private theorem initStates_nodup {σ σ' : Store} {xs : List Core.Expression.Ident}
    {vs : List SemValue} (h : InitStates σ xs vs σ') : xs.Nodup := by
  induction h with
  | init_none => exact .nil
  | @init_some σ₀ x v σ₁ xs vs σ₂ h₁ h₂ ih =>
    refine List.nodup_cons.mpr ⟨fun hx => ?_, ih⟩
    cases h₁ with
    | init _ hs _ =>
    have hq1 := (initStates_bound h₂ x hx).2
    rw [hs] at hq1
    cases hq1

/-- The frame of the body `b` of a procedure `p` of a typed program agrees with the declared
types of `b` (`declAnn`). -/
theorem procFrame_typed {prog : Program} (hty : ProgTyped prog.ctx = true) {p : Procedure}
    (hp : p ∈ prog.ctx.procedures) {b : Body} (hb : p.body = some b) :
    FrTyped prog.ctx (declAnn prog.ctx p b) (procFrame prog.ctx p b) := by
  exact frTyped_of hty hp hb rfl exitChecks_noInit

/-- A well-typed call (`CallArgsTyped`) from a store typed by `ann` enters its callee `p` with
each input holding a value of its erased type. -/
theorem callFrame_inputs_typed {prog : Program} {n : ProcName} {p : Procedure}
    (hfp : prog.ctx.findProcedure? n = some p) {f : Fac} {σ σ₀ : Store} {args : List Expr}
    {lhs : List Core.Expression.Ident} (hcf : CallFrame prog.ctx f σ p args lhs σ₀)
    {ann : Core.Expression.Ident → Option LMonoTy} (ht : TypedStore f ann σ)
    (hca : CallArgsTyped prog.ctx ann lhs n args) :
    ∀ xt ∈ p.inputs, ∀ v m, σ₀ xt.1 = some v → (eraseTy prog.ctx xt.2).toMonoType? = some m →
      IsOfTy f v m := by
  rw [← ctx_ctx prog] at hcf
  obtain ⟨htyi, -⟩ := hca p hfp
  have hce : eraseExpr (Program.unordered prog.ctx).ctx = eraseExpr prog.ctx := by
    exact ctx_eraseExpr prog.ctx
  have hnd : (p.inputs.map Prod.fst).Nodup := by
    obtain ⟨_, _, _, _, _, -, -, -, hii, -, -⟩ := hcf
    exact initStates_nodup hii
  obtain ⟨-, hin, hch, ins, outs, hev, -, hval⟩ := callFrame_facts hcf
  intro xt hxt v m hv hm
  have hxi : xt.1 ∈ p.inputs.map Prod.fst := List.mem_map.mpr ⟨xt, hxt, rfl⟩
  rcases hval _ v hv with ⟨hg, -⟩ | ⟨xt', hxt', he⟩ | ⟨xt', hxt', he⟩
  · exact absurd hg (hin _ hxi)
  · obtain rfl := List.eq_of_mem_of_nodup_fst hnd (List.of_mem_zip hxt').1 hxt he
    obtain ⟨e', he', hev'⟩ := evalExpressions_align hev xt' v hxt'
    rw [List.zip_map_left, List.mem_map] at he'
    obtain ⟨⟨e, xt''⟩, hez, hee⟩ := he'
    simp only [Prod.map, id, Prod.mk.injEq] at hee
    obtain ⟨rfl, rfl⟩ := hee
    obtain ⟨τ, hτ, -, hfv, htc⟩ := htyi e _ hez
    rw [hm] at hτ
    cases hτ
    rw [hce] at hev'
    exact eval_annTyped hfv htc ht hev'
  · exact absurd (he ▸ hxi) (hch _ (List.mem_map.mpr ⟨xt', (List.of_mem_zip hxt').1, rfl⟩)).2

/-- A command of a typed program that agrees with `ann`, where `ann` gives each global its
erased type, run from a state of the factory `f` whose store is typed by `ann`, ends in such a
state. -/
theorem evalIRCmd_typed {prog : Program} (hty : ProgTyped prog.ctx = true) {f : Fac}
    {ann : Core.Expression.Ident → Option LMonoTy} {s s' : CState} {c : IRCmd}
    {evs : Trace Core.Expression} (h : EvalIRCmd prog.ctx s c s' evs) (hc : CmdTyped prog.ctx ann c)
    (hg : GlobalsAnn prog.ctx ann) (hf : s.env.factory = f) (ht : TypedStore f ann s.env.store) :
    s'.env.factory = f ∧ TypedStore f ann s'.env.store := by
  rw [← ctx_ctx prog] at h
  have h' := (typed_all hty).1 _ _ _ _ h ann hc hg hf ht
  exact ⟨h'.1, h'.2.1⟩

/-- A run of the body `b` of a procedure `p` of a typed program, from a state of the factory `f`
whose store is typed by the declared types of `b`, ends in such a state. -/
theorem runBody_typed {prog : Program} (hty : ProgTyped prog.ctx = true) {f : Fac}
    {p : Procedure} (hp : p ∈ prog.ctx.procedures) {b : Body} (hb : p.body = some b)
    {s₀ : CState} {evs : Trace Core.Expression} {r : RunResult} (h : RunBody prog.ctx p s₀ evs r)
    (hf : s₀.env.factory = f) (ht : TypedStore f (declAnn prog.ctx p b) s₀.env.store) :
    match r with
    | .returned s | .raised s _ =>
      s.env.factory = f ∧ TypedStore f (declAnn prog.ctx p b) s.env.store := by
  rw [← ctx_ctx prog] at h
  have hc : CConfig.Typed prog.ctx f (declAnn prog.ctx p b) (.atBlock ((procFrame
      (Program.unordered prog.ctx).ctx p b).cfg (Program.unordered prog.ctx).ctx) b.cfg.entry s₀) :=
    ⟨frTyped_cfg (frTyped_of hty hp hb rfl exitChecks_noInit), hf, ht⟩
  cases h with
  | returned hb' htr =>
    cases hb.symm.trans hb'
    exact (typed_all hty).2 _ _ _ htr _ (atBlock_run_noExn htr (.inl rfl)) hc
  | raised hb' htr =>
    cases hb.symm.trans hb'
    have h' := (typed_all hty).2 _ _ _ htr _ (atBlock_run_noExn htr (.inr ⟨_, rfl⟩)) hc
    exact ⟨h'.1, h'.2.1⟩

/-- Every configuration a run of a typed program reaches from a configuration typed by `ann` that
records no exception is typed by `ann`. -/
theorem trace_typed {prog : Program} (hty : ProgTyped prog.ctx = true) {f : Fac}
    {ann : Core.Expression.Ident → Option LMonoTy} {c c' : CConfig} {evs : Trace Core.Expression}
    (h : ReflTransTrace (StepCortex prog.ctx (EvalIRCmd prog.ctx)) c evs c') (hn : c.NoExn)
    (hc : c.Typed prog.ctx f ann) : c'.Typed prog.ctx f ann := by
  rw [← ctx_ctx prog] at h
  exact (typed_all hty).2 _ _ _ h ann hn hc

/-- **Every variable holds a value of its declared type.** Every configuration that a run of a
typed program reaches, from an initial environment satisfying `CortexInitEnvWF` and an entry
whose frame's body is the body of the procedure `p` the frame names, is typed by the declared
types of that body: its store holds a value of the declared type of each variable it binds. -/
theorem cortex_reachable_typed {prog : Program} (hty : ProgTyped prog.ctx = true)
    {params : Core.Logic.InitEnvWFParams} {st : Entry} {ρ : Imperative.Env Core.Expression}
    (hwf : CortexInitEnvWF prog.ctx params st.frame ρ) {p : Procedure}
    (hp : prog.ctx.findProcedure? st.frame.proc = some p) (hb : p.body = some st.frame.body)
    {τ : Trace Core.Expression} {c : ProcConfig}
    (h : (EventLang.cortex prog).traceStar ((EventLang.cortex prog).stmtCfg st ρ) τ c) :
    c.Typed prog.ctx ρ.factory (declAnn prog.ctx p st.frame.body) := by
  have h' : ReflTransTrace (StepProc (Program.unordered prog.ctx).ctx
      (EvalIRCmd (Program.unordered prog.ctx).ctx)) ((EventLang.cortex prog).stmtCfg st ρ) τ c := by
    rw [ctx_ctx]
    exact h
  have hq := Frame.procOf_eq hp hb
  have h₀ : (st.frame.entryCfg prog.ctx ρ).Typed prog.ctx ρ.factory
      (declAnn prog.ctx p st.frame.body) := by
    refine ⟨frTyped_cfg (frTyped_of hty (List.mem_of_find?_eq_some hp) hb rfl
      (by simpa only [Frame.toFr, hq] using exitChecks_noInit)), fun c hc => ?_, rfl,
      initial_typed (ctx_ctx prog ▸ hwf) hp⟩
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
    obtain ⟨l, e, md, rfl⟩ := entryChecks_assume hc₀
    exact ⟨nofun, trivial, nofun⟩
  rcases StepProc.run_cases h' with ⟨c', rfl, htr⟩ | ⟨s, evs₁, rfl, htr, -⟩
  · exact (typed_all hty).2 _ _ _ htr _ rfl h₀
  · exact (typed_all hty).2 _ _ _ htr _ rfl h₀

/-- A factory whose constructors have no inputs, and that has a null at each nullable type, has
at every ground type but `$Composite` a value that is safe in every heap: the null at a nullable
type, and any value at another type, which is a constructor application without arguments or no
constructor application. -/
theorem safeValues_of_nullary {f : Fac}
    (h : ∀ c ∈ f.factory.toArray, c.isConstr = true → c.inputs.values = [])
    (hnull : ∀ t, isNullableTy t = true →
      ∃ v, IsOfTy f v t ∧ apiHolds f [("$o", v)] (isNullT t (apiVar "$o"))) :
    SafeValues f := by
  intro τ hg hτ
  by_cases hn : isNullableTy τ = true
  · obtain ⟨v, hv, hnv⟩ := hnull τ hn
    refine ⟨v, hv, fun _ => .atom (not_constrOf (isDataSort_nullable hn hv))
      (fun ho => absurd (isOfTy_unique hv ho) hτ) fun t _ ht => ?_⟩
    obtain rfl := isOfTy_unique hv ht
    exact .inl hnv
  · obtain ⟨v, hv⟩ := Core.exists_valueOfTy_of_ground f hg
    refine ⟨v, hv, fun _ => ?_⟩
    by_cases hc : ∃ as, ConstrOf f v as
    · obtain ⟨as, hc⟩ := hc
      refine .constr hc ?_
      rcases hc with ⟨-, c, hc, hcon, vt, args, -, rfl⟩ | ⟨c, hc, hcon, -, t, vt, x, hins, -⟩
      · generalize hL : c.inputs.values.map (LMonoTy.substTyVars vt) = L at args
        rw [h c hc hcon] at hL
        subst hL
        cases args
        nofun
      · simp [h c hc hcon] at hins
    · refine .atom (fun as hc' => hc ⟨as, hc'⟩) (fun ho => absurd (isOfTy_unique hv ho) hτ)
        fun t ht ht' => ?_
      rw [← isOfTy_unique hv ht'] at ht
      exact absurd ht hn

end -- public section

end Cortex.Sem
