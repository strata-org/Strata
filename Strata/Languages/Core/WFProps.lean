/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.ProcedureType
public import Strata.Languages.Core.WF
public import Strata.Languages.Core.IdentifiersProps
public import Strata.DL.Lambda.LExprTypeSpec
public import Strata.DL.Lambda.LExprTProps
public import Strata.DL.Lambda.Denote.LExprResolveAnnotated
public import Strata.DL.Lambda.LExprWF
import all Strata.Languages.Core.Identifiers
import all Strata.DL.Lambda.LExprTypeSpec
import all Strata.DL.Lambda.LExprTProps
import all Strata.DL.Lambda.Denote.LExprResolveAnnotated
import all Strata.DL.Lambda.LExprWF
import all Strata.Languages.Core.Procedure
import Strata.Languages.Core.ProcedureProps
import Strata.Languages.Core.ProgramProps
import Strata.Languages.Core.StatementProps
import Strata.Util.ListMapProps

public section

/-!
# `noOldFvars` for successfully type-checked preconditions

A precondition is resolved against an input environment; the corresponding
well-formedness field `WFPreProp.noOldFvars` inspects `getFvars` of the STORED
(unresolved) expression.

### Key definitions
* `ResolvesInOrder` — inductive predicate for a list of expressions resolved in
  sequence (each resolves against the previous one's output env, `Env₀ → … → Envₙ`).

### Key results
* `env_no_pred_precond_no_pred` — conditional core (arbitrary predicate `P`): if
  no known var of the resolve env satisfies `P`, no output free var does.
* `env_no_pred_preserved_by_resolve` — transport step: the no-`P`-known-var
  invariant survives a successful `resolve`.
* `noOldFvars_of_resolve_in_inputEnv` — top-level bridge for a single expression
  resolved against `envWithInputs`: it has no `old`-prefixed free var.
* `noOldFvars_of_resolvesInOrder` — fold-level result over a whole `ResolvesInOrder`
  chain (a list of expressions resolved in sequence).
* `WFSpecProp.pre_fvars`, `WFSpecProp.post_fvars` — what a well-formed contract reads: its
  preconditions only formals, its postconditions only formals and `old` names of in-out
  formals; `WFSpecProp.of_header_eq` — this depends only on the procedure's header.
* `WFProcedureProp.oldNamesFresh` — a well-formed procedure's `old` names are fresh;
  `WFProcedureProp.withAbstractBody`, `WFProcedureProp.mapTys` and
  `WFProcedureProp.instantiateTypes` — dropping the body, and then mapping or instantiating the
  types, keeps a procedure well formed.
* `WFProgramProp.procedure` — every procedure of a well-formed program is well formed;
  `WFProgramProp.of_procedures` — a program with distinct names whose procedures and blocks of
  recursive functions are well formed is well formed.

The chain assembled here, in detail:

* `env_no_pred_precond_no_pred` — CONDITIONAL CORE, stated for an arbitrary
  identifier predicate `P`. If no known var of the resolve env satisfies `P`,
  then no output free variable does. This is routed through the OUTPUT side of
  `resolve` (`resolve_getVars_mem_knownVars`, `getVars_unresolved` from
  `Lambda.LExpr.Proofs`). The output side is freshness-free: the generated binder
  is closed away by `varCloseT`, so every surviving output fvar is a known var of
  the input context. Instantiated at `P := CoreIdent.isOldIdent` at the
  precondition call sites.

* `env_no_pred_preserved_by_resolve` — TRANSPORT STEP. `resolve` never adds a new
  known var to its output context (`resolve_knownVars_subset`), so the abstract
  "no known var satisfies `P`" invariant survives a successful `resolve` call.

* `noOldFvars_of_resolve_in_inputEnv` — the top-level bridge for a SINGLE
  expression resolved against `envWithInputs` directly (the shape every
  precondition takes). The statement is generic — nothing constrains the
  expression to be syntactically a precondition — so the name reflects the env,
  not the caller. Its env hypothesis is discharged by splitting
  `knownVars envWithInputs` into the input names (not `old` by
  `WFProcedureProp.ioNotOld`-shaped data) and the outer program scopes. There is
  currently no well-formedness invariant forbidding an `old`-named outer/global
  binding, so the outer part is carried as an EXPLICIT hypothesis
  `h_outer_no_old`; if such an invariant is added it plugs in here.  For a chain
  of expressions, compose this with `env_no_pred_preserved_by_resolve` along the
  fold.

* `noOldFvars_of_resolvesInOrder` — the FOLD-LEVEL result over a whole
  `ResolvesInOrder` chain (a list of expressions resolved in sequence). Proved by
  list induction: the atomic `env_no_pred_precond_no_pred` (at
  `P := CoreIdent.isOldIdent`) discharges each head, and
  the three fold invariants (no-`old`-known-var, `TEnvWF`, `context.types ≠ []`)
  advance across each step via the transport lemmas above.
-/

namespace Core
namespace WF

open Lambda Lambda.LExpr.Proofs Imperative

/-- If no known var of the resolve env satisfies a predicate `P`, then no free
    variable of the STORED (unresolved) resolved expression does either. The
    predicate is arbitrary — the proof only forwards membership from
    `resolve_getVars_mem_knownVars` into the env hypothesis. -/
theorem env_no_pred_precond_no_pred
    (C : Core.Expression.TyContext) (Env Env' : Core.Expression.TyEnv)
    (e : Core.Expression.Expr) (et : Lambda.LExprT Core.CoreLParams.mono)
    (P : CoreIdent → Prop)
    (h_env_no : ∀ v ∈ Lambda.TContext.knownVars Env.context, ¬ P v)
    (h : Lambda.LExpr.resolve C Env e = .ok (et, Env')) :
    ∀ id ∈ HasFvars.getFvars (P := Core.Expression) et.unresolved, ¬ P id := by
  intro id hid
  simp only [HasFvars.getFvars] at hid
  rw [getVars_unresolved] at hid
  exact h_env_no id
    (resolve_getVars_mem_knownVars C Env Env' e et h id hid)

/-- The abstract "no known var satisfies `P`" invariant survives a successful
    `resolve` call: `resolve` never adds a new known var (`resolve_knownVars_subset`),
    so any predicate that holds for all knowns of the input env holds for all
    knowns of the output env. -/
theorem env_no_pred_preserved_by_resolve
    (C : Core.Expression.TyContext) (Env Env' : Core.Expression.TyEnv)
    (e : Core.Expression.Expr) (et : Lambda.LExprT Core.CoreLParams.mono)
    (P : CoreIdent → Prop)
    (h_env_no : ∀ v ∈ Lambda.TContext.knownVars Env.context, ¬ P v)
    (h : Lambda.LExpr.resolve C Env e = .ok (et, Env'))
    (h_envwf : Lambda.LExpr.TEnvWF (T := Core.CoreLParams) Env) (h_ne : Env.context.types ≠ [])
    (h_fwf : Lambda.FactorySigWF C.functions) :
    ∀ v ∈ Lambda.TContext.knownVars Env'.context, ¬ P v := by
  intro v hv
  exact h_env_no v (resolve_knownVars_subset C Env Env' e et h h_envwf h_ne h_fwf v hv)

/-- Splitting the known vars into input names and outer scopes, each of which is
    known to carry no identifier satisfying `P`, gives no `P`-satisfying known var
    overall.  Stated for an arbitrary predicate `P` (like the `env_no_pred_*`
    layer above); the proof only forwards membership through the split. -/
private theorem env_no_pred_of_split
    (Env : Core.Expression.TyEnv)
    (inputNames : List CoreIdent) (outer : List CoreIdent)
    (P : CoreIdent → Prop)
    (h_split : ∀ v ∈ Lambda.TContext.knownVars Env.context, v ∈ inputNames ∨ v ∈ outer)
    (h_in : ∀ v ∈ inputNames, ¬ P v)
    (h_out : ∀ v ∈ outer, ¬ P v) :
    ∀ v ∈ Lambda.TContext.knownVars Env.context, ¬ P v := by
  intro v hv
  rcases h_split v hv with h | h
  · exact h_in v h
  · exact h_out v h

/-- Top-level bridge for `WFPreProp.noOldFvars`.  Any expression resolved against
    `envWithInputs` carries no `old`-prefixed free variable in its STORED
    (unresolved) form, provided the known vars split into input names (not `old`)
    and outer scopes (carried as `h_outer_no_old`; no well-formedness invariant
    currently forbids an `old`-named outer/global binding).  The statement is
    generic in the expression. -/
theorem noOldFvars_of_resolve_in_inputEnv
    (C : Core.Expression.TyContext) (envWithInputs Env' : Core.Expression.TyEnv)
    (precond : Core.Expression.Expr) (et : Lambda.LExprT Core.CoreLParams.mono)
    (h_resolve : Lambda.LExpr.resolve C envWithInputs precond = .ok (et, Env'))
    (inputNames outer : List CoreIdent)
    (h_split : ∀ v ∈ Lambda.TContext.knownVars envWithInputs.context,
                 v ∈ inputNames ∨ v ∈ outer)
    (h_io : ∀ id ∈ inputNames, ∀ x, id ≠ CoreIdent.mkOld x)
    (h_outer_no_old : ∀ v ∈ outer, ¬ CoreIdent.isOldIdent v) :
    ∀ id ∈ HasFvars.getFvars (P := Core.Expression) et.unresolved,
      ¬ CoreIdent.isOldIdent id := by
  have h_env_no_old : ∀ v ∈ Lambda.TContext.knownVars envWithInputs.context,
      ¬ CoreIdent.isOldIdent v :=
    env_no_pred_of_split envWithInputs inputNames outer (fun id => CoreIdent.isOldIdent id) h_split
      (fun v hv => not_isOldIdent_of_ne_mkOld v (h_io v hv)) h_outer_no_old
  exact env_no_pred_precond_no_pred C envWithInputs Env' precond et
    (fun id => CoreIdent.isOldIdent id) h_env_no_old h_resolve

/-- A list of expressions resolves in sequence, each against the previous one's output env. -/
inductive ResolvesInOrder (C : Core.Expression.TyContext) :
    List Core.Expression.Expr → List (Lambda.LExprT Core.CoreLParams.mono) →
    Core.Expression.TyEnv → Core.Expression.TyEnv → Prop where
  | nil (Env : Core.Expression.TyEnv) : ResolvesInOrder C [] [] Env Env
  | cons {Env Envₘ Envₙ : Core.Expression.TyEnv}
      {e : Core.Expression.Expr} {et : Lambda.LExprT Core.CoreLParams.mono}
      {conds : List Core.Expression.Expr}
      {ets : List (Lambda.LExprT Core.CoreLParams.mono)}
      (h_head : Lambda.LExpr.resolve C Env e = .ok (et, Envₘ))
      (h_rest : ResolvesInOrder C conds ets Envₘ Envₙ) :
      ResolvesInOrder C (e :: conds) (et :: ets) Env Envₙ

/-- Fold-level `noOldFvars`.  If the starting env's known vars carry no
    `old`-prefixed identifier, then EVERY expression in a `ResolvesInOrder` chain
    (not only the first) carries no `old`-prefixed free variable in its STORED
    (unresolved) form.  Stated generically over a list of expressions resolved in
    sequence.  The induction advances three invariants across each fold step: the
    no-`old`-known-var hypothesis via `env_no_pred_preserved_by_resolve`, `TEnvWF`
    via `resolve_TEnvWF`, and `context.types ≠ []` via `resolve_preserves_context`
    + `TContext.Equiv.types_ne_nil`; the head is discharged by the atomic
    `env_no_pred_precond_no_pred` at `P := CoreIdent.isOldIdent`. -/
theorem noOldFvars_of_resolvesInOrder
    (C : Core.Expression.TyContext) (Env₀ Envₙ : Core.Expression.TyEnv)
    (conds : List Core.Expression.Expr)
    (ets : List (Lambda.LExprT Core.CoreLParams.mono))
    (h_fold : ResolvesInOrder C conds ets Env₀ Envₙ)
    (h_env_no_old : ∀ v ∈ Lambda.TContext.knownVars Env₀.context, ¬ CoreIdent.isOldIdent v)
    (h_envwf : Lambda.LExpr.TEnvWF (T := Core.CoreLParams) Env₀)
    (h_ne : Env₀.context.types ≠ [])
    (h_fwf : Lambda.FactorySigWF C.functions) :
    ∀ et ∈ ets, ∀ id ∈ HasFvars.getFvars (P := Core.Expression) et.unresolved,
      ¬ CoreIdent.isOldIdent id := by
  induction h_fold with
  | nil => intro et h; simp at h
  | @cons Env Envₘ Envₙ e et conds ets h_head h_rest ih =>
    intro et' h_et' id h_id
    rw [List.mem_cons] at h_et'
    rcases h_et' with h_eq | h_tail
    · subst h_eq
      exact env_no_pred_precond_no_pred C Env Envₘ e et' (fun id => CoreIdent.isOldIdent id)
        h_env_no_old h_head id h_id
    · have h_env_no_old' : ∀ v ∈ Lambda.TContext.knownVars Envₘ.context,
          ¬ CoreIdent.isOldIdent v :=
        env_no_pred_preserved_by_resolve C Env Envₘ e et (fun id => CoreIdent.isOldIdent id)
          h_env_no_old h_head h_envwf h_ne h_fwf
      have h_envwf' : Lambda.LExpr.TEnvWF (T := Core.CoreLParams) Envₘ :=
        Lambda.resolve_TEnvWF e et C Env Envₘ h_head h_envwf h_fwf
      have h_ne' : Envₘ.context.types ≠ [] :=
        (Lambda.LExpr.resolve_preserves_context e et C Env Envₘ h_head h_envwf h_ne
          h_fwf).symm.types_ne_nil h_ne
      exact ih h_env_no_old' h_envwf' h_ne' et' h_tail id h_id

/-! ## What a well-formed contract reads -/

/-- The free variables of the preconditions of a procedure with a well-formed contract are its
    formals. -/
theorem WFSpecProp.pre_fvars {p : Program} {d : Procedure} (h : WFSpecProp p d.spec d) :
    ∀ lc ∈ d.spec.preconditions.toList,
      ∀ x ∈ Imperative.HasFvars.getFvars (P := Expression) lc.2.expr,
        x ∈ ListMap.keys d.header.inputs ++ ListMap.keys d.header.outputs :=
  fun lc hlc => (List.Forall_mem_iff.1 h.wfpre lc hlc).fvarsFormals

/-- The free variables of the postconditions of a procedure with a well-formed contract are its
    formals and the `old` names of its in-out formals. -/
theorem WFSpecProp.post_fvars {p : Program} {d : Procedure} (h : WFSpecProp p d.spec d) :
    ∀ lc ∈ d.spec.postconditions.toList,
      ∀ x ∈ Imperative.HasFvars.getFvars (P := Expression) lc.2.expr,
        x ∈ ListMap.keys d.header.inputs ++ ListMap.keys d.header.outputs ∨
          ∃ g ∈ ListMap.keys d.header.getInoutParams, x = CoreIdent.mkOld g.name :=
  fun lc hlc => (List.Forall_mem_iff.1 h.wfpost lc hlc).fvarsFormalsOrOld

/-- The well-formedness of a contract reads only the header of the procedure. -/
theorem WFSpecProp.of_header_eq {p : Program} {s : Procedure.Spec} {d d' : Procedure}
    (hh : d'.header = d.header) (h : WFSpecProp p s d) : WFSpecProp p s d' := by
  obtain ⟨hpre, hpost⟩ := h
  refine ⟨List.Forall_mem_iff.2 fun x hx => ?_, List.Forall_mem_iff.2 fun x hx => ?_⟩
  · have h := List.Forall_mem_iff.1 hpre x hx
    exact { noOldFvars := h.noOldFvars, fvarsFormals := hh ▸ h.fvarsFormals }
  · have h := List.Forall_mem_iff.1 hpost x hx
    exact { oldOnlyInout := hh ▸ h.oldOnlyInout, fvarsFormalsOrOld := hh ▸ h.fvarsFormalsOrOld }

/-! ## Well-formed procedures -/

/-- No formal of a well-formed procedure is the `old` name of an in-out formal. -/
theorem WFProcedureProp.oldNamesFresh {p : Program} {d : Procedure} (h : WFProcedureProp p d) :
    d.header.oldNamesFresh :=
  fun g _ hg => h.ioNotOld _ hg g.name rfl

/-- A well-formed procedure with its body dropped is well formed. -/
theorem WFProcedureProp.withAbstractBody {p : Program} {d : Procedure}
    (h : WFProcedureProp p d) : WFProcedureProp p { d with body := .abstract } where
  wfstmts := fun _ _ h' => nomatch h'
  wfloclnd := fun _ _ h' => nomatch h'
  inputsNodup := h.inputsNodup
  outputsNodup := h.outputsNodup
  ioNotOld := h.ioNotOld
  wfspec := WFSpecProp.of_header_eq (s := d.spec) (d := d) rfl h.wfspec
  bodyExitsCovered := fun _ _ h' => nomatch h'
  wfcfg := fun _ _ h' => nomatch h'
  writesAllowed := fun _ h' => absurd h' List.not_mem_nil

/-- Renaming each name of a signature to its `old` version renames its keys the same way. -/
private theorem keys_map_mkOld (l : @Lambda.LMonoTySignature Unit) :
    ListMap.keys (l.map fun (x, ty) => (CoreIdent.mkOld x.name, ty)) =
      (ListMap.keys l).map fun x => CoreIdent.mkOld x.name := by
  have h1 := ListMap.keys_eq_map_fst (α := CoreIdent) (β := Lambda.LMonoTy)
    (l.map fun (x, ty) => (CoreIdent.mkOld x.name, ty))
  have h2 := ListMap.keys_eq_map_fst (α := CoreIdent) (β := Lambda.LMonoTy) l
  erw [h1, h2, List.map_map, List.map_map]
  rfl

/-- Mapping the types of a well-formed procedure without a body keeps it well formed: the names
    of its formals and the free variables of its contract do not change. -/
theorem WFProcedureProp.mapTys {p : Program} {d : Procedure} (h : WFProcedureProp p d)
    (hb : d.body = .abstract) (f : Lambda.LMonoTy → Lambda.LMonoTy)
    (ta : List Lambda.TyIdentifier) : WFProcedureProp p (d.mapTys f ta) := by
  have hb' : (d.mapTys f ta).body = .abstract := by simp [Procedure.mapTys, hb]
  have hin : (d.mapTys f ta).header.inputs.keys = d.header.inputs.keys :=
    ListMap.keys_map_values _ _
  have hout : (d.mapTys f ta).header.outputs.keys = d.header.outputs.keys :=
    ListMap.keys_map_values _ _
  have hio : ∀ g, g ∈ (d.mapTys f ta).header.getInoutParams.keys ↔
      g ∈ d.header.getInoutParams.keys := fun g => by
    rw [Procedure.Header.mem_keys_getInoutParams, Procedure.Header.mem_keys_getInoutParams, hin,
      hout]
  refine {
    wfstmts := fun _ _ h' => by rw [hb'] at h'; cases h'
    wfloclnd := fun _ _ h' => by rw [hb'] at h'; cases h'
    inputsNodup := hin ▸ h.inputsNodup
    outputsNodup := hout ▸ h.outputsNodup
    ioNotOld := by rw [hin, hout]; exact h.ioNotOld
    wfspec := ⟨List.Forall_mem_iff.2 fun lc hlc => ?_, List.Forall_mem_iff.2 fun lc hlc => ?_⟩
    bodyExitsCovered := fun _ _ h' => by rw [hb'] at h'; cases h'
    wfcfg := fun _ _ h' => by rw [hb'] at h'; cases h'
    writesAllowed := fun _ h' => by rw [hb'] at h'; exact absurd h' List.not_mem_nil }
  · simp only [Procedure.mapTys] at hlc
    obtain ⟨lc0, hlc0, rfl⟩ := List.mem_map.1 hlc
    have h0 := List.Forall_mem_iff.1 h.wfspec.wfpre lc0 hlc0
    refine { noOldFvars := fun id hid => ?_, fvarsFormals := fun id hid => ?_ } <;>
      simp only [getFvars_mapExprTys] at hid
    · exact h0.noOldFvars id hid
    · rw [hin, hout]; exact h0.fvarsFormals id hid
  · simp only [Procedure.mapTys] at hlc
    obtain ⟨lc0, hlc0, rfl⟩ := List.mem_map.1 hlc
    have h0 := List.Forall_mem_iff.1 h.wfspec.wfpost lc0 hlc0
    refine { oldOnlyInout := fun id hid hold => ?_, fvarsFormalsOrOld := fun id hid => ?_ } <;>
      simp only [getFvars_mapExprTys] at hid
    · have h1 := h0.oldOnlyInout id hid hold
      rw [keys_map_mkOld, List.mem_map] at h1 ⊢
      obtain ⟨g, hg, rfl⟩ := h1
      exact ⟨g, (hio g).2 hg, rfl⟩
    · rcases h0.fvarsFormalsOrOld id hid with h1 | ⟨g, hg, rfl⟩
      · rw [hin, hout]; exact .inl h1
      · exact .inr ⟨g, (hio g).2 hg, rfl⟩

/-- An instance of a well-formed procedure without a body is well formed. -/
theorem WFProcedureProp.instantiateTypes {p : Program} {d q : Procedure}
    {tys : List Expression.Ty} (h : WFProcedureProp p d) (hb : d.body = .abstract)
    (hi : d.instantiateTypes tys = some q) : WFProcedureProp p q := by
  unfold Procedure.instantiateTypes at hi
  split at hi
  · split at hi
    · cases hi; exact h
    · cases hi
  split at hi
  · cases hi
  split at hi
  · cases hi
  obtain ⟨ms, -, rfl⟩ := Option.map_eq_some_iff.1 hi
  exact h.mapTys hb _ _

/-! ## Well-formed programs -/

/-- Every procedure of a well-formed program is well formed. -/
theorem WFProgramProp.procedure {p : Program} (h : WFProgramProp p) {x : Expression.Ident}
    {proc : Procedure} (hf : Program.Procedure.find? p x = some proc) :
    WFProcedureProp p proc := by
  obtain ⟨md, hmem, -⟩ := Program.Procedure.find?_mem_decls p x proc hf
  exact List.Forall_mem_iff.1 h.wfdecls _ hmem

/-- A program is well formed when its names are distinct and its procedures and blocks of
    recursive functions are well formed; its other declarations are well formed by
    definition. -/
theorem WFProgramProp.of_procedures {p : Program} (hn : p.getNames.Nodup)
    (hproc : ∀ d md, Decl.proc d md ∈ p.decls → WFProcedureProp p d)
    (hrec : ∀ fs md, Decl.recFuncBlock fs md ∈ p.decls → WFRecFuncBlockProp p fs) :
    WFProgramProp p :=
  ⟨hn, List.Forall_mem_iff.2 fun d hd => by
    cases d with
    | proc d md => exact hproc d md hd
    | recFuncBlock fs md => exact hrec fs md hd
    | _ => exact ⟨⟩⟩

end WF
end Core

end -- public section
