/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.FilterProceduresFirst
import all Strata.DL.Imperative.Stmt
import all Strata.Util.ListUtils
import all Strata.Languages.Core.Procedure
import Strata.Languages.Core.ProgramProps
import Strata.Languages.Core.Typing.Props.StatementTypeProps
import Strata.Languages.Core.Typing.Props.ProcSigAgreementProps
import Strata.Languages.Core.StatementProps

/-! # The first `--procedures` filter keeps the type checker's facts

The first filter keeps `CheckedToStructured`. Its fields other than `BodiesTypeSpecAt` are
stated procedure by procedure or over the runtime factory, so dropping procedures and lemmas
keeps them. `BodiesTypeSpecAt` types each call of a body at the procedure the program finds
under the callee's name, so it is carried by the output being closed under calls
(`FilterCalleesClosed`): every callee of a kept procedure that the input declares is kept, and
among procedures with distinct names the output finds it as the input does, so mainline's
`TypeSpec.StatementsWellTyped.program_congr_calls` moves the typing. Type declarations are not
dropped, so the program declares the same type names. For the same reason the program
stays well typed over the state (`TypedOverState.filter_closed`).

With this, the typed invariant survives the filter except for the call-graph cache, which the
filter sets: `filterProceduresFirst_post_of_cache` gives the invariant from `CallGraphCached` of
the output alone, and the cached graph, the input's restricted to the needed names, meets it
(`filterProceduresFirst_cache`).

## Key theorems

- `CheckedToStructured.filter`: a filter whose output is closed under calls keeps
  `CheckedToStructured`.
- `TypedOverState.filter_closed`: a filter whose output is closed under calls keeps the program
  well typed over the state.
- `filterProceduresFirst_post_of_cache`: the first filter keeps `Inv .typed` when its output
  state's cached call graph has the output's callee closures.
- `filterProceduresFirst_cache`, `filterProceduresFirst_typed_post`: the output state's cached
  call graph meets `CallGraphCached`, so the first filter keeps `Inv .typed`.
-/

public section

namespace Core.Specification.Analysis.WPPipeline

open Core Lambda Imperative Core.TypeSpec

mutual
/-- Every procedure a statement calls is admitted by `g` when every call of it is. -/
private theorem stmt_names_of_callIn {g : String → Bool} :
    ∀ s : Statement, Stmt.allSubstmts (Statement.callIn g) s = Bool.true →
      ∀ n ∈ Statement.calledProcedureNames s, g n = Bool.true
  | .cmd c, hc, n, hn => by
    cases c <;> simp_all [Stmt.allSubstmts, Statement.callIn]
  | .block _ ss _, hc, n, hn => by
    simp only [Stmt.allSubstmts, Statement.callIn, Bool.true_and,
      Statement.calledProcedureNames_block] at hc hn
    exact stmts_names_of_callsIn ss hc n hn
  | .ite _ t e _, hc, n, hn => by
    simp only [Stmt.allSubstmts, Statement.callIn, Bool.true_and, Bool.and_eq_true,
      Statement.calledProcedureNames_ite, List.mem_append] at hc hn
    rcases hn with hn | hn
    · exact stmts_names_of_callsIn t hc.1 n hn
    · exact stmts_names_of_callsIn e hc.2 n hn
  | .loop _ _ _ b _, hc, n, hn => by
    simp only [Stmt.allSubstmts, Statement.callIn, Bool.true_and,
      Statement.calledProcedureNames_loop] at hc hn
    exact stmts_names_of_callsIn b hc n hn
  | .exit _ _, _, n, hn => by simp at hn

/-- Every procedure a statement list calls is admitted by `g` when every call of it is. -/
private theorem stmts_names_of_callsIn {g : String → Bool} :
    ∀ ss : Statements, Statements.callsIn g ss = Bool.true →
      ∀ n ∈ Statements.calledProcedureNames ss, g n = Bool.true
  | [], _, n, hn => by simp at hn
  | s :: ss, hc, n, hn => by
    simp only [Statements.callsIn, Block.allSubstmts, Bool.and_eq_true,
      Statements.calledProcedureNames_cons, List.mem_append] at hc hn
    rcases hn with hn | hn
    · exact stmt_names_of_callIn s hc.1 n hn
    · exact stmts_names_of_callsIn ss hc.2 n hn
end

/-- Dropping procedures and lemmas keeps the type names of the program. -/
private theorem programNamesOfKind_type_filter {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K)
    (p : Program) :
    programNamesOfKind { p with decls := p.decls.filter K } .type = programNamesOfKind p .type := by
  unfold programNamesOfKind
  refine congrArg (List.flatMap Decl.names) ?_
  simp only [List.filter_filter]
  refine List.filter_congr fun d _ => ?_
  cases hd : K d
  · rcases hK d hd with ⟨q, md, rfl⟩ | ⟨l, md, rfl⟩ <;> rfl
  · simp

/-- **A filter whose output is closed under calls finds every callee it admits as its input
    does**, among procedures with distinct names. -/
private theorem filter_procFind_of_closed {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K) {p : Program}
    (hnd : p.ProcNamesUnique) {n : String} {q : Procedure}
    (hc : closedName p { p with decls := p.decls.filter K } n = Bool.true)
    (hq : Program.Procedure.find? p ⟨n, ()⟩ = some q) :
    Program.Procedure.find? { p with decls := p.decls.filter K } ⟨n, ()⟩ = some q := by
  have hq' := Program.Procedure.find?_iff_findProcByString?.1 hq
  simp only [closedName, hq', Option.isNone_some, Bool.false_or] at hc
  obtain ⟨q', hq''⟩ := Option.isSome_iff_exists.1 hc
  cases (filter_lookup_sub hK hnd n q' hq'').symm.trans hq'
  exact Program.Procedure.find?_iff_findProcByString?.2 hq''

/-- **A filter whose output is closed under calls keeps the facts `callElim` reads**: the bodies
    stay typed against the output, which finds every callee of a kept body as the input does. -/
theorem CheckedToStructured.filter {s s' : Transform.CoreTransformState} {p : Program}
    {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K) (hF : s'.factory = s.factory)
    (hcl : FilterCalleesClosed p { p with decls := p.decls.filter K })
    (h : CheckedToStructured s p) :
    CheckedToStructured s' { p with decls := p.decls.filter K } where
  toCheckedToCallFree := h.toCheckedToCallFree.filter hK hF
  bodiesTypeSpecAt q md ss o hq hb := by
    obtain ⟨C, ts, ts', hw, hts⟩ := h.bodiesTypeSpecAt q md ss o (List.mem_filter.1 hq).1 hb
    have hc := hcl q md hq
    rw [hb] at hc
    refine ⟨C, ts, ts', TypeSpec.StatementsWellTyped.program_congr_calls
      (fun n hn => by rwa [programNamesOfKind_type_filter hK p] at hn)
      (fun n hn q hq => ⟨q, ?_, .of_header_eq rfl⟩) hw, hts⟩
    exact filter_procFind_of_closed hK h.procNamesUnique (stmts_names_of_callsIn ss hc n hn) hq
  monoProcsGround q md ss o hq := h.monoProcsGround q md ss o (List.mem_filter.1 hq).1
  typeArgsUnreserved q md hq := h.typeArgsUnreserved q md (List.mem_filter.1 hq).1
  annotTyVarsBound q md hq := h.annotTyVarsBound q md (List.mem_filter.1 hq).1

/-- Every procedure a body calls is admitted by `g` when every call of it is. -/
private theorem body_names_of_callsIn {g : String → Bool} {b : Procedure.Body}
    (h : Body.callsIn g b = Bool.true) :
    ∀ n ∈ Procedure.Body.calledProcedureNames b, g n = Bool.true := by
  cases b with
  | structured ss o => exact stmts_names_of_callsIn ss h
  | cfg c o =>
    intro n hn
    simp only [Body.callsIn, DetCFG.callsIn, List.all_eq_true] at h
    simp only [Procedure.Body.calledProcedureNames, List.mem_flatMap] at hn
    obtain ⟨lb, hlb, x, hx, hn⟩ := hn
    have := h lb hlb x hx
    cases x <;> simp_all [Command.callIn]
  | abstract => simp

/-- **A filter whose output is closed under calls keeps the program well typed over the state.** -/
theorem TypedOverState.filter_closed {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K)
    {s s' : Transform.CoreTransformState} {p : Program} (hF : s'.factory = s.factory)
    (hnd : p.ProcNamesUnique) (hcl : FilterCalleesClosed p { p with decls := p.decls.filter K })
    (h : TypedOverState s p) : TypedOverState s' { p with decls := p.decls.filter K } :=
  h.filter hK hF fun q md hq hk n hn q₁ hq₁ =>
    ⟨q₁, filter_procFind_of_closed hK hnd
      (body_names_of_callsIn (hcl q md (List.mem_filter.2 ⟨hq, hk⟩)) n hn) hq₁, .of_header_eq rfl⟩

/-- **A filter run keeps the typed invariant when its output state's cached call graph has the
    output's callee closures** (`CallGraphCached`), the one fact of `Inv .typed` the filter
    does not carry, since it sets the cache. -/
theorem filterProceduresFirst_post_of_cache {moreFns : Lambda.Factory CoreLParams}
    {ps : List String} {k : Bool} {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : Inv moreFns .typed s p) (hrun : (filterProceduresPipelinePhase ps k).Runs s p s' p')
    (hC : CallGraphCached s' p') : Inv moreFns .typed s' p' := by
  obtain ⟨hb, hsk, hmb, hfw, hpb, hcf, hpr, hsa, hoa⟩ := filter_post_typed h hrun
  obtain ⟨hb₀, -, -, ⟨-, hag, hsig⟩, -, -, -, hcc, -, -, hcs, hmk, hTy⟩ := h
  have hcl := filterCalleesClosed_of_cached hb₀ hcc hmk hrun
  obtain ⟨hF, -, rfl⟩ := filter_runs hrun
  have hs : ∀ d ∈ p.decls.filter (filterKeepDecl (filterCG s p) p ps k), d ∈ p.decls :=
    fun d hd => (List.mem_filter.1 hd).1
  exact ⟨hb, hsk, hmb, ⟨hfw, hag.of_sub hs, hsig.of_sub fun d hd _ _ => hs d hd⟩, hpb, hcf, hpr,
    hC, hsa, hoa,
    hcs.filter (filterKeepDecl_drops _ _ _ _) hF hcl, hmk.filter,
    hTy.filter_closed (filterKeepDecl_drops _ _ _ _) hF hcs.procNamesUnique hcl⟩

/-- **The first filter's output state meets `CallGraphCached`** when its input meets the typed
    invariant: the graph it caches is the one it reads restricted to the names it needs. -/
theorem filterProceduresFirst_cache {moreFns : Lambda.Factory CoreLParams} {ps : List String}
    {k : Bool} {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : Inv moreFns .typed s p) (hrun : (filterProceduresPipelinePhase ps k).Runs s p s' p') :
    CallGraphCached s' p' :=
  filter_callGraphCached h.1 (filter_post_typed h hrun).1 h.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.2.2.1 hrun

/-- **A filter run keeps the typed invariant.** -/
theorem filterProceduresFirst_typed_post {moreFns : Lambda.Factory CoreLParams}
    {ps : List String} {k : Bool} {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : Inv moreFns .typed s p) (hrun : (filterProceduresPipelinePhase ps k).Runs s p s' p') :
    Inv moreFns .typed s' p' :=
  filterProceduresFirst_post_of_cache h hrun (filterProceduresFirst_cache h hrun)

end Core.Specification.Analysis.WPPipeline

end
