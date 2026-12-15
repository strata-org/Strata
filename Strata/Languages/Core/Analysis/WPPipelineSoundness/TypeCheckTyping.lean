/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness
import Strata.Languages.Core.Typing.Soundness
import all Strata.Transform.CoreTypeCheck
import all Strata.Languages.Core.PipelinePhase
import all Strata.Languages.Core.ProgramType
import all Strata.Languages.Core.FactoryProps
import all Strata.Transform.GenOpaqueTypeParams
import all Strata.Languages.Core.Program
import all Strata.Languages.Core.Procedure
import all Strata.DL.Imperative.Procedure
import all Strata.Languages.Core.NameSets

/-! # Type checking makes the program well typed over the state

A run of the type-checking phase from the start state over Core's factory leaves the state as
it is and ends in a program well typed over it (`typeCheck_typedOverState`), in the type
checker's initial context (`initTyContext`): its known types are Core's, none of them is named
like an opaque type (`initTyContext_noOpq`), it has no datatype, and its functions are Core's,
a well-formed factory. The phase records name prefixes only, so the program it returns has the
declarations `Core.typeCheck` returns (`ProgramWellTyped.of_decls_eq`). The type checker's
output typing result needs its graph analyses correct on the input's CFG bodies, which holds
when the input has none; when only the output is known to have none, the input has none either,
since the output erases to the input (`allStructured_of_typeCheck`).

Key theorems: `typeCheck_typedOverState`, `initTyContext_noOpq`, `ProgramWellTyped.of_decls_eq`,
`allStructured_of_typeCheck`. -/

public section

namespace Core.Specification.Analysis.WPPipeline

open Core Lambda TypeSpec

/-- **Programs with the same declarations are well typed together**: a program well typed in a
    context and variable scopes stays so with its declarations kept and its other fields (the
    recorded name prefixes) changed. -/
theorem ProgramWellTyped.of_decls_eq {C : LContext CoreLParams} {ts : TypeScopes}
    {p p' : Program} (hd : p.decls = p'.decls) (h : ProgramWellTyped C ts p) :
    ProgramWellTyped C ts p' := by
  have hal : Decls.Alike p.decls p'.decls := hd ▸ Decls.Alike.refl _
  refine h.of_rel₂ (R := Eq) (hd ▸ List.Rel₂.refl (fun _ => rfl) p.decls)
    (fun _ _ h => .inl h.symm) fun _ proc md b hR _ hp => ?_
  rw [← (Decl.proc.inj hR).1]
  exact hp.program_congr_calls (fun n hn => programNamesOfKind_of_alike hal _ ▸ hn)
    (procedureCallsRel_of_alike hal _)

/-- **No known type of the type checker's initial context is named like an opaque type**
    `genOpaqueTypeParams` generates (`GenOpaqueTypeParams.IsOpq`). -/
theorem initTyContext_noOpq :
    LContext.KnownTypesAll (fun n => GenOpaqueTypeParams.IsOpq n = Bool.false) initTyContext := by
  intro n hn
  have hs := Std.HashMap.mem_iff_isSome_getElem?.1 hn
  rw [show initTyContext.knownTypes = Core.KnownTypes from rfl, knownTypes_getElem?] at hs
  obtain ⟨q, hq, hqn⟩ :=
    List.exists_of_findSome?_eq_some (Option.isSome_iff_exists.1 hs).choose_spec
  have hall : knownArities.all (fun q => !GenOpaqueTypeParams.IsOpq q.1) = Bool.true := by
    simp [knownArities, KnownLTys, LTy.toKnownType!, GenOpaqueTypeParams.opaqueTypePrefix]
  simp only [Option.ite_none_right_eq_some, beq_iff_eq] at hqn
  simpa [hqn.1] using List.all_eq_true.1 hall q hq

/-- **A program whose type-checked output has no CFG body has none**: the output of
    `Core.typeCheck` erases to its input (`typeCheck_eraseAnnots`), and erasing keeps whether a
    procedure body is a CFG. -/
theorem allStructured_of_typeCheck {o : VerifyOptions} {p p' : Program}
    {factory : Option (Lambda.Factory CoreLParams)} {moreFns : Lambda.Factory CoreLParams}
    (h : Core.typeCheck o p factory moreFns = .ok p') (hs : p'.allStructured) :
    p.allStructured := by
  have hE : ∀ q : Program, q.eraseAnnots.allStructured = q.allStructured := by
    intro q
    simp only [Program.allStructured, Program.eraseAnnots, List.all_map]
    congr 1
    funext d
    cases d <;> try rfl
    rename_i proc _
    simp only [Function.comp, Decl.eraseAnnots, Decl.isStructuredOrNonProc,
      Procedure.eraseAnnots]
    split <;> simp_all [Imperative.Body.isCfg, Imperative.Body.getCfg, Except.isOk, Except.toBool]
  rw [← hE, ← typeCheck_eraseAnnots o p p' factory moreFns h, hE]
  exact hs

/-- **Type checking makes the program well typed over the state**: a run of the type-checking
    phase from the start state over Core's factory (`wpStart Core.Factory p`) ends in a program
    well typed over the state it ends in (`TypedOverState`), when no body is a CFG: of the output
    without `--procedures` and of the written program under `--procedures`. Under
    `--procedures` the output alone does not show that the input has none: the procedure filter
    can drop a procedure with a CFG body, and `typeCheck_sound_output` needs the input to have
    none. -/
theorem typeCheck_typedOverState {o : VerifyOptions} {p p' : Program}
    {s' : Transform.CoreTransformState}
    (hr : (typeCheckPipelinePhase o (moreFns := Lambda.FactoryG.default)).Runs
      (wpStart Core.Factory p) p s' p')
    (hn : o.proceduresToVerify = none → ProgramFact.noCFGBodies.holds p')
    (hn' : o.proceduresToVerify ≠ none → ProgramFact.noCFGBodies.holds p) :
    TypedOverState s' p' := by
  obtain ⟨_, h⟩ := hr
  simp only [typeCheckPipelinePhase, modelPreservingPipelinePhase] at h
  split at h
  · cases h
    rename_i prog' hp
    have hs : p.allStructured := by
      by_cases ho : o.proceduresToVerify = none
      · exact allStructured_of_typeCheck hp (hn ho)
      · exact hn' ho
    have hana : p.CFGAnalysesCorrect := .of_no_cfg fun proc md hm c o hc => by
      simpa [Decl.isStructuredOrNonProc, hc, Imperative.Body.isCfg, Imperative.Body.getCfg,
        Except.isOk, Except.toBool] using List.all_eq_true.1 hs _ hm
    obtain ⟨hW, -⟩ := typeCheck_sound_output o p prog' hp hana
    exact ⟨⟨initTyContext, fun _ _ h => h, initTyContext_noOpq, datatypesKnown_init _,
      ProgramWellTyped.of_decls_eq (p := prog') rfl hW⟩, StateFactoryWF.core⟩
  · cases h

end Core.Specification.Analysis.WPPipeline

end -- public section
