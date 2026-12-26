/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.Languages.Core.Program
import all Strata.Languages.Core.Procedure
import all Strata.Languages.Core.Statement
import all Strata.DL.Imperative.Procedure
import all Strata.DL.Imperative.BigStep.Adequacy
import all Strata.DL.Imperative.BigStep.Sem
import all Strata.DL.Imperative.Cmd
import all Strata.DL.Imperative.CmdSemantics
import all Strata.DL.Imperative.Logic.TraceInterpProps
import all Strata.DL.Imperative.Logic.TraceRelationsProps
import all Strata.DL.Imperative.Stmt
import all Strata.DL.Imperative.StmtProps
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.FactoryWF
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.LExprCtorsInProps
import all Strata.DL.Lambda.LExprEval
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.Preconditions
import all Strata.DL.Util.StringGenProps
import all Strata.Languages.Core.Analysis.WPPipelineSoundness
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.DatatypeFnsApartKept
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.FactoryRestrict
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.FactorySwap
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.FactoryTransport
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.ProcedureWiseLift
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.StateFnsLocalFacts
import all Strata.Languages.Core.CoreGen
import all Strata.Languages.Core.CoreGenProps
import all Strata.Languages.Core.Expressions
import all Strata.Languages.Core.ExpressionsProps
import all Strata.Languages.Core.Factory
import all Strata.Languages.Core.Logic.TraceInterpUsingDenoteProps
import all Strata.Languages.Core.MarkerLabels
import all Strata.Languages.Core.NameMangling
import all Strata.Languages.Core.NameSets
import all Strata.Languages.Core.NameSetsProps
import all Strata.Languages.Core.PipelinePhase
import all Strata.Languages.Core.ProgramProps
import all Strata.Languages.Core.StatementCollectExprs
import all Strata.Languages.Core.StatementProps
import all Strata.Languages.Core.StmtExtendCallBridgeProps
import all Strata.Transform.CloseLemmaTypeVars
import all Strata.Transform.ContextualRewrite
import all Strata.Transform.CoreTransform
import all Strata.Transform.CoreTransformProps
import all Strata.Transform.DeadDefElimProps
import all Strata.Transform.GenOpaqueTypeParams
import all Strata.Transform.LoopElim
import all Strata.Transform.LoopElimCoreProps
import all Strata.Transform.LoopElimProps
import all Strata.Transform.MonomorphizeFunctionsProps
import all Strata.Transform.Passive.CoreProgram
import all Strata.Transform.Passive.CoreTyped
import all Strata.Transform.Passive.Typed
import all Strata.Transform.Passive.WellTyped
import all Strata.Transform.PrecondElim
import all Strata.Transform.SeqTotalize
import all Strata.Transform.WP.WPCoreProgram
import all Strata.Util.ListUtilsProps
import all Strata.Util.NameProofs
public import Strata.DL.Imperative.Logic.TraceRelationsProps
public import Strata.DL.Lambda.Denote.LExprDenoteProps
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.DatatypeFnsApartKept
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.FactoryTransport
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.ProcedureWiseLift
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.StateFnsLocalFacts
public import Strata.Languages.Core.ExpressionsProps
public import Strata.Languages.Core.NameSetsProps
public import Strata.Languages.Core.StatementCollectExprs
public import Strata.Transform.LoopElimCoreProps
public import Strata.Util.NameProofs

/-! # Rewrites of structured procedure bodies

A phase that rewrites every structured procedure body by a relation `R` on statement lists, and
keeps every other declaration, relates the declarations of its input and output by
`Core.Decl.BodyRel R`, position by position. Such a rewrite keeps every declaration with its
procedure body forgotten (`bodyRewrite_eraseBody`), so the runtime factory before every
procedure (`bodyRewrite_runtimeFactory`).

Key theorems: `bodyRewrite_eraseBody`, `bodyRewrite_runtimeFactory`. -/

public section

namespace Core.Specification.Analysis.WPPipeline.BodyRewrite

open Core Imperative Lambda _root_.Core.Specification.Analysis.WPPipeline.LoopElim

variable {R : Statements → Statements → Prop} {p p' : Program}

/-- A body rewrite changes only procedure bodies. -/
theorem bodyRewrite_eraseBody (h : List.Rel₂ (Core.Decl.BodyRel R) p.decls p'.decls) :
    p.decls.map eraseBody = p'.decls.map eraseBody := by
  refine h.map_eq fun d d' hr => ?_
  cases d
  case proc proc md =>
    rcases hb : proc.body with ⟨ss, o⟩ | _ | _ <;>
      simp only [Core.Decl.BodyRel, hb] at hr
    · obtain ⟨ss', -, rfl⟩ := hr
      rfl
    all_goals exact hr ▸ rfl
  all_goals exact hr ▸ rfl

/-- The runtime factory before a procedure is the same in the input and the output of a body
    rewrite. -/
theorem bodyRewrite_runtimeFactory (h : List.Rel₂ (Core.Decl.BodyRel R) p.decls p'.decls)
    (base : Lambda.Factory CoreLParams) (n : String) :
    runtimeFactoryOf base (p'.declsBeforeProcedure n) =
      runtimeFactoryOf base (p.declsBeforeProcedure n) :=
  (runtimeFactoryOf_eq_of_eraseBody (bodyRewrite_eraseBody h) base n).symm

end Core.Specification.Analysis.WPPipeline.BodyRewrite

end -- public section
