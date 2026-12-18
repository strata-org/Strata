/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

-- This module serves as the root of the `Strata` library.
-- In each category, imports are sorted by alphabetical order.
module
/- DDM -/
import StrataDDM.Integration.Lean
import StrataDDM.Ion

/- Dialect Library -/
import Strata.DL.Lambda
import Strata.DL.Imperative
import Strata.DL.Str
import Strata.DL.Util.StringGenProps
import Strata.Languages.Core.NameManglingProps
import Strata.Languages.Core.MarkerLabelsProps
import Strata.DL.Util.SmtStrProps
import Strata.DL.Semantics.Monadic
import Strata.DL.Semantics.Monadic.VCGen.Tactic
import Strata.DL.Semantics.Monadic.VCGen.Stutter
import Strata.DL.Semantics.Monadic.Layered.Sym
import Strata.DL.Semantics.Monadic.Layered.M
import Strata.DL.Semantics.Monadic.Layered.Tactic
import Strata.DL.Imperative.Monadic

/- Utilities -/
import Strata.Util.NameProofs
import Strata.Util.ArrayProps
import Strata.Util.HashMapProps
import Strata.Util.OrderedSetProps
import Strata.Util.RealProps
import Strata.Util.PCM
import Strata.Util.PCMProps
import Strata.Util.IonDeserializer
import Strata.Util.Sarif
import Strata.Util.Worklist
import Strata.Util.WorklistProps

/- Strata Languages -/
import Strata.Languages.SMT
import Strata.Languages.Core.FactoryOpsEvalProps.BitVecEvalProps
import Strata.Languages.Core.FactoryOpsEvalProps.BoolEvalProps
import Strata.Languages.Core.FactoryOpsEvalProps.IntEvalProps
import Strata.Languages.Core.FactoryOpsEvalProps.MapEvalProps
import Strata.Languages.Core.FactoryOpsEvalProps.SeqEvalProps
import Strata.Languages.Core.InstWellFormedSemanticsEval
import Strata.Languages.Core.InstExprTyping
import Strata.Languages.Core.FactoryWF
import Strata.Languages.Core.FactoryInterp
import Strata.Languages.Core.FactoryInterpSmtlib
import Strata.Languages.Core.SeqModel
import Strata.Languages.Core.ModelSearch.SeqRecordNames
import Strata.Languages.Core.ModelSearch.SeqRecordRewriteModel
import Strata.Languages.Core.ModelSearch.SeqRecordRewriteProps
import Strata.Languages.Core.SMTEncoderProps
import Strata.Languages.Core.SMTEmitter
import Strata.Languages.Core.StatementProps
import Strata.Languages.Core.StatementSemantics
import Strata.Languages.Core.Monadic
import Strata.Languages.Core.Monadic.LeanVCGen.EvalReading
import Strata.Languages.Core.Monadic.LeanVCGen.Claims
import Strata.Languages.Core.Monadic.LeanVCGen.Env
import Strata.Languages.Core.Monadic.LeanVCGen.Runtime
import Strata.Languages.Core.Monadic.LeanVCGen.Quote
import Strata.Languages.Core.Monadic.DenoteEquivTactic
import Strata.Languages.Core.Monadic.LeanVCGen.EvalLemmas
import Strata.Languages.Core.Monadic.LeanVCGen.EntryFacts
import Strata.Languages.Core.Monadic.LeanVCGen.CheckLemmas
import Strata.Languages.Core.Monadic.LeanVCGen.SimpAttr
import Strata.Languages.Core.Monadic.LeanVCGen.Closers
import Strata.Languages.Core.Monadic.LeanVCGen.OpaqueCalls
import Strata.Languages.Core.Monadic.LeanVCGen.Instantiate
import Strata.Languages.Core.Monadic.LeanVCGen.Annotations
import Strata.Languages.Core.Monadic.LeanVCGen.StepLoops
import Strata.Languages.Core.Monadic.LeanVCGen.StepCalls
import Strata.Languages.Core.Monadic.LeanVCGen.CompWP
import Strata.Languages.Core.Monadic.LeanVCGen.StepWP
import Strata.Languages.Core.Monadic.LeanVCGen.Layered
import Strata.Languages.Core.Monadic.LeanVCGen.Obligations
import Strata.Languages.Core.Monadic.LeanVCGen.ObligationsProps
import Strata.Languages.Core.Monadic.LeanVCGen.Driver
import Strata.Languages.Core.SarifOutput
import Strata.Languages.Core.ToExpr
import Strata.Languages.Core.WFProps
import Strata.DL.Imperative.StmtExtendCallBridge
import Strata.Languages.Core.StmtExtendCallBridgeProps
/- Code Transforms -/
import Strata.Transform.CFGLoopElimProps
import Strata.Transform.CFGLoopElimCorrect
import Strata.Transform.CallElimProps
import Strata.Transform.CallElimCorrect
import Strata.Transform.CallElimPhase
import Strata.Transform.CallElimTraces.Trace
import Strata.Transform.CallElimTraces.Sim
import Strata.Transform.CallElimTraces.Frame
import Strata.Transform.CommonSubexprElimCorrect
import Strata.Transform.CommonSubexprElimProps
import Strata.Transform.PrecondElimProps
import Strata.Transform.CoreSpecification
import Strata.Transform.CoreSpecificationProps
import Strata.Languages.Core.Analysis.ProcedureCorrectness
import Strata.Languages.Core.Analysis.ProcedureCorrectnessProps
import Strata.Languages.Core.Analysis.ProcedureCorrectnessHoareConnection
import Strata.Languages.Core.Analysis.DeductiveVerification
import Strata.Languages.Core.Analysis.DeductiveVerificationProps
import Strata.Languages.Core.Analysis.FragmentFactory
import Strata.Languages.Core.Analysis.WPPipelineSoundness
import Strata.Languages.Core.ProcedureScopeProps
import Strata.Languages.Core.Analysis.WPPipelineSoundness.RoutedSpecsCompose
import Strata.Languages.Core.Analysis.WPPipelineSoundness.ProcedureWiseLift
import Strata.Languages.Core.Analysis.WPPipelineSoundness.AssertNoCFGBodies
import Strata.Languages.Core.Analysis.WPPipelineSoundness.Assembly
import Strata.Languages.Core.Analysis.WPPipelineSoundness.FiltersSeqTotalize
import Strata.Languages.Core.Analysis.WPPipelineSoundness.ObligationsTyped
import Strata.Languages.Core.Analysis.WPPipelineSoundness.TypedOverStatePhases
import Strata.Languages.Core.Analysis.WPPipelineSoundness.TypedOverStateLate
import Strata.Languages.Core.Analysis.WPPipelineSoundness.StandardModelExists
import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeparateVarNamesTyping
import Strata.Languages.Core.Analysis.WPPipelineSoundness.SimplifyTyping
import Strata.Languages.Core.Analysis.WPPipelineSoundness.SSATypingProgram
import Strata.Languages.Core.Analysis.WPPipelineSoundness.TypeCheckTyping
import Strata.Languages.Core.Analysis.WPPipelineSoundness.EraseAscriptionsTyping
import Strata.DL.Lambda.LFuncEvalSound
import Strata.DL.Lambda.LExprRenameOps
import Strata.DL.Lambda.Denote.LConstDataProps
import Strata.Languages.Core.DataLits
import Strata.Languages.Core.DataLitsProps
import Strata.Transform.MonomorphizeFunctionsProps
import Strata.Transform.MonomorphizeFunctionsCorrect
import Strata.Languages.Core.ProcedureProps
import Strata.Languages.Core.ProgramProps
import Strata.Languages.Core.NameSetsProps
import Strata.Transform.CoreTransformProps
import Strata.Transform.DetToKleeneCorrect
import Strata.Transform.FunctionInlining
import Strata.Transform.FunctionInliningProps
import Strata.Transform.LambdaLiftCorrect
import Strata.Transform.UnrollBoundedQuantifiersProps
import Strata.Transform.GenOpaqueTypeParamsPreconditions
import Strata.Transform.GenOpaqueTypeParamsProps
import Strata.Transform.GenOpaqueTypeParamsCorrect
import Strata.Transform.LoopInitHoist
import Strata.Transform.LoopInitHoistProps
import Strata.Transform.LoopInitHoistCorrect
import Strata.Transform.LoopInitHoistCoreCorrect
import Strata.Transform.NondetElim
import Strata.Transform.NondetElimCorrect
import Strata.Transform.NondetElimCoreCorrect
import Strata.Transform.NondetElimProps
import Strata.Transform.ProcBodyVerifyCorrect
import Strata.Transform.SplitBlocks
import Strata.Transform.SplitBlocksProps
import Strata.Transform.SplitBlocksCorrect
import Strata.Transform.MigrateDeclOrderText
import Strata.Transform.MigrateDeclOrderTextProps
import Strata.Transform.Simplify
import Strata.Transform.Simplify.Expr
import Strata.Transform.Simplify.LiveSweep
import Strata.Transform.Simplify.StmtShape
import Strata.Transform.Simplify.DeadDefsShape
import Strata.Transform.Simplify.Entry
import Strata.Transform.Simplify.Precondition
import Strata.Transform.Simplify.FoldFactory
import Strata.Transform.Simplify.ExprCorrect
import Strata.Transform.Simplify.StmtSim
import Strata.Transform.Simplify.SimpRun
import Strata.Transform.Simplify.SweepRun
import Strata.Transform.Simplify.Compose
import Strata.Transform.Simplify.SimpWF
import Strata.Transform.Simplify.OutputGate
import Strata.Transform.Simplify.EvalSoundFold
import Strata.Transform.SimplifyCorrect
import Strata.Transform.RecursiveFunctionAxioms
import Strata.Transform.StringsToSmt
import Strata.Transform.StringsToSmtNames
import Strata.Transform.StringsToSmtProps
import Strata.Transform.SpecHoareConnection
import Strata.Transform.CoreSpecHoareConnection
import Strata.Transform.StructuredToUnstructured
import Strata.Transform.StructuredToUnstructuredProps
import Strata.Transform.StructuredToUnstructuredCorrect
import Strata.Transform.StructuredToUnstructuredCoreCorrect
import Strata.Transform.StructuredToUnstructuredPipeline
import Strata.Transform.StructuredToUnstructuredPipelineCorrect
import Strata.Transform.StructuredToUnstructuredPipelineProps
import Strata.Transform.StructuredToUnstructuredPipelineCoreCorrect

/- Program Logics -/
import Strata.DL.Imperative.Logic.HoareTemplate
import Strata.DL.Imperative.Logic.HoareTotalTemplate
import Strata.DL.Imperative.Logic.HoareUnstructuredTemplate
import Strata.DL.Imperative.Logic.SeparationTemplate
import Strata.DL.Imperative.Logic.SeparationTotalTemplate
import Strata.Languages.Core.Logic.LangDefProps
import Strata.Languages.Core.Logic.TraceInterpUsingDenote
import Strata.Languages.Core.Logic.TraceInterpUsingDenoteProps
import Strata.Languages.Core.Logic.Hoare
import Strata.Languages.Core.Logic.HoareTotal
import Strata.Languages.Core.Logic.HoareCall
import Strata.Languages.Core.Logic.HoareCallAssign
import Strata.Languages.Core.Logic.HoareEvalAgree
import Strata.Languages.Core.Logic.Separation
import Strata.Languages.Core.Logic.SeparationTotal
import Strata.Languages.Core.Logic.SeparationUnstructured
import Strata.Languages.Core.Logic.SeparationUsingMapHeapProps
import Strata.Languages.Core.Logic.SeparationUsingMapHeapLogic
import Strata.Languages.Core.Logic.SeparationUsingMapHeapPrelude
import Strata.Languages.Core.Logic.SeparationUsingMapHeapPreludeProps
import Strata.Languages.Core.Logic.ContractToSeparationTriple
import Strata.Languages.Core.Logic.ContractToSeparationTripleProps
import Strata.Languages.Core.SeparationSpecProps
import Strata.Languages.Core.Logic.ContractToHoareTriple
import Strata.Languages.Core.Logic.ContractToHoareTripleProps
import Strata.Languages.Core.Logic.InterpreterHoareRelation
import Strata.Languages.Core.Logic.HoareWP
import Strata.Languages.Core.Logic.HoareWPProps
import Strata.Languages.Core.Logic.ContractAfterTransforms
import Strata.Languages.Core.Logic.ContractAfterTransformsProps
import Strata.Languages.Core.Logic.HoareWPTactic

/- Strata Languages — additional -/
import Strata.Languages.Cortex
import Strata.Languages.Cortex.HeapFactory
import Strata.Languages.Cortex.HeapFactoryCheck
import Strata.Languages.Cortex.HeapFactoryDefaults
import Strata.Languages.Cortex.HeapFactoryRefs
import Strata.Languages.Cortex.HeapState
import Strata.Languages.Cortex.HeapStateProps
import Strata.Languages.Cortex.InterpreterProps
import Strata.Languages.Cortex.InterpreterSound
import Strata.Languages.Cortex.InterpreterSoundHeap
import Strata.Languages.Cortex.OldLoc
import Strata.Languages.Cortex.TimeElab
import Strata.Languages.Core.EntryPoint
import Strata.Languages.Core.IncrementalSolve
import Strata.Languages.Core.IncrementalSolveCorrect
import Strata.Languages.Core.DeclFormulas
import Strata.Languages.Core.ObligationExtractionProps
import Strata.Languages.Core.ProgramFact
import Strata.Languages.Core.ProgramChecks
import Strata.Languages.Core.ProgramFactProps
import Strata.Languages.Core.ProgramFactSet
import Strata.Languages.Core.ProgramFactSetProps
import Strata.Languages.Core.PipelinePhaseProps
import Strata.Languages.Core.StatementEqMemoProps
import Strata.Languages.Core.VerifierProofs
import Strata.Languages.Core.EvaluatorResultsProps
import Strata.Languages.Core.CoreGenProps
import Strata.Languages.Core.VerifierSlicingProofs
import Strata.Languages.Core.WPRewritePipelineProofs
import Strata.DL.Imperative.PathConditionHoldsProps
import Strata.DL.Imperative.PassiveVCGenProps
import Strata.Languages.GOTO

/- DDM -/
import StrataDDM

/- Backends -/
import Strata.Backends.CBMC

/- SMT language — additional (can't go in aggregates due to cycles) -/
import Strata.Languages.SMT.Denote
import Strata.Languages.SMT.DenoteProps
import Strata.Languages.SMT.EncoderProps
import Strata.Languages.SMT.FactoryCorrect
import Strata.Languages.SMT.Translate
import Strata.Languages.SMT.DenoteTyped
import Strata.Languages.SMT.DenoteTypedProps
import Strata.Languages.SMT.DenoteSemanticsEquiv
import Strata.Languages.SMT.DenoteTypedSMTQuery
import Strata.Languages.SMT.Lean.QueryCorrect
import Strata.Languages.SMT.Lean.QueryProps
import Strata.Languages.SMT.SymbolProps
import Strata.Languages.SMT.VerdictReaderProps
import Strata.Languages.SMT.RegexMatchCorrect
import Strata.Languages.SMT.RegexMatchProps

/- Other -/
import Strata.MetaVerifier

/- Pipeline -/
import Strata.Pipeline.Diagnostic
import Strata.Pipeline.FactSet
import Strata.Pipeline.FactSetProps
import Strata.Pipeline.PhaseContract
import Strata.Pipeline.PhaseContractProps

/- Simple API -/
import Strata.SimpleAPI

/- CLI -/
import Strata.Cli.CoreCommands
import Strata.Cli.DialectCommands
import Strata.Cli.Framework
import Strata.Cli.LeanVCGen
import Strata.Cli.VerifyOptions

-- Dead-definition elimination: its over-approximation proofs.
import Strata.Transform.DeadDefElimCoreCorrect
-- Loop elimination: its over-approximation and assertion-validity proofs.
import Strata.Transform.LoopElimCoreCorrect
-- Inserting loop invariant checks: its over-approximation, assertion-validity and Hoare-triple
-- proofs.
import Strata.Transform.InsertLoopInvariantAssertsCoreCorrect
-- Guard forwarding: its over-approximation proofs and their composition with the SSA phase and
-- dead-definition elimination.
import Strata.Transform.GuardFwdCoreCorrect
-- Guard propagation: its over-approximation proof.
import Strata.Transform.GuardPropCoreCorrect
import Strata.Transform.GuardPropTyping
-- The constructor fold: its over-approximation proof.
import Strata.Transform.CtorFold
import Strata.Transform.CtorFoldCoreCorrect
import Strata.Transform.DefInlineCoreCorrect
import Strata.Transform.NormLawTyped
import Strata.Transform.DefInlineRewrite
import Strata.Transform.DefInlineRewriteCorrect
import Strata.Transform.DefinedFunctionInline
import Strata.Transform.WPLoop
import Strata.Transform.WPRewriteLoop
import Strata.Transform.WPLoopCorrect
import Strata.Transform.WPRewriteLoopCorrect
-- The WP and SSA phases: their properties, the failure preservation of the SSA phase, and
-- the properties of their Core instance.
import Strata.Transform.SSA.SSAEval
import Strata.Transform.SSA.SSAOver
import Strata.Transform.SSA.SSATyping
import Strata.Transform.SSA.SSAUnassignedCorrect
import Strata.Transform.WP.WPProps
import Strata.Util.RopeProps
import Strata.Util.LeftistHeapProps
import Strata.Transform.Passive.CoreProgram
import Strata.Transform.Passive.CoreProgramProps
import Strata.Transform.Passive.WPFactoryProps
import Strata.Transform.Passive.DeclObligationsCoreCorrect
import Strata.Transform.Passive.CoreWPSSA
import Strata.Transform.Passive.CoreWPSSAProps
import Strata.Transform.Passive.CoreTyped
import Strata.Transform.Passive.WellTypedProps
import Strata.Transform.BetaReduceTyping
import Strata.Transform.BetaReduceCorrect
import Strata.Transform.GuardFwdTyping
import Strata.Languages.Core.ObligationExtractionTyping
import Strata.Transform.WP.WPCoreProgram
import Strata.Transform.WP.WPCoreProgramProps
import Strata.Transform.WP.WPCoreCorrect
import Strata.Transform.WP.WPCoreTypeCheck
import Strata.Transform.PassiveVCContractTypeCheck
import Strata.Transform.FilterProceduresProps
import Strata.Transform.CFGLoopElimTypeCheck
import Strata.Transform.ProcBodyVerifyTypeCheck
import Strata.Transform.PhaseTransport
import Strata.Transform.PhaseTransportMono
import Strata.Transform.PhaseTransportOpaque
import Strata.Transform.PhaseTransportPrecondElim
import Strata.Transform.PhaseTransportSimplify
import Strata.Transform.PhaseTransportTransfer
import Strata.Transform.PhaseTransportBodies
import Strata.Transform.PassiveVCBracketTypeCheck
import Strata.Transform.PhaseTransportPassiveVC
import Strata.Transform.SSA.SSACoreProgram
import Strata.Transform.SSA.SSACoreProgramProps
import Strata.Transform.SSA.SSACoreCorrect
import Strata.Transform.Passive.Over
import Strata.Transform.PassiveVCGenCoreProgramProps
import Strata.DL.Imperative.CFGDominatorsDagProps
import Strata.DL.Imperative.CFGOrderProps
import Strata.DL.Imperative.CFGCyclesProps
import Strata.Transform.StructuredToUnstructuredScopes
import Strata.Transform.StructuredToUnstructuredNondetCorrect
import Strata.Transform.StructuredToUnstructuredNondetCoreCorrect
import Strata.Transform.PassiveVCUniquifyCorrect
import Strata.Transform.PassiveVCUniquifyInitsCorrect
import Strata.Transform.PassiveVCBracketContractCorrect
import Strata.Transform.PassiveVCStructuredCFGFacts
import Strata.Transform.PassiveVCStructuredPreTypeCheck
import Strata.Transform.PassiveVC.BoolConnectives
import Strata.Transform.PassiveVC.DeclsDominateReads
import Strata.Transform.PassiveVC.ObligationsProps
import Strata.Transform.PassiveVC.SplitEdgesProps
import Strata.Transform.PassiveVC.RenameSim
import Strata.Transform.PassiveVC.JoinProps
import Strata.Transform.PassiveVC.FoldInv
import Strata.Transform.PassiveVC.PathSim
import Strata.Transform.PassiveVC.PathPoints
import Strata.Transform.PassiveVC.InlineStore
import Strata.Transform.PassiveVC.ConvertProps
import Strata.Transform.PassiveVC.DefNames
import Strata.Transform.PassiveVC.Typing
import Strata.Transform.PassiveVC.TypingDefs
import Strata.Transform.PassiveVC.Gate
import Strata.Transform.PassiveVC.CFGCore
import Strata.Transform.PassiveVC.StructuredDDR
import Strata.Transform.PassiveVC.StructuredLift
import Strata.Transform.PassiveVC.StructuredBracketLift
import Strata.Transform.PassiveVC.StructuredTyping
import Strata.Transform.PassiveVC.StructuredCFGPre
import Strata.Transform.PassiveVC.StructuredGate
import Strata.Transform.PassiveVCOverapproxSpec
import Strata.Transform.PassiveVCOverapproxCorrect
import Strata.Transform.WP.WPRestrict
import Strata.Transform.WP.WPCoreDefs
import Strata.Transform.WP.WPEvalIface
import Strata.Transform.WP.WPOutDecls
import Strata.Transform.WP.WPOutOps
import Strata.Transform.WP.WPOutSyntax
import Strata.Transform.WP.WPOutTypes
import Strata.Transform.WP.WPOutTyping
import Strata.Transform.WP.WPOutTypingWalk
import Strata.Transform.WP.WPReplay
import Strata.Transform.WP.WPCoreGate
import Strata.Transform.WP.WPCoreTyping
import Strata.Transform.WP.WPCoreOps
import Strata.Transform.WP.WPCorePrefix

-- Equality simplification: failures are kept, given its expression-level steps are sound.
import Strata.Transform.EqualitySimplificationCorrect
import Strata.Transform.EqualitySimplificationFoldSound
import Strata.Transform.EqualitySimplificationSubstSound
import Strata.Transform.EqualitySimplificationAssumeSound
import Strata.Transform.EqualitySimplificationPhaseSound
import Strata.Transform.FoldAxiomsEntry

-- Contextual rewriting: rewrites each goal under the facts on its path; it keeps assertions
-- valid, and its engine is sound.
import Strata.Transform.ContextualRewrite
import Strata.Transform.ContextualRewrite.EngineCorrect
import Strata.Transform.ContextualRewrite.RulesCorrect
import Strata.DL.Lambda.Denote.LExprDenoteCongr
import Strata.DL.Imperative.BigStep.Paired
import Strata.DL.Imperative.BigStep.PairedProps
import Strata.Transform.ContextualRewrite.WalkCorrect
import Strata.Transform.ContextualRewrite.CFGPass
import Strata.Transform.ContextualRewrite.CFGCorrect
import Strata.Transform.ContextualRewrite.GatesCorrect
import Strata.Transform.ContextualRewriteCorrect
import Strata.Transform.ContextualRewriteProps

/- The monadic interpreter: the monad-generic engine, its soundness and completeness against
   the reference event semantics, Core's instantiation, the `EvalM`
   instance and its soundness and completeness, counterexample replay, and symbolic execution
   on it -/
import Strata.DL.Imperative.InterpreterFuelMono
import Strata.DL.Imperative.InterpreterTowerProps
import Strata.DL.Imperative.InterpreterNested
import Strata.Languages.Core.ConfigWF
import Strata.Languages.Core.EnvProps
import Strata.Languages.Core.ReplayWF
import Strata.Languages.Core.Interpreter
import Strata.Languages.Core.InterpreterDomainProps
import Strata.Languages.Core.InterpreterEvalSound
import Strata.Languages.Core.AggregateTypesFactoryProps
import Strata.Languages.Core.FactoryEvalSoundWF
import Strata.Languages.Core.InterpreterBridgeStatements
-- Counterexample lifting (CEL): levels (c) model, (b) valuation, (a) run, and back-links
-- (translations of runs across program transformations)
import Strata.Languages.Core.Counterexample.Run
import Strata.Languages.Core.Counterexample.BackLink
import Strata.Languages.Core.Counterexample.ValuationToRun
import Strata.Languages.Core.Counterexample.RunProps
import Strata.Languages.Core.Counterexample.BackLinkChainReplayProps
import Strata.DL.Imperative.Counterexample.RunProps
import Strata.DL.Imperative.Counterexample.BackLinkProps
import Strata.DL.Imperative.Counterexample.PipelineProps
import Strata.DL.Imperative.Counterexample.CFGLiftProps
import Strata.Languages.Core.Counterexample.CFGLift
import Strata.Languages.Core.Counterexample.CFGTarget
import Strata.Languages.Core.Counterexample.ModelToValuation
import Strata.Languages.Core.Counterexample.ModelToValuationProps
import Strata.Languages.Core.Counterexample.ModelProps
import Strata.Languages.Core.Counterexample.ModelAnonymousProps
import Strata.Languages.Core.Counterexample.DivZero
import Strata.Languages.Core.Counterexample.DivZeroProps
import Strata.Languages.Core.Counterexample.Probes
import Strata.Languages.Core.Counterexample.ProbesProps
import Strata.Languages.Core.Counterexample.ProbeEncode
import Strata.Languages.Core.Counterexample.FactRecheck
import Strata.Languages.Core.Counterexample.BackLinkRelSimProps
import Strata.Languages.Core.Counterexample.BackLinkExactProps
import Strata.Languages.Core.InterpreterCallComplete
import Strata.Languages.Core.InterpreterCallSound
import Strata.Languages.Core.InterpreterComplete
import Strata.Languages.Core.InterpreterCFG
import Strata.Languages.Core.InterpreterCFGProps
import Strata.Languages.Core.InterpreterEval
import Strata.Languages.Core.InterpreterEvalProps
import Strata.Languages.Core.InterpreterKleene
import Strata.Languages.Core.InterpreterKleeneProps
import Strata.Languages.Core.InterpreterReach
import Strata.Languages.Core.InterpreterReachBridge
import Strata.Languages.Core.InterpreterReachBuiltins
import Strata.Languages.Core.InterpreterReachCheck
import Strata.Languages.Core.InterpreterReachProps
import Strata.Languages.Core.InterpreterObs
import Strata.Languages.Core.InterpreterObsProps
import Strata.Languages.Core.InterpreterSound
import Strata.Languages.Core.SymExec
import Strata.Languages.Core.PathExplorer
import Strata.Languages.Core.PathExplorerProps
import Strata.Languages.Core.PathExplorerCoverage
import Strata.Languages.Core.PathExplorerComplete
import Strata.Languages.Core.PathExplorerObligations
import Strata.Languages.Core.PathExplorerCollect
import Strata.Languages.Core.PathExplorerFresh
import Strata.Languages.Core.PathExplorerMerging
import Strata.Languages.Core.PathExplorer.RefSimStructured
import Strata.Languages.Core.PathExplorer.RefSimCFG
import Strata.Languages.Core.PathExplorer.RefSimCmd
import Strata.Languages.Core.PathExplorer.RefSimStart
import Strata.Languages.Core.PathExplorer.RefSim
import Strata.Languages.Core.PathExplorer.RefSemTyping
import Strata.Languages.Core.PathExplorer.RefSemWellTyped
import Strata.Languages.Core.PathExplorer.RefSemWellTypedCFG
import Strata.Languages.Core.PathExplorer.RefSemWellTypedAnn
import Strata.Languages.Core.PathExplorer.RefSemEntry
import Strata.Languages.Core.PathExplorer.Triple
import Strata.Languages.Core.PathExplorer.TreeRun
import Strata.Languages.Core.PathExplorer.TreeRun.Step
import Strata.Languages.Core.PathExplorer.TreeRun.Names
import Strata.Languages.Core.PathExplorer.TreeRun.Tree
import Strata.Languages.Core.PathExplorer.TreeRun.Scope
import Strata.Languages.Core.PathExplorer.TreeRun.Structured
import Strata.Languages.Core.PathExplorer.TreeRun.CFG
import Strata.Languages.Core.PathExplorer.OblDecls
import Strata.Languages.Core.PathExplorer.OblDefUse
import Strata.Languages.Core.PathExplorer.Overapprox
import Strata.Languages.Core.PathExplorer.CmdRuns
import Strata.Languages.Core.PathExplorer.OverapproxProc
import Strata.Languages.Core.PathExplorer.Typing
import Strata.Languages.Core.PathExplorer.Typing.Core
import Strata.Languages.Core.PathExplorer.Typing.Loop
import Strata.Languages.Core.PathExplorer.Typing.Structured
import Strata.Languages.Core.PathExplorer.Typing.CFG
import Strata.Languages.Core.PathExplorer.OblEnd
import Strata.Languages.Core.PathExplorer.ProcStart
import Strata.Languages.Core.PathExplorer.ProcStartCFG
import Strata.Languages.Core.PathExplorer.BridgeCFG
import Strata.Languages.Core.PathExplorer.OverapproxCFG
import Strata.Languages.Core.PathExplorerOverapproxCorrect
import Strata.Languages.Core.PathExplorerOverapproxCFGCorrect
import Strata.Languages.Core.PathExplorer.OblRun
import Strata.Languages.Core.PathExplorer.OblProc
import Strata.Languages.Core.PathExplorer.FactorySwap
import Strata.Languages.Core.PathExplorer.FactoryOK
import Strata.Languages.Core.PathExplorer.OpsTyped
import Strata.Languages.Core.PathExplorer.PhaseRun
import Strata.Languages.Core.SymExecProps
import Strata.Languages.Core.SymExecReplay
import Strata.Languages.Core.SymExecReplayProps
import Strata.Languages.Core.SymExecTree
import Strata.Languages.Core.SymExecTreeProps
import Strata.Languages.Core.StmtCallFree
import Strata.Languages.Core.InterpreterCallFree

-- Counterexample lifting: per-phase back-links, exact-phase relations,
-- pipeline composition
import Strata.Languages.Core.PipelineVerifySound
import Strata.Languages.Core.DefinitionSlicingProps
import Strata.Languages.Core.Counterexample.ValuationToRunProducerProps
import Strata.Languages.Core.PipelineUnitChainProps
import Strata.Languages.Core.PipelinePhaseUnitsProps
import Strata.Languages.Core.PipelinePhaseNamesProps
import Strata.Languages.Core.PipelineRunRecordsProps
import Strata.Languages.Core.VerifierProps
import Strata.Languages.Core.Counterexample.ValuationToRunDriveA
import Strata.Languages.Core.Counterexample.ValuationToRunDrive
import Strata.Languages.Core.Counterexample.BackLinkExactNondet
import Strata.Languages.Core.Counterexample.BackLinkTargetLinks
import Strata.Languages.Core.Counterexample.RunTargetSound
import Strata.Languages.Core.ObligationIds
import Strata.Languages.Core.WPBackLink
import Strata.Languages.Core.PassiveVCBackLink
import Strata.Languages.Core.PassiveVCCrossLink
import Strata.Languages.Core.PassiveVCCrossLinkProps
import Strata.Languages.Core.VerifierPassiveCFGProps
import Strata.Languages.Core.PipelineRunRecords
import Strata.Languages.Core.Counterexample.BackLinkCallElimProps
import Strata.Languages.Core.Counterexample.BackLinkExactFilterProps
import Strata.Languages.Core.Counterexample.BackLinkExactInsertProps
import Strata.Languages.Core.Counterexample.BackLinkExactNondetProps
import Strata.Languages.Core.Counterexample.BackLinkExactTermCheckProps
import Strata.Languages.Core.Counterexample.BackLinkLoopElimProps
import Strata.Languages.Core.Counterexample.BackLinkTargetLinksProps
import Strata.Languages.Core.ProcedureUnitProps

 -- deletion candidates: nothing imports these modules:

-- noimport:
import Strata.DL.Lambda.Denote.Assumptions
import Strata.DL.Lambda.Denote.CallOfLFuncDenote
import Strata.DL.Lambda.Denote.LExprDenote
import Strata.DL.Lambda.Denote.LExprDenoteCompute
import Strata.DL.Lambda.Denote.LExprDenoteConstrs
import Strata.DL.Lambda.Denote.LExprDenoteConsts
import Strata.DL.Lambda.Denote.LExprDenoteEq
import Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalSubstOpaque
import Strata.DL.Lambda.IntBoolFactoryProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteAscription
import Strata.DL.Lambda.DenoteEval.LExprDenoteBeta
import Strata.DL.Lambda.LExprEvalFully
import Strata.DL.Lambda.LExprEvalCounted
import Strata.DL.Lambda.LExprEvalCountedProps
import Strata.DL.Lambda.LExprEvalFuelProps
import Strata.DL.Lambda.LExprEvalAnnotateProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalSubst
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalCongr
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalCall
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalResolve
import Strata.DL.Lambda.Denote.LExprDenoteProps
import Strata.DL.Lambda.Denote.LExprDenoteSubst
import Strata.DL.Lambda.Denote.LExprDenoteTySubst
import Strata.DL.Lambda.Denote.LExprDenoteSubstOpaque
import Strata.DL.Lambda.Denote.InterpSubstOpaque
import Strata.DL.Lambda.Denote.LExprDenoteTyRename
import Strata.DL.Lambda.Denote.LExprSemanticsConsistent
import Strata.DL.Lambda.LExprTEraseProps
import Strata.DL.Lambda.FactorySigCheck
import Strata.DL.Lambda.LExprTGroundProps
import Strata.DL.Lambda.LExprTProps
import Strata.DL.Lambda.LExprTypeSpec
import Strata.DL.Lambda.LExprTraversal
import Strata.DL.Lambda.LExprTraversalProps
import Strata.DL.Lambda.LTyMatchProps
import Strata.DL.Lambda.NamePrefixesProps
import Strata.DL.Lambda.Reflect
import Strata.DL.Lambda.OperationalSemantics
import Strata.DL.Lambda.OperationalSemanticsProps
import Strata.DL.Lambda.LExprEvalSound
import Strata.DL.Lambda.TypeFactoryWF
import Strata.DL.Lambda.LExprTypeEnvProps
import Strata.DL.Lambda.DatatypeFactoryWFProps
import Strata.DL.Lambda.TypeFactoryElimProps
import Strata.DL.Lambda.TypeFactoryTesterProps
import Strata.DL.Lambda.TypeFactorySubstOpaqueProps
import Strata.DL.Lambda.KnownTypesProps
import Strata.Util.HEqProps
import Strata.Util.HListProps
import Strata.Util.HMapsProps
import Strata.Languages.Core.ProgramWF
import Strata.Languages.Core.StatementWF
import Strata.DL.Lambda.DatatypeWF
import Strata.Languages.Core.TypeSkolem
import Strata.Languages.Core.WrittenTyVarScope
import Strata.Languages.Core.Typing.Spec.ProcedureTypeSpec
import Strata.Languages.Core.ProcedureTypeProps
import Strata.Languages.Core.InitsNotReachableProps
import Strata.Transform.CFGLoopElimProps
import Strata.Transform.CFGLoopElimReplay
import Strata.Languages.Core.CFGSourceReplay
import Strata.Languages.Core.CFGSourceReplayProps
import Strata.Languages.Core.CFGSymExecLink
import Strata.Languages.Core.CFGSymExecLinkProps
import Strata.Languages.Core.CFGLinks
import Strata.Languages.Core.CFGLinksProps
import Strata.Languages.Core.VerifierCFGProps
import Strata.Languages.Core.Typing.Spec.DatatypeTypeSpec
import Strata.Languages.Core.Typing.Spec.ProgramTypeSpec
import Strata.Languages.Core.Typing.Spec.NamesWF
import Strata.Languages.Core.Typing.Spec.TypeSpecShared
import Strata.Languages.Core.Typing.Spec.TypingSpec
import Strata.Languages.Core.Typing.Spec.ConfigTyping
import Strata.Languages.Core.FactoryProps
import Strata.Languages.Core.Typing.Props.CmdTypeProps
import Strata.Languages.Core.Typing.Props.DatatypeTypeProps
import Strata.Languages.Core.Typing.Props.ExprEraseProps
import Strata.Languages.Core.Typing.Props.FactoryBeforeProcedureProps
import Strata.Languages.Core.Typing.Props.FactoryRegistrationProps
import Strata.Languages.Core.Typing.Props.FunctionTypeProps
import Strata.Languages.Core.Typing.Props.NamesWFProps
import Strata.Languages.Core.Typing.Props.ProcSigAgreementProps
import Strata.Languages.Core.Typing.Props.ProcedureTypeProps
import Strata.Languages.Core.Typing.Props.ProgramTypeProps
import Strata.Languages.Core.Typing.Props.SkolemScopeProps
import Strata.Languages.Core.Typing.Props.SkolemizerProps
import Strata.Languages.Core.Typing.Props.SourceExprResolveProps
import Strata.Languages.Core.Typing.Props.StatementEraseProps
import Strata.Languages.Core.Typing.Props.StatementTypeProps
import Strata.Languages.Core.Typing.Props.TypeSkolemProps
import Strata.Languages.Core.Typing.Props.TypingSpecProps
import Strata.Languages.Core.Typing.Props.WrittenTyVarScopeProps
import Strata.Languages.Core.Typing.Preservation.SmallStep
import Strata.Languages.Core.Typing.Preservation.CFGSmallStep
import Strata.Languages.Core.Typing.Preservation.CFGProgress
import Strata.Languages.Core.Typing.Preservation.ProgressForever
import Strata.Languages.Core.Typing.TypeCheckProgress
import Strata.Languages.Core.Typing.Preservation.Progress
import Strata.Languages.Core.Typing.Soundness
import Strata.Transform.TerminationCheckCorrect
import Strata.Util.Random

import Strata.Examples.Embedded
import Strata.Examples.EmbeddedData
import Strata.Languages.Core.InterpreterReplayTactics
import Strata.Languages.Core.Analysis.WPPipelineSoundness.BodyRewrite
import Strata.Languages.Core.Analysis.WPPipelineSoundness.ConstsNoData
import Strata.Languages.Core.Analysis.WPPipelineSoundness.FreshPrefixUnreserved
import Strata.Languages.Core.Analysis.WPPipelineSoundness.InsertLoopInvariantAsserts
import Strata.Languages.Core.Analysis.WPPipelineSoundness.UnreservedGate
import Strata.Languages.Core.Analysis.WPPipelineSoundness.BodyRewriteBase
import Strata.Languages.Core.Analysis.WPPipelineSoundness.FreshPrefixNames
import Strata.Languages.Core.Analysis.WPPipelineSoundness.InsertLoopGate
import Strata.Languages.Core.Analysis.WPPipelineSoundness.InsertLoopInvariantAssertsPhase
import Strata.Languages.Core.Analysis.WPPipelineSoundness.TypeCheckStmtFacts
import Strata.Languages.Core.Analysis.WPPipelineSoundness.InsertLoopPhaseInv
import Strata.Languages.Core.Analysis.WPPipelineSoundness.LoopElimPolyReady

-- noimport: Strata.Util.IOTests (used for tests)
-- noimport: Strata.Util.Tests (used for tests)
-- noimport: Strata.CodeGen.TypeShape (meta module, used by the code generators)
-- noimport: Strata.Java.Gen (meta module, used by laurelJavaGen executable)
-- noimport: Strata.Go.Gen (meta module, used by laurelGoGen executable)
-- noimport: Strata.Go.GoIonRuntime (embedded Go support templates, used by Strata.Go.Gen)
-- noimport: Strata.Languages.Core.Monadic.LeanVCGen.EnvClosure (non-module, for the fingerprint)
