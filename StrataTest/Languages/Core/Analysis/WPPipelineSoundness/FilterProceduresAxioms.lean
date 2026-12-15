/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.Analysis.WPPipelineSoundness.FilterProceduresFirst
import Strata.Languages.Core.Analysis.WPPipelineSoundness.QSortBinSearch
import Strata.Util.ListUtilsProps

/-! ## Axioms of the soundness of the procedure filters -/

/-- info: 'Core.Specification.Analysis.WPPipeline.filterProceduresFirst_forward' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.filterProceduresFirst_forward

/-- info: 'Core.Specification.Analysis.WPPipeline.filterProceduresFirst_routes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.filterProceduresFirst_routes

/-- info: 'Core.Specification.Analysis.WPPipeline.filterCalleesClosed_of_cached' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.filterCalleesClosed_of_cached

/-- info: 'Core.Specification.Analysis.WPPipeline.CheckedToCallFree.filter' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.CheckedToCallFree.filter

/-- info: 'Core.Specification.Analysis.WPPipeline.filter_post_totalized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.filter_post_totalized

/-- info: 'Core.Specification.Analysis.WPPipeline.filterCalleesClosed_of' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.filterCalleesClosed_of

/-- info: 'Core.Specification.Analysis.WPPipeline.filterProceduresSecond_holds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.filterProceduresSecond_holds

/-- info: 'Core.Specification.Analysis.WPPipeline.filterKeepsListed_holds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.filterKeepsListed_holds

/-- info: 'Core.Specification.Analysis.WPPipeline.binSearch_qsort_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.binSearch_qsort_of_mem

/-- info: 'Core.Specification.Analysis.WPPipeline.coreBlock_traceStar_of_callsIn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.coreBlock_traceStar_of_callsIn

/-- info: 'Core.Specification.Analysis.WPPipeline.coreCFG_traceStar_of_callsIn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.coreCFG_traceStar_of_callsIn

/-- info: 'Core.Specification.Analysis.WPPipeline.evalCommandE_mono' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.evalCommandE_mono

/-- info: 'Core.Specification.Analysis.WPPipeline.filter_routes_callFree' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.filter_routes_callFree

/-- info: 'Core.Specification.Analysis.WPPipeline.filter_routes_closed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.filter_routes_closed

/-- info: 'Core.Specification.Analysis.WPPipeline.entrySpecHolds_decls_filter' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.entrySpecHolds_decls_filter

/-- info: 'Core.Specification.Analysis.WPPipeline.Base.filterT' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.Base.filterT

/-- info: 'Core.Specification.Analysis.WPPipeline.ProcModelsExpand.filter' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.ProcModelsExpand.filter

/-- info: 'Core.Specification.Analysis.WPPipeline.filter_runs_trusted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.filter_runs_trusted

/-- info: 'Core.Specification.Analysis.WPPipeline.filter_post_typed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.filter_post_typed

/-- info: 'Core.Specification.Analysis.WPPipeline.mem_of_binSearch_qsort' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.mem_of_binSearch_qsort

/-- info: 'Core.Specification.Analysis.WPPipeline.ProgramConstsNoData.filter' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.ProgramConstsNoData.filter

/-- info: 'Core.Specification.Analysis.WPPipeline.filter_caches_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.filter_caches_eq

/-- info: 'Core.Specification.Analysis.WPPipeline.CGReach.trans' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.CGReach.trans

/-- info: 'Core.Specification.Analysis.WPPipeline.CGReach.edge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.CGReach.edge

/-- info: 'Core.Specification.Analysis.WPPipeline.mem_getCalleesClosure_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.mem_getCalleesClosure_iff

/-- info: 'Core.Specification.Analysis.WPPipeline.buildCallGraph_getCallees_inv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.buildCallGraph_getCallees_inv

/-- info: 'Core.Specification.Analysis.WPPipeline.toProcedureCG_getCallees_inv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.toProcedureCG_getCallees_inv

/-- info: 'Core.Specification.Analysis.WPPipeline.mem_filterCacheCG_getCallees' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.mem_filterCacheCG_getCallees

/-- info: 'Core.Specification.Analysis.WPPipeline.filterCacheCG_contains' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.filterCacheCG_contains

/-- info: 'Core.Specification.Analysis.WPPipeline.filter_callGraphCached' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.filter_callGraphCached

/--
info: 'List.foldr_filter_of_drop' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms List.foldr_filter_of_drop

/--
info: 'List.filter_getElem?_take' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms List.filter_getElem?_take

/--
info: 'List.filter_take_exists' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms List.filter_take_exists

/--
info: 'List.filter_getElem?_take_drop' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms List.filter_getElem?_take_drop

/--
info: 'List.forIn_filter_of_drop' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms List.forIn_filter_of_drop

/--
info: 'List.flatMap_filter_of_drop' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms List.flatMap_filter_of_drop

/-- info: 'Core.Specification.Analysis.WPPipeline.programWellTyped_filter' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.programWellTyped_filter

/-- info: 'Core.Specification.Analysis.WPPipeline.TypedOverState.filter' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.TypedOverState.filter

/-- info: 'Core.Specification.Analysis.WPPipeline.calledProcedureNames_of_noCalls' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Core.Specification.Analysis.WPPipeline.calledProcedureNames_of_noCalls
