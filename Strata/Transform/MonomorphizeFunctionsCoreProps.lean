/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.MonomorphizeFunctionsProps
public import Strata.Languages.Core.Logic.Hoare
public import Strata.Languages.Core.Logic.ContractToHoareTriple
public import Strata.DL.Imperative.BigStep.Sem
import all Strata.Transform.MonomorphizeFunctionsProps
import all Strata.Languages.Core.Statement
import all Strata.DL.Imperative.Stmt
import Strata.Languages.Core.StatementProps
import Strata.DL.Imperative.BigStep.SemProps
import Strata.DL.Imperative.BigStep.Adequacy
import Strata.DL.Imperative.CmdSemanticsProps
import Strata.DL.Imperative.StmtSemanticsProps
import Strata.DL.Imperative.Logic.TraceRelationsProps
import Strata.DL.Imperative.Logic.TraceInterpProps
import Strata.Languages.Core.Logic.TraceInterpUsingDenoteProps
import Strata.Languages.Core.Logic.LangDefProps
import Strata.Languages.Core.Logic.ContractToHoareTripleProps
import all Strata.DL.Lambda.TypeFactory
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.TypeFactorySubstOpaqueProps
import Strata.DL.Lambda.DatatypeFactoryWFProps
import Strata.DL.Lambda.TypeFactoryElimProps
import Strata.DL.Lambda.LExprProps
import Strata.DL.Lambda.ConcreteEvalSubstOpaqueProps
import Strata.DL.Lambda.TypeFactoryProps
import Strata.DL.Lambda.FactoryProps
import Strata.Languages.Core.ProgramProps
import Strata.Languages.Core.Typing.Props.TypingSpecProps
import Strata.Util.ListUtilsProps
public import Strata.Transform.CoreSpecification
import Strata.Languages.Core.InstWellFormedSemanticsEval
import Strata.Languages.Core.ProcedureProps
import Strata.Languages.Core.Logic.HoareEvalAgree
import Strata.DL.Imperative.StmtProps
public import Strata.DL.Lambda.LExprRenameOps
import Strata.Languages.Core.Typing.Soundness.StatementInitTys
import all Strata.Languages.Core.ProcedureTypeProps
import Strata.Languages.Core.NameManglingProps
import Strata.Util.HMapsProps

/-! # `MonomorphizeFunctions` carries contract triples back

The pass renames the operators of every expression of a procedure (`rewriteProcedure`), so a run
of the procedure of its input is a run of the procedure of its output from the same store, in
the model of the output's runtime factory that reads each copy as the function it copies
(`instModel`): every renamed expression has the value its original has.

## The contract triples

The generic facts this rests on live with their definitions: a triple on statements whose
expressions are mapped gives one on the originals, over a factory that reads the mapped expressions
as the original factory reads the originals, and so does a triple on a CFG whose commands and guards
are mapped (`Core.Logic.triple_of_evalAgree`, `Core.Logic.tripleUnstructured_of_evalAgree`, in
`Core/Logic/HoareEvalAgree.lean`); renaming operators keeps the entry gates, at parameters that
declare the names the operators are renamed to (`Core.Logic.blockInitEnvWF_renameOpNodes`,
`Core.Logic.cfgInitEnvWF_renameOpNodes`, in `LangDefProps.lean`); and the evaluators of datatype
functions commute with renaming operators (`Lambda.genBlockFactory_concreteEvalRenamesOps`). For the
pass, the gate parameters declare every name with the copies' prefix as well (`declareCopies`).
Every entry of a procedure of the input, structured or a CFG, then gives an entry of the output's
procedure over the model of instances, with the same store, where the preconditions, the axioms
before the procedure and the postconditions have the values they have in the input
(`pipelinePhase_contractTriple`).
-/

namespace Core.MonomorphizeFunctions

open Lambda Imperative

public section

/-! ## The functions of the input's runtime factory

The functions the state's factory and the declarations before an index contribute are those of
the input's typing context there: they have distinct names (`MonoRunBase.contributed_nodup`),
and every function of the context is named like one of them (`MonoRunBase.ctx_mem_runtime`). -/

section Contributed

variable {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes} {p : Program}
  {F F' : Lambda.Factory CoreLParams} {st : MonoWorklistState} {cx : Nat → LContext CoreLParams}

/-- **The functions the factory and the declarations before `j` contribute have distinct
    names**, all functions of the input context at `j`: each declaration adds functions under
    names its context does not have. -/
private theorem MonoRunBase.contributed_nodup (hR : MonoRunBase C ts p F F' st cx) :
    ∀ j ≤ p.decls.length, ((contributed F (p.decls.take j)).map (·.name.name)).Nodup ∧
      ∀ lf ∈ contributed F (p.decls.take j), lf.name.name ∈ (cx j).functions := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [List.take_zero, contributed, List.flatMap_nil, List.append_nil]
    refine ⟨Lambda.FactoryG.name_nodup F, fun lf hlf => ?_⟩
    rw [hR.ctx0]
    exact Lambda.FactoryG.getElem?_some_implies_mem
      (hR.FC _ _ (Lambda.FactoryG.getElem?_of_mem_toArray F lf (Array.mem_toList_iff.mp hlf)))
  | succ j ih =>
    intro hj
    obtain ⟨hnd, hmem⟩ := ih (by omega)
    have hjl : j < p.decls.length := by omega
    have htake : p.decls.take (j + 1) = p.decls.take j ++ [p.decls[j]] :=
      List.take_succ_eq_append_getElem hjl
    have hstep := hR.step j hjl
    have hgrow := (hR.grows (Nat.le_succ j) hj).ext.functions
    have hold : ∀ n ∈ (cx j).functions, n ∈ (cx (j + 1)).functions := fun n hn => by
      obtain ⟨g0, hg0⟩ := Option.isSome_iff_exists.mp
        ((Lambda.FactoryG.mem_iff_getElem?_isSome _ _).mp hn)
      exact Lambda.FactoryG.getElem?_some_implies_mem (hgrow _ _ hg0)
    have hdin : p.decls[j] ∈ p.decls := List.getElem_mem hjl
    have key : ((declFns p.decls[j]).map (·.name.name)).Nodup ∧
        (∀ lf ∈ declFns p.decls[j], lf.name.name ∉ (cx j).functions) ∧
        ∀ lf ∈ declFns p.decls[j], lf.name.name ∈ (cx (j + 1)).functions := by
      generalize p.decls[j] = d at hstep hdin
      cases d with
      | func f md =>
        cases hstep with
        | func _ _ _ _ _ hfresh _ hext =>
          simp only [declFns, List.map_cons, List.map_nil, List.mem_singleton]
          refine ⟨List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
            fun lf h => h ▸ hfresh, fun lf h => ?_⟩
          subst h
          obtain ⟨g0, hg0, -⟩ := hext.contains_new f.toLFunc List.mem_cons_self
          exact Lambda.FactoryG.getElem?_some_implies_mem hg0
      | recFuncBlock fs md =>
        cases hstep with
        | recFuncBlock _ _ _ _ _ _ _ _ hfresh _ _ hfull _ hext _ _ =>
          subst hfull
          simp only [declFns, List.map_map, List.mem_map]
          refine ⟨?_, ?_, ?_⟩
          · have h := hR.fnNodup
            rw [List.map_flatMap] at h
            have hs := List.sublist_flatten_of_mem (List.mem_map_of_mem
              (f := fun d => (Decl.funcs d).map (·.name.name)) hdin)
            rw [← List.flatMap_def] at hs
            simpa [Decl.funcs, Function.comp_def, LFuncDefined.toLFunc] using h.sublist hs
          · rintro lf ⟨f, hf, rfl⟩
            exact hfresh f hf
          · rintro lf ⟨f, hf, rfl⟩
            obtain ⟨g0, hg0, -⟩ := hext.contains_new f.toLFunc (List.mem_map_of_mem hf)
            exact Lambda.FactoryG.getElem?_some_implies_mem hg0
      | type t md =>
        cases t with
        | data block =>
          cases hstep with
          | type_data _ _ _ _ hadd =>
            obtain ⟨fgen, hfgen, hlist⟩ :=
              LContext.addMutualBlock_functions_toList (T := CoreLParams) hadd
            simp only [declFns, hfgen]
            have hn := Lambda.FactoryG.name_nodup (cx (j + 1)).functions
            rw [hlist, List.map_append, List.nodup_append] at hn
            refine ⟨hn.2.1, fun lf hlf hc => ?_, fun lf hlf => ?_⟩
            · rw [Lambda.FactoryG.mem_iff_mem_names, ← Array.mem_toList_iff, Array.toList_map]
                at hc
              exact hn.2.2 _ hc _ (List.mem_map_of_mem hlf) rfl
            · rw [Lambda.FactoryG.mem_iff_mem_names, ← Array.mem_toList_iff, Array.toList_map,
                hlist]
              exact List.mem_map_of_mem (List.mem_append_right _ hlf)
        | _ => simp [declFns]
      | _ => simp [declFns]
    obtain ⟨hk1, hk2, hk3⟩ := key
    have hc : contributed F (p.decls.take j ++ [p.decls[j]]) =
        contributed F (p.decls.take j) ++ declFns p.decls[j] := by
      simp only [contributed, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]
    rw [htake, hc, List.map_append]
    refine ⟨List.nodup_append.mpr ⟨hnd, hk1, ?_⟩, fun lf hlf => ?_⟩
    · intro a ha b hb hab
      obtain ⟨lf1, hlf1, rfl⟩ := List.mem_map.mp ha
      obtain ⟨lf2, hlf2, rfl⟩ := List.mem_map.mp hb
      exact hk2 lf2 hlf2 (hab ▸ hmem lf1 hlf1)
    · rcases List.mem_append.mp hlf with h | h
      · exact hold _ (hmem lf h)
      · exact hk3 lf h

/-- **Every function of the input context at `j` is named like a function the factory and the
    declarations before `j` contribute**, when the context starts with the factory. -/
private theorem MonoRunBase.ctx_mem_runtime (hR : MonoRunBase C ts p F F' st cx)
    (hSC : C.functions = F) :
    ∀ j ≤ p.decls.length, ∀ n ∈ (cx j).functions,
      n ∈ Core.Specification.Analysis.runtimeFactoryOf F (p.decls.take j) := by
  intro j
  induction j with
  | zero =>
    intro _ n hn
    rw [hR.ctx0, hSC] at hn
    rw [List.take_zero]
    exact hn
  | succ j ih =>
    intro hj n hn
    have hjl : j < p.decls.length := by omega
    rw [List.take_succ_eq_append_getElem hjl, Core.Specification.Analysis.runtimeFactoryOf,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact (hR.step j hjl).functions_mem (fun nm hnm => ih (by omega) nm hnm) n hn

end Contributed

/-- The operators of an application of a function to arguments. -/
private theorem getOps_mkApp (m : ExpressionMetadata) :
    ∀ (f : Expression.Expr) (args : List Expression.Expr),
      (LExpr.mkApp m f args).getOps = f.getOps ++ args.flatMap LExpr.getOps
  | f, [] => by simp [LExpr.mkApp]
  | f, a :: rest => by
    simp only [LExpr.mkApp, getOps_mkApp m (.app m f a) rest, LExpr.getOps,
      List.flatMap_cons, List.append_assoc]

/-- An abstraction of a Boolean constant has no operator. -/
private theorem getOps_absMulti_const (m : ExpressionMetadata) (b : Bool) :
    ∀ tys : List LMonoTy,
      (LExpr.absMulti m tys (.const m (.boolConst b)) : Expression.Expr).getOps = []
  | [] => by simp [LExpr.absMulti]
  | t :: ts => by simpa [LExpr.absMulti] using getOps_absMulti_const m b ts

/-- **The bodies and axioms of the functions a datatype block generates** name only functions
    the block generates and hold no datatype value: only the testers have a body, which applies
    the eliminator to case functions returning Boolean constants. -/
private theorem genBlockFactory_exprs {block : MutualDatatype Unit}
    {fac : Lambda.Factory CoreLParams} (hgen : genBlockFactory (T := CoreLParams) block = .ok fac) :
    ∀ f ∈ fac.toArray, ∀ e ∈ f.body.toList ++ f.axioms,
      (∀ o ∈ e.getOps, o.name ∈ block.generatedFuncNames) ∧
        ∀ c ∈ e.getConsts, c.dataOps = [] := by
  intro f hf e he
  rw [genBlockFactory_axioms hgen f hf, List.append_nil] at he
  rcases mem_genBlockFactory hgen hf with
    helim | ⟨d, -, c, -, rfl⟩ | ⟨d, hd, c, -, rfl⟩ | ⟨d, -, c, -, hcf⟩ | ⟨d, -, c, -, hcf⟩
  · simp only [elimFuncs, List.mem_mapIdx] at helim
    obtain ⟨i, _, rfl⟩ := helim
    simp at he
  · simp [constrFunc] at he
  · simp only [testerFunc, Option.toList_some, List.mem_singleton] at he
    subst he
    rw [testerFuncBody_eq (T := CoreLParams)]
    refine ⟨fun o ho => ?_, fun k hk => ?_⟩
    · rw [getOps_mkApp, List.mem_append] at ho
      rcases ho with ho | ho
      · simp only [LExpr.getOps, List.mem_singleton] at ho
        subst ho
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_map.mpr ⟨d, hd, rfl⟩))))
      simp only [List.flatMap_cons, LExpr.getOps, LocShape.children_identifier, List.attach_nil,
        List.flatMap_nil, List.nil_append, List.mem_flatMap] at ho
      obtain ⟨e, he, hoe⟩ := ho
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp he
      rw [getOps_absMulti_const] at hoe
      cases hoe
    · rw [Lambda.getConsts_mkApp (T := CoreLParams)] at hk
      simp only [LExpr.getConsts, List.flatMap_cons, LocShape.children_identifier, List.attach_nil,
        List.flatMap_nil, List.nil_append, List.mem_flatMap] at hk
      obtain ⟨e, he, hke⟩ := hk
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp he
      rw [Lambda.getConsts_absMulti_const (T := CoreLParams), List.mem_singleton] at hke
      subst hke
      rfl
  all_goals
    simp only [destructorFuncs, unsafeDestructorFuncs, List.mem_mapIdx] at hcf
    obtain ⟨i, _, rfl⟩ := hcf
    simp [mkDestructorFunc] at he

/-! ## What the reading of copies needs of the input

The facts `MonoSrc` asks of the input follow from the input being well typed in a context whose
functions are a well-formed factory of a pipeline state (`MonoRunBase.monoSrc`). -/

section Src

variable {C : LContext CoreLParams} {ts : TypeSpec.TypeScopes} {p : Program}
  {F' : Lambda.Factory CoreLParams} {st : MonoWorklistState} {cx : Nat → LContext CoreLParams}

/-- No function the factory and the declarations contribute has a copy's name: the copies'
    prefix is chosen against all their names. -/
private theorem contributed_notCopy {s : Transform.CoreTransformState} :
    ∀ lf ∈ contributed s.factory p.decls, NotCopyName (copyPrefixOf s p) lf.name.name := by
  intro lf hlf
  rcases List.mem_append.mp hlf with h | h
  · exact notCopyName_of_mem_factory (Array.mem_toList_iff.mp h)
  · obtain ⟨d, hd, hfd⟩ := List.mem_flatMap.mp h
    refine notCopyName_of_mem_avoidNames ?_
    cases d with
    | func f md =>
      simp only [declFns, List.mem_singleton] at hfd
      subst hfd
      exact mem_avoidNames_of_func hd
    | recFuncBlock fs md =>
      simp only [declFns, List.mem_map] at hfd
      obtain ⟨f, hf, rfl⟩ := hfd
      exact mem_avoidNames_of_block hd hf
    | type t md =>
      cases t with
      | data b =>
        simp only [declFns] at hfd
        split at hfd
        · rename_i fs hgen
          exact mem_avoidNames_of_data hd (genBlockFactory_names hgen ▸ List.mem_map_of_mem hfd)
        · cases hfd
      | _ => simp [declFns] at hfd
    | _ => simp [declFns] at hfd

/-- **The pass keeps the name of a constructor of an input context**: no polymorphic function
    of the program or of the factory has it, since the factory has no constructor. -/
private theorem MonoRunBase.monoRen_ctor {F : Lambda.Factory CoreLParams}
    (hR : MonoRunBase C ts p F F' st cx) (hnc : ∀ f ∈ F.toArray, f.isConstr = Bool.false)
    {j : Nat} (hj : j ≤ p.decls.length) {n : String} {f0 : LFunc CoreLParams}
    (hf0 : (cx j).functions[n]? = some f0) (hc : f0.isConstr = true) (ty : Option LMonoTy) :
    monoRen (collectPolymorphicFuncDecls p F) F ⟨n, ()⟩ ty = ⟨n, ()⟩ := by
  unfold monoRen
  cases hl : (collectPolymorphicFuncDecls p F).lookup F n with
  | none => rfl
  | some r =>
    obtain ⟨fdef, src⟩ := r
    exfalso
    rcases lookup_spec hl with ⟨-, lf, hlf, -, -⟩ | ⟨i, -, hname, hta, d, hd, hmem⟩
    · have h0 : (cx 0).functions[n]? = some lf := by rw [hR.ctx0]; exact hR.FC _ _ hlf
      have h1 := (hR.grows (Nat.zero_le j) hj).ext.functions _ _ h0
      rw [hf0] at h1
      cases h1
      rw [hnc f0 (Lambda.FactoryG.getElem?_is_some_implies_mem hlf)] at hc
      cases hc
    · exact hR.not_polyName_of_constr hj hf0 hc ⟨i, d, hd, fdef, hmem, hta, hname⟩

/-- **The datatype values of an expression of a declaration name constructors the pass keeps**
    and whose names are no copy's. -/
private theorem MonoRunBase.dataOps_kept {s : Transform.CoreTransformState}
    (hR : MonoRunBase C ts p s.factory F' st cx) (hSC : C.functions = s.factory)
    (hnc : ∀ f ∈ s.factory.toArray, f.isConstr = Bool.false) {j : Nat} {d : Decl}
    (hd : p.decls[j]? = some d) {e : Expression.Expr}
    (he : e ∈ Statements.allExprs d.statements ++ d.ownExprs) :
    ∀ c ∈ e.getConsts, ∀ q ∈ c.dataOps, NotCopyName (copyPrefixOf s p) q.1 ∧
      dataRen (T := CoreLParams) (monoRen (collectPolymorphicFuncDecls p s.factory) s.factory)
        q.1 q.2 = q.1 := by
  intro c hc q hq
  have hj : j ≤ p.decls.length := Nat.le_of_lt (List.getElem?_eq_some_iff.mp hd).1
  obtain ⟨C0, hct, hsub⟩ := hR.exprCtors hd he
  obtain ⟨as, s0, hg0⟩ := LConst.isGroundConstr_of_mem_dataOps c (hct c hc) q hq
  obtain ⟨f0, hf0, hcon, -⟩ := Lambda.FactoryG.exists_of_isGroundConstr (hsub _ _ _ hg0)
  refine ⟨?_, ?_⟩
  · have hm := hR.ctx_mem_runtime hSC j hj q.1 (Lambda.FactoryG.getElem?_some_implies_mem hf0)
    obtain ⟨g0, hg⟩ := Option.isSome_iff_exists.mp
      ((Lambda.FactoryG.mem_iff_getElem?_isSome _ _).mp hm)
    have hname := Lambda.FactoryG.getElem?_name hg
    have hgc := mem_contributed_of_runtimeFactoryOf (Lambda.FactoryG.getElem?_is_some_implies_mem hg)
    rw [← hname]
    exact contributed_notCopy g0 ((contributed_take_sublist _ _ j).subset hgc)
  · simp only [dataRen]
    exact congrArg Identifier.name (hR.monoRen_ctor hnc hj hf0 hcon _)

/-- **What the reading of copies needs of the input holds of a well-typed input** in a context
    whose functions are a well-formed factory of a pipeline state. -/
private theorem MonoRunBase.monoSrc {s : Transform.CoreTransformState}
    (hR : MonoRunBase C ts p s.factory F' st cx) (hSC : C.functions = s.factory)
    (hF : Core.Specification.StateFactoryWF s.factory) :
    MonoSrc s p (monoRen (collectPolymorphicFuncDecls p s.factory) s.factory) where
  names := contributed_notCopy
  opsKept lf hlf e he := by
    rcases List.mem_append.mp hlf with hb | hdl
    · have hlfF := Array.mem_toList_iff.mp hb
      have hex : e ∈ lf.toFunc.exprs := by
        unfold Strata.DL.Util.Func.exprs
        exact List.mem_append_left _ (List.mem_append_left _ he)
      have hcl := hF.exprsClosed lf.name.name lf (Lambda.FactoryG.getElem?_of_mem_toArray _ lf hlfF)
        e hex
      refine ⟨fun o ho => ?_, fun c hc q hq => ?_⟩
      · obtain ⟨g0, hg⟩ := Option.isSome_iff_exists.mp
          ((Lambda.FactoryG.mem_iff_getElem?_isSome _ _).mp (hcl.1 o ho))
        rw [← Lambda.FactoryG.getElem?_name hg]
        exact notCopyName_of_mem_factory (Lambda.FactoryG.getElem?_is_some_implies_mem hg)
      · simp [LConst.dataOps_eq_nil c (hF.noDataLits lf hlfF e he c hc)] at hq
    · obtain ⟨d, hd, hfd⟩ := List.mem_flatMap.mp hdl
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hd
      have hown : ∀ f : Function, f ∈ d.funcs → lf = f.toLFunc →
          e ∈ Statements.allExprs d.statements ++ d.ownExprs := by
        intro f hf hlfe
        subst hlfe
        refine List.mem_append_right _ ?_
        have hex : e ∈ f.exprs := by
          unfold Strata.DL.Util.Func.exprs
          exact List.mem_append_left _ (List.mem_append_left _ he)
        cases d with
        | func f' md =>
          simp only [Decl.funcs, List.mem_singleton] at hf
          subst hf
          exact hex
        | recFuncBlock fs md =>
          simp only [Decl.ownExprs]
          exact List.mem_flatMap.mpr ⟨f, hf, hex⟩
        | _ => simp [Decl.funcs] at hf
      have hprog : ∀ f : Function, f ∈ d.funcs → lf = f.toLFunc →
          OpsKept (copyPrefixOf s p) (monoRen (collectPolymorphicFuncDecls p s.factory) s.factory)
            e := by
        intro f hf hlfe
        have he2 := hown f hf hlfe
        exact ⟨fun o ho => notCopyName_of_mem_avoidNames (mem_avoidNames_of_op hd he2 ho),
          hR.dataOps_kept hSC hF.notConstr hj he2⟩
      cases d with
      | func f md =>
        simp only [declFns, List.mem_singleton] at hfd
        exact hprog f (by simp [Decl.funcs]) hfd
      | recFuncBlock fs md =>
        simp only [declFns, List.mem_map] at hfd
        obtain ⟨f, hf, rfl⟩ := hfd
        exact hprog f hf rfl
      | type t md =>
        cases t with
        | data b =>
          simp only [declFns] at hfd
          split at hfd
          · rename_i fs hgen
            obtain ⟨hops, hdat⟩ := genBlockFactory_exprs hgen lf (Array.mem_toList_iff.mp hfd) e he
            refine ⟨fun o ho => notCopyName_of_mem_avoidNames
              (mem_avoidNames_of_data hd (hops o ho)), fun c hc q hq => ?_⟩
            simp [hdat c hc] at hq
          · cases hfd
        | _ => simp [declFns] at hfd
      | _ => simp [declFns] at hfd
  typed := by
    refine ⟨fun f hf => ⟨hF.bodiesTyped f hf, hF.axiomsTyped f hf⟩, fun f hf => ?_⟩
    obtain ⟨d, hd, hfd⟩ := List.mem_flatMap.mp hf
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hd
    have hfg : f ∈ d.funcs := by cases d <;> simp_all [progFns, Decl.funcs]
    obtain ⟨Cg, hwt, -⟩ := hR.fnWT hj hfg
    exact ⟨fun b hb => (hwt.bodyTyped b hb).1, fun a ha => (hwt.axiomsTyped a ha).1⟩
  noConstr := by
    refine ⟨hF.notConstr, fun f hf => ?_⟩
    obtain ⟨d, hd, hfd⟩ := List.mem_flatMap.mp hf
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hd
    have hfg : f ∈ d.funcs := by cases d <;> simp_all [progFns, Decl.funcs]
    obtain ⟨Cg, hwt, -⟩ := hR.fnWT hj hfg
    exact hwt.notConstr

/-- **The evaluators of the input's runtime factory commute with demangling** on values whose
    datatype values name operators that demangle to themselves: those of the state's factory and
    of the program's datatypes commute with every renaming keeping the names of their factory,
    and the program's functions have no evaluator. -/
private theorem evalsCommute {s : Transform.CoreTransformState}
    (hF : Core.Specification.StateFactoryWF s.factory) (k : Nat) :
    ConcreteEvalsCommuteDemangle (copyPrefixOf s p)
      (Core.Specification.Analysis.runtimeFactoryOf s.factory (p.decls.take k)) := by
  intro o ho c hc md opTy args res hdata h
  have hmem := mem_contributed_of_runtimeFactoryOf (Lambda.FactoryG.getElem_mem_toArray _ o ho)
  generalize (Core.Specification.Analysis.runtimeFactoryOf s.factory (p.decls.take k))[o]'ho = f
    at hmem hc
  let keep : String → Prop := fun n => demangleName (copyPrefixOf s p) n = n
  have hg : ∀ (o : CoreIdent) ty, keep o.name →
      demangleRen (T := CoreLParams) (copyPrefixOf s p) o ty = o := by
    intro o ty ho
    obtain ⟨n, m⟩ := o
    simp only [keep] at ho
    simp only [demangleRen, ho]
  rcases List.mem_append.mp hmem with hb | hdl
  · exact hF.concreteEvalRenamesOps f (Array.mem_toList_iff.mp hb) keep
      (fun c hc => demangleName_of_not_prefix (notCopyName_of_mem_factory hc)) c hc _ hg md opTy
      args res hdata h
  · obtain ⟨d, hd, hfd⟩ := List.mem_flatMap.mp hdl
    have hd' := List.mem_of_mem_take hd
    cases d with
    | func fn md' =>
      simp only [declFns, List.mem_singleton] at hfd
      subst hfd
      cases hc
    | recFuncBlock fs md' =>
      simp only [declFns, List.mem_map] at hfd
      obtain ⟨fn, -, rfl⟩ := hfd
      cases hc
    | type t md' =>
      cases t with
      | data b =>
        simp only [declFns] at hfd
        split at hfd
        · rename_i fs hgen
          exact Lambda.genBlockFactory_concreteEvalRenamesOps hgen
            (fun n hn => demangleName_of_not_prefix
              (notCopyName_of_mem_avoidNames (mem_avoidNames_of_data hd' hn)))
            f (Array.mem_toList_iff.mp hfd) c hc _ hg md opTy args res hdata h
        · cases hfd
      | _ => simp [declFns] at hfd
    | _ => simp [declFns] at hfd

end Src

/-! ## The procedure of the output -/

section OutProc

variable {p : Program} {g : CoreIdent → Option LMonoTy → CoreIdent}
  {m : Std.HashMap (Nat × String) (Array (FuncSpecialization × Function))}
  {tidx : Std.HashMap String Nat} {slots : Std.HashMap Nat (Array PlacedCopy)}

/-- A procedure the output's declarations before index `k` declare is a procedure of the input's
    declarations before `k`, with its operators renamed and so its header kept. -/
private theorem proc_of_take {k : Nat} {q' : Procedure} {md : Imperative.MetaData Expression}
    (h : Decl.proc q' md ∈ ((p.decls.map (topDecl g)).zipIdx.take k).flatMap
      (updDecl g m tidx slots)) :
    ∃ q0, Decl.proc q0 md ∈ p.decls.take k ∧ q'.header = q0.header := by
  obtain ⟨⟨dT, j⟩, hx, hdx⟩ := List.mem_flatMap.mp h
  obtain ⟨hj, hdT⟩ := List.mem_take_zipIdx hx
  simp only [List.getElem?_map, Option.map_eq_some_iff] at hdT
  obtain ⟨d0, hd0, rfl⟩ := hdT
  simp only [updDecl, List.mem_append] at hdx
  rcases hdx with hdx | hdx
  · cases d0 with
    | proc q0 md0 =>
      simp only [topDecl, ownDecl, List.mem_singleton, Decl.proc.injEq] at hdx
      obtain ⟨rfl, rfl⟩ := hdx
      exact ⟨q0, List.mem_take_of_getElem? hj hd0, rfl⟩
    | func f md0 =>
      simp only [topDecl, ownDecl] at hdx
      split at hdx <;> simp at hdx
    | recFuncBlock fs md0 =>
      simp only [topDecl, ownDecl] at hdx
      split at hdx <;> simp at hdx
    | _ => simp [topDecl, ownDecl] at hdx
  · simp only [placedCopies, List.mem_map] at hdx
    obtain ⟨x, -, hx⟩ := hdx
    cases x <;> simp [placedDecl] at hx

/-- **The output's declarations around the procedure**: those before it are what the pass writes
    for the input's declarations before it, then the procedure with its operators renamed. -/
private theorem out_split {pre post : List Decl} {q : Procedure}
    {md : Imperative.MetaData Expression}
    (hd : p.decls = pre ++ .proc q md :: post) :
    (p.decls.map (topDecl g)).zipIdx.flatMap (updDecl g m tidx slots) =
      ((p.decls.map (topDecl g)).zipIdx.take pre.length).flatMap (updDecl g m tidx slots) ++
        .proc (q.mapAllExprs (·.renameOpNodes g)) md ::
          (placedCopies g slots pre.length ++
            ((p.decls.map (topDecl g)).zipIdx.drop (pre.length + 1)).flatMap
              (updDecl g m tidx slots)) := by
  have hk : (p.decls.map (topDecl g)).zipIdx[pre.length]? =
      some (.proc (q.mapAllExprs (·.renameOpNodes g)) md, pre.length) := by
    rw [List.getElem?_zipIdx, List.getElem?_map, hd, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self]
    simp [topDecl]
  have hlt := (List.getElem?_eq_some_iff.mp hk).1
  have he := (List.getElem?_eq_some_iff.mp hk).2
  have hsplit : (p.decls.map (topDecl g)).zipIdx =
      (p.decls.map (topDecl g)).zipIdx.take pre.length ++
        (p.decls.map (topDecl g)).zipIdx[pre.length] ::
          (p.decls.map (topDecl g)).zipIdx.drop (pre.length + 1) := by
    rw [← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  conv =>
    lhs
    rw [hsplit]
  rw [he, List.flatMap_append, List.flatMap_cons]
  simp [updDecl, ownDecl]

/-- **The output's procedure named `f`** is the input's with its operators renamed, and the
    output's declarations before it are what the pass writes for the input's declarations before
    it. -/
private theorem out_findProc {p' : Program} {f : String} {q : Procedure}
    (hout : p'.decls = (p.decls.map (topDecl g)).zipIdx.flatMap (updDecl g m tidx slots))
    (hf : p.findProcByString? f = some q) :
    p.declsBeforeProcedure f = p.decls.take (p.declsBeforeProcedure f).length ∧
    p'.declsBeforeProcedure f = ((p.decls.map (topDecl g)).zipIdx.take
      (p.declsBeforeProcedure f).length).flatMap (updDecl g m tidx slots) ∧
    p'.findProcByString? f = some (q.mapAllExprs (·.renameOpNodes g)) := by
  obtain ⟨md, post, hd, hn⟩ := Program.findProcByString?_decomp hf
  have htake : p.decls.take (p.declsBeforeProcedure f).length = p.declsBeforeProcedure f := by
    rw [hd]
    simp
  have hfn : (q.mapAllExprs (·.renameOpNodes g)).header.name.name = f := by
    show q.header.name.name = f
    rw [hn]
  -- No procedure before is named `f`.
  have hfirst : ∀ q' md', Decl.proc q' md' ∈ ((p.decls.map (topDecl g)).zipIdx.take
      (p.declsBeforeProcedure f).length).flatMap (updDecl g m tidx slots) →
      q'.header.name.name ≠ (q.mapAllExprs (·.renameOpNodes g)).header.name.name := by
    intro q' md' hq'
    obtain ⟨q0, hq0, hhd⟩ := proc_of_take hq'
    rw [htake] at hq0
    rw [hhd, hfn]
    have hall := List.all_eq_true.mp (List.all_takeWhile (l := p.decls)
      (p := fun d => match d with
        | .proc proc _ => proc.header.name.name != f
        | _ => true)) _ hq0
    simpa using hall
  have hp' := hout.trans (out_split (g := g) (m := m) (tidx := tidx) (slots := slots) hd)
  have h1 := Program.declsBeforeProcedure_eq hp' hfirst
  have h2 := Program.findProcByString?_of_decomp hp' hfirst
  rw [hfn] at h1 h2
  exact ⟨htake.symm, h1, h2⟩

/-- A declaration the output writes for the input's declarations before `k` is one of them with
    its operators renamed, or a function or a recursive block. -/
private theorem mem_take_updDecl {k : Nat} {d' : Decl}
    (h : d' ∈ ((p.decls.map (topDecl g)).zipIdx.take k).flatMap (updDecl g m tidx slots)) :
    (∃ d ∈ p.decls.take k, d' = topDecl g d) ∨ (∃ fn md, d' = .func fn md) ∨
      (∃ fs md, d' = .recFuncBlock fs md) := by
  obtain ⟨⟨dT, j⟩, hx, hdx⟩ := List.mem_flatMap.mp h
  obtain ⟨hj, hdT⟩ := List.mem_take_zipIdx hx
  simp only [List.getElem?_map, Option.map_eq_some_iff] at hdT
  obtain ⟨d0, hd0, rfl⟩ := hdT
  simp only [updDecl, List.mem_append] at hdx
  rcases hdx with hdx | hdx
  · cases d0 with
    | func fn md0 =>
      simp only [topDecl, ownDecl] at hdx
      split at hdx
      · simp only [List.mem_singleton] at hdx; exact .inr (.inl ⟨_, _, hdx⟩)
      · simp at hdx
    | recFuncBlock fs md0 =>
      simp only [topDecl, ownDecl] at hdx
      split at hdx
      · simp at hdx
      · simp only [List.mem_singleton] at hdx; exact .inr (.inr ⟨_, _, hdx⟩)
    | _ =>
      simp only [topDecl, ownDecl, List.mem_singleton] at hdx
      exact .inl ⟨_, List.mem_take_of_getElem? hj hd0, hdx⟩
  · simp only [placedCopies, List.mem_map] at hdx
    obtain ⟨x, -, rfl⟩ := hdx
    cases x with
    | func fn md0 => exact .inr (.inl ⟨_, _, rfl⟩)
    | block fns md0 => exact .inr (.inr ⟨_, _, rfl⟩)

end OutProc

/-! ## The phase carries contract triples back -/

section Contract

open Core.NameMangling Core.Specification.Analysis
open Core.Logic (EvalAgree triple_of_evalAgree tripleUnstructured_of_evalAgree
  contractPre_of_evalAgree contractPost_of_evalAgree blockInitEnvWF_renameOpNodes
  cfgInitEnvWF_renameOpNodes)

/-- **The gate parameters of the output**: `params` declaring every name that starts with
    `monoPrefix` as well, so the copies the output calls are declared functions. -/
@[expose] def declareCopies (params : Core.Logic.InitEnvWFParams) : Core.Logic.InitEnvWFParams :=
  { params with declaredFuncs := fun n =>
      params.declaredFuncs n || monoPrefix.toList.isPrefixOf n.name.toList }

/-- A name the pass renames an operator to is declared at `declareCopies params` when the
    operator is declared at `params`. -/
private theorem declareCopies_monoRen {p : Program} {F : Lambda.Factory CoreLParams}
    {params : Core.Logic.InitEnvWFParams} {o : CoreIdent} {ty : Option LMonoTy}
    (h : params.declaredFuncs o = true) :
    (declareCopies params).declaredFuncs (monoRen (collectPolymorphicFuncDecls p F) F o ty) =
      true := by
  have hself : (declareCopies params).declaredFuncs o = true := by simp [declareCopies, h]
  unfold monoRen
  split
  · split
    · rename_i ts _
      simp only [declareCopies, Bool.or_eq_true]
      by_cases he : ts.givenTypes.isEmpty
      · left
        have : mangledName (collectPolymorphicFuncDecls p F).copyPrefix o.name ts.givenTypes =
            o.name := by simp [mangledName, copyName, he]
        rw [this, ← coreIdent_eta]
        exact h
      · right
        rw [List.isPrefixOf_iff_prefix]
        refine (monoPrefix_prefix_choosePrefix (avoidNames p F)).trans ?_
        simp only [mangledName, copyName, he, Bool.false_eq_true, ↓reduceIte,
          collectPolymorphicFuncDecls, String.toList_append, List.append_assoc]
        exact List.prefix_append _ _
    · exact hself
  · exact hself

/-- Renaming operators keeps the contract clauses' types. -/
private theorem contractChecksTyped_of_renameOpNodes {g : CoreIdent → Option LMonoTy → CoreIdent}
    {proc : Procedure}
    (h : Core.Logic.Hoare.Procedure.contractChecksTyped (proc.mapAllExprs (·.renameOpNodes g))) :
    Core.Logic.Hoare.Procedure.contractChecksTyped proc := by
  obtain ⟨h1, h2⟩ := h
  have hm : ∀ (l : List (CoreLabel × Procedure.Check)) x, x ∈ l →
      ((x.1, { x.2 with expr := x.2.expr.renameOpNodes g }) : CoreLabel × Procedure.Check) ∈
        l.map fun (lc : CoreLabel × Procedure.Check) =>
          (lc.1, { lc.2 with expr := lc.2.expr.renameOpNodes g }) :=
    fun _ _ hx => List.mem_map_of_mem hx
  refine ⟨List.all_eq_true.mpr fun x hx => ?_, List.all_eq_true.mpr fun x hx => ?_⟩
  · have := List.all_eq_true.mp h1 _ (hm _ x hx)
    simp only [decide_eq_true_eq] at this ⊢
    rwa [LExpr.typeCheck_renameOpNodes] at this
  · have := List.all_eq_true.mp h2 _ (hm _ x hx)
    simp only [decide_eq_true_eq] at this ⊢
    rwa [LExpr.typeCheck_renameOpNodes] at this

/-- **The pipeline phase carries contract triples back**: on a program without calls or
    polymorphic procedures or lemmas, well typed with no variable in scope in a context whose
    functions are a well-formed factory of a pipeline state, the contract of the procedure named
    `f` of the output, over the factory the run leaves, at `declareCopies params`, gives that of
    `f` in the input, over the factory it starts from, at `params`, whether its body is
    structured or a CFG. -/
theorem pipelinePhase_contractTriple {C : LContext CoreLParams} {p out : Program}
    {s s' : Transform.CoreTransformState} {changed : Bool} {params : Core.Logic.InitEnvWFParams}
    {f : String}
    (hF : Core.Specification.StateFactoryWF s.factory)
    (hcore' : ∀ (nm : String) (fn : Lambda.LFunc CoreLParams), Core.Factory[nm]? = some fn →
      s'.factory[nm]? = some fn)
    (hSC : C.functions = s.factory) (hKT : KnownTypesExtends Core.KnownTypes C.knownTypes)
    (hnc : ProgramFact.noCalls.holds p) (hpp : ProgramFact.noPolymorphicProcedures.holds p)
    (hpl : ProgramFact.noPolymorphicLemmas.holds p)
    (hwt : TypeSpec.ProgramWellTyped C [] p)
    (h : (monomorphizeFunctionsPipelinePhase.transform p).run s = (.ok (changed, out), s'))
    (ht : Core.Logic.Hoare.Procedure.contractTriple out (declareCopies params) f s'.factory) :
    Core.Logic.Hoare.Procedure.contractTriple p params f s.factory := by
  obtain ⟨st, cx, Cend, hR, -, -, hout, -⟩ :=
    pipelinePhase_runBase hF.holdsCore hF.exprsClosed hSC hKT hnc hpp hpl
      Strata.Util.HMaps.find?_nil hwt h
  have hg : RenOK (copyPrefixOf s p) (monoRen (collectPolymorphicFuncDecls p s.factory)
      s.factory) := monoRen_ok _ _
  obtain ⟨q', hq', hall'⟩ := ht
  -- The input declares a procedure named `f`.
  obtain ⟨proc₀, hfp⟩ : ∃ proc₀, p.findProcByString? f = some proc₀ := by
    obtain ⟨md', post', hd', hn'⟩ := Program.findProcByString?_decomp hq'
    have hmem : Decl.proc q' md' ∈ out.decls := by rw [hd']; simp
    rw [hout, ← List.take_length (l := (p.decls.map _).zipIdx)] at hmem
    rcases mem_take_updDecl hmem with ⟨d, hd, hdq⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩
    · cases d with
      | proc q0 md0 =>
        simp only [topDecl, Decl.proc.injEq] at hdq
        obtain ⟨rfl, -⟩ := hdq
        obtain ⟨q1, hq1⟩ := Program.exists_findProcByString?_of_mem (List.mem_of_mem_take hd)
        have : q0.header.name.name = f := congrArg Identifier.name hn'
        rw [this] at hq1
        exact ⟨q1, hq1⟩
      | _ => simp [topDecl] at hdq
    · cases hc
    · cases hc
  obtain ⟨htk, hbef', hfp'⟩ := out_findProc hout hfp
  rw [hfp'] at hq'
  cases hq'
  obtain ⟨md₀, post₀, hdecomp, -⟩ := Program.findProcByString?_decomp hfp
  have hmem₀ : Decl.proc proc₀ md₀ ∈ p.decls := by rw [hdecomp]; simp
  have hta : proc₀.header.typeArgs = [] := hR.monoProc _ _ hmem₀
  refine ⟨proc₀, hfp, fun tys proc hi => ?_⟩
  obtain ⟨rfl, rfl⟩ := (Procedure.instantiateTypes_of_typeArgs_nil hta).mp hi
  obtain ⟨htyped', htr'⟩ := hall' [] _
    ((Procedure.instantiateTypes_of_typeArgs_nil (proc := proc.mapAllExprs _) hta).mpr ⟨rfl, rfl⟩)
  refine ⟨contractChecksTyped_of_renameOpNodes htyped', ?_⟩
  -- The expressions of the input keep their operators.
  have hQd : ∀ d ∈ p.decls, ∀ e ∈ Statements.allExprs d.statements ++ d.ownExprs,
      OpsKept (copyPrefixOf s p) (monoRen (collectPolymorphicFuncDecls p s.factory) s.factory)
        e := by
    intro d hd e he
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hd
    exact ⟨fun o ho => notCopyName_of_mem_avoidNames (mem_avoidNames_of_op hd he ho),
      hR.dataOps_kept hSC hF.notConstr hj he⟩
  have hQpre : ∀ lc ∈ proc.spec.preconditions.toList,
      OpsKept (copyPrefixOf s p) (monoRen (collectPolymorphicFuncDecls p s.factory) s.factory)
        lc.2.expr := by
    intro lc hlc
    refine hQd _ hmem₀ _ (List.mem_append_right _ ?_)
    simp only [Decl.ownExprs, List.mem_append, List.mem_map]
    exact .inl (.inl ⟨lc.2, by rw [ListMap.values_eq_map_snd]; exact List.mem_map_of_mem hlc, rfl⟩)
  have hQpost : ∀ lc ∈ proc.spec.postconditions.toList,
      OpsKept (copyPrefixOf s p) (monoRen (collectPolymorphicFuncDecls p s.factory) s.factory)
        lc.2.expr := by
    intro lc hlc
    refine hQd _ hmem₀ _ (List.mem_append_right _ ?_)
    simp only [Decl.ownExprs, List.mem_append, List.mem_map]
    exact .inl (.inr ⟨lc.2, by rw [ListMap.values_eq_map_snd]; exact List.mem_map_of_mem hlc, rfl⟩)
  -- The factories the procedure is read over.
  generalize hk : (p.declsBeforeProcedure f).length = k at htk hbef'
  have hkle : k ≤ p.decls.length := by
    rw [← hk, hdecomp]; simp
  have hFin : p.factoryBeforeProcedure f s.factory = runtimeFactoryOf s.factory (p.decls.take k) :=
    (factoryBeforeProcedure_eq_runtimeFactoryOf p f s.factory).trans (by rw [← htk])
  obtain ⟨D', hD'⟩ : ∃ D', D' = ((p.decls.map (topDecl (monoRen (collectPolymorphicFuncDecls p
      s.factory) s.factory))).zipIdx.take k).flatMap (updDecl (monoRen
        (collectPolymorphicFuncDecls p s.factory) s.factory) (specsByFnOf st.specializedFnsInProg)
          (typeDeclIdx p) (copiesBySlotOf p (specsByFnOf st.specializedFnsInProg))) := ⟨_, rfl⟩
  have hFout : out.factoryBeforeProcedure f s'.factory = runtimeFactoryOf s'.factory D' :=
    (factoryBeforeProcedure_eq_runtimeFactoryOf out f s'.factory).trans (by rw [hbef', hD'])
  have hBN := Program.factoryBeforeProcedure_getElem?_of_base out f
    (hcore' _ _ Core.coreFactory_boolNot)
  rw [hFout] at hBN htr'
  rw [hFin]
  have hdist := (hR.contributed_nodup k hkle).1
  have hsrc : ∀ f', f' ∈ (runtimeFactoryOf s'.factory D').toArray →
      ∃ lf ∈ contributed s.factory (p.decls.take k), FnInstance (copyPrefixOf s p) lf f' ∧
        ((f'.isConstr = true → f' = lf) ∧ (lf.isConstr = true → f' = lf)) := by
    intro f' h
    have hc := mem_contributed_of_runtimeFactoryOf h
    rw [hR.newFactory, hD'] at hc
    exact newFn_source (hR.monoSrc hSC hF) hg hR.inv k hc
  have hrel : ∀ n (hn : n ∈ runtimeFactoryOf s'.factory D'),
      ∃ o, ∃ ho : o ∈ runtimeFactoryOf s.factory (p.decls.take k),
        FnInstance (copyPrefixOf s p) ((runtimeFactoryOf s.factory (p.decls.take k))[o]'ho)
          (_[n]'hn) := by
    intro n hn
    obtain ⟨lf, hlf, hinst, -, -⟩ := hsrc _ (Lambda.FactoryG.getElem_mem_toArray _ n hn)
    have hget := getElem?_runtimeFactoryOf_of_contributed hdist hlf
    exact ⟨lf.name.name, Lambda.FactoryG.getElem?_some_implies_mem hget, by
      rw [Lambda.FactoryG.getElem?_some_getElem hget]; exact hinst⟩
  have hconstr : ∀ f' ∈ (runtimeFactoryOf s'.factory D').toArray, f'.isConstr = true →
      f' ∈ (runtimeFactoryOf s.factory (p.decls.take k)).toArray ∧
        demangleName (copyPrefixOf s p) f'.name.name = f'.name.name := by
    intro f' hf' hc
    obtain ⟨lf, hlf, -, heq, -⟩ := hsrc f' hf'
    rw [heq hc]
    exact ⟨Lambda.FactoryG.getElem?_is_some_implies_mem
        (getElem?_runtimeFactoryOf_of_contributed hdist hlf),
      demangleName_of_not_prefix ((hR.monoSrc hSC hF).names lf
        ((contributed_take_sublist _ _ k).subset hlf))⟩
  have hcover := runtime_constr_cover (k := k) (hR.monoSrc hSC hF) hD' hdist hsrc
  have hnat := evalsCommute (p := p) hF k
  -- The model of instances reads the renamed expressions as the input's model reads them.
  have hA : ∀ (M : Lambda.Interp (runtimeFactoryOf s.factory (p.decls.take k))) tv,
      EvalAgree ⟨runtimeFactoryOf s.factory (p.decls.take k), M, tv⟩
        (instModel ⟨runtimeFactoryOf s.factory (p.decls.take k), M, tv⟩ hrel hnat hconstr hcover)
        (·.renameOpNodes (monoRen (collectPolymorphicFuncDecls p s.factory) s.factory))
        (OpsKept (copyPrefixOf s p) (monoRen (collectPolymorphicFuncDecls p s.factory)
          s.factory)) := fun M tv =>
    ⟨rfl, fun _ he σ => eval_instModel hg _ σ he, coreEvaluator_WellFormedSemanticEvalVar _⟩
  -- The axioms before the procedure hold in the output.
  have hax' : ∀ (M : Lambda.Interp (runtimeFactoryOf s.factory (p.decls.take k))) tv σ,
      Core.Specification.AxiomsBeforeProcedureDecl f p
        ⟨σ, ⟨runtimeFactoryOf s.factory (p.decls.take k), M, tv⟩⟩ →
      Core.Specification.AxiomsBeforeProcedureDecl f out
        ⟨σ, instModel ⟨runtimeFactoryOf s.factory (p.decls.take k), M, tv⟩ hrel hnat hconstr
          hcover⟩ := by
    intro M tv σ hax
    have hA := hA M tv
    refine Core.Specification.AxiomsBeforeProcedureDecl.of_mem (fun a md hm => ?_)
      (fun n es md hm => ?_)
    · rw [hbef'] at hm
      rcases mem_take_updDecl hm with ⟨d, hd, hdq⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩
      · cases d with
        | ax a0 md0 =>
          simp only [topDecl, Decl.ax.injEq] at hdq
          obtain ⟨rfl, rfl⟩ := hdq
          have h0 := hax.eval_of_mem (by rw [htk]; exact hd)
          exact (hA.eval _ (hQd _ (List.mem_of_mem_take hd) _ (by simp [Decl.ownExprs])) σ).trans
            (h0.trans (by rw [hA.ttVal]))
        | _ => simp [topDecl] at hdq
      · cases hc
      · cases hc
    · rw [hbef'] at hm
      rcases mem_take_updDecl hm with ⟨d, hd, hdq⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩
      · cases d with
        | distinct n0 es0 md0 =>
          simp only [topDecl, Decl.distinct.injEq] at hdq
          obtain ⟨rfl, rfl, rfl⟩ := hdq
          have h0 := hax.pairwise_of_mem (by rw [htk]; exact hd)
          refine List.pairwise_map.mpr (h0.imp_of_mem fun ha hb hne => ?_)
          have hq : ∀ e ∈ es0, OpsKept (copyPrefixOf s p)
              (monoRen (collectPolymorphicFuncDecls p s.factory) s.factory) e :=
            fun e he => hQd _ (List.mem_of_mem_take hd) _
              (List.mem_append_right _ (by simpa [Decl.ownExprs] using he))
          change Expression.eval _ σ _ ≠ Expression.eval _ σ _
          rw [hA.eval _ (hq _ ha), hA.eval _ (hq _ hb)]
          exact hne
        | _ => simp [topDecl] at hdq
      · cases hc
      · cases hc
  -- The output's gate declares Core's built-ins and the functions of its runtime factory.
  have hfd : (∀ n, Core.isNameInFactory n = Bool.true → params.declaredFuncs ⟨n, ()⟩ = Bool.true) →
      ∀ n, Core.isNameInFactory n = Bool.true →
        (declareCopies params).declaredFuncs ⟨n, ()⟩ = Bool.true := fun h n hn => by
    simp [declareCopies, h n hn]
  have hrf : (∀ fn : Expression.Ident,
      fn.name ∈ runtimeFactoryOf s.factory (p.decls.take k) → params.declaredFuncs fn = Bool.true) →
      ∀ fn : Expression.Ident, fn.name ∈ runtimeFactoryOf s'.factory D' →
        (declareCopies params).declaredFuncs fn = Bool.true := by
    intro h fn hfn
    obtain ⟨g0, hg0⟩ := Option.isSome_iff_exists.mp
      ((Lambda.FactoryG.mem_iff_getElem?_isSome _ _).mp hfn)
    have hname := Lambda.FactoryG.getElem?_name hg0
    obtain ⟨lf, hlf, ⟨S, r', hdm, -⟩, -⟩ :=
      hsrc g0 (Lambda.FactoryG.getElem?_is_some_implies_mem hg0)
    simp only [declareCopies, Bool.or_eq_true]
    by_cases hm : monoPrefix.toList <+: g0.name.name.toList
    · right
      rw [List.isPrefixOf_iff_prefix, ← hname]
      exact hm
    · left
      have hnc' : NotCopyName (copyPrefixOf s p) g0.name.name :=
        notCopyName_of_not_monoPrefix (N := avoidNames p s.factory) hm
      rw [demangleName_of_not_prefix hnc'] at hdm
      have hlfin : lf.name.name ∈ runtimeFactoryOf s.factory (p.decls.take k) :=
        Lambda.FactoryG.getElem?_some_implies_mem
          (getElem?_runtimeFactoryOf_of_contributed hdist hlf)
      have h1 := h ⟨lf.name.name, ()⟩ hlfin
      rw [coreIdent_eta fn, ← hname, hdm]
      exact h1
  -- The body.
  rcases hbody : proc.body with ⟨bss, opq⟩ | ⟨G, opq⟩ | _
  · -- A structured body.
    have hbody' : (proc.mapAllExprs (·.renameOpNodes (monoRen (collectPolymorphicFuncDecls p
        s.factory) s.factory))).body = .structured (Statements.mapExprs (·.renameOpNodes
          (monoRen (collectPolymorphicFuncDecls p s.factory) s.factory)) bss) opq := by
      simp [Procedure.mapAllExprs, Procedure.mapExprs, hbody]
    rw [hbody'] at htr'
    dsimp only at htr' ⊢
    have hQb : ∀ e ∈ Statements.collectExprs [Imperative.Stmt.block "" bss #[]],
        OpsKept (copyPrefixOf s p) (monoRen (collectPolymorphicFuncDecls p s.factory) s.factory)
          e := by
      intro e he
      refine hQd _ hmem₀ e (List.mem_append_left _ ?_)
      simpa [Decl.statements, Imperative.Body.statements, hbody, Statements.allExprs] using he
    have hmap : Statements.mapExprs (·.renameOpNodes (monoRen (collectPolymorphicFuncDecls p
        s.factory) s.factory)) [Imperative.Stmt.block "" bss #[]] =
          [Imperative.Stmt.block "" (Statements.mapExprs (·.renameOpNodes (monoRen
            (collectPolymorphicFuncDecls p s.factory) s.factory)) bss) #[]] := by
      simp only [Statements.mapExprs, List.map_cons, List.map_nil]
      exact congrArg (· :: []) (Statement.mapExprs_block _ _ _)
    rw [← hmap] at htr'
    refine triple_of_evalAgree (hnc := ?_) (hentry := ?_) (ht := htr')
    · have h0 := (hR.body _ _ hmem₀).1 bss opq hbody
      simpa [Statements.noCalls, Block.allSubstmts_cons, Stmt.allSubstmts_block,
        Block.allSubstmts, Statement.isNotCall] using h0
    rintro ⟨σ, ⟨F0, M, tv⟩⟩ ⟨hpre, hax⟩ hgate
    have hF0 : F0 = runtimeFactoryOf s.factory (p.decls.take k) := hpre.2.1
    subst hF0
    exact ⟨_, _, hA M tv, hQb, rfl, rfl,
      ⟨contractPre_of_evalAgree (hA M tv) rfl hQpre hpre, hax' M tv σ hax⟩,
      blockInitEnvWF_renameOpNodes hgate rfl rfl (coreEvaluator_WellFormedSemanticEval _ hBN)
        rfl rfl (fun o ty h => declareCopies_monoRen h) (hfd hgate.factoryDeclared)
        (hrf hgate.runtimeFactoryDeclared),
      fun σ' h => contractPost_of_evalAgree (hA M tv) rfl rfl hQpost h⟩
  · -- A CFG body.
    have hbody' : (proc.mapAllExprs (·.renameOpNodes (monoRen (collectPolymorphicFuncDecls p
        s.factory) s.factory))).body = .cfg (Core.DetCFG.mapCmdsGuards G
          (Command.mapExpr (·.renameOpNodes (monoRen (collectPolymorphicFuncDecls p s.factory)
            s.factory))) (·.renameOpNodes (monoRen (collectPolymorphicFuncDecls p s.factory)
              s.factory))) opq := by
      simp [Procedure.mapAllExprs, Procedure.mapExprs, hbody]
    rw [hbody'] at htr'
    dsimp only at htr' ⊢
    have hQG : Core.Logic.DetCFG.ExprsSatisfy (OpsKept (copyPrefixOf s p)
        (monoRen (collectPolymorphicFuncDecls p s.factory) s.factory)) G := by
      intro lb hlb
      refine ⟨fun c hc => ?_, fun e lt lf md htr => ?_⟩
      · obtain ⟨c', rfl⟩ := (hR.body _ _ hmem₀).2 G opq hbody lb hlb _ hc
        refine ⟨c', rfl, fun e he => hQd _ hmem₀ e (List.mem_append_left _ ?_)⟩
        simp only [Decl.statements, Imperative.Body.statements, hbody, Statements.allExprs]
        exact mem_collectExprs_cfgCmds.mpr ⟨lb, hlb, _, hc, he⟩
      · refine hQd _ hmem₀ e (List.mem_append_right _ ?_)
        simp only [Decl.ownExprs, hbody, List.mem_append, List.mem_flatMap]
        exact .inr ⟨lb, hlb, .inr (by rw [htr]; exact List.mem_singleton_self _)⟩
    refine tripleUnstructured_of_evalAgree
      (Post := fun ρE ρ' => Core.Logic.Hoare.Procedure.contractPost
        (runtimeFactoryOf s.factory (p.decls.take k)) proc
          { store := projectStore ρE.store ρ'.store, factory := ρ'.factory })
      (Post' := fun ρE ρ' => Core.Logic.Hoare.Procedure.contractPost
        (runtimeFactoryOf s'.factory D') (proc.mapAllExprs (·.renameOpNodes
          (monoRen (collectPolymorphicFuncDecls p s.factory) s.factory)))
          { store := projectStore ρE.store ρ'.store, factory := ρ'.factory }) ?_ htr'
    rintro ⟨σ, ⟨F0, M, tv⟩⟩ ⟨hpre, hax⟩ hgate
    have hF0 : F0 = runtimeFactoryOf s.factory (p.decls.take k) := hpre.2.1
    subst hF0
    exact ⟨_, _, hA M tv, hQG, rfl, rfl,
      ⟨contractPre_of_evalAgree (hA M tv) rfl hQpre hpre, hax' M tv σ hax⟩,
      cfgInitEnvWF_renameOpNodes hgate rfl rfl (coreEvaluator_WellFormedSemanticEval _ hBN) rfl
        (hfd hgate.factoryDeclared) (hrf hgate.runtimeFactoryDeclared),
      fun σ' h => contractPost_of_evalAgree (hA M tv) rfl rfl hQpost h⟩
  · -- An abstract body is trusted.
    trivial

end Contract

end -- public section

end Core.MonomorphizeFunctions
