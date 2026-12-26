/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalize
public import Strata.Languages.Core.Typing.Props.TypingSpecRenameProps
import all Strata.DL.Imperative.Cmd
import all Strata.Languages.Core.Typing.Spec.TypeSpecShared
import all Strata.Languages.Core.Typing.Spec.TypingSpec
import all Strata.DL.Lambda.LExprTypeEnv
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Imperative.Stmt
import all Strata.Languages.Core.Statement
import all Strata.Languages.Core.Procedure
import all Strata.Languages.Core.Program
import all Strata.Transform.SeqTotalize
import Strata.Languages.Core.StatementProps
import Strata.DL.Imperative.StmtProps
import Strata.Languages.Core.ProcedureProps
import Strata.Util.ListMapProps
import Strata.DL.Lambda.LExprCtorsInProps
import Strata.DL.Lambda.LTyWFCheckSound
import Strata.DL.Lambda.TypeFactoryProps
import Strata.Languages.Core.FactoryProps
import all Strata.Languages.Core.AggregateTypesFactory
import all Strata.Languages.Core.Factory

/-! # `seqTotalize` keeps programs well typed

`seqTotalize` renames each checked sequence operation to its total twin, which has the same
signature, in the program and in the state's functions that are not built-ins. A program well
typed (`TypeSpec.ProgramWellTyped`) over the state's factory stays well typed over the totalized
factory (`programWellTyped_tot`), when its procedures have no call and no control-flow graph body
and the factory holds Core's checked sequence operations and their twins.

The typing of statements, procedures and functions carries over along any expression map that
carries the typing of expressions over and adds no free variable and no annotation type variable
(`TypeSpec.ExprMapTyped`, `StatementsWellTyped.exprMap`, `ProcWellTyped.exprMap`,
`FuncWellTyped.exprMap`). So does the typing of programs, along a map that does so from each
context to that context with functions of the same signatures (`SigCtx`,
`programWellTyped_exprMap`). `totalize` is one when the context holds Core's checked sequence
operations and their twins (`TotCtx`, `exprMapTyped_tot`).

Key definitions: `TypeSpec.ExprMapTyped`, `SigCtx`, `TotCtx`.
Key theorems: `TypeSpec.StatementsWellTyped.exprMap`, `TypeSpec.ProcWellTyped.exprMap`,
`TypeSpec.FuncWellTyped.exprMap`, `programWellTyped_exprMap`, `ExprWellTyped.tot`,
`programWellTyped_tot`, `seqTotalize_typedOverState`. -/

public section

namespace Core.TypeSpec

open Lambda Imperative

/-! ## Typing along an expression map -/

/-- **`f` carries typing from `C` to `D`**: an expression typed in `C` is sent to one typed in
    `D` at the same type, among whose free-variable occurrences and annotation type variables
    are only those of the expression, and `D` has the known types and datatypes of `C`. -/
structure ExprMapTyped (f : Expression.Expr → Expression.Expr) (C D : LContext CoreLParams) :
    Prop where
  typed : ∀ ts e mty, ExprWellTyped C ts e mty → ExprWellTyped D ts (f e) mty
  vars : ∀ e, HasFvars.getFvars (P := Expression) (f e) ⊆ HasFvars.getFvars e
  annotTyVars : ∀ e, annotTyVars (f e) ⊆ annotTyVars e
  knownTypes : D.knownTypes = C.knownTypes
  datatypes : D.datatypes = C.datatypes
  /-- A free variable is sent to itself. -/
  fvar : ∀ md x ty, f (.read md x ty) = .read md x ty

/-- **A typed command stays typed with its expressions mapped**, along a map that carries
    typing. -/
theorem CmdWellTyped.exprMap {f : Expression.Expr → Expression.Expr}
    {C D : LContext CoreLParams} {P' : Program} {ts ts' : TypeScopes} {c : Cmd Expression}
    (hf : ExprMapTyped f C D) (h : CmdWellTyped C ts c ts') :
    CmdExtWellTyped D P' ts (Command.mapExpr f (.cmd c)) ts' := by
  cases h with
  | init_det x xty e mty md _ hfd hnfv hxty hwk hexpr heq =>
    exact .cmd _ _ _ (.init_det _ x _ _ mty md _ hfd (fun hx => hnfv (hf.vars _ hx)) hxty
      (by unfold LContext.WellKindedTy; rw [hf.knownTypes]; exact hwk)
      (hf.typed _ _ _ hexpr) heq)
  | init_nondet x xty mty md _ hfd hxty hwk heq =>
    exact .cmd _ _ _ (.init_nondet _ x _ mty md _ hfd hxty
      (by unfold LContext.WellKindedTy; rw [hf.knownTypes]; exact hwk) heq)
  | set_det x mty e md _ hfd hexpr heq =>
    exact .cmd _ _ _ (.set_det _ x mty _ md _ hfd (hf.typed _ _ _ hexpr) heq)
  | set_nondet x mty md _ hfd heq => exact .cmd _ _ _ (.set_nondet _ x mty md _ hfd heq)
  | assert l e md _ hexpr heq => exact .cmd _ _ _ (.assert _ l _ md _ (hf.typed _ _ _ hexpr) heq)
  | check l e md _ hexpr heq => exact .cmd _ _ _ (.check _ l _ md _ (hf.typed _ _ _ hexpr) heq)
  | assume l e md _ hexpr heq => exact .cmd _ _ _ (.assume _ l _ md _ (hf.typed _ _ _ hexpr) heq)
  | cover l e md _ hexpr heq => exact .cmd _ _ _ (.cover _ l _ md _ (hf.typed _ _ _ hexpr) heq)

mutual

/-- **A statement without calls stays typed with its expressions mapped**
    (`Statement.mapExprs`), along a map that carries typing. -/
theorem StatementWellTyped.exprMap {f : Expression.Expr → Expression.Expr}
    {P P' : Program} {C D : LContext CoreLParams} {ts ts' : TypeScopes} {L : List String}
    {s : Statement} (hf : ExprMapTyped f C D) (hnc : Statement.noCalls s = true)
    (h : StatementWellTyped P C ts L s ts') :
    StatementWellTyped P' D ts L (Statement.mapExprs f s) ts' :=
  match h with
  | .cmd _ _ _ c _ hc => by
    obtain ⟨c', rfl⟩ := exists_baseCmd_of_noCalls hnc
    cases hc with
    | cmd _ _ hc' =>
      simp only [Statement.mapExprs, Stmt.mapExpr]
      exact .cmd _ _ _ _ _ (hc'.exprMap hf)
  | .block _ _ _ _ label body md _ hl hb heq => by
    have hb' := StatementsWellTyped.exprMap (P' := P') hf (noCalls_block hnc) hb
    simp only [Statement.mapExprs, Stmt.mapExpr]
    rw [← Statements.mapExprs_eq_block]
    exact .block _ _ _ _ _ _ _ _ hl hb' heq
  | .ite_det _ _ _ _ _ cond thenb elseb md _ hc ht he heq => by
    obtain ⟨hnt, hne⟩ := noCalls_ite hnc
    have ht' := StatementsWellTyped.exprMap (P' := P') hf hnt ht
    have he' := StatementsWellTyped.exprMap (P' := P') hf hne he
    simp only [Statement.mapExprs, Stmt.mapExpr]
    rw [← Statements.mapExprs_eq_block, ← Statements.mapExprs_eq_block]
    exact .ite_det _ _ _ _ _ _ _ _ _ _ (hf.typed _ _ _ hc) ht' he' heq
  | .ite_nondet _ _ _ _ _ thenb elseb md _ ht he heq => by
    obtain ⟨hnt, hne⟩ := noCalls_ite hnc
    have ht' := StatementsWellTyped.exprMap (P' := P') hf hnt ht
    have he' := StatementsWellTyped.exprMap (P' := P') hf hne he
    simp only [Statement.mapExprs, Stmt.mapExpr]
    rw [← Statements.mapExprs_eq_block, ← Statements.mapExprs_eq_block]
    exact .ite_nondet _ _ _ _ _ _ _ _ _ ht' he' heq
  | .loop _ _ _ _ guard measure invariants body md _ hg hm hi hb heq => by
    have hb' := StatementsWellTyped.exprMap (P' := P') hf (noCalls_loop hnc) hb
    have hm' : ∀ m, measure.map f = some m → ExprWellTyped D ts m .int := by
      intro m hm'
      obtain ⟨m0, hm0, rfl⟩ := Option.map_eq_some_iff.mp hm'
      exact hf.typed _ _ _ (hm m0 hm0)
    have hi' : ∀ p ∈ invariants.map (fun (l, e) => (l, f e)), ExprWellTyped D ts p.2 .bool := by
      intro p hp
      obtain ⟨⟨l, e⟩, hpe, rfl⟩ := List.mem_map.mp hp
      exact hf.typed _ _ _ (hi (l, e) hpe)
    rw [Statements.mapExprs_eq_block] at hb'
    cases guard with
    | det e =>
      simp only [Statement.mapExprs, Stmt.mapExpr]
      refine .loop _ _ _ _ _ _ _ _ _ _ (fun g' hg' => ?_) hm' hi' hb' heq
      cases hg'
      exact hf.typed _ _ _ (hg e rfl)
    | nondet =>
      simp only [Statement.mapExprs, Stmt.mapExpr]
      exact .loop _ _ _ _ _ _ _ _ _ _ (fun _ h => by cases h) hm' hi' hb' heq
  | .exit _ _ _ label md _ hl heq => by
    simp only [Statement.mapExprs, Stmt.mapExpr]
    exact .exit _ _ _ _ _ _ hl heq

/-- **A statement list without calls stays typed with its expressions mapped**
    (`StatementWellTyped.exprMap`). -/
theorem StatementsWellTyped.exprMap {f : Expression.Expr → Expression.Expr}
    {P P' : Program} {C D : LContext CoreLParams} {ts ts' : TypeScopes} {L : List String}
    {ss : List Statement} (hf : ExprMapTyped f C D) (hnc : Statements.noCalls ss = true)
    (h : StatementsWellTyped P C ts L ss ts') :
    StatementsWellTyped P' D ts L (Statements.mapExprs f ss) ts' :=
  match h with
  | .nil _ _ _ _ heq => .nil _ _ _ _ heq
  | .cons _ _ _ _ _ s rest hs hr => by
    obtain ⟨hn1, hn2⟩ := noCalls_cons hnc
    exact .cons _ _ _ _ _ _ _ (StatementWellTyped.exprMap hf hn1 hs)
      (StatementsWellTyped.exprMap hf hn2 hr)

end

/-- Mapping the expressions of a statement list keeps the variables it modifies and defines. -/
theorem vars_mapExprs (f : Expression.Expr → Expression.Expr) (ss : List Statement) :
    Block.modifiedVars (Statements.mapExprs f ss) = Block.modifiedVars ss ∧
      ∀ b, Block.definedVars (Statements.mapExprs f ss) b = Block.definedVars ss b := by
  have hc : Command.mapExpr f = mapCmdWith f id := funext (Command.mapExpr_eq_mapCmdWith _)
  rw [Statements.mapExprs_eq_block, hc]
  exact ⟨Block.modifiedVars_mapExpr_mapCmdWith _ _ ss, Block.definedVars_mapExpr_mapCmdWith _ _ ss⟩

section CollectSubset

variable {β : Type} {fe : Expression.Expr → List β} {ft : LMonoTy → List β}
  {E : Expression.Expr → Expression.Expr}

/-- Mapping the expressions of a command by `E` collects only what the command collects, when
    `fe` collects from `E e` only what it collects from `e`. -/
private theorem cmdCollect_mapExpr_subset (hE : ∀ e, fe (E e) ⊆ fe e) (c : Command) :
    cmdCollect fe ft (Command.mapExpr E c) ⊆ cmdCollect fe ft c := by
  cases c with
  | cmd cc =>
    cases cc with
    | init _ ty e _ =>
      cases e <;> simp [Command.mapExpr, cmdCollect, CmdExt.initTypes, Cmd.initTypes,
        Statement.cmdTyArgs, Statement.cmdExprs, Cmd.readExprs, ExprOrNondet.toList, hE]
    | set _ e _ =>
      cases e <;> simp [Command.mapExpr, cmdCollect, CmdExt.initTypes, Cmd.initTypes,
        Statement.cmdTyArgs, Statement.cmdExprs, Cmd.readExprs, ExprOrNondet.toList, hE]
    | _ =>
      simp [Command.mapExpr, cmdCollect, CmdExt.initTypes, Cmd.initTypes, Statement.cmdTyArgs,
        Statement.cmdExprs, Cmd.readExprs, hE]
  | call _ tyArgs args _ =>
    have hargs : (CallArg.getInputExprs (args.map (CallArg.mapInput E))).flatMap fe ⊆
        (CallArg.getInputExprs args).flatMap fe := by
      induction args with
      | nil => exact List.Subset.refl _
      | cons a rest ih =>
        cases a with
        | inArg e =>
          simp only [List.map_cons, CallArg.mapInput, CallArg.getInputExprs_cons_inArg,
            List.flatMap_cons]
          exact List.append_subset_append (hE e) ih
        | inoutArg id =>
          simp only [List.map_cons, CallArg.mapInput, CallArg.getInputExprs_cons_inoutArg,
            List.flatMap_cons]
          exact List.append_subset_append (List.Subset.refl _) ih
        | outArg id =>
          simpa only [List.map_cons, CallArg.mapInput, CallArg.getInputExprs_cons_outArg] using ih
    simp only [Command.mapExpr, cmdCollect, CmdExt.initTypes, Statement.cmdTyArgs,
      Statement.cmdExprs]
    exact List.append_subset_append (List.Subset.refl _) hargs

/-- Mapping the expressions of a statement list by `E` collects only what the list collects
    (`cmdCollect_mapExpr_subset`). -/
private theorem stmtsCollect_mapExprs_subset (hE : ∀ e, fe (E e) ⊆ fe e) (ss : List Statement) :
    stmtsCollect fe ft (Statements.mapExprs E ss) ⊆ stmtsCollect fe ft ss := by
  have hg : ∀ {γ : Type} (l : List γ) (g : γ → Expression.Expr),
      l.flatMap (fun x => fe (E (g x))) ⊆ l.flatMap (fun x => fe (g x)) := fun l g v hv => by
    simp only [List.mem_flatMap] at hv ⊢
    obtain ⟨a, ha, hv⟩ := hv; exact ⟨a, ha, hE _ hv⟩
  rw [Statements.mapExprs_eq_block]
  induction ss using Block.mapExpr.induct
    (motive1 := fun s => stmtCollect fe ft (Stmt.mapExpr E (Command.mapExpr E) s) ⊆
      stmtCollect fe ft s) <;>
    simp only [Stmt.mapExpr, Block.mapExpr, stmtCollect, stmtsCollect, stmtOwnCollect,
      ExprOrNondet.toList, Statement.loopExprs, List.flatMap_map, Option.toList_map,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
      List.map_map, Function.comp_def, List.append_assoc] at * <;>
    repeat
      first
      | exact cmdCollect_mapExpr_subset hE _
      | assumption
      | exact List.Subset.refl _
      | exact hE _
      | exact hg _ id
      | exact hg _ _
      | apply List.append_subset_append

/-- Mapping the expressions of a procedure by `E` (`Procedure.mapExprs`) collects only what the
    procedure collects (`stmtsCollect_mapExprs_subset`). -/
theorem procCollect_mapExprs_subset (hE : ∀ e, fe (E e) ⊆ fe e) (proc : Procedure) :
    procCollect fe ft (proc.mapExprs E) ⊆ procCollect fe ft proc := by
  have hchk : ∀ cs : ListMap CoreLabel Procedure.Check,
      (ListMap.values (List.map (fun p => (p.1,
        (⟨E p.2.expr, p.2.attr, p.2.md⟩ : Procedure.Check))) cs)).flatMap
          (fun chk => fe chk.expr) ⊆ cs.values.flatMap fun chk => fe chk.expr := by
    intro cs v hv
    rw [ListMap.values_map_snd cs fun c => (⟨E c.expr, c.attr, c.md⟩ : Procedure.Check)] at hv
    simp only [List.flatMap_map, List.mem_flatMap] at hv ⊢
    obtain ⟨a, ha, hv⟩ := hv; exact ⟨a, ha, hE _ hv⟩
  unfold procCollect Procedure.mapExprs
  refine List.append_subset_append (List.append_subset_append (hchk _) (hchk _)) ?_
  cases proc.body with
  | structured ss o => exact stmtsCollect_mapExprs_subset hE ss
  | cfg c o => exact List.Subset.refl _
  | abstract => exact List.Subset.refl _

end CollectSubset

/-- **A procedure without calls and without a control-flow graph body stays typed with its
    expressions mapped** (`Procedure.mapExprs`), along a map that carries typing. -/
theorem ProcWellTyped.exprMap {f : Expression.Expr → Expression.Expr}
    {P P' : Program} {C D : LContext CoreLParams} {ts : TypeScopes} {proc : Procedure}
    (hf : ExprMapTyped f C D)
    (hncs : ∀ ss o, proc.body = .structured ss o → Statements.noCalls ss = true)
    (hncg : ∀ G o, proc.body ≠ .cfg G o) (h : ProcWellTyped P C ts proc) :
    ProcWellTyped P' D ts (proc.mapExprs f) := by
  have hvals : ∀ cs : ListMap CoreLabel Procedure.Check,
      ListMap.values (List.map (fun p => (p.1,
        (⟨f p.2.expr, p.2.attr, p.2.md⟩ : Procedure.Check))) cs) =
      cs.values.map fun c => (⟨f c.expr, c.attr, c.md⟩ : Procedure.Check) :=
    fun cs => ListMap.values_map_snd cs
      (fun c => (⟨f c.expr, c.attr, c.md⟩ : Procedure.Check))
  refine ⟨h.inputsNodup, h.outputsNodup, h.oldNamesFresh, h.inoutTypesEqual, h.typeArgsNodup,
    h.noUndeclaredVars, fun v hv => ?_, fun ty hty => ?_, fun v hv => ?_, fun c hc => ?_,
    fun c hc => ?_, ?_⟩
  · exact h.annotTyVarsBound v (procCollect_mapExprs_subset hf.annotTyVars _ hv)
  · unfold LContext.WellKindedTy; rw [hf.knownTypes]; exact h.signatureWellKinded ty hty
  · have hm := h.modRights v
    simp only [Procedure.mapExprs] at hv ⊢
    cases hb : proc.body with
    | structured ss o =>
      rw [hb] at hv hm
      obtain ⟨h1, h2⟩ := vars_mapExprs f ss
      simp only [HasVarsImp.modifiedVars, HasVarsImp.definedVars] at hv hm ⊢
      rw [h2]
      exact hm (by rw [← h1]; exact hv)
    | cfg G o => exact absurd hb (hncg G o)
    | abstract => rw [hb] at hv; simp [HasVarsImp.modifiedVars] at hv
  · simp only [Procedure.mapExprs, hvals, List.mem_map] at hc
    obtain ⟨c0, hc0, rfl⟩ := hc
    exact hf.typed _ _ _ (h.preconditionsTyped c0 hc0)
  · simp only [Procedure.mapExprs, hvals, List.mem_map] at hc
    obtain ⟨c0, hc0, rfl⟩ := hc
    exact hf.typed _ _ _ (h.postconditionsTyped c0 hc0)
  · have hbt := h.bodyTyped
    simp only [Procedure.mapExprs]
    cases hb : proc.body with
    | structured ss o =>
      rw [hb] at hbt
      cases hbt with
      | structured _ _ _ hss => exact .structured _ _ _ (hss.exprMap hf (hncs ss o hb))
    | cfg G o => exact absurd hb (hncg G o)
    | abstract => exact .abstract

/-- A name bound in the scope of a signature is a name of the signature. -/
private theorem find?_of_formalsScope {sig : @LMonoTySignature Unit} {x : CoreIdent} {t : LTy}
    (h : (formalsScope sig).find? x = some t) : ∃ ty, sig.find? x = some ty := by
  cases hf : sig.find? x with
  | some ty => exact ⟨ty, rfl⟩
  | none =>
    have hk : x ∉ (sig.map (fun q => (q.1, LTy.forAll [] q.2))).map Prod.fst := by
      intro hx
      obtain ⟨p, hp, hpx⟩ := List.mem_map.1 hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      rw [ListMap.find?_eq_lookup, List.lookup_eq_none_iff] at hf
      exact absurd hpx.symm (by simpa using hf q hq)
    rw [Strata.Util.HMap.find?_ofList_of_not_mem hk] at h
    cases h

/-- **A function stays typed with its expressions mapped**, along a map that carries typing, in
    the empty variable scopes. -/
theorem FuncWellTyped.exprMap {f : Expression.Expr → Expression.Expr}
    {C D : LContext CoreLParams} {func : Function} (hf : ExprMapTyped f C D)
    (h : FuncWellTyped C [] func) :
    FuncWellTyped D [] { func with
      body := func.body.map f
      axioms := func.axioms.map f
      preconditions := func.preconditions.map (fun pc => { pc with expr := f pc.expr })
      measure := func.measure.map f } where
  inputsNodup := h.inputsNodup
  typeArgsNodup := h.typeArgsNodup
  noUndeclaredVars := h.noUndeclaredVars
  typeArgsInSignature := h.typeArgsInSignature
  signatureWellKinded ty hty := by
    unfold LContext.WellKindedTy; rw [hf.knownTypes]; exact h.signatureWellKinded ty hty
  bodyTyped b hb := by
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
    exact hf.typed _ _ _ (h.bodyTyped b0 hb0)
  measureOnlyRecursive hr := by simp only [h.measureOnlyRecursive hr, Option.map_none]
  measureTyped m hm := by
    obtain ⟨m0, hm0, rfl⟩ := Option.map_eq_some_iff.mp hm
    have hmt := h.measureTyped m0 hm0
    by_cases hv : ∃ md x ty, m0 = .read md x ty
    · obtain ⟨md, x, ty, rfl⟩ := hv
      have hx := hf.fvar md x ty
      rw [hx]
      obtain ⟨ty', hfind, hor⟩ := hmt
      refine ⟨ty', hfind, ?_⟩
      rcases hor with hint | ⟨n, args, hty, hdt, he⟩
      · exact .inl (hx ▸ hf.typed _ _ _ hint)
      · exact .inr ⟨n, args, hty, by rw [hf.datatypes]; exact hdt, hx ▸ hf.typed _ _ _ he⟩
    · have hint : ExprWellTyped C (funcScopes [] func) m0 .int := by
        cases m0 <;> first | exact hmt | exact absurd ⟨_, _, _, rfl⟩ hv
      have ht := hf.typed _ _ _ hint
      generalize f m0 = m' at ht ⊢
      cases m' with
      | read md x ty =>
        obtain ⟨hty, hk, hagree⟩ := ht
        cases hty
        have hx := hagree.fvarsDeclared x .int (by simp )
        rw [funcScopes, Strata.Util.HMaps.find?_push, Strata.Util.HMaps.find?_nil,
          Option.or_none] at hx
        obtain ⟨ty', hty'⟩ := find?_of_formalsScope hx
        exact ⟨ty', hty', .inl ⟨.read (by intro c hc; simp [LocShape.children_identifier] at hc), hk, hagree⟩⟩
      | _ => exact ht
  preconditionsTyped p hp := by
    obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp
    exact hf.typed _ _ _ (h.preconditionsTyped p0 hp0)
  axiomsTyped ax hax := by
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp hax
    exact hf.typed _ _ _ (h.axiomsTyped a0 ha0)
  annotsScoped e he v hv := by
    simp only [Strata.DL.Util.Func.exprs, List.mem_append, List.mem_map] at he
    rcases he with ((hb | ⟨a, ha, rfl⟩) | ⟨p, ⟨p0, hp0, rfl⟩, rfl⟩) | hm
    · cases hfb : func.body with
      | none => simp [hfb] at hb
      | some b0 =>
        simp only [hfb, Option.map_some, Option.toList_some, List.mem_singleton] at hb
        subst hb
        replace hv := hf.annotTyVars _ hv
        exact h.annotsScoped b0 (by simp [Strata.DL.Util.Func.exprs, hfb]) v hv
    · replace hv := hf.annotTyVars _ hv
      exact h.annotsScoped a (by simp [Strata.DL.Util.Func.exprs, ha]) v hv
    · replace hv := hf.annotTyVars _ hv
      exact h.annotsScoped p0.expr (by
        simp only [Strata.DL.Util.Func.exprs, List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨p0, hp0, rfl⟩)) v hv
    · cases hfm : func.measure with
      | none => simp [hfm] at hm
      | some m0 =>
        simp only [hfm, Option.map_some, Option.toList_some, List.mem_singleton] at hm
        subst hm
        replace hv := hf.annotTyVars _ hv
        exact h.annotsScoped m0 (by simp [Strata.DL.Util.Func.exprs, hfm]) v hv
  notConstr := h.notConstr

end Core.TypeSpec

namespace Core.SeqTotalize

open Lambda Imperative Core.TypeSpec

/-! ## Expressions -/

/-- The operator `tot` renames `o` to: its total twin, if it is a checked sequence operation. -/
@[expose] def twinId (o : CoreLParams.Identifier) : CoreLParams.Identifier :=
  match twin? o.name with
  | some t => ⟨t, ()⟩
  | none => o

/-- `tot` renames an operator node to `twinId`. -/
theorem tot_op_twinId (m : ExpressionMetadata) (o : CoreLParams.Identifier) (ty : Option LMonoTy) :
    ∃ m', tot (.op m o ty) = .op m' (twinId o) ty := by
  cases h : twin? o.name <;> simp [tot, twinId, h]

/-- The annotated operators of `tot e` are those of `e`, renamed by `twinId`. -/
theorem opAnnots_tot (e : Expression.Expr) :
    LExpr.opAnnots (tot e) = (LExpr.opAnnots e).map fun p => (twinId p.1, p.2) := by
  induction e with
  | op m o ty =>
    obtain ⟨m', h⟩ := tot_op_twinId m o ty
    rw [h]
    cases ty <;> simp
  | _ => simp_all [tot]

/-- The operators of `tot e` are those of `e`, renamed by `twinId`. -/
theorem getOps_tot_twinId (e : Expression.Expr) :
    LExpr.getOps (tot e) = (LExpr.getOps e).map twinId := by
  induction e with
  | op m o ty =>
    obtain ⟨m', h⟩ := tot_op_twinId m o ty
    rw [h]
    simp
  | _ => simp_all [tot]

/-- `tot` keeps the binder annotations. -/
theorem binderAnnotations_tot (e : Expression.Expr) :
    LExpr.binderAnnotations (tot e) = LExpr.binderAnnotations e := by
  induction e with
  | op m o ty =>
    obtain ⟨m', h⟩ := tot_op_twinId m o ty
    rw [h]
    simp
  | _ => simp_all [tot]

/-- `tot` keeps the constants. -/
theorem getConsts_tot_eq (e : Expression.Expr) : LExpr.getConsts (tot e) = LExpr.getConsts e := by
  induction e with
  | op m o ty =>
    obtain ⟨m', h⟩ := tot_op_twinId m o ty
    rw [h]
    simp
  | _ => simp_all [tot]

/-- `tot` keeps the free variables. -/
theorem freeVars_tot_eq (e : Expression.Expr) : LExpr.freeVars (tot e) = LExpr.freeVars e := by
  induction e with
  | op m o ty =>
    obtain ⟨m', h⟩ := tot_op_twinId m o ty
    rw [h]
    simp
  | _ => simp_all [tot]

/-! ## Contexts with functions of the same signatures -/

/-- The signature of a function: its name, type parameters, formals, output type and constructor
    flag. -/
@[expose] def fsig (f : LFunc CoreLParams) :
    CoreLParams.Identifier × List TyIdentifier × ListMap CoreLParams.Identifier LMonoTy ×
      LMonoTy × Bool :=
  (f.name, f.typeArgs, f.inputs, f.output, f.isConstr)

/-- A function with the type parameters, formals and output type of one with a type scheme has
    that type scheme. -/
theorem type_ok_of_sig {f g : LFunc CoreLParams} (h2 : g.typeArgs = f.typeArgs)
    (h3 : g.inputs = f.inputs) (h4 : g.output = f.output) {ty : LTy} (h : f.type = .ok ty) :
    g.type = .ok ty := by
  simp only [LFuncG.type, LFuncDefined.type, h2, h3, h4] at h ⊢
  revert h
  split <;> (try split) <;> simp_all [bind, Except.bind]

/-- **`F` has the functions of `C` up to their definitions**: the same names with the same
    signatures, and the functions of `C` satisfy `K`. -/
structure SigCtx (K : Lambda.Factory CoreLParams → Prop) (C : LContext CoreLParams)
    (F : Lambda.Factory CoreLParams) : Prop where
  sig : ∀ n : String, (C.functions[n]?).map fsig = (F[n]?).map fsig
  keep : K C.functions

/-- **`F` has the functions of `C` up to their definitions, and `C` resolves the checked
    sequence operations and their twins to Core's built-ins.** `tot` carries typing from `C` to
    `C` with the functions `F`. -/
abbrev TotCtx (C : LContext CoreLParams) (F : Lambda.Factory CoreLParams) : Prop :=
  SigCtx (fun G => SeqBuiltins G ∧ TwinBuiltins G) C F

/-- `K` holds of every factory that keeps the functions of a factory it holds of. -/
@[expose] def FactoryMono (K : Lambda.Factory CoreLParams → Prop) : Prop :=
  ∀ G G' : Lambda.Factory CoreLParams, K G →
    (∀ (n : String) (f : LFunc CoreLParams), G[n]? = some f → G'[n]? = some f) → K G'

/-- Holding Core's checked sequence operations and their twins is kept by keeping functions. -/
theorem factoryMono_builtins : FactoryMono fun G => SeqBuiltins G ∧ TwinBuiltins G := by
  rintro G G' ⟨⟨c1, c2, c3, c4⟩, ⟨t1, t2, t3, t4⟩⟩ h
  exact ⟨⟨h _ _ c1, h _ _ c2, h _ _ c3, h _ _ c4⟩, ⟨h _ _ t1, h _ _ t2, h _ _ t3, h _ _ t4⟩⟩

/-- `F` finds a function of the signature of each function of `C`. -/
theorem SigCtx.get {K : Lambda.Factory CoreLParams → Prop} {C : LContext CoreLParams}
    {F : Lambda.Factory CoreLParams} (hR : SigCtx K C F)
    {n : String} {f : LFunc CoreLParams} (hf : C.functions[n]? = some f) :
    ∃ g, F[n]? = some g ∧ fsig g = fsig f := by
  have h := hR.sig n
  rw [hf] at h
  cases hg : F[n]? with
  | none => rw [hg] at h; cases h
  | some g => rw [hg] at h; exact ⟨g, rfl, (Option.some.inj h).symm⟩

/-- `C` and `F` have the same constructors. -/
theorem SigCtx.groundConstr {K : Lambda.Factory CoreLParams → Prop} {C : LContext CoreLParams}
    {F : Lambda.Factory CoreLParams} (hR : SigCtx K C F) (n : String) (as : List LSort)
    (s : LSort) : C.functions.isGroundConstr n as s = F.isGroundConstr n as s :=
  FactoryG.isGroundConstr_congr (fun n => by
    have h := congrArg (Option.map fun x => (x.2.2.2.2, x.2.2.2.1, x.2.2.1.values)) (hR.sig n)
    simpa only [Option.map_map, Function.comp_def, fsig] using h) n as s

/-- **The operator `tot` renames keeps a type scheme**: `F` finds, under the name `twinId`
    gives an operator of `C`, a function with that operator's type scheme. -/
theorem TotCtx.op {C : LContext CoreLParams} {F : Lambda.Factory CoreLParams} (hR : TotCtx C F)
    {o : CoreLParams.Identifier} {f : LFunc CoreLParams} (hf : C.functions[o.name]? = some f) :
    ∃ g, F[(twinId o).name]? = some g ∧ ∀ ty, f.type = .ok ty → g.type = .ok ty := by
  obtain ⟨n, ⟨⟩⟩ := o
  have hw : ∀ (c w : LFunc CoreLParams) (t : String), C.functions[n]? = some c →
      C.functions[t]? = some w → w.typeArgs = c.typeArgs → w.inputs = c.inputs →
      w.output = c.output → twinId ⟨n, ()⟩ = ⟨t, ()⟩ →
      ∃ g, F[(twinId ⟨n, ()⟩).name]? = some g ∧ ∀ ty, f.type = .ok ty → g.type = .ok ty := by
    intro c w t hc hw' h1 h2 h3 ht
    obtain rfl : f = c := Option.some.inj (hf.symm.trans hc)
    obtain ⟨g, hg, hgs⟩ := hR.get hw'
    simp only [fsig, Prod.mk.injEq] at hgs
    exact ⟨g, by rw [ht]; exact hg, fun ty h =>
      type_ok_of_sig (hgs.2.1.trans h1) (hgs.2.2.1.trans h2) (hgs.2.2.2.1.trans h3) h⟩
  obtain ⟨c1, c2, c3, c4⟩ := hR.keep.1
  obtain ⟨t1, t2, t3, t4⟩ := hR.keep.2
  by_cases h1 : n = "Sequence.select"
  · subst h1; exact hw _ _ _ c1 t1 rfl rfl rfl rfl
  by_cases h2 : n = "Sequence.update"
  · subst h2; exact hw _ _ _ c2 t2 rfl rfl rfl rfl
  by_cases h3 : n = "Sequence.take"
  · subst h3; exact hw _ _ _ c3 t3 rfl rfl rfl rfl
  by_cases h4 : n = "Sequence.drop"
  · subst h4; exact hw _ _ _ c4 t4 rfl rfl rfl rfl
  have hn : twinId ⟨n, ()⟩ = ⟨n, ()⟩ := by
    have : twin? n = none := by unfold twin?; split <;> simp_all
    simp [twinId, this]
  obtain ⟨g, hg, hgs⟩ := hR.get hf
  simp only [fsig, Prod.mk.injEq] at hgs
  exact ⟨g, by rw [hn]; exact hg, fun ty h => type_ok_of_sig hgs.2.1 hgs.2.2.1 hgs.2.2.2.1 h⟩

/-- **`tot` keeps an expression well typed**, from `C` to `C` with the functions `F`. -/
theorem ExprWellTyped.tot {C : LContext CoreLParams} {F : Lambda.Factory CoreLParams}
    {ts : TypeScopes} {e : Expression.Expr} {mty : LMonoTy} (hR : TotCtx C F)
    (h : ExprWellTyped C ts e mty) : ExprWellTyped { C with functions := F } ts (tot e) mty := by
  obtain ⟨hty, hknown, hagree⟩ := h
  refine ⟨(LExpr.HasTypeA_iff_typeCheck _ _ _).2 ((typeCheck_tot [] e).trans
      ((LExpr.HasTypeA_iff_typeCheck _ _ _).1 hty)),
    ⟨fun t ht => ?_, fun o t ht => ?_⟩, ⟨fun x ann hx => ?_, fun o ty ho => ?_, fun o ho => ?_,
      fun c hc => ?_⟩⟩
  · rw [binderAnnotations_tot] at ht
    exact hknown.binder t ht
  · rw [opAnnots_tot, List.mem_map] at ht
    obtain ⟨⟨o0, t0⟩, hm, he⟩ := ht
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact hknown.op o0 t0 hm
  · rw [freeVars_tot_eq] at hx
    exact hagree.fvarsDeclared x ann hx
  · rw [opAnnots_tot, List.mem_map] at ho
    obtain ⟨⟨o0, t0⟩, hm, he⟩ := ho
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨f, xs, body, hf, hft, hsub⟩ := hagree.opsInstantiate o0 t0 hm
    obtain ⟨g, hg, hgt⟩ := hR.op hf
    exact ⟨g, xs, body, hg, hgt _ hft, hsub⟩
  · rw [getOps_tot_twinId, List.mem_map] at ho
    obtain ⟨o0, hm, rfl⟩ := ho
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (hagree.opsKnown o0 hm)
    obtain ⟨g, hg, -⟩ := hR.op hf
    exact Option.isSome_iff_exists.2 ⟨g, hg⟩
  · rw [getConsts_tot_eq] at hc
    exact LConst.ctorsIn_mono (fun n as s h => (hR.groundConstr n as s) ▸ h) c
      (hagree.ctorsKnown c hc)

/-- **`tot` carries typing** from `C` to `C` with the functions `F`. -/
theorem exprMapTyped_tot {C : LContext CoreLParams} {F : Lambda.Factory CoreLParams}
    (hR : TotCtx C F) : ExprMapTyped tot C { C with functions := F } where
  typed _ _ _ h := ExprWellTyped.tot hR h
  vars e x hx := by
    have h : HasFvars.getFvars (P := Expression) (tot e) = HasFvars.getFvars e := getVars_tot e
    rwa [h] at hx
  annotTyVars e := by simp only [annotTyVars, exprAnnotTys_tot]; exact List.Subset.refl _
  knownTypes := rfl
  datatypes := rfl
  fvar _ _ _ := rfl

/-! ## Contexts -/

/-- **Registering a type keeps the relation**, with the same functions. -/
theorem SigCtx.addKnownTypeWithError {K : Lambda.Factory CoreLParams → Prop}
    {C C' : LContext CoreLParams} {F : Lambda.Factory CoreLParams} {k : KnownType}
    {m : Strata.Message} (hR : SigCtx K C F) (h : C.addKnownTypeWithError k m = .ok C') :
    ({ C with functions := F } : LContext CoreLParams).addKnownTypeWithError k m =
      .ok { C' with functions := F } ∧ SigCtx K C' F := by
  simp only [LContext.addKnownTypeWithError, bind, Except.bind] at h ⊢
  cases hk : C.knownTypes.addWithError k m with
  | error => rw [hk] at h; cases h
  | ok ks =>
    rw [hk] at h
    cases h
    exact ⟨rfl, ⟨hR.sig, hR.keep⟩⟩

/-- **Adding a datatype block keeps the relation**: it succeeds from `F` too, adding the same
    generated functions. -/
theorem SigCtx.addMutualBlock {K : Lambda.Factory CoreLParams → Prop} (hK : FactoryMono K)
    {C C' : LContext CoreLParams} {F : Lambda.Factory CoreLParams} {block : MutualDatatype Unit}
    (hR : SigCtx K C F) (h : C.addMutualBlock block = .ok C') :
    ∃ F', ({ C with functions := F } : LContext CoreLParams).addMutualBlock block =
      .ok { C' with functions := F' } ∧ SigCtx K C' F' := by
  obtain ⟨hfresh, ds, fgen, fs, ks, hds, hfgen, hfs, hks, rfl⟩ :=
    LContext.addMutualBlock_ok_eq C C' block h
  have hfr := FactoryG.addFactory_fresh hfs
  obtain ⟨fs', hfs'⟩ := FactoryG.addFactory_ok (F := F) (G := fgen) fun g hg hmem => by
    obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.1 ((FactoryG.mem_iff_getElem?_isSome _ _).1 hmem)
    have hs := hR.sig g.name.name
    rw [hg'] at hs
    cases hc : C.functions[g.name.name]? with
    | none => rw [hc] at hs; cases hs
    | some c => exact hfr g hg ((FactoryG.mem_iff_getElem?_isSome _ _).2 (by simp [hc]))
  refine ⟨fs', ?_, ⟨fun n => ?_, hK _ _ hR.keep fun n f hc => ?_⟩⟩
  · simp only [LContext.addMutualBlock, bind, Except.bind, hds, hfgen, hfs', hks]
    rw [List.forIn_ok_of_yield]
    intro d hd
    have hnot : KnownTypes.containsName C.knownTypes d.name = false := by
      cases hc : KnownTypes.containsName C.knownTypes d.name with
      | false => rfl
      | true => exact absurd hc (hfresh d hd)
    simp only [hnot, Bool.false_eq_true, reduceIte]
    rfl
  · show (fs[n]?).map fsig = (fs'[n]?).map fsig
    rw [FactoryG.getElem?_addFactory hfs, FactoryG.getElem?_addFactory hfs']
    have hs := hR.sig n
    cases hc : C.functions[n]? <;> cases hf : F[n]? <;> simp_all
  · show fs[n]? = some f
    rw [FactoryG.getElem?_addFactory hfs, hc]
    rfl

/-- `L.map φ` finds, under a name `C` does not hold, the image of what `C'` holds under it, when
    `C'` adds the functions `L` to `C` as they are and `φ` keeps names. -/
theorem find?_map_of_extended {C C' : LContext CoreLParams}
    {L : List (LFunc CoreLParams)} {φ : LFunc CoreLParams → LFunc CoreLParams}
    (hφ : ∀ f, (φ f).name.name = f.name.name) (h : FactoryExtendedBy (fun f g => g = f) C C' L)
    {n : String} (hn : n ∉ C.functions) :
    (L.map φ).find? (fun f => f.name.name == n) = (C'.functions[n]?).map φ := by
  cases hc : C'.functions[n]? with
  | none =>
    show _ = none
    rw [List.find?_eq_none]
    intro x hx hxn
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
    obtain ⟨g, hg, rfl⟩ := h.contains_new f hf
    rw [hφ] at hxn
    simp only [beq_iff_eq] at hxn
    rw [hxn, hc] at hg
    cases hg
  | some g =>
    rcases h.no_other n ((FactoryG.mem_iff_getElem?_isSome _ _).2 (by simp [hc])) with h1 | h1
    · exact absurd h1 hn
    · obtain ⟨f0, hf0, hf0n⟩ := List.mem_map.1 h1
      have hs : ((L.map φ).find? (fun f => f.name.name == n)).isSome := by
        rw [List.find?_isSome]
        exact ⟨φ f0, List.mem_map.2 ⟨f0, hf0, rfl⟩, by simp [hφ, hf0n]⟩
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
      rw [hx]
      have hxn := List.find?_some hx
      simp only [beq_iff_eq] at hxn
      obtain ⟨f1, hf1, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hx)
      obtain ⟨g1, hg1, rfl⟩ := h.contains_new f1 hf1
      rw [hφ] at hxn
      rw [hxn, hc] at hg1
      cases hg1
      rfl

/-- **Adding functions keeps the relation**: when `C'` adds functions `L`, none of whose names `C`
    holds, to `C` as they are, adding their images by a map `φ` that keeps signatures to `F`
    relates `C'` to the result. -/
theorem SigCtx.extend {K : Lambda.Factory CoreLParams → Prop} (hK : FactoryMono K)
    {C C' : LContext CoreLParams} {F : Lambda.Factory CoreLParams}
    {L : List (LFunc CoreLParams)} {φ : LFunc CoreLParams → LFunc CoreLParams}
    (hR : SigCtx K C F) (hφ : ∀ f, fsig (φ f) = fsig f)
    (hfresh : ∀ f ∈ L, f.name.name ∉ C.functions)
    (h : FactoryExtendedBy (fun f g => g = f) C C' L) :
    ∃ F', FactoryExtendedBy (fun f g => g = f) { C with functions := F }
      { C' with functions := F' } (L.map φ) ∧ SigCtx K C' F' := by
  have hφn : ∀ f, (φ f).name.name = f.name.name := fun f => by
    have := congrArg Prod.fst (hφ f)
    simp only [fsig] at this
    rw [this]
  have hnone : ∀ n, n ∉ C.functions → F[n]? = none := fun n hn => by
    have hs := hR.sig n
    rw [FactoryG.getElem?_eq_none_of_not_mem hn] at hs
    cases hf : F[n]? with
    | none => rfl
    | some _ => rw [hf] at hs; cases hs
  obtain ⟨F', hF'⟩ := FactoryG.addFactory_ok (F := F) (G := FactoryG.ofArray (L.map φ).toArray)
    fun g hg hmem => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 (Array.mem_toList_iff.2 (FactoryG.ofArray_mem hg))
      have hn := hfresh f hf
      rw [hφn] at hmem
      exact absurd (hnone _ hn) ((FactoryG.mem_iff_getElem?_ne_none).1 hmem)
  have hget : ∀ n, F'[n]? = (F[n]?).or ((L.map φ).find? (fun f => f.name.name == n)) := fun n => by
    rw [FactoryG.getElem?_addFactory hF', FactoryG.getElem?_ofArray, List.toList_toArray]
  have hnew : ∀ n, n ∉ C.functions → F'[n]? = (C'.functions[n]?).map φ := fun n hn => by
    rw [hget, hnone n hn, find?_map_of_extended hφn h hn]
    rfl
  have hold : ∀ {n : String} {g : LFunc CoreLParams}, F[n]? = some g → F'[n]? = some g :=
    fun hg => by rw [hget, hg]; rfl
  refine ⟨F', ⟨h.knownTypes_eq, h.datatypes_eq, h.idents_eq, h.rigidTypeVars_eq,
    fun nm g hg => hold hg, fun f' hf' => ?_, fun nm hnm => ?_⟩,
    ⟨fun n => ?_, hK _ _ hR.keep fun n g hg => h.preserves_old n g hg⟩⟩
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
    obtain ⟨g, hg, rfl⟩ := h.contains_new f hf
    refine ⟨φ g, ?_, rfl⟩
    rw [hφn, hnew _ (hfresh g hf), hg]
    rfl
  · obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 ((FactoryG.mem_iff_getElem?_isSome _ _).1 hnm)
    rw [hget] at hg
    cases hf : F[nm]? with
    | some _ => exact .inl ((FactoryG.mem_iff_getElem?_isSome _ _).2 (by simp [hf]))
    | none =>
      rw [hf] at hg
      have hx := List.find?_some hg
      simp only [beq_iff_eq] at hx
      exact .inr (List.mem_map.2 ⟨g, List.mem_of_find?_eq_some hg, hx⟩)
  · by_cases hn : n ∈ C.functions
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 ((FactoryG.mem_iff_getElem?_isSome _ _).1 hn)
      obtain ⟨g, hg, hgs⟩ := hR.get hc
      rw [h.preserves_old n c hc, hold hg]
      simp [hgs]
    · rw [hnew n hn]
      cases C'.functions[n]? <;> simp [hφ]

/-! ## Declarations and programs -/

/-- A function of a factory with its expressions mapped by `f`, as an `LFunc`. -/
@[expose] def mapL (f : Expression.Expr → Expression.Expr) (g : LFunc CoreLParams) :
    LFunc CoreLParams :=
  { g with toFunc := LFuncDefined.mapExprs f g.toFunc }

/-- A procedure without a control-flow graph body has all its expressions mapped as
    `Procedure.mapExprs` maps them. -/
theorem mapAllExprs_eq {q : Procedure} (h : ∀ g o, q.body ≠ .cfg g o)
    (f : Expression.Expr → Expression.Expr) : q.mapAllExprs f = q.mapExprs f := by
  unfold Procedure.mapAllExprs
  cases hb : q.body with
  | cfg g o => exact absurd hb (h g o)
  | structured ss o => simp [Procedure.mapExprs, hb]
  | abstract => simp [Procedure.mapExprs, hb]

/-- **A typed declaration stays typed with its expressions mapped** (`Decl.mapExprs`), from `C`
    to `C` with the functions `F`, along a map that carries typing between such contexts, when it
    is a procedure only without calls and without a control-flow graph body. -/
theorem DeclWellTyped.exprMap {K : Lambda.Factory CoreLParams → Prop} (hK : FactoryMono K)
    {fe : Expression.Expr → Expression.Expr}
    (hmap : ∀ C F, SigCtx K C F → ExprMapTyped fe C { C with functions := F })
    {P P' : Program} {C C' : LContext CoreLParams} {F : Lambda.Factory CoreLParams} {d : Decl}
    (hR : SigCtx K C F)
    (hproc : ∀ q md, d = .proc q md →
      (∀ ss o, q.body = .structured ss o → Statements.noCalls ss = true) ∧
      ∀ g o, q.body ≠ .cfg g o)
    (h : DeclWellTyped P C [] d C') :
    ∃ F', DeclWellTyped P' { C with functions := F } [] (d.mapExprs fe)
      { C' with functions := F' } ∧ SigCtx K C' F' := by
  have hm := hmap C F hR
  have hnin : ∀ n, n ∉ C.functions → n ∉ F := fun n hn hF => by
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 ((FactoryG.mem_iff_getElem?_isSome _ _).1 hF)
    have hs := hR.sig n
    rw [FactoryG.getElem?_eq_none_of_not_mem hn, hg] at hs
    cases hs
  cases h with
  | type_con _ _ tc md hadd =>
    obtain ⟨hadd', hR'⟩ := hR.addKnownTypeWithError hadd
    exact ⟨F, .type_con _ _ _ _ _ hadd', hR'⟩
  | type_syn _ syn md hwf hnot hres =>
    exact ⟨F, .type_syn _ _ _ _ hwf hnot
      (ResolvedTyWF.of_knownTypes_contains (C := C) (C' := { C with functions := F })
        (fun _ hk => hk) hres), hR⟩
  | type_data _ _ block md hadd =>
    obtain ⟨F', hadd', hR'⟩ := hR.addMutualBlock hK hadd
    exact ⟨F', .type_data _ _ _ _ _ hadd', hR'⟩
  | ax _ a md he hv =>
    have hs := hm.annotTyVars a.e
    rw [hv] at hs
    exact ⟨F, .ax _ _ _ _ (hm.typed _ _ _ he) (List.subset_nil.1 hs), hR⟩
  | lemma _ l md he hnd hv =>
    exact ⟨F, .lemma _ _ _ _ (hm.typed _ _ _ he) hnd fun v hv' => hv v (hm.annotTyVars _ hv'),
      hR⟩
  | distinct _ l es md hes hv =>
    obtain ⟨mty, hmty⟩ := hes
    refine ⟨F, .distinct _ _ _ _ _ ⟨mty, fun e he => ?_⟩ fun e he => ?_, hR⟩
    · obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      exact hm.typed _ _ _ (hmty e0 he0)
    · obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      have hs := hm.annotTyVars e0
      rw [hv e0 he0] at hs
      exact List.subset_nil.1 hs
  | proc _ q md hp =>
    obtain ⟨hs, hg⟩ := hproc q md rfl
    refine ⟨F, .proc _ _ _ _ ?_, hR⟩
    show ProcWellTyped _ _ _ (q.mapAllExprs fe)
    rw [mapAllExprs_eq hg]
    exact hp.exprMap hm hs hg
  | func _ _ func md hnr hnotin hfwt hfe =>
    obtain ⟨F', hfe', hR'⟩ := hR.extend hK (φ := mapL fe) (fun _ => rfl)
      (fun f hf => by simp only [List.mem_singleton] at hf; subst hf; exact hnotin) hfe
    exact ⟨F', .func _ _ _ _ _ hnr (hnin _ hnotin) (hfwt.exprMap hm) hfe', hR'⟩
  | recFuncBlock Cstub _ _ funcs md stubs fullFuncs hne hnotin hinl hstubs hfull hstub hfe
      hfwt hrec =>
    subst hstubs hfull
    obtain ⟨Fs, hstub', hRs⟩ := hR.extend hK (φ := mapL fe) (fun _ => rfl)
      (fun f hf => by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
        exact hnotin g hg) hstub
    obtain ⟨F', hfe', hR'⟩ := hR.extend hK (φ := mapL fe) (fun _ => rfl)
      (fun f hf => by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
        exact hnotin g hg) hfe
    refine ⟨F', .recFuncBlock _ _ _ _ _ _ _ _ (by simpa using hne)
      (fun f hf => ?_) (fun f hf => ?_) rfl rfl (by rw [List.map_map] at hstub' ⊢; exact hstub')
      (by rw [List.map_map] at hfe' ⊢; exact hfe') (fun f hf => ?_) (fun f hf => ?_), hR'⟩
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
      exact hnin _ (hnotin g hg)
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
      exact hinl g hg
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
      exact (hfwt g hg).exprMap (hmap _ _ hRs)
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
      exact hrec g hg

/-- **A typed declaration list stays typed with its expressions mapped**
    (`DeclWellTyped.exprMap`). -/
theorem DeclsWellTyped.exprMap {K : Lambda.Factory CoreLParams → Prop} (hK : FactoryMono K)
    {fe : Expression.Expr → Expression.Expr}
    (hf : ∀ C F, SigCtx K C F → ExprMapTyped fe C { C with functions := F })
    {P P' : Program} {C C' : LContext CoreLParams} {F : Lambda.Factory CoreLParams}
    {ds : List Decl} (hR : SigCtx K C F)
    (hproc : ∀ q md, Decl.proc q md ∈ ds →
      (∀ ss o, q.body = .structured ss o → Statements.noCalls ss = true) ∧
      ∀ g o, q.body ≠ .cfg g o)
    (h : DeclsWellTyped P C [] ds C') :
    ∃ F', DeclsWellTyped P' { C with functions := F } [] (ds.map (Decl.mapExprs fe))
      { C' with functions := F' } := by
  generalize hts : ([] : TypeScopes) = ts at h
  induction h generalizing F with
  | nil => exact ⟨F, hts ▸ .nil _ _⟩
  | cons _ _ _ _ d ds hd _ ih =>
    subst hts
    obtain ⟨F₁, hd', hR₁⟩ := DeclWellTyped.exprMap (P' := P') hK hf hR
      (fun q md hq => hproc q md (hq ▸ List.mem_cons_self)) hd
    obtain ⟨F', hds'⟩ := ih hR₁ (fun q md hq => hproc q md (List.mem_cons_of_mem _ hq)) rfl
    exact ⟨F', .cons _ _ _ _ _ _ hd' hds'⟩

/-- Totalizing keeps a declaration's kind and names. -/
theorem totDecl_names (d : Decl) :
    declNameKind (totDecl d) = declNameKind d ∧ (totDecl d).names = d.names := by
  refine ⟨by cases d <;> rfl, ?_⟩
  cases d with
  | recFuncBlock fs md => simp [Decl.names, totDecl, totFn]
  | type t md => rfl
  | _ => exact congrArg (fun x => [x]) (totDecl_kind_name _).2

/-- Mapping the expressions of a declaration keeps its kind and names. -/
theorem mapExprs_names (fe : Expression.Expr → Expression.Expr) (d : Decl) :
    declNameKind (d.mapExprs fe) = declNameKind d ∧ (d.mapExprs fe).names = d.names := by
  cases d <;> first | exact ⟨rfl, rfl⟩ | simp [Decl.mapExprs, declNameKind, Decl.names,
    List.map_map, Function.comp_def, LFuncDefined.mapExprs]

/-- **A typed program stays typed with its expressions mapped** (`Program.mapExprs`), from `C`
    to `C` with the functions `F`, along a map that carries typing between such contexts, when
    its procedures have no call and no control-flow graph body. -/
theorem programWellTyped_exprMap {K : Lambda.Factory CoreLParams → Prop} (hK : FactoryMono K)
    {fe : Expression.Expr → Expression.Expr}
    (hf : ∀ C F, SigCtx K C F → ExprMapTyped fe C { C with functions := F })
    {C : LContext CoreLParams} {F : Lambda.Factory CoreLParams} {p : Program}
    (hR : SigCtx K C F)
    (hproc : ∀ q md, Decl.proc q md ∈ p.decls →
      (∀ ss o, q.body = .structured ss o → Statements.noCalls ss = true) ∧
      ∀ g o, q.body ≠ .cfg g o)
    (h : ProgramWellTyped C [] p) :
    ProgramWellTyped { C with functions := F } [] (p.mapExprs fe) := by
  obtain ⟨hnd, C', hds⟩ := h
  refine ⟨fun k => ?_, ?_⟩
  · have he : programNamesOfKind (p.mapExprs fe) k = programNamesOfKind p k := by
      simp only [Program.mapExprs, programNamesOfKind, List.filter_map, List.flatMap_map,
        Function.comp_def, (mapExprs_names _ _).1, (mapExprs_names _ _).2]
    rw [he]
    exact hnd k
  · obtain ⟨F', hds'⟩ := DeclsWellTyped.exprMap hK hf hR hproc hds
    exact ⟨_, hds'⟩

/-- `totalize` is `tot`. -/
private theorem totalize_eq_tot : totalize = tot := funext totalize_eq

/-- A procedure without a control-flow graph body is totalized expression by expression. -/
theorem totProc_eq_tot {q : Procedure} (h : ∀ g o, q.body ≠ .cfg g o) :
    totProc q = q.mapExprs tot := by
  rw [← totalize_eq_tot]
  unfold totProc
  cases hb : q.body with
  | cfg g o => exact absurd hb (h g o)
  | structured ss o => simp [Procedure.mapExprs, hb]
  | abstract => simp [Procedure.mapExprs, hb]

/-- A declaration that is a procedure only without a control-flow graph body is totalized
    expression by expression. -/
private theorem totDecl_eq_mapExprs {d : Decl}
    (h : ∀ q md, d = .proc q md → ∀ g o, q.body ≠ .cfg g o) : totDecl d = d.mapExprs tot := by
  cases d with
  | proc q md =>
    simp only [totDecl, Decl.mapExprs, totProc_eq_tot (h q md rfl), mapAllExprs_eq (h q md rfl)]
  | type t md => rfl
  | recFuncBlock fs md =>
    exact congrArg (Decl.recFuncBlock · md) (List.map_congr_left fun f _ => by
      simp only [totFn, totalize_eq_tot]; rfl)
  | _ => simp only [totDecl, totFn, Decl.mapExprs, totalize_eq_tot] <;> rfl

/-- **A typed program stays typed totalized**, from `C` to `C` with the functions `F`, when its
    procedures have no call and no control-flow graph body (`programWellTyped_exprMap`). -/
theorem programWellTyped_tot {C : LContext CoreLParams} {F : Lambda.Factory CoreLParams}
    {p : Program} (hR : TotCtx C F)
    (hproc : ∀ q md, Decl.proc q md ∈ p.decls →
      (∀ ss o, q.body = .structured ss o → Statements.noCalls ss = true) ∧
      ∀ g o, q.body ≠ .cfg g o)
    (h : ProgramWellTyped C [] p) :
    ProgramWellTyped { C with functions := F } [] { p with decls := p.decls.map totDecl } := by
  have he : p.decls.map totDecl = p.decls.map (Decl.mapExprs tot) :=
    List.map_congr_left fun d hd => totDecl_eq_mapExprs fun q md hq => (hproc q md (hq ▸ hd)).2
  rw [he]
  exact programWellTyped_exprMap factoryMono_builtins (fun _ _ h => exprMapTyped_tot h) hR
    hproc h

end Core.SeqTotalize

namespace Core.Specification.Analysis.WPPipeline

open Core Lambda Core.SeqTotalize

/-- **Without caller functions the state's factory holds only built-ins before `seqTotalize`**,
    so totalizing it keeps it. -/
theorem totalizeFactory_eq_of_bounded {s : Transform.CoreTransformState}
    (h : StartFactoryBounded Lambda.FactoryG.default Bool.false Bool.false s) :
    totalizeFactory s.factory = s.factory := by
  obtain ⟨F₀, hF₀, hb⟩ := h
  rw [Core.addFactory_default] at hF₀
  cases hF₀
  simp only [Bool.false_eq_true, ite_false] at hb
  refine FactoryG.map_eq_self _ _ _ fun f hf => ?_
  have h1 : Core.Factory[f.name.name]? = some f :=
    hb f.name.name f (FactoryG.getElem?_of_mem_toArray _ _ hf)
  have hn : f.name.name ∈ Core.Factory := FactoryG.getElem?_some_implies_mem h1
  simp only [hn, ↓reduceIte]

/-- **`seqTotalize` keeps the program well typed over the state's factory**, from a state and
    program in the invariant of `.callFree`: the totalized program is well typed over the
    totalized factory, which is the factory itself. -/
theorem seqTotalize_typedOverState {s : Transform.CoreTransformState} {p : Program}
    (hinv : Inv Lambda.FactoryG.default .callFree s p) :
    TypedOverState { s with factory := totalizeFactory s.factory }
      { p with decls := p.decls.map totDecl } := by
  have hR := totReady_of_inv hinv
  obtain ⟨-, ⟨hK, hKB⟩, -, -, -, -, -, -, -, -, -, -, -, ⟨C, hKT, hO, hD, hW⟩, hWF⟩ := hinv
  obtain ⟨hSB, hTB⟩ := builtins_of_kept hK
  have heq := totalizeFactory_eq_of_bounded hKB
  have hT : TotCtx { C with functions := s.factory } (totalizeFactory s.factory) :=
    ⟨fun n => by
      rw [totalizeFactory_getElem?]
      cases s.factory[n]? with
      | none => rfl
      | some f =>
        obtain ⟨h1, h2, h3, h4, -, h6⟩ := totLF_sig f
        simp only [Option.map_some, fsig, h1, h2, h3, h4, h6], hSB, hTB⟩
  have hW' := programWellTyped_tot (C := { C with functions := s.factory }) hT
    (fun q md hq => ⟨fun ss o hb => (hR.procs q md ss o hq hb).1, hR.noCfg q md hq⟩) hW
  refine ⟨⟨C, hKT, hO, hD, hW'⟩, ?_⟩
  show StateFactoryWF (totalizeFactory s.factory)
  rw [heq]
  exact hWF

end Core.Specification.Analysis.WPPipeline

end -- public section
