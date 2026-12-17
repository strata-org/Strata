/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.FreshPrefixUnreserved
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.FreshPrefixUnreserved
import Strata.Languages.Core.NameSetsProps
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.NamesAvoid
public import Strata.Languages.Core.Analysis.WPPipelineSoundness
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.InternalNamesSubset
import Strata.Transform.CoreTransformProps
import Strata.Util.StringProps
import Strata.Util.ListMapProps
import Strata.DL.Lambda.LExprWFProps
import Strata.Languages.Core.ExpressionsProps
import all Strata.Languages.Core.NameSets
import all Strata.DL.Imperative.Cmd
import all Strata.DL.Imperative.CmdCallFormals
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.LExprWF
import all Strata.Languages.Core.Expressions
import all Strata.Languages.Core.Statement
import all Strata.Languages.Core.Identifiers
import all Strata.Languages.Core.Procedure
import all Strata.Util.Name

/-! # No name of a program has a prefix chosen apart from its internal names

A name a program mentions in the sense of `ProgramNamesUnreserved` (a read, write or definition
of a command, a guard, measure or invariant read, a contract's entry names and conditions, an
axiom or `distinct` formula) is, when internal, one of the program's internal names
(`Program.internalNames`): the traversal that collects them visits each such place. So a selector
`N` of internal names that are not internal names of `p` selects no name `p` mentions
(`ProgramNamesUnreserved.of_internalNames`). In particular, no name of `p` starts with a prefix
that extends the prefix a pass chooses apart from the internal names of `p`
(`Program.freshPrefix`) from an internal base (`programNamesUnreserved_freshPrefix`).

The chosen prefix holds no `@` when its base holds none (`Program.freshPrefix_no_at`), as
recording it requires.

Key theorems: `ProgramNamesUnreserved.of_internalNames`, `programNamesUnreserved_freshPrefix`,
`Program.freshPrefix_no_at`. -/

public section

namespace Core.Specification.Analysis.WPPipeline

open Core Imperative Lambda Program.InternalNames

/-- A union-like traversal keeps the names it is given. -/
private theorem ul_keep {f : Acc → Acc} (hf : UnionLike f) {acc : Acc} {x : String}
    (h : x ∈ acc) : x ∈ f acc := (hf acc x).2 (.inl h)

/-- A union-like traversal adds, to every set, the names it adds to the empty one. -/
private theorem ul_new {f : Acc → Acc} (hf : UnionLike f) {acc : Acc} {x : String}
    (h : x ∈ f {}) : x ∈ f acc := (hf acc x).2 (.inr h)

/-- A fold of union-like steps over a list, from any start, holds every name one step adds from
    the empty collection for a member of the list. -/
theorem mem_foldl_of_mem {β : Type _} {F : Acc → β → Acc}
    (hF : ∀ b, UnionLike fun acc => F acc b) {x : String} :
    ∀ {l : List β} {b : β} (acc : Acc), b ∈ l → x ∈ F {} b → x ∈ l.foldl F acc
  | _ :: l, _, acc, hb, hx => by
    rw [List.foldl_cons, UnionLike.foldl hF l]
    rcases List.mem_cons.1 hb with rfl | hb
    · exact .inl ((hF _ acc _).2 (.inr hx))
    · exact .inr (mem_foldl_of_mem hF {} hb hx)

/-- An internal free variable of an expression is among the names `exprNames` collects. -/
private theorem mem_exprNames_of_freeVars : ∀ (e : Expression.Expr) {x : Expression.Ident}
    {τ : Option LMonoTy}, (x, τ) ∈ LExpr.freeVars e → Strata.Name.isInternal x.name = Bool.true →
      x.name ∈ exprNames e
  | .read _ y t, x, τ, h, hi => by
    rw [LExpr.freeVars_read_identifier] at h
    cases List.mem_singleton.1 h
    exact ul_keep (optTy_unionLike t) (mem_add.2 (.inr ⟨rfl, hi⟩))
  | .abs _ _ t e, x, τ, h, hi =>
    mem_union'.2 (.inr (mem_exprNames_of_freeVars e (by simpa using h) hi))
  | .quant _ _ _ t tr e, x, τ, h, hi => by
    simp only [LExpr.freeVars, List.mem_append, exprNames, mem_union'] at h ⊢
    exact h.imp (.inr <| mem_exprNames_of_freeVars tr · hi) (mem_exprNames_of_freeVars e · hi)
  | .app _ f a, x, τ, h, hi => by
    simp only [LExpr.freeVars, List.mem_append, exprNames, mem_union'] at h ⊢
    exact h.imp (mem_exprNames_of_freeVars f · hi) (mem_exprNames_of_freeVars a · hi)
  | .ite _ c t e, x, τ, h, hi => by
    simp only [LExpr.freeVars, List.mem_append, exprNames, mem_union'] at h ⊢
    exact h.imp (Or.imp (mem_exprNames_of_freeVars c · hi) (mem_exprNames_of_freeVars t · hi))
      (mem_exprNames_of_freeVars e · hi)
  | .eq _ a b, x, τ, h, hi => by
    simp only [LExpr.freeVars, List.mem_append, exprNames, mem_union'] at h ⊢
    exact h.imp (mem_exprNames_of_freeVars a · hi) (mem_exprNames_of_freeVars b · hi)
  | .const .., _, _, h, _ | .bvar .., _, _, h, _ | .op .., _, _, h, _ => by
    simp at h

/-- An internal read of an expression, plain or annotated, is among the names `expr` adds. -/
private theorem mem_expr_of_read {e : Expression.Expr} {x : Expression.Ident}
    (hx : x ∈ HasFvars.getFvars (P := Expression) e ++
      (HasFvars.getTypedFvars (P := Expression) e).map Prod.fst)
    (hi : Strata.Name.isInternal x.name = Bool.true) (acc : Acc) : x.name ∈ expr acc e := by
  refine (mem_expr acc e _).2 (.inr ?_)
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨⟨y, τ⟩, hm, rfl⟩ :=
      List.mem_map.1 ((congrArg (x ∈ ·) (getVars_eq_freeVars_idents e)).mp hx)
    exact mem_exprNames_of_freeVars e hm hi
  · obtain ⟨⟨y, t⟩, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨T, hm, -⟩ := Expression.mem_typedFvars hp
    exact mem_exprNames_of_freeVars e hm hi

/-- An internal read of a right-hand side is among the names `exprOrNondet` adds. -/
private theorem mem_eon_of_read {g : ExprOrNondet Expression} {x : Expression.Ident}
    (hx : x ∈ g.getVars ++ g.getTypedVars.map Prod.fst)
    (hi : Strata.Name.isInternal x.name = Bool.true) (acc : Acc) : x.name ∈ exprOrNondet acc g := by
  cases g with
  | det e => exact mem_expr_of_read hx hi acc
  | nondet => simp [ExprOrNondet.getVars, ExprOrNondet.getTypedVars] at hx

variable {N : Expression.Ident → Bool}

/-- No name `N` selects is in the set `S`. -/
private abbrev Misses (N : Expression.Ident → Bool) (S : Acc) : Prop :=
  ∀ x, N x = Bool.true → x.name ∉ S

/-- A list of names avoids `N` when each of its internal names is in a set `S` that holds no
    name `N` selects, and `N` selects only internal names. -/
private theorem namesAvoid_of {xs : List Expression.Ident} {S : Acc}
    (hN : ∀ x, N x = Bool.true → Strata.Name.isInternal x.name = Bool.true) (hS : Misses N S)
    (hm : ∀ x ∈ xs, Strata.Name.isInternal x.name = Bool.true → x.name ∈ S) : NamesAvoid N xs :=
  fun x hx => Bool.eq_false_iff.2 fun hNx => hS x hNx (hm x hx (hN x hNx))

/-- A command avoids `N` when the names `command` collects from it do. -/
private theorem cmdAvoid (hN : ∀ x, N x = Bool.true → Strata.Name.isInternal x.name = Bool.true)
    (c : Command) (hc : Misses N (command {} c)) : cmdNamesAvoid N c := by
  refine namesAvoid_of hN hc fun x hx hi => ?_
  rcases c with (⟨y, t, e, _⟩ | ⟨y, e, _⟩ | ⟨_ | _ | _, l, b, _⟩) | ⟨p, tyArgs, args, md⟩
  all_goals simp only [HasVarsImp.readVars, HasVarsImp.modifiedVars, HasVarsImp.definedVars,
    HasTypedVarsImp.typedReadVars, CmdExt.readVars, CmdExt.modifiedVars, CmdExt.definedVars,
    CmdExt.typedReadVars, Cmd.getVars, Cmd.modifiedVars, Cmd.definedVars, Cmd.getTypedVars,
    List.append_nil, List.mem_append, List.mem_singleton, Expression.locVars_eq, List.not_mem_nil,
    false_or] at hx
  any_goals exact mem_expr_of_read (List.mem_append.2 hx) hi _
  · rcases hx with (hx | rfl) | hx
    · exact mem_eon_of_read (List.mem_append_left _ hx) hi _
    · exact ul_keep (exprOrNondet_unionLike e)
        (ul_keep (ty_unionLike t) (mem_add.2 (.inr ⟨rfl, hi⟩)))
    · exact mem_eon_of_read (List.mem_append_right _ hx) hi _
  · rcases hx with (hx | rfl) | hx
    · exact mem_eon_of_read (List.mem_append_left _ hx) hi _
    · exact ul_keep (exprOrNondet_unionLike e) (mem_add.2 (.inr ⟨rfl, hi⟩))
    · exact mem_eon_of_read (List.mem_append_right _ hx) hi _
  simp only [List.mem_map, List.mem_flatMap] at hx
  have hstep : ∀ a : CallArg Expression, UnionLike fun acc => match a with
      | .inArg e => expr acc e
      | .inoutArg x | .outArg x => add acc x.name
    | .inArg e => expr_unionLike e
    | .inoutArg x | .outArg x => add_unionLike x.name
  have hin : ∀ e ∈ Calls.getInputExprs args, x ∈ HasFvars.getFvars (P := Expression) e ++
      (HasFvars.getTypedFvars (P := Expression) e).map Prod.fst →
        x.name ∈ command {} (.call p tyArgs args md) := fun e he hxe => by
    obtain ⟨a, ha, hae⟩ := List.mem_filterMap.1 he
    refine mem_foldl_of_mem hstep _ ha ?_
    cases a with
    | inArg e' => cases hae; exact mem_expr_of_read hxe hi _
    | inoutArg y =>
      cases hae
      simp only [HasFvars.getFvars, HasFvar.mkFvar, LExpr.LExpr.getVars.eq_4, LocShape.vars,
        LocShape.children_identifier, List.attach_nil, List.flatMap_nil, List.append_nil,
        HasFvars.getTypedFvars, Expression.typedFvars, LExpr.freeVars_read, LocShape.toVar?,
        Option.toList_some, List.map_cons, List.map_nil, Option.map_none, List.filterMap_cons_none,
        List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false] at hxe
      subst hxe
      exact mem_add.2 (.inr ⟨rfl, hi⟩)
    | outArg y => cases hae
  rcases hx with (⟨e, he, hxe⟩ | hx) | ⟨⟨y, t⟩, ⟨e, he, hyt⟩, rfl⟩
  · exact hin e he (List.mem_append_left _ hxe)
  · obtain ⟨a, ha, hax⟩ := List.mem_filterMap.1 hx
    refine mem_foldl_of_mem hstep _ ha ?_
    cases a <;> simp only [Option.some.injEq, reduceCtorEq] at hax <;> subst hax <;>
      exact mem_add.2 (.inr ⟨rfl, hi⟩)
  · exact hin e he (List.mem_append_right _ (List.mem_map.2 ⟨_, hyt, rfl⟩))

/-- A guard avoids `N` when the names `exprOrNondet` collects from it do. -/
private theorem guardAvoid (hN : ∀ x, N x = Bool.true → Strata.Name.isInternal x.name = Bool.true)
    {g : ExprOrNondet Expression} {S : Acc} (hS : Misses N S)
    (hg : ∀ y, y ∈ exprOrNondet {} g → y ∈ S) : guardNamesAvoid N g :=
  namesAvoid_of hN hS fun _ hx hi => hg _ (mem_eon_of_read hx hi _)

/-- A list of expressions avoids `N` when the names `expr` collects from each one do. -/
private theorem exprsAvoid (hN : ∀ x, N x = Bool.true → Strata.Name.isInternal x.name = Bool.true)
    {es : List Expression.Expr} {S : Acc} (hS : Misses N S)
    (he : ∀ e ∈ es, ∀ y, y ∈ expr {} e → y ∈ S) : exprsNamesAvoid N es :=
  fun e hm => namesAvoid_of hN hS fun _ hx hi => he e hm _ (mem_expr_of_read hx hi _)

mutual
/-- A statement avoids `N` when the names `stmt` collects from it do. -/
private theorem stmtAvoid (hN : ∀ x, N x = Bool.true → Strata.Name.isInternal x.name = Bool.true) :
    ∀ s : Statement, Misses N (stmt {} s) → stmtNamesAvoid N s
  | .cmd c, h => cmdAvoid hN c h
  | .block l ss _, h => blockAvoid hN ss fun x hx hm =>
      h x hx (show _ ∈ block (add {} l) ss from ul_new (block_unionLike ss) hm)
  | .ite g ts es _, h =>
    have h' : Misses N (block (block (exprOrNondet {} g) ts) es) := h
    ⟨guardAvoid hN h' fun _ hy => ul_keep (block_unionLike es)
        (ul_keep (block_unionLike ts) hy),
      blockAvoid hN ts fun x hx hm => h' x hx (ul_keep (block_unionLike es)
        (ul_new (block_unionLike ts) hm)),
      blockAvoid hN es fun x hx hm => h' x hx (ul_new (block_unionLike es) hm)⟩
  | .loop g m invs body _, h => by
    have h' : Misses N (block (invs.foldl (fun acc (l, e) => expr (add acc l) e)
        (match (generalizing := false) m with
        | some e => expr (exprOrNondet {} g) e | none => exprOrNondet {} g))
        body) := fun x hx hm => h x hx (by rw [stmt.eq_def]; exact hm)
    have hI := invs_unionLike invs
    have hB := block_unionLike body
    refine ⟨guardAvoid hN h' fun _ hy => ul_keep hB (ul_keep hI
        (ul_keep (optExpr_unionLike m) hy)), exprsAvoid hN h' fun e he y hy => ?_,
      blockAvoid hN body fun x hx hm => h' x hx (ul_new hB hm)⟩
    refine ul_keep hB ?_
    rcases List.mem_append.1 he with he | he
    · rcases m with _ | e'
      · cases he
      · exact ul_keep hI (ul_new (expr_unionLike e') (List.mem_singleton.1 he ▸ hy))
    · obtain ⟨⟨l, e'⟩, hle, rfl⟩ := List.mem_map.1 he
      exact ul_new hI (mem_foldl_of_mem (F := fun acc (l, e) => expr (add acc l) e)
        (fun (l, e) => (expr_unionLike e).comp (add_unionLike l)) _ hle
        (ul_new (expr_unionLike e') hy))
  | .exit _ _, _ => trivial

/-- A list of statements avoids `N` when the names `block` collects from it do. -/
private theorem blockAvoid (hN : ∀ x, N x = Bool.true → Strata.Name.isInternal x.name = Bool.true) :
    ∀ ss : Statements, Misses N (block {} ss) → blockNamesAvoid N ss
  | [], _ => trivial
  | s :: ss, h =>
    have h' : Misses N (block (stmt {} s) ss) := h
    ⟨stmtAvoid hN s fun x hx hm => h' x hx (ul_keep (block_unionLike ss) hm),
      blockAvoid hN ss fun x hx hm => h' x hx (ul_new (block_unionLike ss) hm)⟩
end

/-- The parameter names of a signature that are internal are among the names `signature`
    adds. -/
private theorem mem_signature_of_key {sig : List (CoreIdent × LMonoTy)} {x : Expression.Ident}
    (hx : x ∈ sig.map Prod.fst) (hi : Strata.Name.isInternal x.name = Bool.true) (acc : Acc) :
    x.name ∈ signature acc sig := by
  obtain ⟨⟨y, t⟩, hm, rfl⟩ := List.mem_map.1 hx
  exact mem_foldl_of_mem (F := fun acc (x, t) => monoTy (add acc x.name) t)
    (fun (x, t) => (monoTy_unionLike t).comp (add_unionLike x.name)) acc hm
    (ul_keep (monoTy_unionLike t) (mem_add.2 (.inr ⟨rfl, hi⟩)))

/-- A procedure's contract and structured body avoid `N` when the names `procedure` collects
    from it do. -/
private theorem procAvoid (hN : ∀ x, N x = Bool.true → Strata.Name.isInternal x.name = Bool.true)
    (q : Procedure) (h : Misses N (procedure {} q)) :
    ContractNamesAvoid N q ∧ ∀ ss o, q.body = .structured ss o → blockNamesAvoid N ss := by
  have hB := body_unionLike q.body
  have hPo := checks_unionLike q.spec.postconditions
  have hPr := checks_unionLike q.spec.preconditions
  have hsig : ∀ x : Expression.Ident, x ∈ q.header.inputs.map Prod.fst ++
      q.header.outputs.map Prod.fst → Strata.Name.isInternal x.name = Bool.true →
        x.name ∈ procedure {} q := fun x hx hi =>
    ul_keep hB <| ul_keep hPo <| ul_keep hPr <| ul_keep (addAll_unionLike _) <|
      (List.mem_append.1 hx).elim (ul_keep (signature_unionLike _) <| mem_signature_of_key · hi _)
        (mem_signature_of_key · hi _)
  have hchecks : ∀ e ∈ q.spec.preconditions.toList.map (·.2.expr) ++
      q.spec.postconditions.toList.map (·.2.expr), ∀ y, y ∈ expr {} e →
        y ∈ procedure {} q := fun e he y hy => by
    refine ul_keep hB ?_
    have hstep := fun (lc : String × Procedure.Check) =>
      (expr_unionLike lc.2.expr).comp (add_unionLike lc.1)
    rcases List.mem_append.1 he with he | he <;> obtain ⟨⟨l, c⟩, hlc, rfl⟩ := List.mem_map.1 he
    · exact ul_keep hPo (mem_foldl_of_mem hstep _ hlc (ul_new (expr_unionLike c.expr) hy))
    · exact mem_foldl_of_mem hstep _ hlc (ul_new (expr_unionLike c.expr) hy)
  refine ⟨⟨namesAvoid_of hN h fun x hx hi => ?_, exprsAvoid hN h hchecks⟩, fun ss o hb => ?_⟩
  · simp only [contractEntryNames, List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact hsig x (List.mem_append.2 (.inl hx)) hi
    · exact hsig x (List.mem_append.2 (.inr hx)) hi
    · simp only [Procedure.Header.getInoutParams, getInoutParams] at hx
      obtain ⟨⟨y, t⟩, hm, rfl⟩ :=
        List.mem_map.1 ((congrArg (x ∈ ·) (ListMap.keys_eq_map_fst _)).mp hx)
      exact hsig _ (List.mem_append_left _ (List.mem_map.2 ⟨_, (List.mem_filter.1 hm).1, rfl⟩)) hi
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact nomatch (mkOld_not_internal _).symm.trans hi
  · exact blockAvoid hN ss fun x hx hm => h x hx (ul_new hB (hb ▸ hm))

/-- **A selector of internal names that are not internal names of `p` selects no name `p`
    mentions** (`ProgramNamesUnreserved`). -/
theorem ProgramNamesUnreserved.of_internalNames {p : Program}
    (hN : ∀ x, N x = Bool.true →
      Strata.Name.isInternal x.name = Bool.true ∧ x.name ∉ p.internalNames) :
    ProgramNamesUnreserved N p := by
  have hN₁ := fun x hx => (hN x hx).1
  have hd : ∀ d ∈ p.decls, Misses N (decl {} d) := fun d hd x hx hm =>
    (hN x hx).2 ((Program.mem_internalNames p _).2 ⟨(hN x hx).1, d, hd, hm⟩)
  refine ⟨fun q md hq => procAvoid hN₁ q fun x hx hm => hd _ hq x hx ?_, fun d hdm => ?_⟩
  · exact ul_new (procedure_unionLike q) hm
  · have h := hd d hdm
    match d with
    | .ax a _ =>
      refine exprsAvoid hN₁ h fun e he y hy => ?_
      cases List.mem_singleton.1 he
      exact ul_new (expr_unionLike a.e) hy
    | .distinct n es _ =>
      refine exprsAvoid hN₁ h fun e he y hy => ?_
      exact ul_new (exprs_unionLike es) (mem_foldl_of_mem expr_unionLike _ he hy)
    | .type .. | .lemma .. | .proc .. | .func .. | .recFuncBlock .. =>
      exact fun e he => by simp [entryFormulas] at he

/-- **No name of `p` starts with a prefix that extends the prefix chosen apart from the internal
    names of `p`** (`Program.freshPrefix`) from an internal base `B`: the selector of the names
    starting with one of `pfxs` selects no name `p` mentions. -/
theorem programNamesUnreserved_freshPrefix {p : Program} {B : String} {pfxs : List String}
    (hB : Strata.Name.internalMarker.toList <+: B.toList)
    (hpf : ∀ q ∈ pfxs, (p.freshPrefix B).toList <+: q.toList) :
    ProgramNamesUnreserved (fun x => pfxs.any fun q => q.toList.isPrefixOf x.name.toList) p :=
  ProgramNamesUnreserved.of_internalNames fun x hx => by
    obtain ⟨q, hq, hpre⟩ := List.any_eq_true.1 hx
    have hx' := (hpf q hq).trans (List.isPrefixOf_iff_prefix.1 hpre)
    exact ⟨String.startsWith_string_iff.2 (hB.trans ((Program.freshPrefix_prefix p B).trans hx')),
      fun hm => Bool.eq_false_iff.1 (Program.freshPrefix_free hm)
        (String.startsWith_string_iff.2 hx')⟩

/-- Every candidate `firstUntaken` may return has a property when all of them have it. -/
private theorem firstUntaken_of_forall {P : String → Prop} {taken : String → Bool}
    {cand : Nat → String} (h : ∀ k, P (cand k)) :
    ∀ fuel i, P (Strata.Name.firstUntaken taken cand fuel i)
  | 0, i => h i
  | fuel + 1, i => by
    unfold Strata.Name.firstUntaken
    split
    · exact firstUntaken_of_forall h fuel (i + 1)
    · exact h i

/-- **The prefix `Program.freshPrefix` chooses holds no `@` when its base holds none**: it is the
    base followed by underscores. -/
theorem Program.freshPrefix_no_at {p : Program} {B : String} (hB : '@' ∉ B.toList) :
    '@' ∉ (p.freshPrefix B).toList :=
  firstUntaken_of_forall (P := fun q => '@' ∉ q.toList) (fun k h => by
    simp only [String.toList_append, String.toList_ofList, List.mem_append,
      List.mem_replicate] at h
    exact h.elim hB fun h => absurd h.2 (by decide)) _ _

end Core.Specification.Analysis.WPPipeline

end -- public section
