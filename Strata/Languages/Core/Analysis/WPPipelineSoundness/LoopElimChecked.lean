/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.NamesAvoid

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.FactoryTransportFilter
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.LoopElim
public import Strata.Languages.Core.Analysis.WPPipelineSoundness
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.PrefixesRecordedDef
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.ConstsNoData
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.StmtsOkReads
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.LoopElim
import Strata.Languages.Core.Analysis.WPPipelineSoundness.SeqTotalizeRun
import Strata.Languages.Core.Analysis.WPPipelineSoundness.MonomorphizeClosure
import all Strata.Transform.LoopElim
import all Strata.Transform.MonomorphizeFunctions
import all Strata.DL.Imperative.Stmt
import all Strata.DL.Imperative.Cmd
import all Strata.DL.Imperative.CmdCallFormals
import all Strata.DL.Lambda.LExpr
import all Strata.Languages.Core.Statement
import all Strata.Languages.Core.Expressions
import all Strata.Languages.Core.Program
import all Strata.Languages.Core.Procedure

/-! # Loop elimination keeps the facts of type checking in the bodies it rewrites

Loop elimination replaces each loop by its passive encoding: two blocks of havocs over the
loop-carried variables, the guard assumed and its negation assumed, and the body with its loops
eliminated. The encoding reads the guard's variables, modifies only variables the body modifies,
defines what the body defines, and adds the Boolean negation `Bool.Not` and the literal `true`.
So it keeps the expressions and assignments the ground instances read (`stmtsOk_of_blockRel`)
and the constants (`loopElimPhase_constsNoData`). Its negation is the factory's monomorphic
`Bool.Not`, which monomorphization instantiates at every annotation, when the invariant of the
totalized segment holds (`loopElimPhase_opsInstantiable`). So the phase keeps the facts of type
checking in its bodies: operators annotated at instances of their functions and ground instances
reading only their parameters and locals (`loopElim_checkedBodiesKeptInv`).

Key theorems: `loopElim_checkedBodiesKeptInv`, `loopElimPhase_constsNoData`,
`loopElimPhase_opsInstantiable`, `loopElimPhase_groundInstancesScoped`, `stmtsOk_of_blockRel`,
`getConsts_not`, `opNodes_not`, `exprOk_not`, `lookup_eraseBody`,
`boolNot_of_startFactoryKept`. -/

public section

namespace Core.Specification.Analysis.WPPipeline.LoopElim

open Core Imperative Lambda Core.Logic

variable {lp : String}

/-! ## Boolean negation -/

/-- The constants of a negation hold no datatype value when those of the negated expression do
    not. -/
theorem getConsts_not {g : Expression.Expr}
    (h : ∀ c ∈ LExpr.getConsts g, c.hasData = Bool.false) :
    ∀ c ∈ LExpr.getConsts (HasBoolOps.not (P := Expression) g), c.hasData = Bool.false := by
  rcases not_cases g with ⟨m, b, rfl, he⟩ | he <;> rw [he]
  · intro c hc
    simp only [LExpr.getConsts, List.mem_cons, List.not_mem_nil, or_false] at hc
    exact hc ▸ rfl
  · simpa [LExpr.getConsts] using h

/-- An operator node of a negation is one of the negated expression or `Bool.Not` at
    `bool → bool`. -/
theorem opNodes_not (g : Expression.Expr) :
    ∀ x ∈ opNodes (HasBoolOps.not (P := Expression) g),
      x ∈ opNodes g ∨ x = (⟨"Bool.Not", ()⟩, some (LMonoTy.arrow .bool .bool)) := by
  rcases not_cases g with ⟨m, b, rfl, he⟩ | he <;> rw [he]
  · exact nofun
  · exact fun x hx => (List.mem_append.1 hx).symm.imp_right List.mem_singleton.1

/-- A negation reads the free variables and type variables of the negated expression. -/
theorem exprOk_not {X : Expression.Ident → Prop} {A : String → Prop} {g : Expression.Expr}
    (h : ExprOk X A g) : ExprOk X A (HasBoolOps.not (P := Expression) g) := by
  rcases not_cases g with ⟨m, b, rfl, he⟩ | he <;> rw [he]
  · exact ⟨fun _ hp => by simp at hp, fun _ ha => by
      simp [Lambda.annotTyVars] at ha⟩
  · refine ⟨fun p hp => h.1 p (by simpa [LExpr.freeVars] using hp), fun a ha => h.2 a ?_⟩
    simpa [Lambda.annotTyVars, Lambda.exprAnnotTys, LMonoTy.freeVars, LMonoTys.freeVars] using ha

/-! ## What a ground instance reads -/

/-- Havocs read no expression. -/
private theorem readsOfB_havocs (M : List Expression.Ident) (md : MetaData Expression) :
    readsOfB (M.map fun n => Stmt.cmd (P := Expression)
      (HasHavoc.havoc (P := Expression) (CmdT := Command) n md)) = [] :=
  M.rec rfl fun _ _ ih => ih

/-- The commands of havocs are the havocs. -/
private theorem stmtsCmds_havocs (M : List Expression.Ident) (md : MetaData Expression) :
    stmtsCmds (M.map fun n => Stmt.cmd (P := Expression)
      (HasHavoc.havoc (P := Expression) (CmdT := Command) n md)) =
      M.map fun x => .cmd (.set x .nondet md) :=
  M.rec rfl fun _ _ ih => congrArg (_ :: ·) ih

/-- Havocs read no variable. -/
private theorem getVars_havocs (M : List Expression.Ident) (md : MetaData Expression) :
    Block.getVars (M.map fun n => Stmt.cmd (P := Expression)
      (HasHavoc.havoc (P := Expression) (CmdT := Command) n md)) = [] :=
  M.rec rfl fun _ _ ih => ih

/-- The expressions the passive encoding of a loop reads: its guard, the negated guard or
    `true`, and those of the body with its loops eliminated. -/
private theorem readsOf_loopPassive (n : String) (g : ExprOrNondet Expression)
    (M : List Expression.Ident) (body' : Statements) (md : MetaData Expression) :
    ∀ e ∈ readsOf (Stmt.loopPassive lp n g M body' md), e ∈ g.toList ∨ e ∈ readsOfB body' ∨
      e = HasBool.tt (P := Expression) ∨ ∃ g',
          g = .det g' ∧ e = HasBoolOps.not (P := Expression) g' := by
  intro e he
  have hh : stmtsCollect _ _ _ = [] := readsOfB_havocs M md
  cases g <;>
    simp only [readsOf, Stmt.loopPassive, LoopElim.havocBlock, LoopElim.enterAssume,
      LoopElim.exitAssume, stmtCollect, stmtOwnCollect, stmtsCollect, hh, List.cons_append,
      List.nil_append, List.append_nil, HasPassiveCmds.assume, cmdCollect,
      CmdExt.initTypes, Statement.cmdTyArgs, Statement.cmdExprs, Cmd.readExprs,
      List.flatMap_nil, List.flatMap_cons, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, ExprOrNondet.toList] at he ⊢ <;> grind

/-- The commands of the passive encoding of a loop: those of the body with its loops
    eliminated, havocs of the loop-carried variables, and assumptions. -/
private theorem cmds_loopPassive (n : String) (g : ExprOrNondet Expression)
    (M : List Expression.Ident) (body' : Statements) (md : MetaData Expression) :
    ∀ c ∈ stmtCmds (Stmt.loopPassive lp n g M body' md), c ∈ stmtsCmds body' ∨
      (∃ x ∈ M, c = .cmd (.set x .nondet md)) ∨ ∃ l e, c = .cmd (.assume l e md) := by
  intro c hc
  have hh := stmtsCmds_havocs M md
  cases g <;>
    simp only [Stmt.loopPassive, LoopElim.havocBlock, LoopElim.enterAssume, LoopElim.exitAssume,
      stmtCmds, stmtsCmds, hh, List.cons_append, List.nil_append,
      List.append_nil, HasPassiveCmds.assume, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map] at hc ⊢ <;> grind

/-- The variables the passive encoding of a loop reads: its guard's and those of the body with
    its loops eliminated. -/
private theorem getVars_loopPassive (n : String) (g : ExprOrNondet Expression)
    (M : List Expression.Ident) (body' : Statements) (md : MetaData Expression) :
    ∀ x ∈ Stmt.getVars (Stmt.loopPassive lp n g M body' md),
      x ∈ g.getVars ∨ x ∈ Block.getVars body' := by
  intro x hx
  have hh := getVars_havocs M md
  have hn := fun g => Core.not_getFvars g x
  cases g <;>
    simp only [Stmt.loopPassive, LoopElim.havocBlock, LoopElim.enterAssume, LoopElim.exitAssume,
      Stmt.getVars, Block.getVars, hh, List.cons_append, List.nil_append, List.append_nil,
      HasPassiveCmds.assume, HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars,
      ExprOrNondet.getVars, List.mem_append, HasBool.tt, Core.true, LExpr.boolConst,
      HasFvars.getFvars, LExpr.LExpr.getVars] at hx hn ⊢ <;> grind

mutual
/-- A property of expressions closed under negation and true of `true` holds of every
    expression a statement with its loops eliminated reads when it does of the statement's. -/
private theorem reads_of_stmtRel {P : Expression.Expr → Prop}
    (hnot : ∀ g, P g → P (HasBoolOps.not (P := Expression) g))
    (htt : P (HasBool.tt (P := Expression))) {s s' : Statement} :
    Imperative.LoopElim.StmtRel lp s s' → (∀ e ∈ readsOf s, P e) → ∀ e ∈ readsOf s', P e
  | .cmd _, h => h
  | .exit _ _, h => h
  | .block hb, h => by
    simp only [readsOf, stmtCollect, stmtOwnCollect, List.nil_append] at h ⊢
    exact reads_of_blockRel hnot htt hb h
  | .ite ht he, h => by
    simp only [readsOf, stmtCollect, stmtOwnCollect, List.mem_append] at h ⊢
    rintro e (he' | he' | he')
    · exact h e (.inl he')
    · exact reads_of_blockRel hnot htt ht (fun e he => h e (.inr (.inl he))) e he'
    · exact reads_of_blockRel hnot htt he (fun e he => h e (.inr (.inr he))) e he'
  | @Imperative.LoopElim.StmtRel.loop _ _ _ _ _ g body body' md n hb _, h => by
    simp only [readsOf, stmtCollect, stmtOwnCollect, Statement.loopExprs, List.mem_append,
      Option.toList_none, List.map_nil, List.append_nil, List.flatMap_singleton'] at h
    have hg : ∀ e ∈ g.toList, P e := fun e he => h e (.inl (by simpa using he))
    intro e he
    rcases readsOf_loopPassive n g _ body' md e he with he | he | rfl | ⟨g', rfl, rfl⟩
    · exact hg e he
    · exact reads_of_blockRel hnot htt hb (fun e he => h e (.inr he)) e he
    · exact htt
    · exact hnot g' (hg g' (List.mem_singleton_self _))

/-- A property of expressions closed under negation and true of `true` holds of every
    expression a list with its loops eliminated reads when it does of the list's. -/
private theorem reads_of_blockRel {P : Expression.Expr → Prop}
    (hnot : ∀ g, P g → P (HasBoolOps.not (P := Expression) g))
    (htt : P (HasBool.tt (P := Expression))) {ss ss' : Statements} :
    Imperative.LoopElim.BlockRel lp ss ss' → (∀ e ∈ readsOfB ss, P e) → ∀ e ∈ readsOfB ss', P e
  | .nil, _ => fun _ h => nomatch h
  | .cons hs hr, h => by
    simp only [readsOfB, stmtsCollect, List.mem_append] at h ⊢
    rintro e (he | he)
    · exact reads_of_stmtRel hnot htt hs (fun e he => h e (.inl he)) e he
    · exact reads_of_blockRel hnot htt hr (fun e he => h e (.inr he)) e he
end

mutual
/-- A command of a statement with its loops eliminated is one of the statement, a havoc of a
    variable the statement modifies, or an assumption. -/
private theorem cmds_of_stmtRel {s s' : Statement} : Imperative.LoopElim.StmtRel lp s s' →
    ∀ c ∈ stmtCmds s', c ∈ stmtCmds s ∨
      (∃ x md, c = .cmd (.set x .nondet md) ∧ x ∈ Stmt.modifiedVars s) ∨
      ∃ l e md, c = .cmd (.assume l e md)
  | .cmd _ => fun _ h => .inl h
  | .exit _ _ => fun _ h => .inl h
  | .block hb => fun c hc => cmds_of_blockRel hb c hc
  | .ite ht he => fun c hc => by
    simp only [stmtCmds, Stmt.modifiedVars, List.mem_append] at hc ⊢
    rcases hc with hc | hc
    · exact (cmds_of_blockRel ht c hc).imp .inl
        (.imp_left fun ⟨x, md, h1, h2⟩ => ⟨x, md, h1, .inl h2⟩)
    · exact (cmds_of_blockRel he c hc).imp .inr
        (.imp_left fun ⟨x, md, h1, h2⟩ => ⟨x, md, h1, .inr h2⟩)
  | @Imperative.LoopElim.StmtRel.loop _ _ _ _ _ g body body' md n hb _ => fun c hc => by
    rcases cmds_loopPassive n g _ body' md c hc with hc | ⟨x, hx, rfl⟩ | ⟨l, e, rfl⟩
    · exact cmds_of_blockRel hb c hc
    · exact .inr (.inl ⟨x, md, rfl, (List.mem_filter.1 hx).1⟩)
    · exact .inr (.inr ⟨l, e, md, rfl⟩)

/-- A command of a list with its loops eliminated is one of the list, a havoc of a variable the
    list modifies, or an assumption. -/
private theorem cmds_of_blockRel {ss ss' : Statements} : Imperative.LoopElim.BlockRel lp ss ss' →
    ∀ c ∈ stmtsCmds ss', c ∈ stmtsCmds ss ∨
      (∃ x md, c = .cmd (.set x .nondet md) ∧ x ∈ Block.modifiedVars ss) ∨
      ∃ l e md, c = .cmd (.assume l e md)
  | .nil => fun _ h => nomatch h
  | .cons hs hr => fun c hc => by
    simp only [stmtsCmds, Block.modifiedVars, List.mem_append] at hc ⊢
    rcases hc with hc | hc
    · exact (cmds_of_stmtRel hs c hc).imp .inl
        (.imp_left fun ⟨x, md, h1, h2⟩ => ⟨x, md, h1, .inl h2⟩)
    · exact (cmds_of_blockRel hr c hc).imp .inr
        (.imp_left fun ⟨x, md, h1, h2⟩ => ⟨x, md, h1, .inr h2⟩)
end

mutual
/-- A statement with its loops eliminated reads only variables the statement reads. -/
private theorem getVars_of_stmtRel {s s' : Statement} : Imperative.LoopElim.StmtRel lp s s' →
    ∀ x ∈ Stmt.getVars s', x ∈ Stmt.getVars s
  | .cmd _ => fun _ h => h
  | .exit _ _ => fun _ h => h
  | .block hb => fun x hx => getVars_of_blockRel hb x hx
  | .ite ht he => fun x hx => by
    simp only [Stmt.getVars, List.mem_append] at hx ⊢
    exact hx.imp (Or.imp_right (getVars_of_blockRel ht x)) (getVars_of_blockRel he x)
  | @Imperative.LoopElim.StmtRel.loop _ _ _ _ _ g body body' md n hb _ => fun x hx => by
    simp only [Stmt.getVars, List.mem_append]
    exact (getVars_loopPassive n g _ body' md x hx).imp (fun h => .inl (.inl h))
      (getVars_of_blockRel hb x)

/-- A list with its loops eliminated reads only variables the list reads. -/
private theorem getVars_of_blockRel {ss ss' : Statements} : Imperative.LoopElim.BlockRel lp ss ss' →
    ∀ x ∈ Block.getVars ss', x ∈ Block.getVars ss
  | .nil => fun _ h => h
  | .cons hs hr => fun x hx => by
    simp only [Block.getVars, List.mem_append] at hx ⊢
    exact hx.imp (getVars_of_stmtRel hs x) (getVars_of_blockRel hr x)
end

/-- Eliminating the loops of a list reading only `X` and `A` keeps it reading only them, when
    the variables it modifies are in `X`. -/
theorem stmtsOk_of_blockRel {X : Expression.Ident → Prop} {A : String → Prop}
    {ss ss' : Statements} (hr : Imperative.LoopElim.BlockRel lp ss ss') (h : StmtsOk X A ss)
    (hm : ∀ x ∈ Block.modifiedVars ss, X x) : StmtsOk X A ss' := by
  refine ⟨reads_of_blockRel (P := ExprOk X A) (fun _ => exprOk_not)
    ⟨fun _ hp => by simp [HasBool.tt, Core.true, LExpr.boolConst] at hp, fun _ ha => by
      simp [HasBool.tt, Core.true, LExpr.boolConst, Lambda.annotTyVars] at ha⟩ hr h.1,
    fun c hc x e md he => ?_⟩
  rcases cmds_of_blockRel hr c hc with hc | ⟨y, md', rfl, hy⟩ | ⟨l, e', md', rfl⟩
  · exact h.2 c hc x e md he
  · cases he
    exact hm x hy
  · cases he

/-! ## The phase -/

/-- The literal `true` holds no datatype value. -/
private theorem tt_consts :
    ∀ c ∈ LExpr.getConsts (HasBool.tt (P := Expression)), c.hasData = Bool.false :=
  fun _ hc => by
    simp only [HasBool.tt, Core.true, LExpr.boolConst, LExpr.getConsts.eq_1, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    exact hc ▸ rfl

/-- **The loop-elimination phase keeps every constant free of datatype values**
    (`ProgramConstsNoDataP`): the encoding of a loop adds only Boolean literals. -/
theorem loopElimPhase_constsNoData {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p') (hp : ProgramConstsNoDataP p) :
    ProgramConstsNoDataP p' := by
  refine ⟨fun d' hd' e he => ?_, fun q' md' ss₁ o₁ hq' hb₁ e he => ?_⟩
  · obtain ⟨d, hd, ⟨q, md, ss, ss', o, rfl, hb, hr, rfl⟩ | ⟨-, rfl⟩⟩ := loopElimPhase_decl h hd'
    · exact hp.1 _ hd e (by simpa [Decl.ownExprs, hb] using he)
    · exact hp.1 d' hd e he
  · obtain ⟨d, hd, ⟨q, md, ss, ss', o, rfl, hb, hr, he'⟩ | ⟨-, rfl⟩⟩ := loopElimPhase_decl h hq'
    · cases he'
      obtain ⟨rfl, rfl⟩ : ss' = ss₁ ∧ o = o₁ := by simpa using hb₁
      have h2 := hp.2 q md' ss o hd hb
      simp only [List.mem_append] at he
      rcases he with (he | he) | he
      · rw [Statements.allExprs] at he
        refine exprs_of_blockRel (P := fun e => ∀ c ∈ LExpr.getConsts e, c.hasData = Bool.false)
          (fun _ => getConsts_not) tt_consts hr (fun e' he' => h2 e' ?_) e he
        rw [Statements.allExprs]
        exact List.mem_append_left _ (List.mem_append_left _ he')
      · exact h2 e (List.mem_append_left _ (List.mem_append_right _ he))
      · exact h2 e (List.mem_append_right _ he)
    · exact hp.2 q' md' ss₁ o₁ hd hb₁ e he

/-- One declaration's step of monomorphization's index of polymorphic functions. -/
private def idxStep (acc : Std.HashMap String Function × Std.HashMap String Nat)
    (x : Decl × Nat) : Std.HashMap String Function × Std.HashMap String Nat :=
  match x.1 with
  | .func f _ => MonomorphizeFunctions.collectPolymorphicFuncDecls.insertIfPoly acc x.2 f
  | .recFuncBlock fs _ => fs.foldl (init := acc) fun acc f =>
    MonomorphizeFunctions.collectPolymorphicFuncDecls.insertIfPoly acc x.2 f
  | _ => acc

/-- **Monomorphization's index of polymorphic functions reads no procedure body**: two programs
    equal up to their procedure bodies look every name up alike. -/
theorem lookup_eraseBody {p p' : Program} (hd : p.decls.map eraseBody = p'.decls.map eraseBody)
    (F : Lambda.Factory CoreLParams) (n : String) :
    (MonomorphizeFunctions.collectPolymorphicFuncDecls p' F).lookup F n =
      (MonomorphizeFunctions.collectPolymorphicFuncDecls p F).lookup F n := by
  have key : ∀ ds : List Decl, ds.zipIdx.foldl idxStep ({}, {}) =
      (ds.map eraseBody).zipIdx.foldl idxStep ({}, {}) := fun ds => by
    rw [List.zipIdx_map, List.foldl_map]
    congr 1
    funext acc ⟨d, _⟩
    cases d <;> rfl
  have e := (key p'.decls).trans ((congrArg (fun ds => ds.zipIdx.foldl idxStep ({}, {}))
    hd.symm).trans (key p.decls).symm)
  unfold MonomorphizeFunctions.PolymorphicFuncDecls.lookup
  rw [show (MonomorphizeFunctions.collectPolymorphicFuncDecls p' F).functionByName = _ from
      congrArg Prod.fst e,
    show (MonomorphizeFunctions.collectPolymorphicFuncDecls p' F).declIdxByName = _ from
      congrArg Prod.snd e]
  rfl

open Core.SeqTotalize (totalizeFactory_getElem? totLF) in
/-- A state keeping the start factory, totalized or not, has Core's Boolean negation as its
    function `Bool.Not`. -/
theorem boolNot_of_startFactoryKept {moreFns : Lambda.Factory CoreLParams}
    {s : Transform.CoreTransformState} {t : Bool} (h : StartFactoryKept moreFns t Bool.false s) :
    s.factory["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func := by
  obtain ⟨F₀, hF₀, hk⟩ := h
  have hb : F₀["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func := by
    rw [Lambda.FactoryG.getElem?_addFactory hF₀, coreFactory_boolNot]
    rfl
  have hm : (Lambda.boolNotFunc (T := CoreLParams)).func.name.name ∈ Core.Factory :=
    Lambda.FactoryG.getElem?_some_implies_mem coreFactory_boolNot
  cases t
  · exact hk _ _ hb (.inl rfl)
  · exact hk _ (Lambda.boolNotFunc (T := CoreLParams)).func
      (by simp only [ite_true]; rw [totalizeFactory_getElem?, hb]; simp [totLF, hm])
      (.inl rfl)

/-- **The loop-elimination phase keeps every operator node monomorphization indexes annotated at
    an instance of its function** (`ProgOpsInstantiable`), when the state's `Bool.Not` is Core's
    negation and no program function is named like a function of the state's factory: the
    negations the encoding adds name the monomorphic `Bool.Not` at its signature. -/
theorem loopElimPhase_opsInstantiable {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p')
    (hnot : s.factory["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func)
    (hfn : ∀ d ∈ p.decls, ∀ f ∈ d.funcs, s.factory[f.name.name]? = none)
    (hp : ProgOpsInstantiable s p) : ProgOpsInstantiable s' p' := by
  let Inst : Expression.Expr → Prop := fun e => ∀ x ∈ opNodes e, ∀ fdef src,
    (MonomorphizeFunctions.collectPolymorphicFuncDecls p s.factory).lookup s.factory x.1.name =
      some (fdef, src) → (MonomorphizeFunctions.getTypeSubstitution fdef x.2).isSome
  have hnotI : ∀ g, Inst g → Inst (HasBoolOps.not (P := Expression) g) := by
    intro g hg x hx fdef src hl
    rcases opNodes_not g x hx with hx | rfl
    · exact hg x hx fdef src hl
    · rcases lookup_some hl with ⟨didx, d, -, hdd, hf, hn⟩ | ⟨-, lf, hlf, rfl⟩
      · cases (hn ▸ hfn d (List.mem_of_getElem? hdd) fdef hf :).symm.trans hnot
      · cases hlf.symm.trans hnot
        rfl
  have htt : Inst (HasBool.tt (P := Expression)) := nofun
  intro d' hd' e he x hx fdef src hl
  rw [loopElimPhase_factory h, lookup_eraseBody (loopElimPhase_eraseBody h)] at hl
  obtain ⟨d, hd, ⟨q, md, ss, ss', o, rfl, hb, hr, rfl⟩ | ⟨-, rfl⟩⟩ := loopElimPhase_decl h hd'
  · simp only [Decl.statements, Body.statements, List.mem_append] at he
    rcases he with he | he
    · rw [Statements.allExprs] at he
      refine exprs_of_blockRel (P := Inst) hnotI htt hr (fun e' he' => hp _ hd e' ?_) e he x hx
        fdef src (loopElimPhase_factory h ▸ hl)
      simp only [Decl.statements, Body.statements, hb, Statements.allExprs]
      exact List.mem_append_left _ he'
    · refine hp _ hd e (List.mem_append_right _ ?_) x hx fdef src (loopElimPhase_factory h ▸ hl)
      simpa [Decl.ownExprs, hb] using he
  · exact hp d' hd e he x hx fdef src (loopElimPhase_factory h ▸ hl)

/-- **The loop-elimination phase keeps the ground instances of the polymorphic procedures reading
    only their parameters and locals** (`GroundInstancesScoped`): eliminating loops commutes with
    instantiation, keeps the variables a body defines, and reads and assigns only what the body
    reads and modifies. -/
theorem loopElimPhase_groundInstancesScoped {s s' : Transform.CoreTransformState}
    {p p' : Program} (h : loopElimPipelinePhase.Runs s p s' p') (hp : GroundInstancesScoped p) :
    GroundInstancesScoped p' := by
  intro q' md' hq' hta tys qi' hi hg body opq hb'
  obtain ⟨d, hd, ⟨q, md, ss, ss', o, rfl, hb, hr, he⟩ | ⟨-, rfl⟩⟩ := loopElimPhase_decl h hq'
  · cases he
    obtain ⟨S, qi, hqi, hqb, rfl⟩ := instantiateTypes_of_blockRel' hb hr hi
    obtain ⟨rfl, rfl⟩ : mapStmtsTys (LMonoTy.subst S) ss' = body ∧ o = opq := by simpa using hb'
    obtain ⟨h1, h2, h3, h4⟩ := hp q md' hd hta tys qi hqi hg _ o hqb
    have hr' := hr.mapStmtsTys_subst S
    have hiv : InstVars { qi with body := .structured (mapStmtsTys (LMonoTy.subst S) ss') o }
        (mapStmtsTys (LMonoTy.subst S) ss') = InstVars qi (mapStmtsTys (LMonoTy.subst S) ss) :=
      funext fun x => propext (or_congr Iff.rfl (hr'.mem_definedVars false x))
    rw [hiv]
    exact ⟨stmtsOk_of_blockRel hr' h1 fun x hx => h2 x (List.mem_append_right _ hx),
      fun x hx => h2 x (List.mem_append.2 ((List.mem_append.1 hx).imp
        (getVars_of_blockRel hr' x) (modifiedVars_of_blockRel hr' x))),
      h3, hr'.fvarTypesWellAnnotated Core.not_getTypedFvars
        Core.true_getTypedFvars h4⟩
  · exact hp q' md' hd hta tys qi' hi hg body opq hb'

/-- **Loop elimination keeps the facts of type checking in the bodies it rewrites**: a run of the
    loop-elimination phase from the invariant of the totalized segment ends in a program that
    annotates every operator node monomorphization indexes at an
    instance of its function (`ProgOpsInstantiable`), and whose ground instances read only their
    parameters and locals (`GroundInstancesScoped`). -/
theorem loopElim_checkedBodiesKeptInv {moreFns : Lambda.Factory CoreLParams}
    {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p') (hI : Inv moreFns .totalized s p) :
    ProgOpsInstantiable s' p' ∧ GroundInstancesScoped p' := by
  obtain ⟨hb, hsk, -, -, -, -, -, -, -, hct, -⟩ := hI
  exact ⟨loopElimPhase_opsInstantiable h (boolNot_of_startFactoryKept hsk.1) hb.funcNamesNotInState
      hct.opsInstantiable,
    loopElimPhase_groundInstancesScoped h hct.groundInstancesScoped⟩

end Core.Specification.Analysis.WPPipeline.LoopElim
