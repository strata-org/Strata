/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.PassiveVCGenCoreProgram
import all Strata.Transform.PassiveVCGenCoreProgram
public import Strata.Languages.Core.StatementProps
public import Strata.Languages.Core.PathExplorer.TreeRun
public import Strata.Languages.Core.SymExecTreeProps
public import Strata.Languages.Core.PathExplorer.OblProc
import all Strata.DL.Imperative.Cmd
import all Strata.DL.Imperative.Stmt
import all Strata.Languages.Core.Statement
import all Strata.Languages.Core.SymExecTreeProps
import Strata.Languages.Core.InstExprTyping
import all Strata.Languages.Core.Verifier
import all Strata.DL.Lambda.LTy
import Strata.Transform.PassiveVC.Gate
import Strata.Util.ListUtilsProps

/-! # The declarations of an obligation procedure

`PassiveVC.obligationVars` lists the variables an obligation procedure's expressions read and
do not declare, each at the annotation of its first occurrence. When every free variable of the
expressions is annotated, it succeeds (`PassiveVC.obligationVars_ok_of_annotated`, in
`PassiveVC/Gate`), with distinct names, none declared, each annotated as at some occurrence, and
every undeclared variable of the expressions among them (`PassiveVC.obligationVars_spec`).

For a shaped, typed run with an empty root start, the names `obligationVars` finds declare the
obligation procedure's statements and suit its tree (`TreeVarsOK`, `tree_blockVarDecls`), from
what the tree program writes (`treeStmts_writes`, in `SymExecTreeProps`).
-/

namespace Core.SymExec

open Imperative Lambda

/-! ## The declarations of the obligation procedure -/

/-- A command of a flattened list of blocks is one of a block. -/
private theorem deepIn_flatten {c : Command} :
    ∀ {L : List (List Statement)}, CmdDeepIn c L.flatten → ∃ b ∈ L, CmdDeepIn c b
  | [], h => by cases h
  | b :: L, h => by
    rw [List.flatten_cons] at h
    rcases CmdDeepIn.append_iff.1 h with h | h
    · exact ⟨b, List.mem_cons_self .., h⟩
    · obtain ⟨b', hb', h'⟩ := deepIn_flatten h
      exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩

/-- A command of a point's entries is the declaration of one of its definitions or the `assume`
    of one of its path-condition entries. -/
private theorem mem_entryCmds {pc : List PCEntry} {a : Nat} {defs : List Def}
    {b : Nat} {c : Command} (h : c ∈ entryCmds pc a defs b) :
    (∃ d ∈ defs, c ∈ defCmds d) ∨ ∃ q ∈ pc, c = CmdExt.cmd (Cmd.assume q.1 q.2.1 q.2.2) := by
  simp only [entryCmds, List.mem_append, List.mem_flatMap, List.mem_reverse, List.mem_map] at h
  rcases h with ⟨d, hd, hc⟩ | ⟨q, hq, rfl⟩
  · exact Or.inl ⟨d, List.mem_of_mem_take hd, hc⟩
  · exact Or.inr ⟨q, List.mem_of_mem_take hq, rfl⟩

/-- A definition's command declares its symbol at its value. -/
private theorem mem_defCmds {d : Def} {c : Command} (h : c ∈ defCmds d) :
    ∃ m x ty, d.sym = .read m x (some ty) ∧
      c = CmdExt.cmd (Cmd.init x (Lambda.LTy.forAll [] ty) (.det d.value) #[]) := by
  unfold defCmds at h
  split at h
  · rename_i m x ty hs
    simp only [List.mem_singleton] at h
    exact ⟨m, x, ty, hs, h⟩
  · cases h

/-- The names `vars` declared for the statements `ss` of the obligation procedure of `r`: distinct
    names `ss` does not define, covering every name of an expression of `ss` it does not define;
    and the names `ss` defines are those of the tree's definitions (`TreeD`). -/
public structure TreeVarsOK (r : Result) (ss : List Statement)
    (vars : List (CoreIdent × LMonoTy)) : Prop where
  nodup : (vars.map (·.1)).Nodup
  notDefined : ∀ p ∈ vars, p.1 ∉ Block.definedVars ss false
  occurs : ∀ p ∈ vars, ∃ e ∈ stmtsCollect (fun e => [e]) (fun _ => []) ss,
    (p.1, some p.2) ∈ LExpr.freeVars e
  covers : ∀ e ∈ stmtsCollect (fun e => [e]) (fun _ => []) ss, ∀ p ∈ LExpr.freeVars e,
    p.1 ∉ Block.definedVars ss false → ∃ ty, (p.1, ty) ∈ vars
  definedTree : ∀ x ∈ Block.definedVars ss false, TreeD r.nodes x
  treeDefined : ∀ x, TreeD r.nodes x → x ∈ Block.definedVars ss false
  /-- A set of names giving each name one annotation holds every free variable of an
      expression of `ss` and every symbol of a definition of the tree. -/
  good : ∃ Good : NameSet, KnownFunctional Good ∧
    (∀ e ∈ stmtsCollect (fun e => [e]) (fun _ => []) ss, ∀ p ∈ LExpr.freeVars e, Good p) ∧
    ∀ d, TreeDef r.nodes d → ∀ p ∈ LExpr.freeVars d.sym, Good p

/-- **The declarations of the obligation procedure suit its tree.** For a run whose tree is
    shaped without merged continuations, with an empty root start, and typed (`RunTyped`), and
    axioms without free variables, the obligation procedure's statements (the axioms' `assume`s
    and the tree program, then one block per check no path reached) are declared by
    `blockVarDecls pn` at the names `vars` that `obligationVars` finds, and those suit the tree for
    the names of its definitions (`OblDeclsOK`) under every factory, and meet `TreeVarsOK`. -/
public theorem tree_blockVarDecls {pre : String} {r : Result} (pn : String)
    (hts : TreeShaped r.nodes) (hnc : NoCont r.nodes)
    (hroot : ∀ n, r.nodes[0]? = some n → n.startSnap = ([], []))
    (hty : RunTyped pre r.nodes r.unreached) (axioms : List PCEntry)
    (hcl : ∀ a ∈ axioms, LExpr.freeVars a.2.1 = []) :
    ∃ vars : List (CoreIdent × LMonoTy),
      blockVarDecls pn (((axioms.map (fun (l, e, md) => Statement.assume l e md)) ++
        r.treeStmts) :: symExecRestBlocks axioms r).flatten = vars.map PassiveVC.obVarDecl ∧
      TreeVarsOK r (((axioms.map (fun (l, e, md) => Statement.assume l e md)) ++ r.treeStmts) ::
        symExecRestBlocks axioms r).flatten vars ∧
      ∀ M : Expression.Factory, OblDeclsOK (TreeD r.nodes) M r vars := by
  obtain ⟨G, Dg, N, hpts, -, hdg, hkf, hdead⟩ := hty
  obtain ⟨hwr, hchk⟩ := treeStmts_writes hts hnc
  let axA : List Statement := axioms.map (fun (l, e, md) => Statement.assume l e md)
  let rest := symExecRestBlocks axioms r
  let ss := ((axA ++ r.treeStmts) :: rest).flatten
  have hss : ss = axA ++ r.treeStmts ++ rest.flatten := by simp [ss]
  have haxA :
      axA = (axioms.map (fun a => CmdExt.cmd (Cmd.assume a.1 a.2.1 a.2.2))).map Stmt.cmd := by
    simp only [axA, List.map_map]; rfl
  have hflatT := (nodeStmts_sound r hnc r.nodes.size 0 ([], [])).1
  have hflat : FlatStmts ss := by
    rw [hss]
    refine ((haxA ▸ FlatStmts.cmds _).append (treeStmts_eq r ▸ hflatT)).append ?_
    have hrestF : ∀ us : List Obl, FlatStmts ((us.map (symExecBlock axA)).flatten) := by
      intro us
      induction us with
      | nil => exact .nil
      | cons o us ih =>
        simp only [List.map_cons, List.flatten_cons, symExecBlock]
        refine FlatStmts.append ?_ ih
        rw [newEntries_eq, checkStmt_eq]
        exact ((haxA ▸ FlatStmts.cmds _).append (FlatStmts.cmds _)).append (.cmd .nil)
    exact hrestF _
  -- Names of `G` or `Dg` are annotated, at one annotation each.
  let Good : NameSet := fun p => G p ∨ Dg p
  -- Every point's definitions are the tree's, and each is a symbol in `Dg`.
  have hptDefs : ∀ (i : Nat) (n : Node), r.nodes[i]? = some n → ∀ d,
      (d ∈ n.startDefs ∨ ∃ o ∈ n.obls.toList, d ∈ o.defs) → ∀ p ∈ LExpr.freeVars d.sym, Dg p :=
    fun i n hi d hd => hdg d ⟨i, n, hi, hd⟩
  -- A command of the obligation procedure mentions only good names and declares only names of
  -- the tree's definitions.
  have hcmd : ∀ c, CmdDeepIn c ss → (∀ e ∈ Statement.cmdExprs c, ∀ p ∈ LExpr.freeVars e, Good p) ∧
      ∀ x ∈ CmdExt.definedVars c, TreeD r.nodes x := by
    -- An entry of a point of the tree.
    have hentry : ∀ (i : Nat) (n : Node) (Y : Snap), r.nodes[i]? = some n →
        (Y = n.startSnap ∨ ∃ o ∈ n.obls.toList, Y = o.snap) → ∀ a b c,
        c ∈ entryCmds Y.1 a Y.2 b →
        (∀ e ∈ Statement.cmdExprs c, ∀ p ∈ LExpr.freeVars e, Good p) ∧
          ∀ x ∈ CmdExt.definedVars c, TreeD r.nodes x := by
      intro i n Y hi hY a b c hc
      have hPt : PointScoped pre G N Y := by
        rcases hY with rfl | ⟨o, ho, rfl⟩
        · exact (hpts i n hi).1
        · exact ((hpts i n hi).2 o ho).1
      have hYd : ∀ d ∈ Y.2, TreeDef r.nodes d := by
        intro d hd
        rcases hY with rfl | ⟨o, ho, rfl⟩
        · exact ⟨i, n, hi, Or.inl hd⟩
        · exact ⟨i, n, hi, Or.inr ⟨o, ho, hd⟩⟩
      have hgood : ∀ p, (G p ∨ DefVars Y.2 p) → Good p := by
        intro p hp
        rcases hp with hp | ⟨d, hd, hp⟩
        · exact Or.inl hp
        · exact Or.inr (hdg d (hYd d hd) p hp)
      rcases mem_entryCmds hc with ⟨d, hd, hc⟩ | ⟨q, hq, rfl⟩
      · obtain ⟨m, x, ty, hsy, rfl⟩ := mem_defCmds hc
        obtain ⟨newer, older, he⟩ := List.mem_iff_append.1 hd
        refine ⟨fun e he' p hp => ?_, fun x' hx => ?_⟩
        · simp only [Statement.cmdExprs, Cmd.readExprs, ExprOrNondet.toList,
            List.mem_singleton] at he'
          subst he'
          have := (hPt.2.1 newer d older he p hp).1
          refine hgood p (this.imp id fun ⟨d', hd', hp'⟩ => ⟨d', ?_, hp'⟩)
          rw [he]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hd')
        · simp only [CmdExt.definedVars, Cmd.definedVars, List.mem_singleton] at hx
          subst hx
          exact ⟨d, hYd d hd, by simp [Def.symName?, hsy]⟩
      · refine ⟨fun e he' p hp => ?_, fun x hx => by
          simp [CmdExt.definedVars, Cmd.definedVars] at hx⟩
        simp only [Statement.cmdExprs, Cmd.readExprs, List.mem_singleton] at he'
        subst he'
        exact hgood p ((hPt.1 q hq p hp).1)
    intro c hc
    rw [hss] at hc
    rcases CmdDeepIn.append_iff.1 hc with hc | hc
    · rcases CmdDeepIn.append_iff.1 hc with hc | hc
      · rw [haxA] at hc
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (CmdDeepIn.cmds_iff.1 hc)
        refine ⟨fun e he p hp => ?_, fun x hx => by
          simp [CmdExt.definedVars, Cmd.definedVars] at hx⟩
        simp only [Statement.cmdExprs, Cmd.readExprs, List.mem_singleton] at he
        subst he
        rw [hcl a ha] at hp; cases hp
      · rw [treeStmts_eq] at hc
        rcases (nodeStmts_sound r hnc r.nodes.size 0 ([], [])).2 c hc with
          ⟨Y, hY, a, b, hcY⟩ | ⟨j, n, o, hn, ho, rfl⟩ | rfl
        · rcases hY with ⟨i, n, o, hi, ho, rfl⟩ | ⟨i, n, p, hi, -, rfl⟩
          · exact hentry i n o.snap hi (Or.inr ⟨o, ho, rfl⟩) a b c hcY
          · exact hentry i n n.startSnap hi (Or.inl rfl) a b c hcY
        · refine ⟨fun e he p hp => ?_, fun x hx => by
            unfold checkCmd OblKind.checkCmd at hx
            split at hx <;> simp [CmdExt.definedVars, Cmd.definedVars] at hx⟩
          have hO := (hpts j n hn).2 o ho
          have hce : e = o.cond := by
            unfold checkCmd OblKind.checkCmd at he
            split at he <;>
              simpa [Statement.cmdExprs, Cmd.readExprs] using he
          subst hce
          rcases (hO.2 p hp).1 with h | ⟨d, hd, hp'⟩
          · exact Or.inl h
          · exact Or.inr (hptDefs j n hn d (Or.inr ⟨o, ho, hd⟩) p hp')
        · refine ⟨fun e he p hp => ?_, fun x hx => by
            simp [CmdExt.definedVars, Cmd.definedVars] at hx⟩
          simp only [Statement.cmdExprs, Cmd.readExprs, List.mem_singleton] at he
          subst he
          simp [Core.false, LExpr.boolConst] at hp
    · obtain ⟨blk, hblk, hc⟩ := deepIn_flatten hc
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hblk
      obtain ⟨d1, d2, d3⟩ := (hdead o ho).deadG G Dg
      rw [show symExecBlock _ o = axA ++ newEntries o.pc 0 o.defs 0 ++ [checkStmt o] from rfl,
        newEntries_eq, checkStmt_eq] at hc
      rcases CmdDeepIn.append_iff.1 hc with hc | hc
      · rcases CmdDeepIn.append_iff.1 hc with hc | hc
        · rw [haxA] at hc
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (CmdDeepIn.cmds_iff.1 hc)
          refine ⟨fun e he p hp => ?_, fun x hx => by
            simp [CmdExt.definedVars, Cmd.definedVars] at hx⟩
          simp only [Statement.cmdExprs, Cmd.readExprs, List.mem_singleton] at he
          subst he
          rw [hcl a ha] at hp; cases hp
        · rcases mem_entryCmds (CmdDeepIn.cmds_iff.1 hc) with ⟨d, hd, -⟩ | ⟨q, hq, rfl⟩
          · rw [d3] at hd; cases hd
          · refine ⟨fun e he p hp => ?_, fun x hx => by
              simp [CmdExt.definedVars, Cmd.definedVars] at hx⟩
            simp only [Statement.cmdExprs, Cmd.readExprs, List.mem_singleton] at he
            subst he
            exact d1 q hq p hp
      · cases hc with
        | head =>
          refine ⟨fun e he p hp => ?_, fun x hx => by
            unfold checkCmd OblKind.checkCmd at hx
            split at hx <;> simp [CmdExt.definedVars, Cmd.definedVars] at hx⟩
          have hce : e = o.cond := by
            unfold checkCmd OblKind.checkCmd at he
            split at he <;>
              simpa [Statement.cmdExprs, Cmd.readExprs] using he
          subst hce
          exact d2 p hp
        | tail hc => cases hc
  -- Every name of the tree's definitions is declared.
  have hdefd : ∀ x, TreeD r.nodes x → x ∈ Block.definedVars ss false := by
    intro x ⟨d, ⟨i, n, hi, hd⟩, hx⟩
    have hY : ∃ Y, (OblPt r.nodes Y ∨ ChildPt r.nodes Y) ∧ d ∈ Y.2 := by
      rcases hd with hd | ⟨o, ho, hd⟩
      · cases hp : n.parent with
        | none =>
          rcases hts.roots i n hi hp with rfl | ⟨j, nj, hj, hc⟩
          · rw [show n.startDefs = [] from congrArg Prod.snd (hroot n hi)] at hd; cases hd
          · rw [hnc j nj hj] at hc; cases hc
        | some p => exact ⟨n.startSnap, Or.inr ⟨i, n, p, hi, hp, rfl⟩, hd⟩
      · exact ⟨o.snap, Or.inl ⟨i, n, o, hi, ho, rfl⟩, hd⟩
    obtain ⟨Y, hY, hdY⟩ := hY
    unfold Def.symName? at hx
    split at hx
    · rename_i m x' ty hsy
      cases hx
      have hc : CmdExt.cmd (Cmd.init x (Lambda.LTy.forAll [] ty) (.det d.value) #[]) ∈
          defCmds d := by simp [defCmds, hsy]
      have hdeep := (hwr Y hY).1 d hdY _ hc
      rw [hss]
      exact CmdDeepIn.defined (CmdDeepIn.append_iff.2 (Or.inl (CmdDeepIn.append_iff.2
          (Or.inr hdeep))))
        x (by simp [CmdExt.definedVars, Cmd.definedVars])
    · cases hx
  -- What a command of the tree program reads is collected.
  have hcollT : ∀ c, CmdDeepIn c r.treeStmts → ∀ e ∈ Statement.cmdExprs c,
      e ∈ stmtsCollect (fun e => [e]) (fun _ => []) ss := by
    intro c hc e he
    rw [hss]
    exact CmdDeepIn.collect (CmdDeepIn.append_iff.2 (Or.inl (CmdDeepIn.append_iff.2
        (Or.inr hc)))) e he
  -- Each name of an obligation of the tree occurs in a collected expression.
  have hoccT : ∀ (i : Nat) (n : Node), r.nodes[i]? = some n → ∀ o ∈ n.obls.toList, ∀ x t,
      OblOccurs o x t → ∃ e ∈ stmtsCollect (fun e => [e]) (fun _ => []) ss,
        (x, t) ∈ LExpr.freeVars e := by
    intro i n hi o ho x t hocc
    have hY : OblPt r.nodes o.snap ∨ ChildPt r.nodes o.snap := Or.inl ⟨i, n, o, hi, ho, rfl⟩
    rcases hocc with h | ⟨q, hq, h⟩ | ⟨d, hd, h⟩
    · refine ⟨o.cond, hcollT _ (hchk i n hi o ho) _ ?_, h⟩
      unfold checkCmd OblKind.checkCmd
      split <;> simp [Statement.cmdExprs, Cmd.readExprs]
    · exact ⟨q.2.1, hcollT _ ((hwr _ hY).2 q hq) _ (by simp [Statement.cmdExprs, Cmd.readExprs]),
        h⟩
    · obtain ⟨-, ty, nm, hsy⟩ := ((hpts i n hi).2 o ho).1.2.2.1 d hd
      have hc : CmdExt.cmd (Cmd.init (symIdent pre d.idx nm) (Lambda.LTy.forAll [] ty)
          (.det d.value) #[]) ∈ defCmds d := by simp [defCmds, hsy, mkSym_eq]
      exact ⟨d.value, hcollT _ ((hwr _ hY).1 d hd _ hc) _
        (by simp [Statement.cmdExprs, Cmd.readExprs, ExprOrNondet.toList]), h⟩
  -- Every collected name is good.
  have hgoodC : ∀ e ∈ stmtsCollect (fun e => [e]) (fun _ => []) ss, ∀ p ∈ LExpr.freeVars e,
      Good p := by
    intro e he p hp
    obtain ⟨c, hc, he'⟩ := hflat.collect e he
    exact (hcmd c hc).1 e he' p hp
  -- A defined name is one of the tree's definitions.
  have hdefT : ∀ x ∈ Block.definedVars ss false, TreeD r.nodes x := by
    intro x hx
    obtain ⟨c, hc, hx'⟩ := hflat.defined x hx
    exact (hcmd c hc).2 x hx'
  obtain ⟨vars, hov⟩ := PassiveVC.obligationVars_ok_of_annotated (name := pn)
    (defined := Block.definedVars ss false) (exprs := stmtsCollect (fun e => [e]) (fun _ => []) ss)
    (fun e he p hp => by
      obtain ⟨τ, hτ, -⟩ := hkf.2 p (hgoodC e he p hp)
      rw [hτ]; rfl)
  obtain ⟨hnd, hnotdef, hcov', hsrc⟩ := PassiveVC.obligationVars_spec hov
  have hvars : ∀ p ∈ vars, p.1 ∉ Block.definedVars ss false ∧
      ∃ e ∈ stmtsCollect (fun e => [e]) (fun _ => []) ss, (p.1, some p.2) ∈ LExpr.freeVars e :=
    fun p hp => ⟨hnotdef p.1 (List.mem_map_of_mem hp), hsrc p hp⟩
  have hcov : ∀ e ∈ stmtsCollect (fun e => [e]) (fun _ => []) ss, ∀ p ∈ LExpr.freeVars e,
      p.1 ∉ Block.definedVars ss false → ∃ ty, (p.1, ty) ∈ vars := by
    intro e he p hp hpd
    have hy : p.1 ∈ HasFvars.getFvars (P := Expression) e := by
      show p.1 ∈ LExpr.LExpr.getVars e
      rw [Lambda.getVars_eq_freeVars_idents]
      exact List.mem_map_of_mem hp
    obtain ⟨q, hq, hqp⟩ := List.mem_map.1 ((hcov' e he p.1 hy).resolve_left hpd)
    exact ⟨q.2, hqp ▸ hq⟩
  have hinh : ∀ M : Expression.Factory, ∀ e ∈ stmtsCollect (fun e => [e]) (fun _ => []) ss,
      ∀ x ty, (x, some ty) ∈ LExpr.freeVars e →
        ∃ v, HasVal.valueOfTy (P := Expression) M v (Lambda.LTy.forAll [] ty) := by
    intro M e he x ty hx
    obtain ⟨τ, hτ, hg⟩ := hkf.2 _ (hgoodC e he _ hx)
    cases hτ
    exact exists_valueOfTy_of_ground M hg
  refine ⟨vars, ?_, ⟨hnd, fun p hp => (hvars p hp).1, fun p hp => (hvars p hp).2,
    fun e he p hp hpd => hcov e he p hp hpd,
    hdefT, hdefd, ⟨Good, hkf, hgoodC, fun d hd p hp => Or.inr (hdg d hd p hp)⟩⟩,
    fun M => ⟨hnd, fun p hp hD => (hvars p hp).1 (hdefd p.1 hD),
    fun i n hi o ho x hnD hm => ?_, fun p hp i n hi o ho t hocc => ?_,
    fun p hp => let ⟨_, e, he, hpe⟩ := hvars p hp; hinh M e he p.1 p.2 hpe⟩⟩
  · show blockVarDecls pn ss = _
    unfold blockVarDecls blockVars obligationBlockVars
    rw [hov]
  · obtain ⟨t, hocc⟩ := hm
    obtain ⟨e, he, hxe⟩ := hoccT i n hi o ho x t hocc
    exact hcov e he (x, t) hxe (fun hx => hnD (hdefT x hx))
  · obtain ⟨-, e, he, hpe⟩ := hvars p hp
    have g1 := hgoodC e he _ hpe
    have hO := (hpts i n hi).2 o ho
    have g2 : Good (p.1, some t) := by
      have hDg : ∀ q, DefVars o.defs q → Dg q := fun q ⟨d, hd, hq⟩ =>
        hptDefs i n hi d (Or.inr ⟨o, ho, hd⟩) q hq
      rcases hocc with h | ⟨q, hq, h⟩ | ⟨d, hd, h⟩
      · exact ((hO.2 _ h).1).imp id (hDg _)
      · exact ((hO.1.1 q hq _ h).1).imp id (hDg _)
      · obtain ⟨newer, older, heq⟩ := List.mem_iff_append.1 hd
        refine ((hO.1.2.1 newer d older heq _ h).1).imp id fun ⟨d', hd', hq'⟩ => ?_
        refine hDg _ ⟨d', ?_, hq'⟩
        rw [heq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hd')
    exact (Option.some.inj (hkf.1 _ _ _ g2 g1))

end Core.SymExec
