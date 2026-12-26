/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.CFGLoopElim
public import Strata.Languages.Core.ProcedureType
import all Strata.Transform.CFGLoopElim
import all Strata.Transform.CoreTransformProps
public import Strata.Languages.Core.Logic.LangDef
public import Strata.Transform.Specification
import Strata.DL.Imperative.CFGProps
import Strata.DL.Imperative.CFGDominatorsProps
import Strata.DL.Imperative.CFGDominatorsCorrect
import Strata.DL.Imperative.CFGReachProps
import Strata.Util.StringProps
import Strata.Util.NameProofs
import Strata.Util.ListUtilsProps
import Strata.Util.ArrayProps
import Strata.Util.HashMapProps
import Strata.Util.StateMProps
import Strata.Util.ExceptProps
import all Strata.DL.Imperative.CFG
import all Strata.Transform.CoreTransform
import all Strata.Languages.Core.ProcedureType
import all Strata.DL.Imperative.MetaData
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas
public import Strata.DL.Imperative.Logic.TraceRelations
import Strata.DL.Imperative.Logic.TraceRelationsProps
import Strata.Util.RelationsProps
import all Strata.Languages.Core.StatementSemanticsProps
import Strata.Languages.Core.StmtExtendCallBridgeProps
import Strata.DL.Imperative.CmdSemanticsProps
import Strata.Languages.Core.FactoryOpsEvalProps.IntEvalProps

/-! # Properties of CFG loop elimination

* `cutLoops_acyclic`: a body `cutLoops` returns has no cycle reachable from its entry,
  which is what the fact `noCFGCycles` asks of every CFG body after `cfgLoopElim`.
* `cutLoops_of_cutLoopsBody`: a body `cutLoopsBody` gives is one `cutLoops` returns.
* `cfgLoopElim_body`: what `cfgLoopElim` makes of each CFG body of a program: the body
  `cutLoopsBody` gives for it (`cutLoops` returns its input when it reports no change).
* `cutLoops_shape` (private, for the simulation below): the shape of a body `cutLoops`
  returns (`CutShape`): each loop header `h` the cut finds has a pre-header running the
  commands `preCmds` of its invariants, every back edge into `h` goes to a block checking the
  invariants and stopping, the other blocks are kept, and `h`'s natural loop and the variables
  it modifies are those the simulation needs.
* `cutLoops_shape_be` (private): the same, with the block each back edge goes to given: it
  checks the invariants of the header in order, then assumes `false` (`BackBlk`).
* `cutLoops_initEnvWF` (private): the body `cutLoops` returns accepts every entry environment
  the input accepts (`CFGInitEnvWF`).
* `overapproximatesTraces_of_cutShape`, `assertHolds_of_cutShape` (private, section
  "The simulation"): a run of the input is followed by a run of a body of shape `CutShape`, and
  an assertion holding on every run of the output holds on every run of the input; the theorems
  of `CFGLoopElimCorrect` are their instances. -/

namespace Core.Transform

/-- `r` is what `runProgram` makes of the declaration `d`, with its change flag, when every
    successful run of `runStmtsRec` on a list `ss` returning `(c, ss')` satisfies
    `Q ss (c, ss')` and every successful run of the rewrite of whole CFG bodies on a procedure
    `proc` with CFG body `g` returning `(c, g')` satisfies `K proc g (c, g')`: a procedure with a
    structured body `ss` gets the body `ss'` when `c` is set and is kept otherwise; a procedure
    with a CFG body `g` gets the body `g'` when `c` is set and is kept otherwise; an abstract
    procedure and any other declaration are kept, with no change. -/
private def DeclStepCFG (Q : Statements → Bool × Statements → Prop)
    (K : Procedure → DetCFG → Bool × DetCFG → Prop) (d : Decl) (r : Bool × Decl) : Prop :=
  match d with
  | .proc proc md => (∃ ss ss' opq, proc.body = .structured ss opq ∧ Q ss (r.1, ss') ∧
      r.2 = if r.1 then .proc { proc with body := .structured ss' opq } md else .proc proc md) ∨
    (∃ g g' opq, proc.body = .cfg g opq ∧ K proc g (r.1, g') ∧
      r.2 = if r.1 then .proc { proc with body := .cfg g' opq } md else .proc proc md) ∨
    (proc.body = .abstract ∧ r = (false, d))
  | _ => r = (false, d)

/-- **What `runProgram` with a rewrite of whole CFG bodies does to each declaration.**  When
    every successful run of `runStmtsRec f` on a list `ss` returns a value satisfying `Q ss`,
    and every successful run of the rewrite `kb` on a procedure `proc` with CFG body `g` returns
    a value satisfying `K proc g`, a successful run of `runProgram f p` with `kb` as the rewrite
    of CFG bodies returns the program of the declarations `rs` makes of those of `p`
    (`DeclStepCFG Q K`), and reports a change exactly when one of them does. -/
private theorem runProgram_cfgBody_post {f : Statement → CoreTransformM (Option (List Statement))}
    {Q : Statements → Bool × Statements → Prop} (hf : ∀ ss, Post (runStmtsRec f ss) (Q ss))
    {kb : Procedure → DetCFG → CoreTransformM (Bool × DetCFG)}
    {K : Procedure → DetCFG → Bool × DetCFG → Prop} (hkb : ∀ proc g, Post (kb proc g) (K proc g))
    (p : Program) :
    Post (runProgram f p (cfgBody := some kb)) fun r =>
      ∃ rs : List (Bool × Decl),
      List.Rel₂ (DeclStepCFG Q K) p.decls rs ∧ r.2.decls = rs.map (·.2) ∧ r.1 = rs.any (·.1) := by
  unfold runProgram runProgramTyped
  refine Post.bind (Post.true _) fun _ _ => ?_
  refine Post.bind (Q₁ := fun (s : Bool × List Decl) => ∃ rs : List (Bool × Decl),
      List.Rel₂ (DeclStepCFG Q K) p.decls rs ∧ s.2 = rs.map (·.2) ∧ s.1 = rs.any (·.1))
    ?_ fun s hs => Post.bind (Post.true _) fun _ _ => Post.pure hs
  refine Post.forIn (I := fun rest s => ∃ k rs, rest = p.decls.zipIdx.drop k ∧
      rs.length = k ∧ List.Rel₂ (DeclStepCFG Q K) (p.decls.take k) rs ∧
      s.2 = rs.map (·.2) ++ p.decls.drop k ∧ s.1 = rs.any (·.1)) ?_ ?_ _ _
    ⟨0, [], by simp, rfl, .nil, by simp, rfl⟩
  · rintro s ⟨k, rs, hrest, -, hrel, h2, h1⟩
    have hk : p.decls.length ≤ k := by
      have hl := congrArg List.length hrest
      simp only [List.length_nil, List.length_drop, List.length_zipIdx] at hl
      omega
    exact ⟨rs, by rwa [List.take_of_length_le hk] at hrel,
      by rw [h2, List.drop_of_length_le hk, List.append_nil], h1⟩
  · rintro x rest s ⟨k, rs, hrest, hlen, hrel, h2, h1⟩
    have hk : k < p.decls.length := by
      have hl := congrArg List.length hrest
      simp only [List.length_cons, List.length_drop, List.length_zipIdx] at hl
      omega
    rw [List.drop_eq_getElem_cons (by simpa using hk)] at hrest
    obtain ⟨rfl, rfl⟩ := List.cons.inj hrest
    simp only [List.getElem_zipIdx, Nat.zero_add]
    have hdrop : p.decls.drop k = p.decls[k] :: p.decls.drop (k + 1) :=
      List.drop_eq_getElem_cons hk
    have htake : p.decls.take (k + 1) = p.decls.take k ++ [p.decls[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk]; rfl
    have hnext : ∀ (r : Bool × Decl), DeclStepCFG Q K p.decls[k] r →
        ∃ k' rs', p.decls.zipIdx.drop (k + 1) = p.decls.zipIdx.drop k' ∧ rs'.length = k' ∧
          List.Rel₂ (DeclStepCFG Q K) (p.decls.take k') rs' ∧
          rs.map (·.2) ++ r.2 :: p.decls.drop (k + 1) = rs'.map (·.2) ++ p.decls.drop k' ∧
          (s.1 || r.1) = rs'.any (·.1) := fun r hr =>
      ⟨k + 1, rs ++ [r], rfl, by simp [hlen], htake ▸ hrel.append (.cons hr .nil),
        by simp, by simp [h1]⟩
    have hset : ∀ d', s.2.set k d' = rs.map (·.2) ++ d' :: p.decls.drop (k + 1) := fun d' => by
      rw [h2, hdrop, List.set_append_right _ _ (by simp [hlen])]
      simp only [List.length_map, hlen, Nat.sub_self, List.set_cons_zero]
    generalize hd : p.decls[k] = d at hnext hdrop
    cases d
    case proc proc md =>
      simp only [↓reduceIte]
      refine Post.bind (Post.true _) fun _ _ => ?_
      split
      · rename_i ss o hbody
        rw [runStmtsRecTyped_eq_runStmtsRec]
        refine Post.bind (hf ss) fun r hq => ?_
        obtain ⟨c, ss'⟩ := r
        refine Post.bind (Post.pure (Q := fun a => a = (c, .structured ss' o)) rfl) fun a ha => ?_
        subst ha
        cases c
        · obtain ⟨k', rs', h₁, h₂, h₃, h₄, h₅⟩ := hnext (false, .proc proc md)
            (.inl ⟨ss, ss', o, hbody, hq, by simp⟩)
          exact Post.pure ⟨k', rs', h₁, h₂, h₃, by rw [h2, hdrop]; exact h₄, by simpa using h₅⟩
        · obtain ⟨k', rs', h₁, h₂, h₃, h₄, h₅⟩ :=
            hnext (true, .proc { proc with body := .structured ss' o } md)
              (.inl ⟨ss, ss', o, hbody, hq, by simp⟩)
          exact Post.bind (Post.true _) fun _ _ =>
            Post.pure ⟨k', rs', h₁, h₂, h₃, (hset _).trans h₄, by simpa using h₅⟩
      · rename_i g o k₀ hbody hk₀
        cases hk₀
        refine Post.bind (hkb proc g) fun r hq => ?_
        obtain ⟨c, g'⟩ := r
        refine Post.bind (Post.pure (Q := fun a => a = (c, .cfg g' o)) rfl) fun a ha => ?_
        subst ha
        cases c
        · obtain ⟨k', rs', h₁, h₂, h₃, h₄, h₅⟩ := hnext (false, .proc proc md)
            (.inr (.inl ⟨g, g', o, hbody, hq, by simp⟩))
          exact Post.pure ⟨k', rs', h₁, h₂, h₃, by rw [h2, hdrop]; exact h₄, by simpa using h₅⟩
        · obtain ⟨k', rs', h₁, h₂, h₃, h₄, h₅⟩ :=
            hnext (true, .proc { proc with body := .cfg g' o } md)
              (.inr (.inl ⟨g, g', o, hbody, hq, by simp⟩))
          exact Post.bind (Post.true _) fun _ _ =>
            Post.pure ⟨k', rs', h₁, h₂, h₃, (hset _).trans h₄, by simpa using h₅⟩
      · rename_i hk₀ _
        cases hk₀
      · rename_i hk₀ _
        cases hk₀
      · rename_i hbody
        refine Post.bind (Post.pure (Q := fun a => a = (false, .abstract)) rfl) fun a ha => ?_
        subst ha
        obtain ⟨k', rs', h₁, h₂, h₃, h₄, h₅⟩ :=
          hnext (false, .proc proc md) (.inr (.inr ⟨hbody, rfl⟩))
        exact Post.pure ⟨k', rs', h₁, h₂, h₃, by rw [h2, hdrop]; exact h₄, by simpa using h₅⟩
    all_goals
      obtain ⟨k', rs', h₁, h₂, h₃, h₄, h₅⟩ := hnext (false, _) rfl
      exact Post.pure ⟨k', rs', h₁, h₂, h₃, by rw [h2, hdrop]; exact h₄, by simpa using h₅⟩

end Core.Transform

namespace Core.CFGLoopElim

public section

/-- `rejectCycles` succeeds only on a body with no cycle reachable from its entry. -/
private theorem rejectCycles_ok {procName : String} {cfg : DetCFG}
    (h : rejectCycles procName cfg = .ok ()) :
    (Imperative.CFG.cycleLabelsWith cfg.succMap [cfg.entry]).isEmpty = true := by
  unfold rejectCycles at h
  by_cases hc : (Imperative.CFG.cycleLabelsWith cfg.succMap [cfg.entry]).isEmpty = true
  · exact hc
  · simp [hc] at h

/-- A body `cutLoops` returns has no cycle reachable from its entry. -/
theorem cutLoops_acyclic {procName : String} {cfg cut : DetCFG} {changed : Bool}
    (h : cutLoops procName cfg = .ok (changed, cut)) :
    (Imperative.CFG.cycleLabelsWith cut.succMap [cut.entry]).isEmpty = true := by
  unfold cutLoops at h
  cases hcore : cutLoopsCore procName cfg with
  | error e => rw [hcore] at h; cases h
  | ok r =>
    obtain ⟨_, g⟩ := r
    rw [hcore] at h
    cases hr : rejectCycles procName g with
    | error e =>
      simp only [bind, Except.bind, hr] at h
      cases h
    | ok u =>
      simp only [bind, Except.bind, hr, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact rejectCycles_ok hr

/-! ## The shape of the cut -/

section Shape

open Core Core.Logic Imperative Imperative.Specification Imperative.Specification.Transform
  Strata.Logic

/-- The commands of the pre-header of header `h` with invariants `invs`, transfer metadata `md`
    and modified variables `M`: the entry checks, the marking `assume true`, the havocs and the
    assumptions of the invariants, the one of invariant `inv` at index `i` with metadata
    `amd i inv` (see "The cut" in `CFGLoopElim`). -/
private def preCmds (h : String) (invs : List Expression.Expr) (md : MetaData Expression)
    (M : List Expression.Ident) (emd amd : Nat → Expression.Expr → MetaData Expression) :
    List Command :=
  invs.mapIdx (fun i inv =>
      .cmd (.check s!"{cfgLoopElimAssertPrefix}{s!"entry_{h}"}_{i}" inv (emd i inv))) ++
    [havocMark h md] ++ Transform.createHavocCmds M md ++
    invs.mapIdx fun i inv =>
      .cmd (.assume s!"{cfgLoopElimAssumePrefix}invariant_{h}_{i}" inv (amd i inv))

/-- What `cutLoops` builds, as functions of the labels: which labels are cut headers, the
    pre-header of each, which edges are back edges, and per header its modified variables, its
    natural loop, its invariants, the metadata of its transfer and that of its invariant
    assumptions. -/
private structure CutData where
  /-- The cut headers. -/
  hdr : String → Bool
  /-- The pre-header label of a header. -/
  pre : String → String
  /-- The back edges, by source and header. -/
  BE : String → String → Bool
  /-- The variables the loop of a header modifies. -/
  M : String → List Expression.Ident
  /-- The natural loop of a header: `body h l` when block `l` is in it. -/
  body : String → String → Bool
  /-- The invariants of a header. -/
  invs : String → List Expression.Expr
  /-- The metadata of a header's transfer. -/
  hmd : String → MetaData Expression
  /-- The metadata of a header's invariant entry checks, by index and invariant. -/
  emd : String → Nat → Expression.Expr → MetaData Expression
  /-- The metadata of a header's invariant assumptions, by index and invariant. -/
  amd : String → Nat → Expression.Expr → MetaData Expression

/-- The facts about the output `g'` of `cutLoops` on `g` that the over-approximation proof uses,
    for the data `d`. -/
private structure CutShape (g g' : DetCFG) (d : CutData) : Prop where
  entry : g'.entry = if d.hdr g.entry then d.pre g.entry else g.entry
  orig : ∀ l blk, g.blocks.lookup l = some blk → ∃ f md, g'.blocks.lookup l =
    some { cmds := blk.cmds, transfer := TransferCmd.mapTargets f blk.transfer, md := md } ∧
    ∀ t, d.BE l t = Bool.false → f t = if d.hdr t then d.pre t else t
  preBlk : ∀ h blk, d.hdr h = Bool.true → g.blocks.lookup h = some blk → ∃ md,
    g'.blocks.lookup (d.pre h) =
      some ⟨preCmds h (d.invs h) (d.hmd h) (d.M h) (d.emd h) (d.amd h), TransferCmd.jump h (d.hmd h), md⟩
  be_dom : ∀ l t, d.BE l t = Bool.true →
    g.reachableLabels.contains l = Bool.true ∧ CFG.Dom.dominates g.computeDominators t l = Bool.true
  be_hdr : ∀ l t, d.BE l t = Bool.true → d.hdr t = Bool.true
  body_hdr : ∀ h, d.hdr h = Bool.true → d.body h h = Bool.true
  body_src : ∀ b h, d.BE b h = Bool.true → d.body h b = Bool.true
  body_pred : ∀ h y x blk, d.hdr h = Bool.true → d.body h y = Bool.true → y ≠ h →
    g.reachableLabels.contains x = Bool.true → g.blocks.lookup x = some blk →
    y ∈ blk.transfer.targets → d.body h x = Bool.true
  body_reach : ∀ h y, d.body h y = Bool.true → y = h ∨ g.reachableLabels.contains y = Bool.true
  body_sound : ∀ h y, d.hdr h = Bool.true → d.body h y = Bool.true → y ≠ h → ∃ b,
      d.BE b h = Bool.true ∧
    ReflTrans (fun u v => CFG.Edge g.succMap u v ∧ v ≠ h) y b
  body_cmds : ∀ h l blk,
      d.hdr h = Bool.true → d.body h l = Bool.true → g.blocks.lookup l = some blk →
    ∀ c ∈ blk.cmds, Command.definedVars c = [] ∧ ∀ x ∈ Command.modifiedVars c, x ∈ d.M h
  M_sound : ∀ h x, d.hdr h = Bool.true → x ∈ d.M h → ∃ l blk c, d.body h l = Bool.true ∧
    g.blocks.lookup l = some blk ∧ c ∈ blk.cmds ∧ x ∈ Command.modifiedVars c
  blocks_mem : ∀ lb ∈ g'.blocks,
    (∃ blk f, (lb.1, blk) ∈ g.blocks ∧ lb.2.cmds = blk.cmds ∧
      lb.2.transfer = TransferCmd.mapTargets f blk.transfer ∧ ∀ y ∈ lb.2.md.toList, y ∈ blk.md.toList) ∨
    (∃ h, d.hdr h = Bool.true ∧ lb.2.cmds = preCmds h (d.invs h) (d.hmd h) (d.M h) (d.emd h) (d.amd h) ∧
      lb.2.transfer = TransferCmd.jump h (d.hmd h) ∧ lb.2.md = .empty) ∨
    (∃ h, ∃ (lab : Nat → String) (md₁ : Nat → MetaData Expression) (lab' : String), d.hdr h = Bool.true ∧
      lb.2.cmds = (d.invs h).mapIdx (fun i inv => .cmd (.check (lab i) inv (md₁ i))) ++
        [.cmd (.assume lab' (Lambda.LExpr.boolConst cfgLoopElimLoc Bool.false) (d.hmd h))] ∧
      lb.2.transfer = .finish (d.hmd h) ∧ lb.2.md = .empty)
  orig_mem : ∀ lb ∈ g.blocks, ∃ lb' ∈ g'.blocks, lb'.2.cmds = lb.2.cmds
  invs_md : ∀ h, d.hdr h = Bool.true → ∀ e ∈ d.invs h, ∃ lb ∈ g.blocks,
    MetaDataElem.Value.expr e ∈ lb.2.md.loopInvariantValues

/-- The assertions the cut adds: the invariant checks, labelled with
    `cfgLoopElimAssertPrefix`. -/
@[expose] def CutCheck (c : EventArg Expression) : Prop :=
  cfgLoopElimAssertPrefix.toList.isPrefixOf c.label.toList = Bool.true

/-- The body `cutLoops` returns, when it succeeds. -/
@[expose] def cutLoopsBody (procName : String) (g : DetCFG) : Option DetCFG :=
  match cutLoops procName g with
  | .ok (_, g') => some g'
  | .error _ => none

/-- When `cutLoops` returns a body, it succeeds with that body. -/
theorem cutLoops_of_cutLoopsBody {procName : String} {g g' : DetCFG}
    (h : cutLoopsBody procName g = some g') : ∃ c, cutLoops procName g = .ok (c, g') := by
  unfold cutLoopsBody at h
  split at h
  · cases h; exact ⟨_, ‹_›⟩
  · cases h

/-- When `cutLoops` reports no change, it returns its input. -/
private theorem cutLoops_unchanged {procName : String} {g g' : DetCFG}
    (h : cutLoops procName g = .ok (false, g')) : g' = g := by
  have hcore : cutLoopsCore procName g = .ok (false, g') := by
    obtain ⟨⟨c', g''⟩, hc, h⟩ := (Except.bind_is_ok _ _ _).mp h
    obtain ⟨-, -, ⟨⟩⟩ := (Except.bind_is_ok _ _ _).mp h
    exact hc
  clear h
  unfold cutLoopsCore at hcore
  dsimp only at hcore
  generalize hreach : CFG.reachableLabels g = reach at hcore
  generalize hdrop : dropUnreachableInvariants reach g = p at hcore
  obtain ⟨dd, cfg0⟩ := p
  dsimp only at hcore
  generalize (if (CFG.cycleLabelsWith (CFG.succMap cfg0) [cfg0.entry]).isEmpty = Bool.true
    then ∅ else CFG.computeDominators cfg0) = dom at hcore
  generalize CFG.backEdges dom reach cfg0 = edges at hcore
  generalize CFG.naturalLoop (CFG.predMap cfg0) reach (CFG.predEdges (CFG.predMap cfg0)) = NL
    at hcore
  generalize Std.HashMap.ofList cfg0.blocks = blockOf at hcore
  split at hcore
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcore
    obtain ⟨rfl, rfl⟩ := hcore
    unfold dropUnreachableInvariants at hdrop
    dsimp only at hdrop
    split at hdrop
    · cases hdrop
    · cases hdrop; rfl
  · obtain ⟨st, -, hcore⟩ := (Except.bind_is_ok _ _ _).mp hcore
    obtain ⟨r, -, hcore⟩ := (Except.bind_is_ok _ _ _).mp hcore
    simp [pure, Except.pure] at hcore

/-- When `cfgLoopElim p` succeeds with `p'`, a procedure of `p` with a CFG body `g` has a body
    `g'` that `cutLoops` returns for `g`, and at its position in `p'` the procedure with body
    `g'`. -/
theorem cfgLoopElim_body {p p' : Program} {c : Bool} {σ σ' : Transform.CoreTransformState}
    (h : cfgLoopElim p σ = (.ok (c, p'), σ')) {i : Nat} {proc : Procedure}
    {md : Imperative.MetaData Expression} {g : DetCFG}
    (hproc : p.decls[i]? = some (.proc proc md)) (hbody : proc.body = .cfg g opq) :
    ∃ g', cutLoopsBody proc.header.name.1 g = some g' ∧
      p'.decls[i]? = some (.proc { proc with body := .cfg g' opq } md) := by
  obtain ⟨rs, hrel, hdecls, -⟩ := Transform.runProgram_cfgBody_post (Q := fun _ _ => True)
    (K := fun proc g r => cutLoops proc.header.name.1 g = .ok r) (fun _ => Transform.Post.true _)
    (fun proc g => by
      split
      · exact Transform.Post.pure ‹_›
      · exact Transform.Post.throw) p σ (c, p') σ' h
  obtain ⟨r, hr, hd⟩ := hrel.getElem?_some hproc
  rcases hd with ⟨_, _, _, hb, -⟩ | ⟨g₀, g', o, hb, hk, hr2⟩ | ⟨hb, -⟩
  · simp [hbody] at hb
  · rw [hbody] at hb
    cases hb
    simp only at hdecls
    rw [hdecls, List.getElem?_map, hr, Option.map_some, hr2]
    obtain ⟨c', d'⟩ := r
    dsimp only at hk ⊢
    cases c'
    · refine ⟨g', by simp [cutLoopsBody, hk], ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [cutLoops_unchanged hk, ← hbody]
    · exact ⟨g', by simp [cutLoopsBody, hk], rfl⟩
  · simp [hbody] at hb

/-- A state property that every step of a `for` loop in `Id` keeps, stopping or not, holds of the
    state the loop ends in. -/
private theorem forIn_id_keep {α β : Type} (I : β → Prop) (f : α → β → Id (ForInStep β))
    (hf : ∀ a b b', I b → (f a b = .done b' ∨ f a b = .yield b') → I b') :
    ∀ (l : List α) (b : β), I b → ∀ r, (forIn l b f).run = r → I r
  | [], _, hb, _, hr => hr ▸ hb
  | a :: l, b, hb, r, hr => by
    rw [List.forIn_cons] at hr
    rcases hfa : f a b with b' | b'
    · rw [hfa] at hr; exact hr ▸ hf a b b' hb (.inl hfa)
    · rw [hfa] at hr; exact forIn_id_keep I f hf l b' (hf a b b' hb (.inr hfa)) r hr

/-- What the natural-loop search finds, for an edge relation `E` holding the reversed edges of
    `preds`: the header; labels that are the header, or are reachable and reach a back-edge
    source by a walk along `E` whose steps avoid the header; every reachable source; and every
    reachable predecessor of a held label other than the header. -/
private theorem naturalLoop_spec {preds : Std.HashMap String (List String)}
    {reach : Std.HashSet String} {h : String} {srcs : List String}
    {E : String → String → Prop} (hE : ∀ n m, m ∈ preds.getD n [] → E m n) :
    let B := CFG.naturalLoop preds reach (CFG.predEdges preds) h srcs
    B.contains h = Bool.true ∧
    (∀ y, B.contains y = Bool.true → y = h ∨
      (reach.contains y = Bool.true ∧ ∃ b ∈ srcs, ReflTrans (fun u v => E u v ∧ v ≠ h) y b)) ∧
    (∀ s ∈ srcs, reach.contains s = Bool.true → B.contains s = Bool.true) ∧
    (∀ y, B.contains y = Bool.true → y ≠ h → ∀ m ∈ preds.getD y [],
      reach.contains m = Bool.true → B.contains m = Bool.true) := by
  intro B
  obtain ⟨c1, c2, c3⟩ := CFG.naturalLoop_closed preds reach h srcs
  simp only [Std.HashSet.mem_iff_contains] at c1 c2 c3
  refine ⟨c1, ?_, fun s hs hr => c2 s hs hr, fun y hy hyh m hm hr => c3 y hy hyh m hm hr⟩
  let Path : String → String → Prop := fun y b => ReflTrans (fun u v => E u v ∧ v ≠ h) y b
  let I : Std.HashSet String × List String → Prop := fun st => st.1.contains h = Bool.true ∧
    (∀ y, st.1.contains y = Bool.true → y = h ∨
      (reach.contains y = Bool.true ∧ ∃ b ∈ srcs, Path y b)) ∧
    ∀ w ∈ st.2, ∃ b ∈ srcs, Path w b
  intro y hy
  unfold B CFG.naturalLoop at hy
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at hy
  refine (forIn_id_keep I _ ?_ _ _ ⟨by simp, fun z hz => ?_, fun w hw => ⟨w, hw, .refl _⟩⟩ _
    rfl).2.1 y hy
  · rintro _ ⟨loop, work⟩ b' ⟨i0, i1, i2⟩ hb
    cases work with
    | nil => rcases hb with hb | hb <;> cases hb; exact ⟨i0, i1, i2⟩
    | cons b rest =>
      simp only at hb
      split at hb
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        rcases hb with hb | hb <;> cases hb
        obtain ⟨b₀, hb₀, hp⟩ := i2 b List.mem_cons_self
        have hbh : b ≠ h := fun e => by simp [e, i0] at hc
        refine ⟨by simp [Std.HashSet.contains_insert, i0], fun z hz => ?_, fun w hw => ?_⟩
        · rw [Std.HashSet.contains_insert] at hz
          rcases Bool.or_eq_true _ _ ▸ hz with hz | hz
          · simp only [beq_iff_eq] at hz; subst hz; exact .inr ⟨hc.2, b₀, hb₀, hp⟩
          · exact i1 z hz
        · rcases List.mem_append.mp hw with hw | hw
          · exact ⟨b₀, hb₀, .step _ _ _ ⟨hE b w hw, hbh⟩ hp⟩
          · exact i2 w (List.mem_cons_of_mem _ hw)
      · rcases hb with hb | hb <;> cases hb
        exact ⟨i0, i1, fun w hw => i2 w (List.mem_cons_of_mem _ hw)⟩
  · rw [Std.HashSet.contains_insert] at hz
    rcases Bool.or_eq_true _ _ ▸ hz with hz | hz
    · simp only [beq_iff_eq] at hz; exact .inl hz.symm
    · simp at hz

/-- A relabelling of blocks that keeps labels, commands and transfers, and keeps or drops
    metadata entries. -/
private def KeepsBlock (e : String × CBlock → String × CBlock) : Prop :=
  ∀ x, (e x).1 = x.1 ∧ (e x).2.cmds = x.2.cmds ∧ (e x).2.transfer = x.2.transfer ∧
    ∀ y ∈ (e x).2.md.toList, y ∈ x.2.md.toList

/-- `dropUnreachableInvariants` keeps the entry and changes only the metadata of blocks. -/
private theorem dropUnreachableInvariants_spec {reach : Std.HashSet String} {g cfg0 : DetCFG}
    {dd : Bool} (h : dropUnreachableInvariants reach g = (dd, cfg0)) :
    cfg0.entry = g.entry ∧ ∃ e, KeepsBlock e ∧ cfg0.blocks = g.blocks.map e := by
  unfold dropUnreachableInvariants at h
  dsimp only at h
  split at h
  · cases h
    refine ⟨rfl, _, fun x => ?_, rfl⟩
    split
    · refine ⟨rfl, rfl, rfl, fun y hy => ?_⟩
      simp only [MetaData.eraseAllElems, Array.toList_filter, List.mem_filter] at hy
      exact hy.1
    · exact ⟨rfl, rfl, rfl, fun _ h => h⟩
  · cases h
    exact ⟨rfl, id, fun _ => ⟨rfl, rfl, rfl, fun _ h => h⟩, (List.map_id _).symm⟩

/-- Mapping blocks by `KeepsBlock` keeps the successor map. -/
private theorem succMapWith_map {e : String × CBlock → String × CBlock} (he : KeepsBlock e)
    (L : List (String × CBlock)) :
    CFG.succMapWith (·.transfer.targets) (L.map e) = CFG.succMapWith (·.transfer.targets) L := by
  unfold CFG.succMapWith
  rw [List.foldl_map]
  congr 1
  funext m lb
  obtain ⟨l, b⟩ := lb
  have h := he (l, b)
  rcases hlb : e (l, b) with ⟨l', b'⟩
  rw [hlb] at h
  obtain ⟨h1, -, h3, -⟩ := h
  dsimp only at h1 h3 ⊢
  rw [h1, h3]

/-- Mapping blocks by `KeepsBlock` keeps the predecessor map. -/
private theorem predMapWith_map {e : String × CBlock → String × CBlock} (he : KeepsBlock e)
    (L : List (String × CBlock)) :
    CFG.predMapWith (·.transfer.targets) (L.map e) = CFG.predMapWith (·.transfer.targets) L := by
  unfold CFG.predMapWith
  simp only [Id.run, Bool.not_eq_eq_eq_not, Bool.not_true,
      Std.HashMap.contains_eq_false_iff_not_mem,
    ite_not, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, bind_pure]
  have h1 : ∀ (L : List (String × CBlock)) (m : Std.HashMap String (List String)),
      (Id.run (forIn (L.map e) m fun x (s : Std.HashMap String (List String)) =>
        if x.fst ∈ s then pure (ForInStep.yield s) else pure (ForInStep.yield (s.insert x.fst
            [])))) =
      Id.run (forIn L m fun x (s : Std.HashMap String (List String)) =>
        if x.fst ∈ s then pure (ForInStep.yield s) else pure (ForInStep.yield (s.insert x.fst
            []))) := by
    intro L
    induction L with
    | nil => intro m; rfl
    | cons a L ih =>
      intro m
      simp only [List.map_cons, List.forIn_cons, (he a).1]
      split <;> exact ih _
  have h2 : ∀ (L : List (String × CBlock)) (m : Std.HashMap String (List String)),
      List.foldl (fun b a => List.foldl (fun b a_1 => b.insert a_1 (a.fst :: b.getD a_1 [])) b
        a.snd.transfer.targets) m (L.map e) =
      List.foldl (fun b a => List.foldl (fun b a_1 => b.insert a_1 (a.fst :: b.getD a_1 [])) b
        a.snd.transfer.targets) m L := by
    intro L
    induction L with
    | nil => intro m; rfl
    | cons a L ih =>
      intro m
      simp only [List.map_cons, List.foldl_cons, (he a).1, (he a).2.2.1]
      exact ih _
  have hmap := h1 L ∅
  simp only [Id.run] at hmap
  rw [hmap]
  simp only [h2]

/-- Mapping blocks by `KeepsBlock` keeps the computed dominators. -/
private theorem computeDominators_map {g cfg0 : DetCFG} {e : String × CBlock → String × CBlock}
    (he : KeepsBlock e) (hb : cfg0.blocks = g.blocks.map e) (hent : cfg0.entry = g.entry) :
    cfg0.computeDominators = g.computeDominators := by
  have hs : cfg0.succMap = g.succMap := by
    unfold CFG.succMap; rw [hb]; exact succMapWith_map he _
  have hp : cfg0.predMap = g.predMap := by
    unfold CFG.predMap; rw [hb]; exact predMapWith_map he _
  have hl : cfg0.labels = g.labels := by
    unfold CFG.labels; rw [hb, List.map_map]; congr 1; funext x; exact (he x).1
  unfold CFG.computeDominators CFG.dominatorsOfIdoms CFG.computeIdoms
  rw [hs, hp, hl, hent]

/-- Looking a label up in blocks mapped by `KeepsBlock` finds the mapped block. -/
private theorem lookup_map_keep {e : String × CBlock → String × CBlock} (he : KeepsBlock e)
    {L : List (String × CBlock)} {l : String} {blk : CBlock} (h : L.lookup l = some blk) :
    (L.map e).lookup l = some (e (l, blk)).2 := by
  induction L with
  | nil => cases h
  | cons x L ih =>
    obtain ⟨k, b⟩ := x
    have hk := (he (k, b)).1
    simp only [List.lookup_cons, List.map_cons] at h ⊢
    rcases hek : e (k, b) with ⟨k', b'⟩
    rw [hek] at hk
    dsimp only at hk
    subst hk
    simp only [List.lookup_cons]
    by_cases hlk : l = k'
    · subst hlk
      simp only [beq_self_eq_true] at h ⊢
      cases h
      rw [hek]
    · have : (l == k') = Bool.false := by simpa using hlk
      simp only [this] at h ⊢
      exact ih h

/-- Retargeting by the identity changes nothing. -/
private theorem retarget_id (tr : TransferCmd String Expression) : TransferCmd.mapTargets id tr = tr := by
  cases tr <;> rfl

/-- Erasing the entries of a field from metadata, or not, keeps only entries it had. -/
private theorem mem_ite_erase (c : Prop) [Decidable c] (md : MetaData Expression)
    (fld : MetaDataElem.Field Expression) :
    ∀ z ∈ (if c then md.eraseAllElems fld else md).toList, z ∈ md.toList := by
  intro z hz
  split at hz
  · simp only [MetaData.eraseAllElems, Array.toList_filter, List.mem_filter] at hz
    exact hz.1
  · exact hz

/-- The back-edge sources of header `h`. -/
private def srcsOf (edges : Array (String × Array String)) (h : String) : List String :=
  ((Std.HashMap.ofList edges.toList).getD h #[]).toList

/-- The blocks of the natural loop of `h`, as `cutLoopsCore` lists them. -/
private def bodyBlocksOf (cfg0 : DetCFG) (NL : String → List String → Std.HashSet String)
    (edges : Array (String × Array String)) (h : String) : List (String × CBlock) :=
  List.filterMap (fun i => cfg0.blocks.toArray[i]?)
    ((List.filterMap (List.foldl (fun (m : Std.HashMap String Nat) x =>
        m.insertIfNew x.1.fst x.snd) ∅
        cfg0.blocks.zipIdx).get?
      (NL h (srcsOf edges h)).toList).toArray.qsort fun x1 x2 => decide (x1 < x2)).toList

/-- The variables the loop of `h` modifies, as `cutLoopsCore` lists them. -/
private def modifiedOf (cfg0 : DetCFG) (NL : String → List String → Std.HashSet String)
    (edges : Array (String × Array String)) (h : String) : List Expression.Ident :=
  (List.foldl (fun (x : Std.HashSet String × Array Expression.Ident) v =>
      if x.fst.contains v.name = Bool.true then (x.fst, x.snd) else (x.fst.insert v.name,
          x.snd.push v))
    (∅, #[]) (List.flatMap Command.modifiedVars
      (List.flatMap (fun x => x.snd.cmds) (bodyBlocksOf cfg0 NL edges h)))).snd.toList

/-- The block `cutLoopsCore` reads for header `h`. -/
private def hblkOf (blockOf : Std.HashMap String CBlock) (h : String) : CBlock :=
  blockOf.getD h { cmds := [], transfer := .finish .empty }

/-- The state of the loop over the headers in `cutLoopsCore`. -/
private abbrev HState := Std.HashSet String × Std.HashSet String × Std.HashMap String String ×
  Std.HashMap String CBlock × Std.HashMap (String × String) String × Array (String × CBlock)

/-- The invariant of the loop over the headers: the taken labels hold the input's; each cut
    header has a fresh pre-header label of its own, its invariants, its pre-header block, blocks of
    its loop that declare nothing, and a back-edge label for each of its back-edge sources; every
    back-edge label is that of a source of a cut header; every back-edge block checks the
    invariants of a cut header. -/
private def HInv (n : String) (cfg0 : DetCFG) (blockOf : Std.HashMap String CBlock)
    (NL : String → List String → Std.HashSet String) (edges : Array (String × Array String))
    (st : HState) : Prop :=
  (∀ l ∈ cfg0.labels, st.1.contains l = Bool.true) ∧
  (∀ h p, st.2.2.1.get? h = some p → st.1.contains p = Bool.true ∧ p ∉ cfg0.labels ∧
    (∀ h', st.2.2.1.get? h' = some p → h' = h) ∧
    ∃ invs, loopInvariants n h (hblkOf blockOf h) = .ok invs ∧
      (∃ emd amd, st.2.2.2.1.get? h = some ⟨preCmds h invs (hblkOf blockOf h).transfer.md
        (modifiedOf cfg0 NL edges h) emd amd, TransferCmd.jump h (hblkOf blockOf h).transfer.md,
            .empty⟩) ∧
      (∀ lb ∈ bodyBlocksOf cfg0 NL edges h, lb.2.cmds.flatMap Command.definedVars = []) ∧
      (∀ b ∈ srcsOf edges h, (st.2.2.2.2.1.get? (b, h)).isSome = Bool.true)) ∧
  (∀ b t bl, st.2.2.2.2.1.get? (b, t) = some bl → (st.2.2.1.get? t).isSome = Bool.true ∧
    b ∈ srcsOf edges t) ∧
  (∀ x ∈ st.2.2.2.2.2.toList, ∃ t, (st.2.2.1.get? t).isSome = Bool.true ∧ ∃ invs,
    loopInvariants n t (hblkOf blockOf t) = .ok invs ∧ ∃ (lab : Nat →
        String) (md₁ : Nat → MetaData Expression)
      (lab' : String), x.2 = ⟨invs.mapIdx (fun i inv => .cmd (.check (lab i) inv (md₁ i))) ++
        [.cmd (.assume lab' (Lambda.LExpr.boolConst cfgLoopElimLoc Bool.false)
          (hblkOf blockOf t).transfer.md)], .finish (hblkOf blockOf t).transfer.md, .empty⟩)

/-- The index map `cutLoopsCore` builds sends a label to the position of a block with it, and
    holds every label. -/
private theorem blockIdx_spec (L : List (String × CBlock)) :
    (∀ l i, (List.foldl (fun (m : Std.HashMap String Nat) x => m.insertIfNew x.1.fst x.snd) ∅
        L.zipIdx).get? l = some i → ∃ b, L[i]? = some (l, b)) ∧
    (∀ lb ∈ L, ((List.foldl (fun (m : Std.HashMap String Nat) x => m.insertIfNew x.1.fst x.snd) ∅
        L.zipIdx).get? lb.1).isSome = Bool.true) := by
  have key : ∀ (Z : List ((String × CBlock) × Nat)) (m : Std.HashMap String Nat),
      (∀ x ∈ Z, L[x.2]? = some x.1) → (∀ l i, m.get? l = some i → ∃ b, L[i]? = some (l, b)) →
      (∀ l i, (Z.foldl (fun (m : Std.HashMap String Nat) x =>
          m.insertIfNew x.1.fst x.snd) m).get? l =
        some i → ∃ b, L[i]? = some (l, b)) ∧
      (∀ x ∈ Z, ((Z.foldl (fun (m : Std.HashMap String Nat) x =>
          m.insertIfNew x.1.fst x.snd) m).get?
        x.1.1).isSome = Bool.true) ∧
      (∀ l, (m.get? l).isSome = Bool.true → ((Z.foldl (fun (m : Std.HashMap String Nat) x =>
        m.insertIfNew x.1.fst x.snd) m).get? l).isSome = Bool.true) := by
    intro Z
    induction Z with
    | nil => exact fun m _ hm => ⟨hm, by simp, fun _ h => h⟩
    | cons z Z ih =>
      intro m hZ hm
      have hz := hZ z List.mem_cons_self
      have hm' : ∀ l i, (m.insertIfNew z.1.1 z.2).get? l = some i → ∃ b, L[i]? = some (l, b) := by
        intro l i hi
        simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insertIfNew] at hi
        split at hi
        · rename_i hc
          obtain ⟨hk, -⟩ := hc
          simp only [beq_iff_eq] at hk
          cases hi
          exact ⟨z.1.2, by rw [hz, ← hk]⟩
        · exact hm l i hi
      obtain ⟨i1, i2, i3⟩ := ih _ (fun x hx => hZ x (List.mem_cons_of_mem _ hx)) hm'
      refine ⟨i1, fun x hx => ?_, fun l hl => i3 l ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact i3 _ (by rw [Std.HashMap.isSome_get?_insertIfNew]; simp)
        · exact i2 x hx
      · rw [Std.HashMap.isSome_get?_insertIfNew, hl, Bool.or_true]
  have hZ : ∀ x ∈ L.zipIdx, L[x.2]? = some x.1 := by
    intro x hx
    obtain ⟨⟨a, i⟩⟩ := x
    have := List.mem_zipIdx hx
    simp_all
  obtain ⟨h1, h2, -⟩ := key L.zipIdx ∅ hZ (fun _ _ h => by simp at h)
  refine ⟨h1, fun lb hlb => ?_⟩
  obtain ⟨i, hi⟩ := List.getElem_of_mem hlb
  obtain ⟨hlt, hi⟩ := hi
  exact h2 (lb, i) (List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hlt, hi]))

/-- The blocks of the natural loop are blocks of the input whose labels are in the loop, and every
    block of the input with a label in the loop is among them. -/
private theorem mem_bodyBlocksOf {cfg0 : DetCFG} (hnd : cfg0.labels.Nodup)
    {NL : String → List String → Std.HashSet String} {edges : Array (String × Array String)}
    {h : String} {lb : String × CBlock} :
    lb ∈ bodyBlocksOf cfg0 NL edges h ↔
      lb ∈ cfg0.blocks ∧ (NL h (srcsOf edges h)).contains lb.1 = Bool.true := by
  obtain ⟨h1, h2⟩ := blockIdx_spec cfg0.blocks
  unfold bodyBlocksOf
  simp only [List.mem_filterMap, Array.mem_qsort, List.getElem?_toArray]
  constructor
  · rintro ⟨i, ⟨l, hl, hi⟩, hlb⟩
    obtain ⟨b, hb⟩ := h1 l i hi
    rw [hb] at hlb
    cases hlb
    refine ⟨List.mem_of_getElem? hb, ?_⟩
    simpa [Std.HashSet.mem_toList] using hl
  · rintro ⟨hmem, hc⟩
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (h2 lb hmem)
    obtain ⟨b, hb⟩ := h1 lb.1 i hi
    refine ⟨i, ⟨lb.1, by simpa [Std.HashSet.mem_toList] using hc, hi⟩, ?_⟩
    rw [hb]
    have hm := List.mem_of_getElem? hb
    have : b = lb.2 := by
      have e1 := List.lookup_of_mem_nodup _ hnd _ _ hm
      have e2 := List.lookup_of_mem_nodup _ hnd _ _ hmem
      rw [e1] at e2
      exact Option.some.inj e2
    subst this
    rfl

/-- The variables `modifiedOf` lists are those modified by a command of a block of the loop, each
    once by name. -/
private theorem mem_modifiedOf {cfg0 : DetCFG} {NL : String → List String → Std.HashSet String}
    {edges : Array (String × Array String)} {h : String} {x : Expression.Ident} :
    x ∈ modifiedOf cfg0 NL edges h ↔ ∃ lb ∈ bodyBlocksOf cfg0 NL edges h, ∃ c ∈ lb.2.cmds,
      x ∈ Command.modifiedVars c := by
  have key : ∀ (vs : List Expression.Ident) (st : Std.HashSet String × Array Expression.Ident),
      (∀ y ∈ st.2.toList, st.1.contains y.name = Bool.true) →
      (∀ n, st.1.contains n = Bool.true → ∃ y ∈ st.2.toList, y.name = n) →
      ∀ x, x ∈ (vs.foldl (fun (x : Std.HashSet String × Array Expression.Ident) v =>
        if x.fst.contains v.name = Bool.true then (x.fst, x.snd)
        else (x.fst.insert v.name, x.snd.push v)) st).2.toList ↔ x ∈ st.2.toList ∨ x ∈ vs := by
    intro vs
    induction vs with
    | nil => intro st _ _ x; simp
    | cons v vs ih =>
      intro st hs1 hs2 x
      rw [List.foldl_cons]
      split
      · rename_i hc
        rw [ih _ hs1 hs2]
        obtain ⟨y, hy, hyn⟩ := hs2 _ hc
        have : y = v := by cases y; cases v; simp_all
        subst this
        constructor
        · rintro (h | h)
          · exact .inl h
          · exact .inr (List.mem_cons_of_mem _ h)
        · rintro (h | h)
          · exact .inl h
          · rcases List.mem_cons.mp h with rfl | h
            · exact .inl hy
            · exact .inr h
      · rename_i hc
        rw [ih _ ?_ ?_]
        · simp only [Array.toList_push, List.mem_append, List.mem_cons, List.not_mem_nil, false_or,
            or_assoc]
        · intro y hy
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · simp [hs1 y hy]
          · simp
        · intro n hn
          simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hn
          rcases hn with rfl | hn
          · exact ⟨v, by simp, rfl⟩
          · obtain ⟨y, hy, rfl⟩ := hs2 _ hn
            exact ⟨y, by simp [hy], rfl⟩
  unfold modifiedOf
  rw [key _ (∅, #[]) (by simp) (by simp)]
  simp only [List.not_mem_nil, false_or, List.mem_flatMap]
  constructor
  · rintro ⟨c, ⟨lb, hlb, hc⟩, hx⟩
    exact ⟨lb, hlb, c, hc, hx⟩
  · rintro ⟨lb, hlb, c, hc, hx⟩
    exact ⟨c, ⟨lb, hlb, hc⟩, hx⟩

/-- A back-edge source of `t` is a source of an edge into `t` that `backEdges` found. -/
private theorem of_mem_srcsOf {edges : Array (String × Array String)} {t b : String}
    (h : b ∈ srcsOf edges t) : ∃ v, (t, v) ∈ edges.toList ∧ b ∈ v.toList := by
  unfold srcsOf at h
  rcases Std.HashMap.getD_ofList_cases edges.toList t #[] with he | he
  · rw [he] at h; cases h
  · exact ⟨_, he, h⟩

/-- The state of the loop over the back-edge sources of one header. -/
private abbrev BState :=
    Std.HashSet String × Std.HashSet String × Std.HashMap (String × String) String ×
  Array (String × CBlock)

/-- The loop over the back-edge sources of header `a`, when each step grows the taken labels,
    records a label for its edge, and pushes a block satisfying `P`. -/
private theorem backFold (a : String) (P : String × CBlock → Prop) (F : String → BState → BState)
    (hF : ∀ b st, (∀ x, st.1.contains x = Bool.true → (F b st).1.contains x = Bool.true) ∧
      (∃ v, (F b st).2.2.1 = st.2.2.1.insert (b, a) v) ∧
      ∃ x, P x ∧ (F b st).2.2.2 = st.2.2.2.push x) :
    ∀ (srcs : List String) (st : BState),
    (∀ x, st.1.contains x = Bool.true →
      (srcs.foldl (fun st b => F b st) st).1.contains x = Bool.true) ∧
    (∀ k, (st.2.2.1.get? k).isSome = Bool.true →
      ((srcs.foldl (fun st b => F b st) st).2.2.1.get? k).isSome = Bool.true) ∧
    (∀ b ∈ srcs, ((srcs.foldl (fun st b => F b st) st).2.2.1.get? (b, a)).isSome = Bool.true) ∧
    (∀ k v, (srcs.foldl (fun st b => F b st) st).2.2.1.get? k = some v →
      st.2.2.1.get? k = some v ∨ (k.2 = a ∧ k.1 ∈ srcs)) ∧
    (∀ x ∈ (srcs.foldl (fun st b => F b st) st).2.2.2.toList, x ∈ st.2.2.2.toList ∨ P x)
  | [], st => ⟨fun _ h => h, fun _ h => h, by simp, fun _ _ h => .inl h, fun _ h => .inl h⟩
  | b :: srcs, st => by
    obtain ⟨h1, ⟨v, h2⟩, x, hx, h3⟩ := hF b st
    obtain ⟨i1, i2, i3, i4, i5⟩ := backFold a P F hF srcs (F b st)
    simp only [List.foldl_cons]
    refine ⟨fun y hy => i1 y (h1 y hy), fun k hk => i2 k ?_, fun b' hb' => ?_, fun k v' hk => ?_,
      fun y hy => ?_⟩
    · rw [h2, Std.HashMap.get?_insert]; split
      · simp
      · exact hk
    · rcases List.mem_cons.mp hb' with rfl | hb'
      · exact i2 _ (by rw [h2, Std.HashMap.get?_insert]; simp)
      · exact i3 b' hb'
    · rcases i4 k v' hk with hk | ⟨hk1, hk2⟩
      · rw [h2, Std.HashMap.get?_insert] at hk
        split at hk
        · rename_i heq
          simp only [beq_iff_eq] at heq
          subst heq
          exact .inr ⟨rfl, List.mem_cons_self⟩
        · exact .inl hk
      · exact .inr ⟨hk1, List.mem_cons_of_mem _ hk2⟩
    · rcases i5 y hy with hy | hy
      · rw [h3, Array.toList_push] at hy
        rcases List.mem_append.mp hy with hy | hy
        · exact .inl hy
        · rw [List.mem_singleton.mp hy]; exact .inr hx
      · exact .inr hy

/-- One step of the loop over the headers keeps `HInv`. -/
private theorem hinv_step {n : String} {cfg0 : DetCFG} {blockOf : Std.HashMap String CBlock}
    {NL : String → List String → Std.HashSet String} {edges : Array (String × Array String)}
    {st : HState} (hP : HInv n cfg0 blockOf NL edges st) (a : String) {invs : List Expression.Expr}
    (hinvs : loopInvariants n a (hblkOf blockOf a) = .ok invs)
    (hguard : ∀ lb ∈ bodyBlocksOf cfg0 NL edges a, lb.2.cmds.flatMap Command.definedVars = [])
    (emd amd : Nat → Expression.Expr → MetaData Expression) (R : BState)
    (h1 : ∀ x, (st.1.insert (Strata.Name.freshName st.1
      (toString cfgLoopElimBlockPrefix ++ toString "pre_" ++ toString a))).contains x = Bool.true →
      R.1.contains x = Bool.true)
    (h2 : ∀ k, (st.2.2.2.2.1.get? k).isSome = Bool.true → (R.2.2.1.get? k).isSome = Bool.true)
    (h3 : ∀ b ∈ srcsOf edges a, (R.2.2.1.get? (b, a)).isSome = Bool.true)
    (h4 : ∀ k v, R.2.2.1.get? k = some v → st.2.2.2.2.1.get? k = some v ∨
      (k.2 = a ∧ k.1 ∈ srcsOf edges a))
    (h5 : ∀ x ∈ R.2.2.2.toList, x ∈ st.2.2.2.2.2.toList ∨ ∃ (lab : Nat → String)
      (md₁ : Nat → MetaData Expression) (lab' : String),
      x.2 = ⟨invs.mapIdx (fun i inv => .cmd (.check (lab i) inv (md₁ i))) ++
        [.cmd (.assume lab' (Lambda.LExpr.boolConst cfgLoopElimLoc Bool.false)
          (hblkOf blockOf a).transfer.md)], .finish (hblkOf blockOf a).transfer.md, .empty⟩) :
    HInv n cfg0 blockOf NL edges (R.1, R.2.1, st.2.2.1.insert a (Strata.Name.freshName st.1
        (toString cfgLoopElimBlockPrefix ++ toString "pre_" ++ toString a)),
      st.2.2.2.1.insert a ⟨preCmds a invs (hblkOf blockOf a).transfer.md (modifiedOf cfg0 NL edges
          a) emd amd,
        TransferCmd.jump a (hblkOf blockOf a).transfer.md, .empty⟩, R.2.2.1, R.2.2.2) := by
  obtain ⟨T1, T2, T3, T4⟩ := hP
  have hfresh₀ := Strata.Name.freshName_not_mem st.1
    (toString cfgLoopElimBlockPrefix ++ toString "pre_" ++ toString a)
  generalize Strata.Name.freshName st.1
    (toString cfgLoopElimBlockPrefix ++ toString "pre_" ++ toString a) = pre at *
  have hfresh : st.1.contains pre = Bool.false := by simpa using hfresh₀
  clear hfresh₀
  have hmono : ∀ x, st.1.contains x = Bool.true → R.1.contains x = Bool.true :=
    fun x hx => h1 x (by simp [hx])
  refine ⟨fun l hl => hmono l (T1 l hl), fun h p hp => ?_, fun b t bl hb => ?_, fun x hx => ?_⟩
  · simp only [Std.HashMap.get?_insert] at hp ⊢
    by_cases hha : a = h
    · subst hha
      simp only [beq_self_eq_true, ite_true, Option.some.injEq] at hp
      subst hp
      refine ⟨h1 _ (by simp), fun hl => absurd (T1 _ hl) (by rw [hfresh]; simp), fun h' hh' => ?_,
        invs, hinvs, ⟨emd, amd, by simp⟩,
        hguard, h3⟩
      by_cases hah : a = h'
      · exact hah.symm
      · simp only [beq_iff_eq, hah, ite_false] at hh'
        exact absurd (T2 h' _ hh').1 (by rw [hfresh]; simp)
    · simp only [beq_iff_eq, hha, ite_false] at hp ⊢
      obtain ⟨p1, p2, p3, invs', p4, p5, p6, p7⟩ := T2 h p hp
      refine ⟨hmono p p1, p2, fun h' hh' => ?_, invs', p4,
        p5.imp fun _ p5 => p5.imp fun _ p5 => by simpa [hha] using p5,
        p6,
        fun b hb => h2 _ (p7 b hb)⟩
      by_cases hah : a = h'
      · subst hah
        simp only [ite_true, Option.some.injEq] at hh'
        rw [← hh'] at p1
        exact absurd p1 (by rw [hfresh]; simp)
      · simp only [hah, ite_false] at hh'
        exact p3 h' hh'
  · rcases h4 _ _ hb with hb | ⟨rfl, hsrc⟩
    · obtain ⟨q1, q2⟩ := T3 b t bl hb
      exact ⟨Std.HashMap.isSome_get?_insert q1, q2⟩
    · exact ⟨by simp, hsrc⟩
  · rcases h5 x hx with hx | hx
    · obtain ⟨t, ht, rest⟩ := T4 x hx
      exact ⟨t, Std.HashMap.isSome_get?_insert ht, rest⟩
    · exact ⟨a, by simp, invs, hinvs, hx⟩

/-- One step of the loop over the headers keeps `HInv`, its inner loop over the back-edge
    sources given by its step `F`. -/
private theorem hinv_step' {n : String} {cfg0 : DetCFG} {blockOf : Std.HashMap String CBlock}
    {NL : String → List String → Std.HashSet String} {edges : Array (String × Array String)}
    {st : HState} (hP : HInv n cfg0 blockOf NL edges st) (a : String) {invs : List Expression.Expr}
    (hinvs : loopInvariants n a (hblkOf blockOf a) = .ok invs)
    (hguard : ∀ lb ∈ bodyBlocksOf cfg0 NL edges a, lb.2.cmds.flatMap Command.definedVars = [])
    (emd amd : Nat → Expression.Expr → MetaData Expression) (F : String → BState → BState)
    (hF : ∀ b st, (∀ x, st.1.contains x = Bool.true → (F b st).1.contains x = Bool.true) ∧
      (∃ v, (F b st).2.2.1 = st.2.2.1.insert (b, a) v) ∧
      ∃ x, (∃ (lab : Nat → String) (md₁ : Nat → MetaData Expression) (lab' : String),
        x.2 = ⟨invs.mapIdx (fun i inv => .cmd (.check (lab i) inv (md₁ i))) ++
          [.cmd (.assume lab' (Lambda.LExpr.boolConst cfgLoopElimLoc Bool.false)
            (hblkOf blockOf a).transfer.md)], .finish (hblkOf blockOf a).transfer.md, .empty⟩) ∧
        (F b st).2.2.2 = st.2.2.2.push x) :
    let R := (srcsOf edges a).foldl (fun st b => F b st) (st.1.insert (Strata.Name.freshName st.1
      (toString cfgLoopElimBlockPrefix ++ toString "pre_" ++ toString a)), st.2.1, st.2.2.2.2.1,
      st.2.2.2.2.2)
    HInv n cfg0 blockOf NL edges (R.1, R.2.1, st.2.2.1.insert a (Strata.Name.freshName st.1
        (toString cfgLoopElimBlockPrefix ++ toString "pre_" ++ toString a)),
      st.2.2.2.1.insert a ⟨preCmds a invs (hblkOf blockOf a).transfer.md (modifiedOf cfg0 NL edges
          a) emd amd,
        TransferCmd.jump a (hblkOf blockOf a).transfer.md, .empty⟩, R.2.2.1, R.2.2.2) := by
  intro R
  obtain ⟨i1, i2, i3, i4,
      i5⟩ := backFold a _ F hF (srcsOf edges a) (st.1.insert (Strata.Name.freshName st.1
      (toString cfgLoopElimBlockPrefix ++ toString "pre_" ++ toString a)), st.2.1, st.2.2.2.2.1,
      st.2.2.2.2.2)
  exact hinv_step hP a hinvs hguard emd amd R i1 i2 i3 i4 i5

/-- The step `F1` of a loop over the back-edge sources, with each element it pushes onto the last
    component replaced by its image under `k`. -/
private def fuseStep {A B C γ δ : Type} (F1 : A × B × C × Array γ → String → A × B × C × Array γ)
    (k : γ → δ) (st : A × B × C × Array δ) (b : String) : A × B × C × Array δ :=
  let r := F1 (st.1, st.2.1, st.2.2.1, #[]) b
  (r.1, r.2.1, r.2.2.1, r.2.2.2.foldl (fun acc z => acc.push (k z)) st.2.2.2)

/-- A loop over `l` whose step `F1` appends to the last component, without reading it, followed by
    a loop pushing the image under `k` of each element it appended, is the loop of
    `fuseStep F1 k`. -/
private theorem foldl_fuse {A B C D E γ δ : Type}
    {F1 : A × B × C × Array γ → String → A × B × C × Array γ} {k : γ → δ}
    {l : List String} {t : A} {u : B} {c : C} {x : D} {y : E} {ys : Array δ}
    (hF1 : ∀ st b, F1 st b = ((F1 (st.1, st.2.1, st.2.2.1, #[]) b).1,
      (F1 (st.1, st.2.1, st.2.2.1, #[]) b).2.1, (F1 (st.1, st.2.1, st.2.2.1, #[]) b).2.2.1,
      st.2.2.2 ++ (F1 (st.1, st.2.1, st.2.2.1, #[]) b).2.2.2)) :
    ((l.foldl F1 (t, u, c, #[])).1, (l.foldl F1 (t, u, c, #[])).2.1, x, y,
      (l.foldl F1 (t, u, c, #[])).2.2.1,
      (l.foldl F1 (t, u, c, #[])).2.2.2.foldl (fun acc z => acc.push (k z)) ys) =
    ((l.foldl (fuseStep F1 k) (t, u, c, ys)).1, (l.foldl (fuseStep F1 k) (t, u, c, ys)).2.1, x, y,
      (l.foldl (fuseStep F1 k) (t, u, c, ys)).2.2.1,
      (l.foldl (fuseStep F1 k) (t, u, c, ys)).2.2.2) := by
  have key : ∀ (l : List String) (st : A × B × C × Array γ) (ys : Array δ),
      ((l.foldl F1 st).1, (l.foldl F1 st).2.1, (l.foldl F1 st).2.2.1,
        (l.foldl F1 st).2.2.2.foldl (fun acc z => acc.push (k z)) ys) =
      l.foldl (fuseStep F1 k)
        (st.1, st.2.1, st.2.2.1, st.2.2.2.foldl (fun acc z => acc.push (k z)) ys) := by
    intro l
    induction l with
    | nil => exact fun _ _ => rfl
    | cons b l ih =>
      intro st ys
      simp only [List.foldl_cons]
      rw [ih, hF1 st b, Array.foldl_append]
      rfl
  exact congrArg (fun R => (R.1, R.2.1, x, y, R.2.2.1, R.2.2.2)) (key l (t, u, c, #[]) ys)

/-- The block `cutLoops` puts on a back edge into a header with invariants `invs` and transfer
    metadata `md`: checks of the invariants, then `assume false`. -/
private abbrev BackBlk (invs : List Expression.Expr) (lab : Nat → String)
    (md₁ : Nat → MetaData Expression) (lab' : String) (md : MetaData Expression) : CBlock :=
  ⟨invs.mapIdx (fun i inv => .cmd (.check (lab i) inv (md₁ i))) ++
    [.cmd (.assume lab' (Lambda.LExpr.boolConst cfgLoopElimLoc Bool.false) md)], .finish md, .empty⟩

/-- The invariant of the loop over the headers about back-edge labels, for the taken labels `T`,
    the pre-header labels `pl`, the back-edge labels `bl` and the back-edge blocks `bb`: `T`
    holds the input's labels, the pre-header labels and the back-edge block labels, and every
    back-edge label is new to the input, labels no pre-header, and labels in `bb` a back-edge
    block that checks the invariants of its header. -/
private def HInvB (n : String) (cfg0 : DetCFG) (blockOf : Std.HashMap String CBlock)
    (T : Std.HashSet String) (pl : Std.HashMap String String)
    (bl : Std.HashMap (String × String) String) (bb : Array (String × CBlock)) : Prop :=
  (∀ l ∈ cfg0.labels, T.contains l = Bool.true) ∧
  (∀ h p, pl.get? h = some p → T.contains p = Bool.true) ∧
  (∀ x ∈ bb.toList, T.contains x.1 = Bool.true) ∧
  (∀ k b, bl.get? k = some b → b ∉ cfg0.labels ∧ (∀ h, pl.get? h ≠ some b) ∧
    ∃ invs, loopInvariants n k.2 (hblkOf blockOf k.2) = .ok invs ∧
    ∃ (lab : Nat → String) (md₁ : Nat → MetaData Expression) (lab' : String),
      bb.toList.lookup b = some (BackBlk invs lab md₁ lab' (hblkOf blockOf k.2).transfer.md))

/-- Taking a label new to the taken labels as the pre-header label of header `a` keeps
    `HInvB`. -/
private theorem hinvB_pre {n : String} {cfg0 : DetCFG} {blockOf : Std.HashMap String CBlock}
    {T : Std.HashSet String} {pl : Std.HashMap String String}
    {bl : Std.HashMap (String × String) String} {bb : Array (String × CBlock)} {a x : String}
    (h : HInvB n cfg0 blockOf T pl bl bb) (hx : T.contains x = Bool.false) :
    HInvB n cfg0 blockOf (T.insert x) (pl.insert a x) bl bb := by
  obtain ⟨B1, B2, B3, B4⟩ := h
  refine ⟨fun l hl => by simp [B1 l hl], fun h p hp => ?_, fun y hy => by simp [B3 y hy],
    fun k b hk => ?_⟩
  · rw [Std.HashMap.get?_insert] at hp
    split at hp
    · cases hp; simp
    · simp [B2 h p hp]
  · obtain ⟨c1, c2, rest⟩ := B4 k b hk
    refine ⟨c1, fun h hp => ?_, rest⟩
    rw [Std.HashMap.get?_insert] at hp
    split at hp
    · cases hp
      obtain ⟨invs, -, lab, md₁, lab', hbb⟩ := rest
      obtain ⟨z, hz, rfl⟩ : ∃ z ∈ bb.toList, z.1 = x := by
        obtain ⟨v, hv⟩ : ∃ v, bb.toList.lookup x = some v := ⟨_, hbb⟩
        exact ⟨(x, v), List.mem_of_lookup_eq_some hv, rfl⟩
      rw [B3 z hz] at hx; cases hx
    · exact c2 h hp

/-- A key of a list of pairs whose keys a set holds is not looked up when the set lacks it. -/
private theorem lookup_none_of_fresh {T : Std.HashSet String} {bb : List (String × CBlock)}
    (hbb : ∀ x ∈ bb, T.contains x.1 = Bool.true) {b : String} (hb : T.contains b = Bool.false) :
    bb.lookup b = none := by
  rw [List.lookup_eq_none_iff]
  intro x hx
  have hne : b ≠ x.1 := fun he => by rw [he, hbb x hx] at hb; cases hb
  simpa using hne

/-- The loop over the back-edge sources of header `a`, whose step takes a label new to the taken
    labels for its edge, takes it, and pushes a back-edge block with that label for the
    invariants `invs` of `a`, keeps `HInvB` for the pre-header labels `pl`. -/
private theorem hinvB_fold {n : String} {cfg0 : DetCFG} {blockOf : Std.HashMap String CBlock}
    {pl : Std.HashMap String String} (a : String) {invs : List Expression.Expr}
    (hinvs : loopInvariants n a (hblkOf blockOf a) = .ok invs) (F : String → BState → BState)
    (hF : ∀ b S, ∃ x lab md₁ lab' U, S.1.contains x = Bool.false ∧
      F b S = (S.1.insert x, U, S.2.2.1.insert (b, a) x,
        S.2.2.2.push (x, BackBlk invs lab md₁ lab' (hblkOf blockOf a).transfer.md))) :
    ∀ (srcs : List String) (S : BState), HInvB n cfg0 blockOf S.1 pl S.2.2.1 S.2.2.2 →
      HInvB n cfg0 blockOf (srcs.foldl (fun st b => F b st) S).1 pl
        (srcs.foldl (fun st b => F b st) S).2.2.1 (srcs.foldl (fun st b => F b st) S).2.2.2
  | [], _, h => h
  | b :: srcs, S, ⟨B1, B2, B3, B4⟩ => by
    obtain ⟨x, lab, md₁, lab', U, hx, hFS⟩ := hF b S
    refine hinvB_fold a hinvs F hF srcs (F b S) ?_
    rw [hFS]
    have hnone := lookup_none_of_fresh B3 hx
    refine ⟨fun l hl => by simp [B1 l hl], fun h p hp => by simp [B2 h p hp],
      fun y hy => ?_, fun k c hk => ?_⟩
    · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · simp [B3 y hy]
      · simp
    · simp only [Array.toList_push]
      rw [Std.HashMap.get?_insert] at hk
      split at hk
      · rename_i heq
        simp only [beq_iff_eq] at heq
        subst heq
        cases hk
        refine ⟨fun hl => ?_, fun h hp => ?_, invs, hinvs, lab, md₁, lab',
          by rw [List.lookup_append, hnone]; simp⟩
        · rw [B1 _ hl] at hx; cases hx
        · rw [B2 h _ hp] at hx; cases hx
      · obtain ⟨c1, c2, invs', i1, lab₀, md₀, lab₀', i2⟩ := B4 k c hk
        exact ⟨c1, c2, invs', i1, lab₀, md₀, lab₀', by rw [List.lookup_append, i2]; rfl⟩

/-- Retargeting agrees with another retargeting only if they send each target alike. -/
private theorem retarget_eq_apply {f f' : String → String} {tr : TransferCmd String Expression}
    (h : TransferCmd.mapTargets f tr = TransferCmd.mapTargets f' tr) {t : String} (ht : t ∈ tr.targets) : f t = f' t := by
  cases tr with
  | condGoto c lt lf md =>
    simp only [TransferCmd.mapTargets, TransferCmd.condGoto.injEq] at h
    simp only [TransferCmd.targets] at ht
    split at ht <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ht <;>
      rcases ht with rfl | rfl <;> simp_all
  | nondetGoto lt lf md =>
    simp only [TransferCmd.mapTargets, TransferCmd.nondetGoto.injEq] at h
    simp only [TransferCmd.targets] at ht
    split at ht <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ht <;>
      rcases ht with rfl | rfl <;> simp_all
  | finish => simp [TransferCmd.targets] at ht

/-- What `cutLoops` returns has the shape `CutShape`, and a back edge from a block of the input
    goes to a block of the output that checks the invariants of its header, then assumes
    `false` (`BackBlk`).  The cut headers are the targets of back
    edges, edges from a reachable block to a target the computed dominators say dominates it.
    Each block of the input is kept with its commands, its edges into a cut header `h` that are
    not back edges going to `h`'s new pre-header, which runs `preCmds` (the entry checks of
    `h`'s invariants, a marking `assume true`, havocs of the variables `M h` and assumptions of
    the invariants) and jumps to `h`; a back edge goes to a new block asserting the invariants
    and then `assume false`.  The natural loop of `h` holds `h` and the back-edge sources, is
    closed under reachable predecessors of its labels other than `h`, reaches a back-edge source
    from each of its labels without passing `h`, declares no local, and modifies exactly
    `M h`. -/
private theorem cutLoops_shape_be {procName : String} {g g' : DetCFG} {c : Bool}
    (h : cutLoops procName g = .ok (c, g')) (hnd : g.labels.Nodup) :
    ∃ d, CutShape g g' d ∧ ∀ l blk f md, g.blocks.lookup l = some blk →
      g'.blocks.lookup l = some ⟨blk.cmds, TransferCmd.mapTargets f blk.transfer, md⟩ →
      ∀ t ∈ blk.transfer.targets, d.BE l t = Bool.true →
      ∃ (lab : Nat → String) (md₁ : Nat → MetaData Expression) (lab' : String),
        g'.blocks.lookup (f t) = some (BackBlk (d.invs t) lab md₁ lab' (d.hmd t)) := by
  have hcore : cutLoopsCore procName g = .ok (c, g') := by
    obtain ⟨⟨c', g''⟩, hc, h⟩ := (Except.bind_is_ok _ _ _).mp h
    obtain ⟨-, -, ⟨⟩⟩ := (Except.bind_is_ok _ _ _).mp h
    exact hc
  clear h
  unfold cutLoopsCore at hcore
  dsimp only at hcore
  generalize hreach : CFG.reachableLabels g = reach at hcore
  generalize hdrop : dropUnreachableInvariants reach g = p at hcore
  obtain ⟨dd, cfg0⟩ := p
  dsimp only at hcore
  generalize hdom : (if (CFG.cycleLabelsWith (CFG.succMap cfg0) [cfg0.entry]).isEmpty = Bool.true
    then ∅ else CFG.computeDominators cfg0) = dom at hcore
  generalize hedges : CFG.backEdges dom reach cfg0 = edges at hcore
  generalize hNL : CFG.naturalLoop (CFG.predMap cfg0) reach (CFG.predEdges (CFG.predMap cfg0)) =
    NL at hcore
  generalize hbo : Std.HashMap.ofList cfg0.blocks = blockOf at hcore
  split at hcore
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcore
    obtain ⟨-, rfl⟩ := hcore
    obtain ⟨hent, e, he, hblocks⟩ := dropUnreachableInvariants_spec hdrop
    let d : CutData := ⟨fun _ => Bool.false, id, fun _ _ => Bool.false, fun _ => [],
      fun _ _ => Bool.false, fun _ => [], fun _ => .empty, fun _ _ _ => .empty, fun _ _ _ => .empty⟩
    refine ⟨d, ⟨by simp [d, hent], fun l blk hlk => ?_, fun _ _ h => by simp [d] at h,
      fun _ _ h => by simp [d] at h, fun _ _ h => by simp [d] at h, fun _ h => by simp [d] at h,
      fun _ _ h => by simp [d] at h, fun _ _ _ _ h => by simp [d] at h,
          fun _ _ h => by simp [d] at h,
      fun _ _ h => by simp [d] at h, fun _ _ _ h => by simp [d] at h, fun _ _ h => by simp [d] at h,
      fun lb hlb => ?_, fun lb hlb => ?_, fun _ h => by simp [d] at h⟩,
      fun _ _ _ _ _ _ _ _ h => by simp [d] at h⟩
    · obtain ⟨-, k2, k3, -⟩ := he (l, blk)
      refine ⟨id, (e (l, blk)).2.md, ?_, fun t _ => rfl⟩
      rw [hblocks, lookup_map_keep he hlk, retarget_id]
      rcases hel : (e (l, blk)).2 with ⟨ec, et, em⟩
      rw [hel] at k2 k3
      dsimp only at k2 k3
      subst k2 k3
      rfl
    · rw [hblocks, List.mem_map] at hlb
      obtain ⟨x, hx, rfl⟩ := hlb
      obtain ⟨k1, k2, k3, k4⟩ := he x
      exact .inl ⟨x.2, id, k1 ▸ hx, k2, by rw [retarget_id, k3], k4⟩
    · exact ⟨e lb, hblocks ▸ List.mem_map_of_mem hlb, (he lb).2.1⟩
  · rename_i hne
    obtain ⟨st, hloop, hcore⟩ := (Except.bind_is_ok _ _ _).mp hcore
    have hinv := forIn_except_inv (fun _ st => HInv procName cfg0 blockOf NL edges st ∧
      HInvB procName cfg0 blockOf st.1 st.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2) _ _ []
      _ _ ?_ ?_ ?_ (by rw [← Array.forIn_toList] at hloop; exact hloop)
    · obtain ⟨taken, uk, pL, pB, bL, bB⟩ := st
      obtain ⟨⟨T1, T2, T3, T4⟩, -, -, -, B4⟩ := hinv
      dsimp only at T1 T2 T3 T4 hcore
      obtain ⟨r, hr, hcore⟩ := (Except.bind_is_ok _ _ _).mp hcore
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcore
      obtain ⟨-, rfl⟩ := hcore
      -- The rebuilt blocks: each input block, retargeted, and the pre-headers of the cut headers.
      let fT : String → String → String := fun l t =>
        match bL.get? (l, t) with
        | some bl => bl
        | none => (pL.get? t).getD t
      have hrb :=
          forIn_except_inv (fun pre (st : Array (String × CBlock) × Array (String × CBlock)) =>
        List.Rel₂ (fun x y => y.1 = x.1 ∧ y.2.cmds = x.2.cmds ∧
          y.2.transfer = TransferCmd.mapTargets (fT x.1) x.2.transfer ∧
          ∀ z ∈ y.2.md.toList, z ∈ x.2.md.toList) pre st.1.toList ∧
        (∀ y ∈ st.2.toList, ∃ x ∈ pre, pL.get? x.1 = some y.1 ∧
          y.2 = pB.getD x.1 { cmds := [], transfer := .finish .empty }) ∧
        (∀ x ∈ pre, ∀ pl, pL.get? x.1 = some pl →
          (pl, pB.getD x.1 { cmds := [], transfer := .finish .empty }) ∈ st.2.toList))
        _ cfg0.blocks [] (#[], #[]) r ⟨.nil, by simp, by simp⟩ ?_ ?_ hr
      rotate_left
      · intro pre x ⟨B, PB⟩ st' _ ⟨h1, h2, h3⟩ hstep
        split at hstep <;>
          simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at hstep <;>
          subst hstep <;>
          refine ⟨by
              simp only [Array.toList_push]
              exact h1.append (.cons ⟨rfl, rfl, rfl, mem_ite_erase _ _ _⟩ .nil),
            fun y hy => ?_, fun x' hx' pl' hpl' => ?_⟩
        · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · obtain ⟨x', hx', e1, e2⟩ := h2 y hy
            exact ⟨x', List.mem_append_left _ hx', e1, e2⟩
          · exact ⟨x, by simp, ‹_›, rfl⟩
        · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx' ⊢
          rcases hx' with hx' | rfl
          · exact .inl (h3 x' hx' pl' hpl')
          · rename_i hpl
            cases hpl.symm.trans hpl'
            exact .inr rfl
        · obtain ⟨x', hx', e1, e2⟩ := h2 y hy
          exact ⟨x', List.mem_append_left _ hx', e1, e2⟩
        · simp only [List.mem_append, List.mem_singleton] at hx'
          rcases hx' with hx' | rfl
          · exact h3 x' hx' pl' hpl'
          · rename_i hpl
            exact absurd hpl' (hpl pl')
      · intro x st' st'' _ hstep
        split at hstep <;> simp [pure, Except.pure] at hstep
      simp only [List.nil_append] at hrb
      obtain ⟨hB, hPB1, hPB2⟩ := hrb
      have hkeys : (r.1.toList.map Prod.fst) = cfg0.labels := List.rel₂_keys hB fun _ _ h => h.1
      obtain ⟨hent, e, he, hblocks⟩ := dropUnreachableInvariants_spec hdrop
      have hlab0 : cfg0.labels = g.labels := by
        unfold CFG.labels; rw [hblocks, List.map_map]; congr 1; funext x; exact (he x).1
      have hnd0 : cfg0.labels.Nodup := hlab0 ▸ hnd
      have hlk0 : ∀ l blk, g.blocks.lookup l = some blk → cfg0.blocks.lookup l = some (e (l,
          blk)).2 :=
        fun l blk h => hblocks ▸ lookup_map_keep he h
      -- A block of `cfg0` is a block of `g` with the same label, commands and transfer.
      have hback0 : ∀ l b0, (l, b0) ∈ cfg0.blocks → ∃ b, (l, b) ∈ g.blocks ∧ b0.cmds = b.cmds ∧
          b0.transfer = b.transfer ∧ ∀ y ∈ b0.md.toList, y ∈ b.md.toList := by
        intro l b0 hm
        rw [hblocks, List.mem_map] at hm
        obtain ⟨⟨l', b⟩, hb, hx⟩ := hm
        obtain ⟨k1, k2, k3, k4⟩ := he (l', b)
        rw [hx] at k1 k2 k3 k4
        dsimp only at k1
        subst k1
        exact ⟨b, hb, k2, k3, k4⟩
      have hlkg : ∀ l b0, (l, b0) ∈ cfg0.blocks → ∃ b, g.blocks.lookup l = some b ∧
          b0.cmds = b.cmds ∧ b0.transfer = b.transfer := by
        intro l b0 hm
        obtain ⟨b, hb, k2, k3, -⟩ := hback0 l b0 hm
        exact ⟨b, List.lookup_of_mem_nodup _ hnd _ _ hb, k2, k3⟩
      have hdomeq : CFG.Dom.dominates dom = CFG.Dom.dominates g.computeDominators ∨
          ∀ a b, CFG.Dom.dominates dom a b = Bool.false := by
        rw [← hdom]
        split
        · exact .inr fun a b => by simp [CFG.Dom.dominates]
        · exact .inl (by rw [computeDominators_map he hblocks hent])
      -- What the natural-loop search gives for each header.
      have hNLspec : ∀ h, let B := NL h (srcsOf edges h)
          B.contains h = Bool.true ∧
          (∀ y, B.contains y = Bool.true → y = h ∨ (reach.contains y = Bool.true ∧
            ∃ b ∈ srcsOf edges h, ReflTrans (fun u v => CFG.Edge g.succMap u v ∧ v ≠ h) y b)) ∧
          (∀ s ∈ srcsOf edges h, reach.contains s = Bool.true → B.contains s = Bool.true) ∧
          (∀ y, B.contains y = Bool.true → y ≠ h → ∀ m ∈ (CFG.predMap cfg0).getD y [],
            reach.contains m = Bool.true → B.contains m = Bool.true) := by
        intro h
        rw [← hNL]
        refine naturalLoop_spec fun n m hm => ?_
        obtain ⟨blk0, hm0, ht⟩ := CFG.of_mem_predMap hm
        obtain ⟨b, hb, -, htr⟩ := hlkg m blk0 hm0
        unfold CFG.Edge
        rw [CFG.succMap_getD_lookup hnd, hb]
        show n ∈ b.transfer.targets
        rw [← htr]; exact ht
      let mds (h : String) : (Nat → Expression.Expr → MetaData Expression) ×
          (Nat → Expression.Expr → MetaData Expression) :=
        Classical.epsilon fun ea => pB.get? h = some ⟨preCmds h
          (match loopInvariants procName h (hblkOf blockOf h) with | .ok v => v | .error _ => [])
          (hblkOf blockOf h).transfer.md (modifiedOf cfg0 NL edges h) ea.1 ea.2,
          TransferCmd.jump h (hblkOf blockOf h).transfer.md, .empty⟩
      let d : CutData := {
        hdr := fun h => (pL.get? h).isSome
        pre := fun h => (pL.get? h).getD h
        BE := fun l t => (bL.get? (l, t)).isSome
        M := modifiedOf cfg0 NL edges
        body := fun h y => (NL h (srcsOf edges h)).contains y
        invs := fun h => match loopInvariants procName h (hblkOf blockOf h) with
          | .ok v => v
          | .error _ => []
        hmd := fun h => (hblkOf blockOf h).transfer.md
        emd := fun h => (mds h).1
        amd := fun h => (mds h).2 }
      -- The facts of a cut header.
      have hhdr : ∀ h, d.hdr h = Bool.true → ∃ p, pL.get? h = some p ∧ d.pre h = p ∧
          p ∉ cfg0.labels ∧ (∀ h', pL.get? h' = some p → h' = h) ∧
          ∃ invs, loopInvariants procName h (hblkOf blockOf h) = .ok invs ∧ d.invs h = invs ∧
          pB.get? h = some ⟨preCmds h invs (hblkOf blockOf h).transfer.md
            (modifiedOf cfg0 NL edges h) (d.emd h) (d.amd h),
            TransferCmd.jump h (hblkOf blockOf h).transfer.md, .empty⟩ ∧
          (∀ lb ∈ bodyBlocksOf cfg0 NL edges h, lb.2.cmds.flatMap Command.definedVars = []) ∧
          (∀ b ∈ srcsOf edges h, (bL.get? (b, h)).isSome = Bool.true) := by
        intro h hh
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hh
        obtain ⟨-, p2, p3, invs, p4, p5, p6, p7⟩ := T2 h p hp
        have hinv : d.invs h = invs := by
          show (match loopInvariants procName h (hblkOf blockOf h) with
            | .ok v => v
            | .error _ => []) = invs
          rw [p4]
        have hx : ∃ ea : (Nat → Expression.Expr → MetaData Expression) ×
            (Nat → Expression.Expr → MetaData Expression),
            pB.get? h = some ⟨preCmds h (d.invs h) (hblkOf blockOf h).transfer.md
            (modifiedOf cfg0 NL edges h) ea.1 ea.2,
            TransferCmd.jump h (hblkOf blockOf h).transfer.md, .empty⟩ := by
          obtain ⟨e, a, hea⟩ := hinv ▸ p5
          exact ⟨(e, a), hea⟩
        refine ⟨p, hp, ?_, p2, p3, invs, p4, hinv, ?_, p6, p7⟩
        · show (pL.get? h).getD h = p
          rw [hp]; rfl
        · rw [← hinv]
          exact Classical.epsilon_spec hx
      -- The back edges of the output are edges of the input from a reachable block to a block
      -- the dominators of the input say dominates it.
      have hbe : ∀ l t, d.BE l t = Bool.true → reach.contains l = Bool.true ∧
          CFG.Dom.dominates g.computeDominators t l = Bool.true ∧ d.hdr t = Bool.true ∧
          l ∈ srcsOf edges t := by
        intro l t hlt
        obtain ⟨bl, hbl⟩ := Option.isSome_iff_exists.mp hlt
        obtain ⟨q1, q2⟩ := T3 l t bl hbl
        obtain ⟨v, hv, hlv⟩ := of_mem_srcsOf q2
        rw [← hedges] at hv
        obtain ⟨r1, r2, -⟩ := CFG.mem_backEdges hv hlv
        refine ⟨r1, ?_, q1, q2⟩
        rcases hdomeq with h | h
        · rwa [h] at r2
        · rw [h] at r2; cases r2
      have hg1 : ∀ k v,
          r.1.toList.lookup k = some v → ((r.1 ++ r.2 ++ bB).toList).lookup k = some v :=
        fun k v h => by
          rw [Array.toList_append, Array.toList_append]
          rw [List.lookup_append, List.lookup_append, h]; rfl
      have hg2 : ∀ k v, r.1.toList.lookup k = none → r.2.toList.lookup k = some v →
          ((r.1 ++ r.2 ++ bB).toList).lookup k = some v := by
        intro k v h1 h2
        rw [Array.toList_append, Array.toList_append]
        rw [List.lookup_append, List.lookup_append, h1, h2]; rfl
      refine ⟨d, ⟨?_, ?_, ?_, fun l t h => ?_, fun l t h => (hbe l t h).2.2.1, fun h hh => ?_,
        fun b h hb => ?_, fun h y x blk hh hy hyh hx hlk ht => ?_, fun h y hy => ?_,
        fun h y hh hy hyh => ?_, fun h l blk hh hl hlk c hc => ?_, fun h x hh hx => ?_,
        fun lb hlb => ?_, fun lb hlb => ?_, fun h hh e' he' => ?_⟩, ?_⟩
      · -- entry
        show (pL.get? cfg0.entry).getD cfg0.entry = if (pL.get? g.entry).isSome = Bool.true then
          (pL.get? g.entry).getD g.entry else g.entry
        rw [hent]
        cases pL.get? g.entry <;> rfl
      · -- orig
        intro l blk hlk
        obtain ⟨y, hy, hy1, hy2, -⟩ := List.lookup_rel₂ (S := fun (k : String) (x y : CBlock) =>
          y.cmds = x.cmds ∧ y.transfer = TransferCmd.mapTargets (fT k) x.transfer ∧
            ∀ z ∈ y.md.toList, z ∈ x.md.toList) hB (hlk0 l blk hlk)
        obtain ⟨-, k2, k3, -⟩ := he (l, blk)
        refine ⟨fT l, y.md, ?_, fun t ht => ?_⟩
        · obtain ⟨yc, yt, ym⟩ := y
          dsimp only at hy1 hy2
          subst hy1 hy2
          rw [k2, k3] at hy
          exact hg1 _ _ hy
        · have hnone : bL.get? (l, t) = none := by simpa [d] using ht
          show (match bL.get? (l, t) with | some bl => bl | none => (pL.get? t).getD t) =
            if (pL.get? t).isSome = Bool.true then (pL.get? t).getD t else t
          rw [hnone]
          cases pL.get? t <;> rfl
      · -- preBlk
        intro h blk hh hlk
        obtain ⟨p, hp, hpre, p2, p3, invs, p4, hinvs, p5, -, -⟩ := hhdr h hh
        refine ⟨.empty, ?_⟩
        have hpB : pB.getD h { cmds := [], transfer := .finish .empty } =
            ⟨preCmds h invs (hblkOf blockOf h).transfer.md (modifiedOf cfg0 NL edges h) (d.emd h) (d.amd h),
              TransferCmd.jump h (hblkOf blockOf h).transfer.md, .empty⟩ := by
          exact Std.HashMap.getD_of_get? p5
        have h1 : r.1.toList.lookup p = none := by
          rw [List.lookup_eq_none_iff]
          intro y hy
          have hyl : y.1 ∈ cfg0.labels := hkeys ▸ List.mem_map_of_mem hy
          simp only [bne_iff_ne, ne_eq]
          intro hyp
          subst hyp
          exact p2 hyl
        have h2 : r.2.toList.lookup p = some ⟨preCmds h invs (hblkOf blockOf h).transfer.md
            (modifiedOf cfg0 NL edges h) (d.emd h) (d.amd h),
            TransferCmd.jump h (hblkOf blockOf h).transfer.md,
            .empty⟩ := by
          refine List.lookup_of_all (fun y hy hyp => ?_) ⟨_, hPB2 (h, (e (h, blk)).2)
            (List.mem_of_lookup_eq_some (hlk0 h blk hlk)) p hp, rfl⟩
          obtain ⟨x, hx, hxp, hxy⟩ := hPB1 y hy
          rw [hyp] at hxp
          rw [hxy, p3 x.1 hxp, hpB]
        rw [hpre, hinvs]
        exact hg2 _ _ h1 h2
      · -- be_dom
        obtain ⟨h1, h2, -⟩ := hbe l t h
        exact ⟨hreach ▸ h1, h2⟩
      · -- body_hdr
        exact (hNLspec h).1
      · -- body_src
        obtain ⟨h1, -, -, h4⟩ := hbe b h hb
        exact (hNLspec h).2.2.1 b h4 h1
      · -- body_pred
        have hm := List.mem_of_lookup_eq_some (hlk0 x blk hlk)
        obtain ⟨-, -, k3, -⟩ := he (x, blk)
        refine (hNLspec h).2.2.2 y hy hyh x (CFG.predMap_complete' hm (by rw [k3]; exact ht))
          (hreach ▸ hx)
      · -- body_reach
        rcases (hNLspec h).2.1 y hy with h1 | ⟨h1, -⟩
        · exact .inl h1
        · exact .inr (hreach ▸ h1)
      · -- body_sound
        rcases (hNLspec h).2.1 y hy with h1 | ⟨-, b, hb, hp⟩
        · exact absurd h1 hyh
        · obtain ⟨-, -, -, -, -, -, -, -, -, -, h11⟩ := hhdr h hh
          exact ⟨b, h11 b hb, hp⟩
      · -- body_cmds
        have hm := List.mem_of_lookup_eq_some (hlk0 l blk hlk)
        obtain ⟨-, k2, -, -⟩ := he (l, blk)
        have hbb : (l, (e (l, blk)).2) ∈ bodyBlocksOf cfg0 NL edges h :=
          (mem_bodyBlocksOf hnd0).mpr ⟨hm, hl⟩
        obtain ⟨-, -, -, -, -, -, -, -, -, h10, -⟩ := hhdr h hh
        have hdef := h10 _ hbb
        rw [k2] at hdef
        refine ⟨?_, fun x hx => (mem_modifiedOf).mpr ⟨_, hbb, c, by rw [k2]; exact hc, hx⟩⟩
        rw [List.flatMap_eq_nil_iff] at hdef
        exact hdef c hc
      · -- M_sound
        obtain ⟨lb, hlb, c, hc, hxc⟩ := (mem_modifiedOf).mp hx
        obtain ⟨hlbm, hlbb⟩ := (mem_bodyBlocksOf hnd0).mp hlb
        obtain ⟨b, hb, k2, -⟩ := hlkg lb.1 lb.2 hlbm
        exact ⟨lb.1, b, c, hlbb, hb, k2 ▸ hc, hxc⟩
      · -- blocks_mem
        simp only [Array.toList_append, List.mem_append] at hlb
        rcases hlb with (hlb | hlb) | hlb
        · obtain ⟨x, hx, hx1, hx2, hx3, hx4⟩ := hB.exists_of_mem_right hlb
          obtain ⟨b, hb, k2, k3, k4⟩ := hback0 x.1 x.2 hx
          refine .inl ⟨b, fT x.1, hx1 ▸ hb, hx2.trans k2, hx3.trans (by rw [k3]),
            fun z hz => k4 z (hx4 z hz)⟩
        · obtain ⟨x, hx, hxp, hxy⟩ := hPB1 lb hlb
          have hh : d.hdr x.1 = Bool.true := by
            show (pL.get? x.1).isSome = Bool.true
            rw [hxp]; rfl
          obtain ⟨p, -, -, -, -, invs, -, hinvs, p5, -, -⟩ := hhdr x.1 hh
          have hpB : pB.getD x.1 { cmds := [], transfer := .finish .empty } =
              ⟨preCmds x.1 invs (hblkOf blockOf x.1).transfer.md (modifiedOf cfg0 NL edges x.1)
                (d.emd x.1) (d.amd x.1),
                TransferCmd.jump x.1 (hblkOf blockOf x.1).transfer.md, .empty⟩ := by
            exact Std.HashMap.getD_of_get? p5
          rw [hpB] at hxy
          refine .inr (.inl ⟨x.1, hh, by rw [hxy, hinvs], by rw [hxy], by rw [hxy]⟩)
        · obtain ⟨t, ht, invs, hinvs, lab, md₁, lab', hx⟩ := T4 lb hlb
          have hinvs' : d.invs t = invs := by
            show (match loopInvariants procName t (hblkOf blockOf t) with
              | .ok v => v
              | .error _ => []) = invs
            rw [hinvs]
          refine .inr (.inr ⟨t, lab, md₁, lab', ht, by rw [hx, hinvs'], by rw [hx], by rw [hx]⟩)
      · -- orig_mem
        have hm : e lb ∈ cfg0.blocks := hblocks ▸ List.mem_map_of_mem hlb
        obtain ⟨y, hy, -, hy2, -⟩ := hB.exists_of_mem_left hm
        refine ⟨y, by simp [Array.toList_append, hy], hy2.trans (he lb).2.1⟩
      · -- invs_md
        obtain ⟨-, -, -, -, -, invs, p4, hinvs, -, -, -⟩ := hhdr h hh
        rw [hinvs] at he'
        unfold loopInvariants at p4
        obtain ⟨v, hv, hve⟩ := mapM_except_mem_right _ _ _ p4 e' he'
        have hvx : v = .expr e' := by
          cases v with
          | expr x => cases hve; rfl
          | _ => cases hve
        subst hvx
        unfold hblkOf at hv
        rw [← hbo] at hv
        rcases Std.HashMap.getD_ofList_cases cfg0.blocks h
            { cmds := [], transfer := .finish .empty }
          with hd | hd
        · rw [hd] at hv
          simp [MetaData.loopInvariantValues, MetaData.empty] at hv
        · obtain ⟨b, hb, -, -, hmd⟩ := hback0 _ _ hd
          refine ⟨(h, b), hb, ?_⟩
          simp only [MetaData.loopInvariantValues, List.mem_filterMap] at hv ⊢
          obtain ⟨y, hy, hyv⟩ := hv
          exact ⟨y, hmd y hy, hyv⟩
      · -- back edges
        intro l blk f md hlk hlk' t ht hbe'
        obtain ⟨bl, hbl⟩ := Option.isSome_iff_exists.mp hbe'
        obtain ⟨c1, c2, invs, hinvs, lab, md₁, lab', hbb⟩ := B4 (l, t) bl hbl
        obtain ⟨y, hy, -, hy2, -⟩ := List.lookup_rel₂ (S := fun (k : String) (x y : CBlock) =>
          y.cmds = x.cmds ∧ y.transfer = TransferCmd.mapTargets (fT k) x.transfer ∧
            ∀ z ∈ y.md.toList, z ∈ x.md.toList) hB (hlk0 l blk hlk)
        obtain ⟨-, -, k3, -⟩ := he (l, blk)
        have hyt : y.transfer = TransferCmd.mapTargets f blk.transfer := by
          have hyy := (hg1 _ _ hy).symm.trans hlk'
          cases hyy; rfl
        have hft : f t = bl := by
          have hret : TransferCmd.mapTargets f blk.transfer = TransferCmd.mapTargets (fT l) blk.transfer :=
            hyt.symm.trans (hy2.trans (by rw [k3]))
          rw [retarget_eq_apply hret ht]
          show (match bL.get? (l, t) with | some bl => bl | none => (pL.get? t).getD t) = bl
          rw [hbl]
        have hinvs' : d.invs t = invs := by
          show (match loopInvariants procName t (hblkOf blockOf t) with
            | .ok v => v
            | .error _ => []) = invs
          rw [hinvs]
        have h1 : r.1.toList.lookup bl = none := by
          rw [List.lookup_eq_none_iff]
          intro y hy
          have hyl : y.1 ∈ cfg0.labels := hkeys ▸ List.mem_map_of_mem hy
          simp only [bne_iff_ne, ne_eq]
          intro hyp
          subst hyp
          exact c1 hyl
        have h2 : r.2.toList.lookup bl = none := by
          rw [List.lookup_eq_none_iff]
          intro y hy
          obtain ⟨x, -, hxp, -⟩ := hPB1 y hy
          simp only [bne_iff_ne, ne_eq]
          intro hyp
          rw [← hyp] at hxp
          exact c2 x.1 hxp
        refine ⟨lab, md₁, lab', ?_⟩
        rw [hft, hinvs']
        show ((r.1 ++ r.2 ++ bB).toList).lookup bl = _
        rw [Array.toList_append, Array.toList_append]
        rw [List.lookup_append, List.lookup_append, h1, h2, hbb]; rfl
    · refine ⟨⟨fun l hl => by simp [Std.HashSet.contains_ofList, hl], fun h p hp => by simp at hp,
        fun b t bl hb => by simp at hb, fun x hx => by simp at hx⟩,
        fun l hl => by simp [Std.HashSet.contains_ofList, hl], fun h p hp => by simp at hp,
        fun x hx => by simp at hx, fun k b hk => by simp at hk⟩
    · intro pre' a st st' _ hP hstep
      obtain ⟨invs, hinvs, hstep⟩ := (Except.bind_is_ok _ _ _).mp hstep
      obtain ⟨u, hguard, hstep⟩ := (Except.bind_is_ok _ _ _).mp hstep
      rw [List.forIn_pure_yield_eq_foldl, pure_bind, Array.forIn_pure_yield_eq_foldl] at hstep
      simp only [pure, Except.pure, bind, Except.bind, Except.ok.injEq,
          ForInStep.yield.injEq] at hstep
      rw [foldl_fuse] at hstep
      rotate_left
      · intro st b
        simp
      subst hstep
      have hg : ∀ lb ∈ bodyBlocksOf cfg0 NL edges a,
          lb.2.cmds.flatMap Command.definedVars = [] := by
        have hfi := forIn_except_inv (fun pre _ => ∀ lb ∈ pre,
            lb.2.cmds.flatMap Command.definedVars = [])
          _ _ [] _ _ (by simp) ?_ ?_ hguard
        · simp only [List.nil_append] at hfi
          exact hfi
        · intro pre lb _ _ _ hP' hlb
          split at hlb
          · simp only [bind, Except.bind] at hlb; cases hlb
          · rename_i hn
            intro lb' hlb'
            rcases List.mem_append.mp hlb' with hlb' | hlb'
            · exact hP' lb' hlb'
            · rw [List.mem_singleton.mp hlb']
              cases hl : List.flatMap Command.definedVars lb.2.cmds with
              | nil => rfl
              | cons x _ => exact absurd (by simp [hl]) (hn x)
        · intro lb _ _ _ hlb
          split at hlb
          · simp only [bind, Except.bind] at hlb; cases hlb
          · cases hlb
      refine ⟨hinv_step' hP.1 a hinvs hg _ _ _ fun b st => ⟨fun x hx => ?_, ⟨_, rfl⟩, _,
          ⟨_, _, _, rfl⟩, rfl⟩, ?_⟩
      · simp [fuseStep, hx]
      · exact hinvB_fold a hinvs _ (fun b S => ⟨_, _, _, _, _,
          by simpa using Strata.Name.freshName_not_mem S.1 _, rfl⟩) _ _
          (hinvB_pre hP.2 (by simpa using Strata.Name.freshName_not_mem st.1 _))
    · intro a st st' _ hstep
      obtain ⟨invs, hinvs, hstep⟩ := (Except.bind_is_ok _ _ _).mp hstep
      obtain ⟨u, hguard, hstep⟩ := (Except.bind_is_ok _ _ _).mp hstep
      rw [List.forIn_pure_yield_eq_foldl, pure_bind, Array.forIn_pure_yield_eq_foldl] at hstep
      simp only [pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hstep
      cases hstep

/-- What `cutLoops` returns has the shape `CutShape`: each cut loop header gets a pre-header
    that checks its invariants, havocs the variables its loop modifies and assumes the
    invariants; each back edge goes to a new block; every other block is kept, its edges into
    cut headers retargeted to their pre-headers; and each header's natural loop holds the
    back-edge sources, is closed under reachable predecessors, declares no local and modifies
    exactly the havocked variables. -/
private theorem cutLoops_shape {procName : String} {g g' : DetCFG} {c : Bool}
    (h : cutLoops procName g = .ok (c, g')) (hnd : g.labels.Nodup) : ∃ d, CutShape g g' d :=
  (cutLoops_shape_be h hnd).imp fun _ h => h.1

/-- A command `cutLoops` adds for header `h` declares nothing, reads only variables of the
    invariants of `h`, and writes only variables its loop modifies. -/
private def GenCmd (d : CutData) (h : String) (c : Command) : Prop :=
  HasVarsImp.definedVars (P := Expression) c false = [] ∧
  HasInitTypesImp.initTypes (P := Expression) c = [] ∧
  (∀ x ∈ HasVarsImp.readVars (P := Expression) c, ∃ e ∈ d.invs h, x ∈ HasFvars.getFvars e) ∧
  (∀ x ∈ HasVarsImp.modifiedVars (P := Expression) c, x ∈ d.M h)

/-- The checks of the invariants of `h` are commands `cutLoops` adds for `h`. -/
private theorem genCmd_checks (d : CutData) (h : String) (lab : Nat → Expression.Expr → String)
    (mdf : Nat → Expression.Expr → MetaData Expression) :
    ∀ c ∈ (d.invs h).mapIdx (fun i inv => (.cmd (.check (lab i inv) inv (mdf i inv)) : Command)),
      GenCmd d h c := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hc
  refine ⟨rfl, rfl, fun x hx => ⟨_, List.getElem_mem hi, hx⟩, fun x hx => ?_⟩
  simp [HasVarsImp.modifiedVars, CmdExt.modifiedVars, Cmd.modifiedVars] at hx

/-- The assumptions of the invariants of `h` are commands `cutLoops` adds for `h`. -/
private theorem genCmd_assumes (d : CutData) (h : String) (lab : Nat → Expression.Expr → String)
    (mdf : Nat → Expression.Expr → MetaData Expression) :
    ∀ c ∈ (d.invs h).mapIdx (fun i inv => (.cmd (.assume (lab i inv) inv (mdf i inv)) : Command)),
      GenCmd d h c := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hc
  refine ⟨rfl, rfl, fun x hx => ⟨_, List.getElem_mem hi, hx⟩, fun x hx => ?_⟩
  simp [HasVarsImp.modifiedVars, CmdExt.modifiedVars, Cmd.modifiedVars] at hx

/-- An assumption of a Boolean literal is a command `cutLoops` adds for every header. -/
private theorem genCmd_assumeConst (d : CutData) (h lab : String) (b : Bool)
    (md : MetaData Expression) :
    GenCmd d h (.cmd (.assume lab (Lambda.LExpr.boolConst cfgLoopElimLoc b) md)) := by
  refine ⟨rfl, rfl, fun x hx => ?_, fun x hx => ?_⟩
  · simp [HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars, HasFvars.getFvars,
      Lambda.LExpr.boolConst] at hx
  · simp [HasVarsImp.modifiedVars, CmdExt.modifiedVars, Cmd.modifiedVars] at hx

/-- The pre-header commands of `h` are commands `cutLoops` adds for `h`. -/
private theorem genCmd_pre (d : CutData) (h : String) :
    ∀ c ∈ preCmds h (d.invs h) (d.hmd h) (d.M h) (d.emd h) (d.amd h), GenCmd d h c := by
  intro c hc
  simp only [preCmds, List.mem_append, List.mem_singleton] at hc
  rcases hc with ((hc | rfl) | hc) | hc
  · exact genCmd_checks d h _ _ c hc
  · exact genCmd_assumeConst d h _ _ _
  · simp only [Transform.createHavocCmds, List.mem_map] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    refine ⟨rfl, rfl, fun y hy => ?_, fun y hy => ?_⟩
    · simp [Transform.createHavocCmd, HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars,
        ExprOrNondet.getVars] at hy
    · simp only [Transform.createHavocCmd, HasVarsImp.modifiedVars, CmdExt.modifiedVars,
        Cmd.modifiedVars, Expression.locVars_eq, List.mem_singleton] at hy
      exact hy ▸ hx
  · exact genCmd_assumes d h _ _ c hc

/-- The output of `cutLoops` satisfies the entry gate where the input does. -/
private theorem cutLoops_initEnvWF {procName : String} {g g' : DetCFG} {c : Bool}
    {params : InitEnvWFParams} {ρ₀ : Imperative.Env Expression}
    (h : cutLoops procName g = .ok (c, g')) (hnd : g.labels.Nodup)
    (hwf : CFGInitEnvWF params g ρ₀) :
    CFGInitEnvWF params g' ρ₀ := by
  obtain ⟨d, hs⟩ := cutLoops_shape h hnd
  -- Every block of the output holds commands of the input, or commands `cutLoops` adds.
  have hblk : ∀ lb ∈ g'.blocks, (∃ blk, (lb.1, blk) ∈ g.blocks ∧ lb.2.cmds = blk.cmds ∧
      lb.2.transfer.guardFvars = blk.transfer.guardFvars ∧
      ∀ y ∈ lb.2.md.toList, y ∈ blk.md.toList) ∨
      ∃ h, d.hdr h = Bool.true ∧ (∀ c ∈ lb.2.cmds, GenCmd d h c) ∧
        lb.2.transfer.guardFvars = [] ∧ lb.2.md = .empty := by
    intro lb hlb
    rcases hs.blocks_mem lb hlb with ⟨blk, f, hm, hc, ht, hmd⟩ | ⟨h, hh, hc, ht, hmd⟩ |
      ⟨h, lab, md₁, lab', hh, hc, ht, hmd⟩
    · refine .inl ⟨blk, hm, hc, ?_, hmd⟩
      rw [ht]
      cases blk.transfer <;> rfl
    · exact .inr ⟨h, hh, hc ▸ genCmd_pre d h, by rw [ht]; simp [TransferCmd.guardFvars,
        ExprOrNondet.getVars, LawfulHasBool.tt_getFvars], hmd⟩
    · refine .inr ⟨h, hh, fun c' hc' => ?_, by rw [ht]; rfl, hmd⟩
      rw [hc, List.mem_append, List.mem_singleton] at hc'
      rcases hc' with hc' | rfl
      · exact genCmd_checks d h (fun i _ => lab i) (fun i _ => md₁ i) c' hc'
      · exact genCmd_assumeConst d h _ _ _
  -- A variable of a loop invariant of a block of the input is read by the input.
  have hmdv : ∀ lb ∈ g.blocks, ∀ e, MetaDataElem.Value.expr e ∈ lb.2.md.loopInvariantValues →
      ∀ x ∈ HasFvars.getFvars e, x ∈ HasVarsImp.readVars (P := Expression) g := by
    intro lb hlb e he x hx
    simp only [HasVarsImp.readVars, List.mem_flatMap, List.mem_append]
    exact ⟨lb, hlb, .inr ⟨_, he, hx⟩⟩
  have hinvv : ∀ h, d.hdr h = Bool.true → ∀ e ∈ d.invs h, ∀ x ∈ HasFvars.getFvars e,
      x ∈ HasVarsImp.readVars (P := Expression) g := by
    intro h hh e he x hx
    obtain ⟨lb, hlb, hv⟩ := hs.invs_md h hh e he
    exact hmdv lb hlb e hv x hx
  have hdef : ∀ x, x ∈ HasVarsImp.definedVars (P := Expression) g' false ↔
      x ∈ HasVarsImp.definedVars (P := Expression) g false := by
    intro x
    simp only [HasVarsImp.definedVars, List.mem_flatMap]
    constructor
    · rintro ⟨lb, hlb, c', hc', hx⟩
      rcases hblk lb hlb with ⟨blk, hm, hc, -⟩ | ⟨h, -, hg, -⟩
      · exact ⟨(lb.1, blk), hm, c', hc ▸ hc', hx⟩
      · have h0 : CmdExt.definedVars c' = [] := (hg c' hc').1
        rw [h0] at hx; cases hx
    · rintro ⟨lb, hlb, c', hc', hx⟩
      obtain ⟨lb', hlb', hc⟩ := hs.orig_mem lb hlb
      exact ⟨lb', hlb', c', hc ▸ hc', hx⟩
  have hvars : ∀ x ∈ HasVarsImp.modifiedVars (P := Expression) g' ++
      HasVarsImp.definedVars (P := Expression) g' false ++ HasVarsImp.readVars (P := Expression) g',
      x ∈ HasVarsImp.modifiedVars (P := Expression) g ++
        HasVarsImp.definedVars (P := Expression) g false ++ HasVarsImp.readVars (P :=
            Expression) g := by
    have hM : ∀ h, d.hdr h = Bool.true → ∀ x ∈ d.M h,
        x ∈ HasVarsImp.modifiedVars (P := Expression) g := by
      intro h hh x hx
      obtain ⟨l, blk, c', -, hlk, hc', hxc⟩ := hs.M_sound h x hh hx
      simp only [HasVarsImp.modifiedVars, List.mem_flatMap]
      exact ⟨(l, blk), List.mem_of_lookup_eq_some hlk, c', hc', hxc⟩
    have hinv' : ∀ h, d.hdr h = Bool.true → ∀ e ∈ d.invs h, ∀ x ∈ HasFvars.getFvars e,
        x ∈ HasVarsImp.modifiedVars (P := Expression) g ++
          HasVarsImp.definedVars (P := Expression) g false ++ HasVarsImp.readVars (P :=
              Expression) g := by
      intro h hh e he x hx
      exact List.mem_append_right _ (hinvv h hh e he x hx)
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · simp only [HasVarsImp.modifiedVars, List.mem_flatMap] at hx
      obtain ⟨lb, hlb, c', hc', hxc⟩ := hx
      rcases hblk lb hlb with ⟨blk, hm, hc, -⟩ | ⟨h, hh, hg, -⟩
      · refine List.mem_append_left _ (List.mem_append_left _ ?_)
        simp only [HasVarsImp.modifiedVars, List.mem_flatMap]
        exact ⟨(lb.1, blk), hm, c', hc ▸ hc', hxc⟩
      · exact List.mem_append_left _ (List.mem_append_left _ (hM h hh x ((hg c' hc').2.2.2 x hxc)))
    · exact List.mem_append_left _ (List.mem_append_right _ ((hdef x).mp hx))
    · simp only [HasVarsImp.readVars, List.mem_flatMap, List.mem_append] at hx
      obtain ⟨lb, hlb, hx⟩ := hx
      rcases hx with (⟨c', hc', hxc⟩ | hx) | ⟨v, hv, hxv⟩
      · rcases hblk lb hlb with ⟨blk, hm, hc, -⟩ | ⟨h, hh, hg, -⟩
        · refine List.mem_append_right _ ?_
          simp only [HasVarsImp.readVars, List.mem_flatMap, List.mem_append]
          exact ⟨(lb.1, blk), hm, .inl (.inl ⟨c', hc ▸ hc', hxc⟩)⟩
        · obtain ⟨e, he, hxe⟩ := (hg c' hc').2.2.1 x hxc
          exact hinv' h hh e he x hxe
      · have hx' : x ∈ lb.2.transfer.guardFvars := by
          revert hx; cases lb.2.transfer <;> simp [TransferCmd.guardFvars]
        rcases hblk lb hlb with ⟨blk, hm, -, hgd, -⟩ | ⟨h, -, -, hgd, -⟩
        · refine List.mem_append_right _ ?_
          simp only [HasVarsImp.readVars, List.mem_flatMap, List.mem_append]
          refine ⟨(lb.1, blk), hm, .inl (.inr ?_)⟩
          have hx'' := hgd ▸ hx'
          revert hx''; cases blk.transfer <;> simp [TransferCmd.guardFvars]
        · rw [hgd] at hx'; cases hx'
      · -- A variable of a loop invariant of an output block.
        rcases hblk lb hlb with ⟨blk, hm, -, -, hmd⟩ | ⟨h, -, -, -, hmd⟩
        · refine List.mem_append_right _ ?_
          cases v with
          | expr e =>
            refine hmdv (lb.1, blk) hm e ?_ x hxv
            simp only [MetaData.loopInvariantValues, List.mem_filterMap] at hv ⊢
            obtain ⟨y, hy, hyv⟩ := hv
            exact ⟨y, hmd y hy, hyv⟩
          | _ => cases hxv
        · rw [hmd] at hv
          simp [MetaData.loopInvariantValues, MetaData.empty] at hv
  have hinit : ∀ ty ∈ DetCFG.initTypes g', ty ∈ DetCFG.initTypes g := by
    intro ty hty
    simp only [DetCFG.initTypes, List.mem_flatMap] at hty ⊢
    obtain ⟨lb, hlb, c', hc', hty⟩ := hty
    rcases hblk lb hlb with ⟨blk, hm, hc, -⟩ | ⟨h, -, hg, -⟩
    · exact ⟨(lb.1, blk), hm, c', hc ▸ hc', hty⟩
    · rw [(hg c' hc').2.1] at hty; cases hty
  exact { toWellFormedSemanticEval := hwf.toWellFormedSemanticEval
          storeWellDefined := hwf.storeWellDefined
          readWritesDefined := fun x hx hnd' => hwf.readWritesDefined x (hvars x hx)
            fun h => hnd' ((hdef x).mpr h)
          defsUndefined := fun x hx => hwf.defsUndefined x ((hdef x).mp hx)
          definedVarsNotReserved := fun x hx => hwf.definedVarsNotReserved x ((hdef x).mp hx)
          reservedFresh := hwf.reservedFresh
          initTypesInhabited := fun ty hty => hwf.initTypesInhabited ty (hinit ty hty)
          factoryDeclared := hwf.factoryDeclared
          runtimeFactoryDeclared := hwf.runtimeFactoryDeclared }

end Shape

/-! ## The simulation

A run of the input body is followed by a run of the body `cutLoops` returns, whenever the output
has the shape `CutShape` (`overapproximatesTraces_of_cutShape`).  A trace of the output is
related to one of the input in two steps, the composition of the relations of the two
structured phases the cut performs at once:
* inserting the checks of the invariants (`Trace.InsertsAsserts`, then
  `Trace.InsertsCheckedAssumes` with the cut's assertions `CutCheck` as the checks): the input's
  trace with an assertion of each invariant on each arrival at a loop header, and an assumption
  of it after that assertion;
* replaying one iteration of each loop (`Trace.MayDropEvents`, then `Trace.InsertsTrueAssumes`
  for the cut's `assume true`): the events of the other iterations are dropped.

The output follows a run of the input through every edge that is not a back edge; an edge into a
cut header goes through its pre-header, whose havoc keeps the store.  When the input takes a back
edge into a header, the output instead replays the iteration from the header's last arrival by
another edge: its havoc chooses the store the input has reached, which differs from the one at
that arrival only in the variables the loop modifies.  That the input cannot reach a back-edge
source without passing its header, and that the loop's modified variables are defined at the
header, rest on the computed dominators being sound (`Imperative.CFG.DomSound`, which
`Imperative.CFG.domSound` proves for a CFG with distinct labels whose entry is a label), with the
CFG type checker's scoping of locals (`WF.WFCFGProp.domScoped`).

The same simulation, with the assumptions of the intermediate trace holding where those of the
input's trace do, carries assertion validity back: where the input takes a back edge, the
output's assumption of an invariant after the havoc holds because the output also runs, from that
point, to the block the back edge goes to, which checks the invariant in the same store
(`assertHolds_of_cutShape`).

Key theorems: `overapproximatesTraces_of_cutShape`, `assertHolds_of_cutShape`. -/

section Simulation

open Core Core.Logic Imperative Imperative.Specification Imperative.Specification.Transform
  Strata.Logic

variable (π : String → Option Procedure)

/-- Inserting the invariant checks: the first of the two steps relating a trace of the input to
    one of the output. -/
private abbrev R1 : Trace Expression → Trace Expression → Prop :=
  RComp (Trace.InsertsAsserts (WellFormedSemanticEval (P := Expression)))
    (Trace.InsertsCheckedAssumes (WellFormedSemanticEval (P := Expression)) CutCheck [])

/-- Replaying one iteration: the second step. -/
private abbrev R2 : Trace Expression → Trace Expression → Prop :=
  RComp Trace.MayDropEvents (Trace.InsertsTrueAssumes (WellFormedSemanticEval (P := Expression)))

/-- The conditions of the entry checks of the pre-header of `h`, run in the store `σ`. -/
private def entryArgs (h : String) (invs : List Expression.Expr)
    (emd : Nat → Expression.Expr → MetaData Expression)
    (fac : Expression.Factory) (σ : SemanticStore Expression) : List (EventArg Expression) :=
  invs.mapIdx fun i inv => ⟨fac, σ, s!"{cfgLoopElimAssertPrefix}{s!"entry_{h}"}_{i}",
    inv, emd i inv⟩

/-- The entry checks of the pre-header of `h`, run in the store `σ`: check-only assertions. -/
private def evA (h : String) (invs : List Expression.Expr)
    (emd : Nat → Expression.Expr → MetaData Expression)
    (fac : Expression.Factory) (σ : SemanticStore Expression) : Trace Expression :=
  (entryArgs h invs emd fac σ).map Event.check

/-- The invariant assumptions of the pre-header of `h`, run in the store `σ`. -/
private def evS (h : String) (invs : List Expression.Expr)
    (amd : Nat → Expression.Expr → MetaData Expression) (fac : Expression.Factory)
    (σ : SemanticStore Expression) : Trace Expression :=
  invs.mapIdx fun i inv =>
    .assume ⟨fac, σ, s!"{cfgLoopElimAssumePrefix}invariant_{h}_{i}", inv, amd i inv⟩

/-- The marking assumption of the pre-header of `h`, run in the store `σ`. -/
private def evMark (h : String) (md : MetaData Expression) (fac : Expression.Factory)
    (σ : SemanticStore Expression) : Event Expression :=
  .assume ⟨fac, σ, s!"{cfgLoopElimAssumePrefix}havoc_{h}",
      Lambda.LExpr.boolConst cfgLoopElimLoc true,
    md⟩

/-- `σ` differs from `σe` only on `M`, where both hold values of one type. -/
private def StoreRel (fac : Expression.Factory) (M : List Expression.Ident)
    (σe σ : SemanticStore Expression) : Prop :=
  (∀ y, y ∉ M → σ y = σe y) ∧ ∀ x ∈ M, ∃ v ty, σe x = some v ∧ HasVal.valueOfTy fac v ty ∧
    ∃ v', σ x = some v' ∧ HasVal.valueOfTy fac v' ty

/-- Every variable that a command of a block in `ws` declares is defined in `σ`. -/
private def Completed (g : DetCFG) (ws : List String) (σ : SemanticStore Expression) : Prop :=
  ∀ D ∈ ws, ∀ blk, g.blocks.lookup D = some blk → ∀ c ∈ blk.cmds,
    ∀ x ∈ Command.definedVars c, (σ x).isSome = Bool.true

/-- The retargeting `f` of block `l`'s transfer sends every edge that is not a back edge to the
    pre-header of a cut header and leaves the others. -/
private def FProp (d : CutData) (l : String) (f : String → String) : Prop :=
  ∀ t, d.BE l t = Bool.false → f t = if d.hdr t then d.pre t else t

/-- A run of the output from `ρ₀`. -/
private abbrev TRun (π : String → Option Procedure) (g' : DetCFG) (ρ₀ : Imperative.Env Expression)
    (τ : Trace Expression) (c : CFGConfig String Command Expression) : Prop :=
  ReflTransTrace (coreCFGStep π) (.atBlock g' g'.entry ρ₀) τ c

/-- The records of the loops whose natural loop contains block `l`: for each, a run of the
    output to its pre-header in a store `σe` the current store `σ` differs from only on its
    modified variables, related to a prefix of `mid` that its entry checks follow. -/
private def Recs (π : String → Option Procedure) (g' : DetCFG) (d : CutData)
    (ρ₀ : Imperative.Env Expression) (l : String) (mid : Trace Expression) (σ : SemanticStore
        Expression) :
    Prop :=
  ∀ h, d.hdr h = Bool.true → d.body h l = Bool.true → ∃ τ σe midh rest,
    TRun π g' ρ₀ τ (.atBlock g' (d.pre h) ⟨σe, ρ₀.factory⟩) ∧ R2 midh τ ∧
    mid = midh ++ evA h (d.invs h) (d.emd h) ρ₀.factory σe ++
      evS h (d.invs h) (d.amd h) ρ₀.factory σe ++ rest ∧
    StoreRel ρ₀.factory (d.M h) σe σ

/-- The simulation invariant after a run of the input from `ρ₀` with trace `t` to `c`. -/
private def Sim (π : String → Option Procedure) (g g' : DetCFG) (d : CutData)
    (ρ₀ : Imperative.Env Expression) (t : Trace Expression) (c : CFGConfig String Command
        Expression) :
    Prop :=
  ∃ mid w, R1 t mid ∧ (∀ ev ∈ t, ev.condition.factory = ρ₀.factory) ∧
    c.getEnv.factory = ρ₀.factory ∧ WellFormedStore c.getEnv.store ρ₀.factory ∧
    (∀ y, (ρ₀.store y).isSome = Bool.true → (c.getEnv.store y).isSome = Bool.true) ∧
    w.getLast? = some g.entry ∧ (∃ a, CFG.Walk (CFG.Edge g.succMap) g.entry a w) ∧
    match c with
    | .atBlock g₀ t₀ ρ => g₀ = g ∧
      ((t₀ = g.entry ∧ t = [] ∧ mid = [] ∧ ρ = ρ₀ ∧ w = [g.entry]) ∨
       ∃ l blk f t', w.head? = some l ∧ g.blocks.lookup l = some blk ∧ Completed g w ρ.store ∧
        TRun π g' ρ₀ t' (.inBlock g' l [] (TransferCmd.mapTargets f blk.transfer) ρ) ∧ R2 mid t' ∧ FProp d l f ∧
        coreCFGStep π (.inBlock g l [] blk.transfer ρ) [] (.atBlock g t₀ ρ) ∧
        Recs π g' d ρ₀ l mid ρ.store)
    | .inBlock g₀ l cs tr ρ => g₀ = g ∧ ∃ blk done f t', g.blocks.lookup l = some blk ∧
        blk.cmds = done ++ cs ∧ tr = blk.transfer ∧ w.head? = some l ∧
        Completed g w.tail ρ.store ∧
        (∀ c ∈ done, ∀ x ∈ Command.definedVars c, (ρ.store x).isSome = Bool.true) ∧
        TRun π g' ρ₀ t' (.inBlock g' l cs (TransferCmd.mapTargets f tr) ρ) ∧ R2 mid t' ∧ FProp d l f ∧
        Recs π g' d ρ₀ l mid ρ.store
    | .terminal _ => True

/-- The simulation invariant `Sim` with its intermediate trace `mid` and walk `w` given. -/
private def SimAt (π : String → Option Procedure) (g g' : DetCFG) (d : CutData)
    (ρ₀ : Imperative.Env Expression) (t : Trace Expression) (c : CFGConfig String Command
        Expression) (mid : Trace Expression) (w : List String) : Prop :=
  R1 t mid ∧ (∀ ev ∈ t, ev.condition.factory = ρ₀.factory) ∧
    c.getEnv.factory = ρ₀.factory ∧ WellFormedStore c.getEnv.store ρ₀.factory ∧
    (∀ y, (ρ₀.store y).isSome = Bool.true → (c.getEnv.store y).isSome = Bool.true) ∧
    w.getLast? = some g.entry ∧ (∃ a, CFG.Walk (CFG.Edge g.succMap) g.entry a w) ∧
    match c with
    | .atBlock g₀ t₀ ρ => g₀ = g ∧
      ((t₀ = g.entry ∧ t = [] ∧ mid = [] ∧ ρ = ρ₀ ∧ w = [g.entry]) ∨
       ∃ l blk f t', w.head? = some l ∧ g.blocks.lookup l = some blk ∧ Completed g w ρ.store ∧
        TRun π g' ρ₀ t' (.inBlock g' l [] (TransferCmd.mapTargets f blk.transfer) ρ) ∧ R2 mid t' ∧ FProp d l f ∧
        coreCFGStep π (.inBlock g l [] blk.transfer ρ) [] (.atBlock g t₀ ρ) ∧
        Recs π g' d ρ₀ l mid ρ.store)
    | .inBlock g₀ l cs tr ρ => g₀ = g ∧ ∃ blk done f t', g.blocks.lookup l = some blk ∧
        blk.cmds = done ++ cs ∧ tr = blk.transfer ∧ w.head? = some l ∧
        Completed g w.tail ρ.store ∧
        (∀ c ∈ done, ∀ x ∈ Command.definedVars c, (ρ.store x).isSome = Bool.true) ∧
        TRun π g' ρ₀ t' (.inBlock g' l cs (TransferCmd.mapTargets f tr) ρ) ∧ R2 mid t' ∧ FProp d l f ∧
        Recs π g' d ρ₀ l mid ρ.store
    | .terminal _ => True

/-- Extending both traces of `R1` by the same events, captured under a factory satisfying
    `WellFormedSemanticEval`. -/
private theorem R1.append {t mid e : Trace Expression}
    (h : R1 t mid) (he : ∀ ev ∈ e, WellFormedSemanticEval (P := Expression) ev.condition.factory) :
    R1 (t ++ e) (mid ++ e) := by
  obtain ⟨x, h₁, h₂⟩ := h
  refine ⟨x ++ e, ?_, ?_⟩
  · have hrefl : ∀ e : Trace Expression,
        (∀ ev ∈ e, WellFormedSemanticEval (P := Expression) ev.condition.factory) →
        Trace.InsertsAsserts (WellFormedSemanticEval (P := Expression)) e e := by
      intro e he
      induction e with
      | nil => exact .nil
      | cons ev e ih =>
        refine .keep ?_ (ih fun ev' h => he ev' (List.mem_cons_of_mem _ h))
        have hf := he ev List.mem_cons_self
        cases ev <;> exact ⟨rfl, rfl, hf, rfl, rfl, rfl⟩
    clear h₂
    induction h₁ with
    | nil => exact hrefl e he
    | keep hs _ ih => exact .keep hs ih
    | assert _ ih => exact .assert ih
    | check _ ih => exact .check ih
  · exact Trace.insertsCheckedAssumes_append h₂ (Trace.insertsCheckedAssumes_refl e _)

/-- The hypotheses of the simulation: the shape of the output, distinct labels, sound
    dominance, the type checker's scoping of locals, and the entry gate. -/
private structure SimHyps (π : String → Option Procedure) (params : InitEnvWFParams)
    (g g' : DetCFG) (d : CutData) (ρ₀ : Imperative.Env Expression) : Prop where
  shape : CutShape g g' d
  nodup : g.labels.Nodup
  dom : CFG.DomSound g
  scope : ∀ Blbl Bblk, (Blbl, Bblk) ∈ g.blocks → g.isReachable Blbl = Bool.true →
    ∀ x ∈ WF.blockReadVars Bblk ++ WF.blockSetTargets Bblk, x ∈ WF.cfgInitVars g →
      ∃ Dlbl Dblk, (Dlbl, Dblk) ∈ g.blocks ∧ x ∈ WF.blockInitVars Dblk ∧
        CFG.Dom.dominates g.computeDominators Dlbl Blbl = Bool.true
  wf : CFGInitEnvWF params g ρ₀

/-- The simulation holds at the start, with the empty intermediate trace and walk. -/
private theorem simAt_start {π params g g' d ρ₀} (H : SimHyps π params g g' d ρ₀) :
    SimAt π g g' d ρ₀ [] (.atBlock g g.entry ρ₀) [] [g.entry] :=
  ⟨⟨[], .nil, .nil⟩, by simp, rfl, H.wf.storeWellDefined, fun _ h => h, rfl,
    ⟨_, .refl _⟩, rfl, .inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The simulation holds at the start. -/
private theorem sim_start {π params g g' d ρ₀} (H : SimHyps π params g g' d ρ₀) :
    Sim π g g' d ρ₀ [] (.atBlock g g.entry ρ₀) :=
  ⟨_, _, simAt_start H⟩

/-- The cut's entry checks are among its assertions. -/
private theorem cutCheck_evA {h : String} {invs : List Expression.Expr} {md fac σ}
    {c : EventArg Expression} (hc : Event.check c ∈ evA h invs md fac σ) : CutCheck c := by
  obtain ⟨c', hc', he'⟩ := List.mem_map.mp hc
  cases he'
  obtain ⟨i, _, he⟩ := List.mem_mapIdx.mp hc'
  cases he
  unfold CutCheck
  simp only [toString, String.append_assoc]
  exact String.toList_isPrefixOf_toList_append _ _

/-- Adding the arrival checks at a header keeps `R1`. -/
private theorem R1.arrive {t mid : Trace Expression} (h : R1 t mid) (hh : String)
    (invs : List Expression.Expr) (md amd : Nat → Expression.Expr → MetaData Expression)
    {fac : Expression.Factory}
    (hfac : WellFormedSemanticEval (P := Expression) fac) (σ : SemanticStore Expression) :
    R1 t (mid ++ evA hh invs md fac σ ++ evS hh invs amd fac σ) := by
  obtain ⟨x, h₁, h₂⟩ := h
  have hA : ∀ ev ∈ evA hh invs md fac σ, ∃ a, ev = .check a := by
    intro ev hev
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hev
    exact ⟨_, rfl⟩
  refine ⟨x ++ evA hh invs md fac σ, ?_, ?_⟩
  · clear h₂
    have hins : ∀ As : Trace Expression, (∀ ev ∈ As, ∃ a, ev = .check a) →
        Trace.InsertsAsserts (WellFormedSemanticEval (P := Expression)) [] As := by
      intro As
      induction As with
      | nil => exact fun _ => .nil
      | cons ev As ih =>
        intro hAs
        obtain ⟨a, rfl⟩ := hAs ev List.mem_cons_self
        exact .check (ih fun ev' h => hAs ev' (List.mem_cons_of_mem _ h))
    induction h₁ with
    | nil => exact hins _ hA
    | keep hs _ ih => exact .keep hs ih
    | assert _ ih => exact .assert ih
    | check _ ih => exact .check ih
  · -- Each entry check is kept, and each invariant assumption copies the check before it.
    have hS : ∀ (S : Trace Expression) (before : Trace Expression),
        (∀ e ∈ S, ∃ a c, e = .assume a ∧ Event.check c ∈ before ∧ CutCheck c ∧
          EventArg.SameValue (WellFormedSemanticEval (P := Expression)) c a) →
        Trace.InsertsCheckedAssumes (WellFormedSemanticEval (P :=
            Expression)) CutCheck before [] S := by
      intro S
      induction S with
      | nil => exact fun _ _ => .nil
      | cons e S ih =>
        intro before hS'
        obtain ⟨a, c, rfl, hc, hC, hsv⟩ := hS' _ List.mem_cons_self
        refine .assumeChecked hc hC hsv (ih _ fun e' he' => ?_)
        obtain ⟨a', c', h1, h2, h3, h4⟩ := hS' e' (List.mem_cons_of_mem _ he')
        exact ⟨a', c', h1, List.mem_append_left _ h2, h3, h4⟩
    have hP : Trace.InsertsCheckedAssumes (WellFormedSemanticEval (P := Expression)) CutCheck
        mid (evA hh invs md fac σ) (evA hh invs md fac σ) :=
      Trace.insertsCheckedAssumes_refl _ _
    have hchunk := Trace.insertsCheckedAssumes_append hP
      (hS (evS hh invs amd fac σ) _ fun e he => by
        obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp he
        have hm : Event.check _ ∈ evA hh invs md fac σ :=
          List.mem_map.mpr ⟨_, List.mem_mapIdx.mpr ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨_, _, rfl, List.mem_append_right _ hm, cutCheck_evA hm, hfac, rfl, rfl, rfl⟩)
    simpa [List.append_assoc] using Trace.insertsCheckedAssumes_append h₂ (by simpa using hchunk)

/-- The marking assumption holds. -/
private theorem evMark_true {h md} {fac : Expression.Factory} {σ : SemanticStore Expression}
    (hfac : WellFormedSemanticEval (P := Expression) fac) :
    Trace.InsertsTrueAssumes (WellFormedSemanticEval (P := Expression))
      [] [evMark h md fac σ] := by
  refine .assume hfac ?_ .nil
  exact eval_boolConst fac σ Bool.true

/-- Arrival at a header by an edge that is not a back edge keeps `R2`. -/
private theorem R2.arrive {mid t' : Trace Expression} (h : R2 mid t') (A S : Trace Expression)
    {hh md fac σ} (hfac : WellFormedSemanticEval (P := Expression) fac) :
    R2 (mid ++ A ++ S) (t' ++ (A ++ evMark hh md fac σ :: S)) := by
  obtain ⟨s, hs, hi⟩ := h
  refine ⟨s ++ A ++ S, (hs.append (.refl A)).append (.refl S), ?_⟩
  have := (hi.append (Trace.InsertsTrueAssumes.refl A)).append
    ((evMark_true (h := hh) (md := md) (σ := σ) hfac).append (Trace.InsertsTrueAssumes.refl S))
  simpa [List.append_assoc] using this

/-- Arrival at a header by a back edge keeps `R2`: the iterations since the record are dropped. -/
private theorem R2.back {midh τ : Trace Expression} (h : R2 midh τ) (Ae Se rest A S : Trace
    Expression)
    {hh md fac σ} (hfac : WellFormedSemanticEval (P := Expression) fac) :
    R2 (midh ++ Ae ++ Se ++ rest ++ A ++ S) (τ ++ (Ae ++ evMark hh md fac σ :: S)) := by
  obtain ⟨s, hs, hi⟩ := h
  refine ⟨s ++ Ae ++ S, ?_, ?_⟩
  · have h1 : List.Sublist (s ++ Ae) (midh ++ Ae) := hs.append (.refl Ae)
    have h2 : List.Sublist S (Se ++ rest ++ A ++ S) := List.sublist_append_right _ _
    simpa [List.append_assoc] using h1.append h2
  · have := (hi.append (Trace.InsertsTrueAssumes.refl Ae)).append
      ((evMark_true (h := hh) (md := md) (σ := σ) hfac).append (Trace.InsertsTrueAssumes.refl S))
    simpa [List.append_assoc] using this

/-- A fetch step of the CFG semantics. -/
private theorem fetchStep {π : String → Option Procedure} {g : DetCFG} {t : String} {b : CBlock}
    {ρ : Imperative.Env Expression} (hlk : g.blocks.lookup t = some b) :
    coreCFGStep π (.atBlock g t ρ) [] (.inBlock g t b.cmds b.transfer ρ) :=
  StepCFGGeneric.fetch hlk

/-- Running a list of check-only assertions emits their checks. -/
private theorem run_checks {π : String → Option Procedure} {g' : DetCFG} {p : String}
    {tr : TransferCmd String Expression} {fac : Expression.Factory}
    {σ : SemanticStore Expression}
    (rest : List Command) : ∀ (invs : List Expression.Expr) (F : Nat → Expression.Expr → String)
      (G : Nat → Expression.Expr → MetaData Expression),
    ReflTransTrace (coreCFGStep π)
      (.inBlock g' p ((invs.mapIdx fun i inv => .cmd (.check (F i inv) inv (G i inv))) ++ rest) tr
        ⟨σ, fac⟩)
      ((invs.mapIdx fun i inv => ⟨fac, σ, F i inv, inv, G i inv⟩).map Event.check)
      (.inBlock g' p rest tr ⟨σ, fac⟩)
  | [], _, _ => .refl _
  | inv :: invs, F, G => by
    simp only [List.mapIdx_cons, List.cons_append, List.map_cons]
    exact .step _ [_] _ _ _ (.step_cmd (EvalCmdExtE.cmd_sem EvalCmdE.eval_check))
      (run_checks rest invs (fun i => F (i + 1)) (fun i => G (i + 1)))

/-- Running a list of assumptions emits their events. -/
private theorem run_assumes {π : String → Option Procedure} {g' : DetCFG} {p : String}
    {tr : TransferCmd String Expression} {fac : Expression.Factory}
    {σ : SemanticStore Expression}
    (rest : List Command) : ∀ (invs : List Expression.Expr)
      (F : Nat → Expression.Expr → String) (G : Nat → Expression.Expr → MetaData Expression),
    ReflTransTrace (coreCFGStep π)
      (.inBlock g' p ((invs.mapIdx fun i inv => .cmd (.assume (F i inv) inv (G i inv))) ++ rest)
        tr ⟨σ, fac⟩)
      (invs.mapIdx fun i inv => .assume ⟨fac, σ, F i inv, inv, G i inv⟩)
      (.inBlock g' p rest tr ⟨σ, fac⟩)
  | [], _, _ => .refl _
  | inv :: invs, F, G => by
    simp only [List.mapIdx_cons, List.cons_append]
    exact .step _ [_] _ _ _ (.step_cmd (EvalCmdExtE.cmd_sem EvalCmdE.eval_assume))
      (run_assumes rest invs (fun i => F (i + 1)) (fun i => G (i + 1)))

/-- Running the havocs of `M` from `σ₁` can end in every store `σ` that differs from `σ₁` only on
    `M`, where each holds a value of the type of the one in `σ₁`. -/
private theorem run_havocs {π : String → Option Procedure} {g' : DetCFG} {p : String}
    {tr : TransferCmd String Expression} {fac : Expression.Factory}
    {σ : SemanticStore Expression}
    (hvar : WellFormedSemanticEvalVar (P := Expression) fac) (rest : List Command)
    (md : MetaData Expression) : ∀ (M : List Expression.Ident) (σ₁ : SemanticStore Expression),
    StoreRel fac M σ₁ σ →
    ReflTransTrace (coreCFGStep π)
      (.inBlock g' p (Transform.createHavocCmds M md ++ rest) tr ⟨σ₁, fac⟩)
      [] (.inBlock g' p rest tr ⟨σ, fac⟩)
  | [], σ₁, ⟨hfr, _⟩ => by
    have : σ = σ₁ := funext fun y => hfr y (by simp)
    subst this
    exact .refl _
  | x :: M, σ₁, ⟨hfr, hty⟩ => by
    obtain ⟨v, ty, hv, hvt, v', hv', hv't⟩ := hty x List.mem_cons_self
    let σ₂ : SemanticStore Expression := fun y => if y = x then σ x else σ₁ y
    have hupd : UpdateState Expression σ₁ x v' σ₂ :=
      .update hv (by simp [σ₂, hv']) fun y hy => by simp [σ₂, Ne.symm hy]
    have hrel : StoreRel fac M σ₂ σ := by
      refine ⟨fun y hy => ?_, fun x' hx' => ?_⟩
      · by_cases hyx : y = x
        · simp [σ₂, hyx]
        · simp only [σ₂, hyx, ite_false]
          exact hfr y (by simp [hyx, hy])
      · by_cases hxx : x' = x
        · subst hxx
          exact ⟨v', ty, by simp [σ₂, hv'], hv't, v', hv', hv't⟩
        · obtain ⟨u, ty', hu, hut, u', hu', hu't⟩ := hty x' (List.mem_cons_of_mem _ hx')
          exact ⟨u, ty', by simp [σ₂, hxx, hu], hut, u', hu', hu't⟩
    have hstep : coreCFGStep π (.inBlock g' p (Transform.createHavocCmd x md ::
        (Transform.createHavocCmds M md ++ rest)) tr ⟨σ₁, fac⟩) []
        (.inBlock g' p (Transform.createHavocCmds M md ++ rest) tr ⟨σ₂, fac⟩) :=
      .step_cmd (EvalCmdExtE.cmd_sem (EvalCmdE.eval_set_nondet hupd ⟨v, ty, hv, hvt, hv't⟩ hvar))
    exact .step _ [] _ _ _ hstep (run_havocs hvar rest md M σ₂ hrel)

/-- The output runs a pre-header: from `σe` it reaches the header in any store `σ` that differs
    from `σe` only on the loop's modified variables, emitting the entry checks in `σe`, the
    marking assumption and the invariant assumptions in `σ`, and fetches the header. -/
private theorem pre_run {π params g g' d ρ₀ h blk} (H : SimHyps π params g g' d ρ₀)
    (hh : d.hdr h = Bool.true) (hb : g.blocks.lookup h = some blk) {σe σ : SemanticStore Expression}
    (hrel : StoreRel ρ₀.factory (d.M h) σe σ) :
    ∃ f, FProp d h f ∧ ReflTransTrace (coreCFGStep π) (.atBlock g' (d.pre h) ⟨σe, ρ₀.factory⟩)
      (evA h (d.invs h) (d.emd h) ρ₀.factory σe ++
        evMark h (d.hmd h) ρ₀.factory σe :: evS h (d.invs h) (d.amd h) ρ₀.factory σ)
      (.inBlock g' h blk.cmds (TransferCmd.mapTargets f blk.transfer) ⟨σ, ρ₀.factory⟩) := by
  have hWF := H.wf.toWellFormedSemanticEval
  obtain ⟨md', hpre⟩ := H.shape.preBlk h blk hh hb
  obtain ⟨f, md, hlk, hf⟩ := H.shape.orig h blk hb
  refine ⟨f, hf, ?_⟩
  -- The four parts of the pre-header: entry checks, mark, havocs, invariant assumptions.
  let As : List Command := (d.invs h).mapIdx fun i inv =>
    .cmd (.check s!"{cfgLoopElimAssertPrefix}{s!"entry_{h}"}_{i}" inv
      (d.emd h i inv))
  let Hs : List Command := Transform.createHavocCmds (d.M h) (d.hmd h)
  let Ss : List Command := (d.invs h).mapIdx fun i inv =>
    .cmd (.assume s!"{cfgLoopElimAssumePrefix}invariant_{h}_{i}" inv (d.amd h i inv))
  let tr := TransferCmd.jump (P := Expression) h (d.hmd h)
  have h0 : coreCFGStep π (.atBlock g' (d.pre h) ⟨σe, ρ₀.factory⟩) []
      (.inBlock g' (d.pre h) (As ++ (havocMark h (d.hmd h) :: (Hs ++ Ss))) tr ⟨σe,
          ρ₀.factory⟩) := by
    have h0 := fetchStep (π := π) (ρ := ⟨σe, ρ₀.factory⟩) hpre
    have e : preCmds h (d.invs h) (d.hmd h) (d.M h) (d.emd h) (d.amd h) =
        As ++ (havocMark h (d.hmd h) :: (Hs ++ Ss)) := by
      unfold preCmds
      simp only [List.append_assoc, List.cons_append]
      rfl
    dsimp only at h0
    rw [e] at h0
    exact h0
  have h1 : ReflTransTrace (coreCFGStep π)
      (.inBlock g' (d.pre h) (As ++ (havocMark h (d.hmd h) :: (Hs ++ Ss))) tr ⟨σe, ρ₀.factory⟩)
      (evA h (d.invs h) (d.emd h) ρ₀.factory σe)
      (.inBlock g' (d.pre h) (havocMark h (d.hmd h) :: (Hs ++ Ss)) tr ⟨σe, ρ₀.factory⟩) :=
    run_checks _ (d.invs h) (fun i _ => s!"{cfgLoopElimAssertPrefix}{s!"entry_{h}"}_{i}")
      (fun i inv => d.emd h i inv)
  have h2 : coreCFGStep π (.inBlock g' (d.pre h) (havocMark h (d.hmd h) :: (Hs ++ Ss)) tr
      ⟨σe, ρ₀.factory⟩) [evMark h (d.hmd h) ρ₀.factory σe]
      (.inBlock g' (d.pre h) (Hs ++ Ss) tr ⟨σe, ρ₀.factory⟩) :=
    .step_cmd (EvalCmdExtE.cmd_sem EvalCmdE.eval_assume)
  have h3 : ReflTransTrace (coreCFGStep π) (.inBlock g' (d.pre h) (Hs ++ Ss) tr ⟨σe, ρ₀.factory⟩) []
      (.inBlock g' (d.pre h) Ss tr ⟨σ, ρ₀.factory⟩) :=
    run_havocs hWF.var Ss (d.hmd h) (d.M h) σe hrel
  have h4 : ReflTransTrace (coreCFGStep π) (.inBlock g' (d.pre h) Ss tr ⟨σ, ρ₀.factory⟩)
      (evS h (d.invs h) (d.amd h) ρ₀.factory σ) (.inBlock g' (d.pre h) [] tr ⟨σ, ρ₀.factory⟩) := by
    have h4 := run_assumes (π := π) (g' := g') (p := d.pre h) (tr := tr) (fac := ρ₀.factory) (σ :=
        σ)
      [] (d.invs h) (fun i _ => s!"{cfgLoopElimAssumePrefix}invariant_{h}_{i}") (d.amd h)
    rw [List.append_nil] at h4
    exact h4
  have h5 : coreCFGStep π (.inBlock g' (d.pre h) [] tr ⟨σ, ρ₀.factory⟩) []
      (.atBlock g' h ⟨σ, ρ₀.factory⟩) := .goto_true (hWF.val.eval_tt σ)
  have h6 : coreCFGStep π (.atBlock g' h ⟨σ, ρ₀.factory⟩) []
      (.inBlock g' h blk.cmds (TransferCmd.mapTargets f blk.transfer) ⟨σ, ρ₀.factory⟩) := fetchStep hlk
  have := ReflTransTrace.step _ _ _ _ _ h0 (h1.trans _ (ReflTransTrace.step _ _ _ _ _ h2
    (h3.trans _ (h4.trans _ (.step _ _ _ _ _ h5 (.step _ _ _ _ _ h6 (.refl _)))))))
  simpa using this

/-- A jump of the input is a jump of the output along the retargeted edge. -/
private theorem goto_retarget {π : String → Option Procedure} {g g' : DetCFG} {l t₀ : String}
    {tr : TransferCmd String Expression} {ρ : Imperative.Env Expression}
    (h : coreCFGStep π (.inBlock g l [] tr ρ) [] (.atBlock g t₀ ρ)) :
    t₀ ∈ tr.targets ∧ ∀ f,
        coreCFGStep π (.inBlock g' l [] (TransferCmd.mapTargets f tr) ρ) []
          (.atBlock g' (f t₀) ρ) := by
  cases h with
  | goto_true hc =>
    refine ⟨?_, fun f => .goto_true hc⟩
    simp only [TransferCmd.targets]
    split <;> simp
  | goto_false hc =>
    refine ⟨?_, fun f => .goto_false hc⟩
    simp only [TransferCmd.targets]
    split <;> simp_all
  | nondet_true =>
    refine ⟨?_, fun f => .nondet_true⟩
    simp only [TransferCmd.targets]
    split <;> simp
  | nondet_false =>
    refine ⟨?_, fun f => .nondet_false⟩
    simp only [TransferCmd.targets]
    split <;> simp_all

/-- The form of `CFG.DomSound` the simulation uses: a block the computed dominators say `h`
    dominates is reached by no walk avoiding `h`, unless `h` is the entry. -/
private theorem domSound_avoid {g : DetCFG} (hdom : CFG.DomSound g) {h b : String}
    (hd : CFG.Dom.dominates g.computeDominators h b = Bool.true)
    (hp : ReflTrans (fun u v => CFG.Edge g.succMap u v ∧ v ≠ h) g.entry b) : g.entry = h := by
  obtain ⟨w, hw, hx⟩ := CFG.Walk.extend_avoid hp (.refl g.entry) (by simp)
  rcases hx h (hdom h b w hw hd) with he | hne
  · exact he.symm
  · exact absurd rfl hne

/-- The entry is in the natural loop of a header only if it is the header. -/
private theorem body_entry {π params g g' d ρ₀ h} (H : SimHyps π params g g' d ρ₀)
    (hh : d.hdr h = Bool.true) (hb : d.body h g.entry = Bool.true) : g.entry = h := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨b, hbe, havoid⟩ := H.shape.body_sound h g.entry hh hb hne
  exact hne (domSound_avoid H.dom (H.shape.be_dom b h hbe).2 havoid)

/-- A walk avoiding `h` that ends in the natural loop of `h` and starts at a reachable label stays
    in that loop, so it avoids every label outside it. -/
private theorem path_in_body {π params g g' d ρ₀ h D} (H : SimHyps π params g g' d ρ₀)
    (hh : d.hdr h = Bool.true) (hD : d.body h D = Bool.false) {y v : String}
    (hp : ReflTrans (fun u v => CFG.Edge g.succMap u v ∧ v ≠ h) y v) (hv : d.body h v = Bool.true)
    (hy : ReflTrans (CFG.Edge g.succMap) g.entry y) :
    d.body h y = Bool.true ∧ ReflTrans (fun u v => CFG.Edge g.succMap u v ∧ v ≠ D) y v := by
  induction hp with
  | refl => exact ⟨hv, .refl _⟩
  | step y z v hyz _ ih =>
    obtain ⟨hz, hzv⟩ := ih hv (ReflTrans_Transitive _ _ _ _ hy (.step _ _ _ hyz.1 (.refl _)))
    obtain ⟨blk, hblk, ht⟩ := hyz.1.block H.nodup
    refine ⟨H.shape.body_pred h z y blk hh hz hyz.2
        (CFG.reachableLabels_contains_of_reflTrans H.nodup hy) hblk ht,
      .step _ _ _ ⟨hyz.1, fun he => by rw [he] at hz; simp [hz] at hD⟩ hzv⟩

/-- A reachable label `v` in the natural loop of `h` is reached from `h` by a walk avoiding every
    label outside that loop. -/
private theorem body_reached {π params g g' d ρ₀ h D} (H : SimHyps π params g g' d ρ₀)
    (hh : d.hdr h = Bool.true) (hD : d.body h D = Bool.false) {v : String}
    (hv : d.body h v = Bool.true) (hrv : ReflTrans (CFG.Edge g.succMap) g.entry v) :
    ReflTrans (fun u v => CFG.Edge g.succMap u v ∧ v ≠ D) h v := by
  by_cases hvh : v = h
  · subst hvh; exact .refl _
  -- From any `u` reached from the entry, a walk to `v` either passes `h`, or avoids it.
  have key : ∀ u x, ReflTrans (CFG.Edge g.succMap) u x → x = v →
      ReflTrans (CFG.Edge g.succMap) g.entry u →
      ReflTrans (fun u v => CFG.Edge g.succMap u v ∧ v ≠ D) h v ∨
        (u ≠ h ∧ ReflTrans (fun u v => CFG.Edge g.succMap u v ∧ v ≠ h) u v) := by
    intro u x huv
    induction huv with
    | refl => intro hx _; subst hx; exact .inr ⟨hvh, .refl _⟩
    | step u y x huy _ ih =>
      intro hx hu
      have hy : ReflTrans (CFG.Edge g.succMap) g.entry y :=
        ReflTrans_Transitive _ _ _ _ hu (.step _ _ _ huy (.refl _))
      rcases ih hx hy with h1 | ⟨hyh, hp⟩
      · exact .inl h1
      · by_cases huh : u = h
        · subst huh
          obtain ⟨hyb, hyv'⟩ := path_in_body H hh hD hp hv hy
          exact .inl (.step _ _ _ ⟨huy, fun he => by rw [he] at hyb; simp [hyb] at hD⟩ hyv')
        · exact .inr ⟨huh, .step _ _ _ ⟨huy, hyh⟩ hp⟩
  rcases key g.entry v hrv rfl (.refl _) with h1 | ⟨hne, hp⟩
  · exact h1
  · obtain ⟨b, hbe, hvb⟩ := H.shape.body_sound h v hh hv hvh
    have hav := ReflTrans_Transitive _ _ _ _ hp hvb
    exact absurd (domSound_avoid H.dom (H.shape.be_dom b h hbe).2 hav) hne

/-- At a walk to a header `h` along which every block was completed, every variable the loop of
    `h` modifies is defined. -/
private theorem M_defined {π params g g' d ρ₀ h w} {σ : SemanticStore Expression}
    (H : SimHyps π params g g' d ρ₀) (hh : d.hdr h = Bool.true)
    (hw : CFG.Walk (CFG.Edge g.succMap) g.entry h (h :: w))
    (hlast : (h :: w).getLast? = some g.entry) (hcomp : Completed g w σ)
    (hdefd : ∀ y, (ρ₀.store y).isSome = Bool.true → (σ y).isSome = Bool.true) :
    ∀ x ∈ d.M h, (σ x).isSome = Bool.true := by
  intro x hx
  obtain ⟨B, blkB, c, hbody, hlkB, hc, hxc⟩ := H.shape.M_sound h x hh hx
  have hmemB := List.mem_of_lookup_eq_some hlkB
  by_cases hxd : x ∈ HasVarsImp.definedVars (P := Expression) g false
  · have hinit : x ∈ WF.cfgInitVars g := by simpa [WF.cfgInitVars, WF.blockInitVars,
      HasVarsImp.definedVars] using hxd
    have hrh : ReflTrans (CFG.Edge g.succMap) g.entry h := CFG.Walk.reflTrans hw
    have hreachB : g.reachableLabels.contains B = Bool.true := by
      rcases H.shape.body_reach h B hbody with rfl | hr
      · exact CFG.reachableLabels_contains_of_reflTrans H.nodup hrh
      · exact hr
    obtain ⟨D, Dblk, hDmem, hxD, hdom⟩ := H.scope B blkB hmemB hreachB x
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, hxc⟩)) hinit
    have hlkD : g.blocks.lookup D = some Dblk := List.lookup_of_mem_nodup _ H.nodup _ _ hDmem
    obtain ⟨c', hc', hxc'⟩ := List.mem_flatMap.mp hxD
    -- `D` declares `x`, so it is outside the loop of `h`.
    have hDb : d.body h D = Bool.false := by
      cases hb : d.body h D
      · rfl
      · simp [(H.shape.body_cmds h D Dblk hh hb hlkD c' hc').1] at hxc'
    have hDw : D ∈ h :: w := by
      refine Classical.byContradiction fun hDw => ?_
      have h2 := body_reached H hh hDb hbody
        (CFG.reflTrans_of_reachableLabels_contains H.nodup hreachB)
      have hne : g.entry ≠ D := fun he => hDw (he ▸ List.mem_of_getLast? hlast)
      exact hne (domSound_avoid H.dom hdom
        (ReflTrans_Transitive _ _ _ _ (CFG.Walk.reflTrans_avoid hw hDw) h2))
    rcases List.mem_cons.mp hDw with rfl | hDw
    · simp [H.shape.body_hdr _ hh] at hDb
    · exact hcomp D hDw Dblk hlkD c' hc' x hxc'
  · refine hdefd x (H.wf.readWritesDefined x ?_ hxd)
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    simp only [HasVarsImp.modifiedVars, List.mem_flatMap]
    exact ⟨(B, blkB), hmemB, c, hc, hxc⟩

/-- A store whose modified variables are defined is related to itself. -/
private theorem StoreRel.refl {fac : Expression.Factory} {M : List Expression.Ident}
    {σ : SemanticStore Expression} (hwfs : WellFormedStore σ fac)
    (hdef : ∀ x ∈ M, (σ x).isSome = Bool.true) : StoreRel fac M σ σ := by
  refine ⟨fun _ _ => rfl, fun x hx => ?_⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hdef x hx)
  obtain ⟨ty, hty⟩ := LawfulHasVal.value_typed fac v (hwfs x v hv)
  exact ⟨v, ty, hv, hty, v, hv, hty⟩

/-- The simulation is kept by the fetch of the entry block, its intermediate trace holding the
    entry checks and invariant assumptions of the entry when it is a cut header. -/
private theorem simAt_fetch_start {π params g g' d ρ₀ blk} (H : SimHyps π params g g' d ρ₀)
    (hb : g.blocks.lookup g.entry = some blk) :
    SimAt π g g' d ρ₀ [] (.inBlock g g.entry blk.cmds blk.transfer ρ₀)
      (if d.hdr g.entry = Bool.true then
        [] ++ evA g.entry (d.invs g.entry) (d.emd g.entry) ρ₀.factory ρ₀.store ++
          evS g.entry (d.invs g.entry) (d.amd g.entry) ρ₀.factory ρ₀.store else [])
      [g.entry] := by
  have hWF := H.wf.toWellFormedSemanticEval
  have hw : CFG.Walk (CFG.Edge g.succMap) g.entry g.entry [g.entry] := .refl _
  have hR20 : R2 [] [] := Trace.mayDropEvents_insertsTrueAssumes_refl []
  by_cases hh : d.hdr g.entry = Bool.true
  · have hdef := M_defined H hh hw rfl (fun _ h => nomatch h) fun _ h => h
    obtain ⟨f, hf, hrun⟩ := pre_run H hh hb (StoreRel.refl H.wf.storeWellDefined hdef)
    have hent : g'.entry = d.pre g.entry := by rw [H.shape.entry]; simp [hh]
    rw [ite_eq_left hh]
    refine ⟨R1.arrive ⟨[], .nil, .nil⟩ _ _ _ _ hWF _, by simp, rfl, H.wf.storeWellDefined,
      fun _ h => h,
          rfl,
      ⟨_, hw⟩, rfl, blk, [], f, evA g.entry (d.invs g.entry) (d.emd g.entry) ρ₀.factory ρ₀.store ++
        evMark g.entry (d.hmd g.entry) ρ₀.factory ρ₀.store ::
          evS g.entry (d.invs g.entry) (d.amd g.entry) ρ₀.factory ρ₀.store,
      hb, rfl, rfl, rfl, ?_, ?_, ?_, ?_, hf, ?_⟩
    · intro _ h; cases h
    · intro _ h; cases h
    · show ReflTransTrace (coreCFGStep π) (CFGConfig.atBlock g' g'.entry ρ₀) _ _
      rw [hent]; exact hrun
    · simpa using R2.arrive hR20 (evA g.entry (d.invs g.entry) (d.emd g.entry) ρ₀.factory ρ₀.store)
        (evS g.entry (d.invs g.entry) (d.amd g.entry) ρ₀.factory ρ₀.store) (σ := ρ₀.store) hWF
    · intro h' hh' hb'
      obtain rfl := (body_entry H hh' hb').symm
      exact ⟨[], ρ₀.store, [], [], by
        show ReflTransTrace (coreCFGStep π) (CFGConfig.atBlock g' g'.entry ρ₀) _ _
        rw [hent]; exact .refl _, hR20, by simp,
        StoreRel.refl H.wf.storeWellDefined hdef⟩
  · have hh' : d.hdr g.entry = Bool.false := by simpa using hh
    have hent : g'.entry = g.entry := by rw [H.shape.entry]; simp [hh']
    obtain ⟨f, md, hlk, hf⟩ := H.shape.orig _ _ hb
    rw [ite_eq_right hh]
    refine ⟨⟨[], .nil, .nil⟩, by simp, rfl, H.wf.storeWellDefined, fun _ h => h, rfl,
      ⟨_, hw⟩, rfl, blk, [], f, [], hb, rfl, rfl, rfl, ?_, ?_, ?_, hR20, hf, ?_⟩
    · intro _ h; cases h
    · intro _ h; cases h
    · show ReflTransTrace (coreCFGStep π) (CFGConfig.atBlock g' g'.entry ρ₀) _ _
      rw [hent]
      exact .step _ _ _ _ _ (StepCFGGeneric.fetch hlk) (.refl _)
    · intro h' hh₁ hb'
      obtain rfl := (body_entry H hh₁ hb').symm
      exact absurd hh₁ (by simp [hh'])

/-- The simulation is kept by the fetch of the entry block. -/
private theorem sim_fetch_start {π params g g' d ρ₀ blk} (H : SimHyps π params g g' d ρ₀)
    (hb : g.blocks.lookup g.entry = some blk) :
    Sim π g g' d ρ₀ [] (.inBlock g g.entry blk.cmds blk.transfer ρ₀) :=
  ⟨_, _, simAt_fetch_start H hb⟩

/-- The simulation is kept by the fetch of a block reached by an edge, its intermediate trace
    extended by the entry checks and invariant assumptions of the block, in the current store, when
    it is a cut header. -/
private theorem simAt_fetch_arr {π params g g' d ρ₀ t mid w l blk f t' t₀ ρ blk₀}
    (H : SimHyps π params g g' d ρ₀) (hr1 : R1 t mid) (hev : ∀ ev ∈ t,
        ev.condition.factory = ρ₀.factory)
    (hfac : ρ.factory = ρ₀.factory) (hwfs : WellFormedStore ρ.store ρ₀.factory)
    (hdefd : ∀ y, (ρ₀.store y).isSome = Bool.true → (ρ.store y).isSome = Bool.true)
    (hlast : w.getLast? = some g.entry) (hw : ∃ a, CFG.Walk (CFG.Edge g.succMap) g.entry a w)
    (hl : w.head? = some l)
    (hblk : g.blocks.lookup l = some blk) (hcomp : Completed g w ρ.store)
    (ht' : TRun π g' ρ₀ t' (.inBlock g' l [] (TransferCmd.mapTargets f blk.transfer) ρ)) (hr2 : R2 mid t')
    (hf : FProp d l f) (hstep : coreCFGStep π (.inBlock g l [] blk.transfer ρ) [] (.atBlock g t₀ ρ))
    (hrecs : Recs π g' d ρ₀ l mid ρ.store) (hb₀ : g.blocks.lookup t₀ = some blk₀) :
    SimAt π g g' d ρ₀ t (.inBlock g t₀ blk₀.cmds blk₀.transfer ρ)
      (if d.hdr t₀ = Bool.true then mid ++ evA t₀ (d.invs t₀) (d.emd t₀) ρ₀.factory ρ.store ++
        evS t₀ (d.invs t₀) (d.amd t₀) ρ₀.factory ρ.store else mid) (t₀ :: w) := by
  have hWF := H.wf.toWellFormedSemanticEval
  obtain ⟨σρ, fρ⟩ := ρ
  subst hfac
  obtain ⟨htgt, hstep'⟩ := goto_retarget (g' := g') hstep
  have hedge : CFG.Edge g.succMap l t₀ := by
    unfold CFG.Edge; rw [CFG.succMap_getD_lookup H.nodup, hblk]; exact htgt
  obtain ⟨w', rfl⟩ : ∃ w', w = l :: w' := by
    cases w with
    | nil => cases hl
    | cons a w' => cases hl; exact ⟨w', rfl⟩
  obtain ⟨a, hwl⟩ := hw
  obtain rfl : l = a := by simpa using CFG.Walk.head_eq hwl
  have hw₀ : CFG.Walk (CFG.Edge g.succMap) g.entry t₀ (t₀ :: l :: w') := .step hwl hedge
  have hlast₀ : (t₀ :: l :: w').getLast? = some g.entry := by simpa using hlast
  have hreachl : g.reachableLabels.contains l = Bool.true :=
    CFG.reachableLabels_contains_of_reflTrans H.nodup (CFG.Walk.reflTrans hwl)
  -- The records of the other headers whose loop holds `t₀` are those of `l`, extended.
  have hother : ∀ ext₁ ext₂, ∀ h', d.hdr h' = Bool.true → d.body h' t₀ = Bool.true → t₀ ≠ h' →
      ∃ τ σe midh rest, TRun π g' ρ₀ τ (.atBlock g' (d.pre h') ⟨σe, ρ₀.factory⟩) ∧ R2 midh τ ∧
        mid ++ ext₁ ++ ext₂ = midh ++ evA h' (d.invs h') (d.emd h') ρ₀.factory σe ++
          evS h' (d.invs h') (d.amd h') ρ₀.factory σe ++ rest ∧
        StoreRel ρ₀.factory (d.M h') σe σρ := by
    intro ext₁ ext₂ h' hh' hb' hne
    obtain ⟨τ, σe, midh, rest, hτ, hr, hm, hrel⟩ :=
      hrecs h' hh' (H.shape.body_pred h' t₀ l blk hh' hb' hne hreachl hblk htgt)
    exact ⟨τ, σe, midh, rest ++ ext₁ ++ ext₂, hτ, hr, by simp [hm], hrel⟩
  have hcompw : Completed g (t₀ :: l :: w').tail σρ := hcomp
  cases hbe : d.BE l t₀ with
  | true =>
    have hh := H.shape.be_hdr l t₀ hbe
    obtain ⟨τ, σe, midh, rest, hτ, hr2h, hmid, hrel⟩ := hrecs t₀ hh (H.shape.body_src l t₀ hbe)
    obtain ⟨f₀, hf₀, hrun⟩ := pre_run H hh hb₀ hrel
    rw [ite_eq_left hh]
    refine ⟨R1.arrive hr1 _ _ _ _ hWF _,
            hev, rfl, hwfs, hdefd,
      hlast₀, ⟨_, hw₀⟩, rfl, blk₀, [], f₀, τ ++ (evA t₀ (d.invs t₀) (d.emd t₀) ρ₀.factory σe ++
        evMark t₀ (d.hmd t₀) ρ₀.factory σe :: (evS t₀ (d.invs t₀) (d.amd t₀) ρ₀.factory σρ)), hb₀,
            rfl, rfl, rfl, hcompw, ?_, ?_, ?_, hf₀, ?_⟩
    · intro _ h; cases h
    · exact hτ.trans _ hrun
    · rw [hmid]
      simpa [List.append_assoc] using R2.back hr2h
        (evA t₀ (d.invs t₀) (d.emd t₀) ρ₀.factory σe) (evS t₀ (d.invs t₀) (d.amd t₀) ρ₀.factory σe)
        rest (evA t₀ (d.invs t₀) (d.emd t₀) ρ₀.factory σρ) (evS t₀ (d.invs t₀) (d.amd t₀)
            ρ₀.factory σρ) (σ := σe) hWF
    · intro h' hh' hb'
      by_cases hne : t₀ = h'
      · subst hne
        exact ⟨τ, σe, midh,
            rest ++ (evA t₀ (d.invs t₀) (d.emd t₀) ρ₀.factory σρ) ++
                (evS t₀ (d.invs t₀) (d.amd t₀) ρ₀.factory σρ), hτ, hr2h, by simp [hmid], hrel⟩
      · exact hother _ _ h' hh' hb' hne
  | false =>
    have hft := hf t₀ hbe
    by_cases hh : d.hdr t₀ = Bool.true
    · simp only [hh, ite_true] at hft
      have hdef := M_defined H hh hw₀ hlast₀ hcomp hdefd
      have hrel := StoreRel.refl hwfs hdef
      obtain ⟨f₀, hf₀, hrun⟩ := pre_run H hh hb₀ hrel
      have hto : TRun π g' ρ₀ t' (.atBlock g' (d.pre t₀) ⟨σρ, ρ₀.factory⟩) := by
        have hrt := ht'.trans _ (.step _ _ _ _ _ (hstep' f) (.refl _))
        rw [hft] at hrt
        simpa using hrt
      rw [ite_eq_left hh]
      refine ⟨R1.arrive hr1 _ _ _ _ hWF _,
              hev, rfl, hwfs, hdefd,
        hlast₀, ⟨_, hw₀⟩, rfl, blk₀, [], f₀,
            t' ++ ((evA t₀ (d.invs t₀) (d.emd t₀) ρ₀.factory σρ) ++
                evMark t₀ (d.hmd t₀) ρ₀.factory σρ :: (evS t₀ (d.invs t₀) (d.amd t₀) ρ₀.factory
                    σρ)),
        hb₀, rfl, rfl, rfl, hcompw, ?_, ?_,
            R2.arrive hr2 (evA t₀ (d.invs t₀) (d.emd t₀) ρ₀.factory σρ) (evS t₀ (d.invs t₀) (d.amd
                t₀) ρ₀.factory σρ) hWF, hf₀, ?_⟩
      · intro _ h; cases h
      · exact hto.trans _ hrun
      intro h' hh' hb'
      by_cases hne : t₀ = h'
      · subst hne
        exact ⟨t', σρ, mid, [], hto, hr2, by simp, hrel⟩
      · exact hother _ _ h' hh' hb' hne
    · have hh₀ : d.hdr t₀ = Bool.false := by simpa using hh
      simp only [hh₀] at hft
      obtain ⟨f₀, md₀, hlk, hf₀⟩ := H.shape.orig _ _ hb₀
      rw [ite_eq_right hh]
      refine ⟨hr1, hev, rfl, hwfs, hdefd, hlast₀, ⟨_, hw₀⟩, rfl, blk₀, [], f₀, t',
        hb₀, rfl, rfl, rfl, hcompw, ?_, ?_, hr2, hf₀, ?_⟩
      · intro _ h; cases h
      · have hst := hstep' f
        rw [hft] at hst
        simpa using ht'.trans _ (.step _ _ _ _ _ hst
          (.step _ _ _ _ _ (fetchStep hlk) (.refl _)))
      · intro h' hh' hb'
        have hne : t₀ ≠ h' := fun he => by rw [he] at hh₀; simp [hh₀] at hh'
        simpa using hother [] [] h' hh' hb' hne

/-- The simulation is kept by the fetch of a block reached by an edge. -/
private theorem sim_fetch_arr {π params g g' d ρ₀ t mid w l blk f t' t₀ ρ blk₀}
    (H : SimHyps π params g g' d ρ₀) (hr1 : R1 t mid) (hev : ∀ ev ∈ t,
        ev.condition.factory = ρ₀.factory)
    (hfac : ρ.factory = ρ₀.factory) (hwfs : WellFormedStore ρ.store ρ₀.factory)
    (hdefd : ∀ y, (ρ₀.store y).isSome = Bool.true → (ρ.store y).isSome = Bool.true)
    (hlast : w.getLast? = some g.entry) (hw : ∃ a, CFG.Walk (CFG.Edge g.succMap) g.entry a w)
    (hl : w.head? = some l)
    (hblk : g.blocks.lookup l = some blk) (hcomp : Completed g w ρ.store)
    (ht' : TRun π g' ρ₀ t' (.inBlock g' l [] (TransferCmd.mapTargets f blk.transfer) ρ)) (hr2 : R2 mid t')
    (hf : FProp d l f) (hstep : coreCFGStep π (.inBlock g l [] blk.transfer ρ) [] (.atBlock g t₀ ρ))
    (hrecs : Recs π g' d ρ₀ l mid ρ.store) (hb₀ : g.blocks.lookup t₀ = some blk₀) :
    Sim π g g' d ρ₀ t (.inBlock g t₀ blk₀.cmds blk₀.transfer ρ) :=
  ⟨_, _, simAt_fetch_arr H hr1 hev hfac hwfs hdefd hlast hw hl hblk hcomp ht' hr2 hf hstep hrecs
    hb₀⟩

/-- The simulation is kept by a command step, its intermediate trace extended by the step's
    events. -/
private theorem simAt_cmd {π params g g' d ρ₀ t fr l c cs tr ρ e σ' mid w}
    (H : SimHyps π params g g' d ρ₀) (hs : SimAt π g g' d ρ₀ t (.inBlock fr l (c :: cs) tr ρ) mid w)
    (he : EvalCommandE π ρ.factory ρ.store c σ' e) :
    SimAt π g g' d ρ₀ (t ++ e) (.inBlock fr l cs tr { ρ with store := σ' }) (mid ++ e) w := by
  obtain ⟨hr1, hev, hfac, hwfs, hdefd, hlast, hw, rfl, blk, done, f, t', hblk, hcmds, htr,
    hl, hcomp, hdone, ht', hr2, hf, hrecs⟩ := hs
  have hfe := Core.Logic.evalCommandE_events_factory he
  have hWF := H.wf.toWellFormedSemanticEval
  have hsome : ∀ y, (ρ.store y).isSome = Bool.true → (σ' y).isSome = Bool.true :=
    fun y hy => evalCommandE_preserves_isSome π he hy
  have hc : c ∈ blk.cmds := by simp [hcmds]
  refine ⟨R1.append hr1 fun ev hev => (hfe ev hev).trans hfac ▸ hWF, ?_, hfac,
    hfac ▸ evalCommandE_storeWellDefined π he (hfac ▸ hwfs), fun y hy => hsome y (hdefd y hy),
    hlast, hw, rfl, blk, done ++ [c], f, t' ++ e, hblk, by simp [hcmds], htr, hl,
    fun D hD b hb c' hc' x hx => hsome x (hcomp D hD b hb c' hc' x hx), ?_,
    by simpa using ht'.trans _ (.step _ _ _ _ _ (.step_cmd he) (.refl _)),
    Trace.mayDropEvents_insertsTrueAssumes_append hr2 (Trace.mayDropEvents_insertsTrueAssumes_refl
        e),
    hf, ?_⟩
  · intro ev hev'
    rcases List.mem_append.mp hev' with h | h
    · exact hev ev h
    · exact (hfe ev h).trans hfac
  · intro c' hc' x hx
    rcases List.mem_append.mp hc' with h | h
    · exact hsome x (hdone c' h x hx)
    · rw [List.mem_singleton.mp h] at hx
      exact evalCommandE_definedVars_isSome π he (by simpa [HasVarsImp.definedVars] using hx)
  · intro h hh hbody
    obtain ⟨τ, σe, midh, rest, hτ, hr2h, hmid, hrel₁, hrel₂⟩ := hrecs h hh hbody
    obtain ⟨hnd, hmod⟩ := H.shape.body_cmds h l blk hh hbody hblk c hc
    refine ⟨τ, σe, midh, rest ++ e, hτ, hr2h, by simp [hmid], fun y hy => ?_, fun x hx => ?_⟩
    · rw [← hrel₁ y hy]
      exact evalCommandE_frame he (fun h => hy (hmod y h)) (by simp [hnd])
    · obtain ⟨v, ty, hv, hvt, v', hv', hv't⟩ := hrel₂ x hx
      refine ⟨v, ty, hv, hvt, ?_⟩
      exact hfac ▸ evalCommandE_preserves_typedAt π he (hfac ▸ ⟨v', hv', hv't⟩)

/-- The simulation is kept by a jump, with the same intermediate trace and walk. -/
private theorem simAt_goto {π params g g' d ρ₀ t fr l tr ρ t₀ mid w}
    (H : SimHyps π params g g' d ρ₀) (hs : SimAt π g g' d ρ₀ t (.inBlock fr l [] tr ρ) mid w)
    (hstep : coreCFGStep π (.inBlock fr l [] tr ρ) [] (.atBlock fr t₀ ρ)) :
    SimAt π g g' d ρ₀ t (.atBlock fr t₀ ρ) mid w := by
  obtain ⟨hr1, hev, hfac, hwfs, hdefd, hlast, hw, rfl, blk, done, f, t', hblk, hcmds, rfl,
    hl, hcomp, hdone, ht', hr2, hf, hrecs⟩ := hs
  refine ⟨hr1, hev, hfac, hwfs, hdefd, hlast, hw, rfl, .inr ⟨l, blk, f, t', hl, hblk, ?_,
    ht', hr2, hf, hstep, hrecs⟩⟩
  intro D hD blk' hb' c hc x hx
  obtain ⟨w', rfl⟩ : ∃ w', w = l :: w' := by
    cases w with
    | nil => cases hl
    | cons a w' => cases hl; exact ⟨w', rfl⟩
  rcases List.mem_cons.mp hD with rfl | hD
  · rw [hblk] at hb'
    cases hb'
    rw [hcmds, List.append_nil] at hc
    exact hdone c hc x hx
  · exact hcomp D hD blk' hb' c hc x hx

/-- The simulation is kept by a command step. -/
private theorem sim_cmd {π params g g' d ρ₀ t fr l c cs tr ρ e σ'}
    (H : SimHyps π params g g' d ρ₀) (hs : Sim π g g' d ρ₀ t (.inBlock fr l (c :: cs) tr ρ))
    (he : EvalCommandE π ρ.factory ρ.store c σ' e) :
    Sim π g g' d ρ₀ (t ++ e) (.inBlock fr l cs tr { ρ with store := σ' }) :=
  have ⟨_, _, h⟩ := hs
  ⟨_, _, simAt_cmd H h he⟩

/-- The simulation is kept by a jump. -/
private theorem sim_goto {π params g g' d ρ₀ t fr l tr ρ t₀}
    (H : SimHyps π params g g' d ρ₀) (hs : Sim π g g' d ρ₀ t (.inBlock fr l [] tr ρ))
    (hstep : coreCFGStep π (.inBlock fr l [] tr ρ) [] (.atBlock fr t₀ ρ)) :
    Sim π g g' d ρ₀ t (.atBlock fr t₀ ρ) := by
  obtain ⟨_, _, h⟩ := hs
  exact ⟨_, _, simAt_goto H h hstep⟩

/-- The simulation is kept by every step. -/
private theorem sim_step {π params g g' d ρ₀ t c e c'} (H : SimHyps π params g g' d ρ₀)
    (hs : Sim π g g' d ρ₀ t c) (hstep : coreCFGStep π c e c') : Sim π g g' d ρ₀ (t ++ e) c' := by
  cases hstep with
  | fetch hb =>
    obtain ⟨mid, w, hr1, hev, hfac, hwfs, hdefd, hlast, hw, hg, hpos⟩ := hs
    subst hg
    rw [List.append_nil]
    rcases hpos with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨l, blk, f, t', hl, hblk, hcomp, ht', hr2, hf,
        hst, hrecs⟩
    · exact sim_fetch_start H hb
    · exact sim_fetch_arr H hr1 hev hfac hwfs hdefd hlast hw hl hblk hcomp ht' hr2 hf hst hrecs hb
  | step_cmd he => exact sim_cmd H hs he
  | goto_true hc =>
    rw [List.append_nil]
    exact sim_goto H hs (.goto_true hc)
  | goto_false hc =>
    rw [List.append_nil]
    exact sim_goto H hs (.goto_false hc)
  | nondet_true =>
    rw [List.append_nil]
    exact sim_goto H hs .nondet_true
  | nondet_false =>
    rw [List.append_nil]
    exact sim_goto H hs .nondet_false
  | finish =>
    obtain ⟨mid, w, hr1, hev, hfac, hwfs, hdefd, hlast, hw, -⟩ := hs
    exact ⟨mid, w, by simpa using hr1, by simpa using hev, hfac, hwfs, hdefd, hlast, hw, trivial⟩

/-- The simulation holds after every run of the input from `ρ₀`. -/
private theorem sim_run {π params g g' d ρ₀ t c} (H : SimHyps π params g g' d ρ₀)
    (hrun : ReflTransTrace (coreCFGStep π) (.atBlock g g.entry ρ₀) t c) : Sim π g g' d ρ₀ t c := by
  have key : ∀ b u c, ReflTransTrace (coreCFGStep π) b u c → ∀ t, Sim π g g' d ρ₀ t b →
      Sim π g g' d ρ₀ (t ++ u) c := by
    intro b u c h
    induction h with
    | refl => intro t ht; simpa using ht
    | step _ e _ rest _ hst _ ih =>
      intro t ht
      rw [← List.append_assoc]
      exact ih _ (sim_step H ht hst)
  simpa using key _ _ _ hrun [] (sim_start H)

/-! ### Assertion validity

A run of the input whose assumptions hold in a world is followed by a run of the output whose
assumptions hold there too, when every assertion of every run of the output from the same entry
holds in that world where the assumptions before it do.  The output's assumptions are the
input's, `assume true`s, and the assumptions of the invariants at each arrival at a cut header,
in the store of the arrival.  The latter hold because the output also runs, from that point,
the checks of these invariants in that store: the entry checks of the header's pre-header, or
the checks of the block a back edge goes to. -/

/-- A run of the output from its entry is in a block only with the transfer of that block. -/
private theorem trun_inBlock {π : String → Option Procedure} {g' : DetCFG}
    {ρ₀ : Imperative.Env Expression} {τ : Trace Expression} {l : String} {cs : List Command}
    {tr : TransferCmd String Expression} {ρ : Imperative.Env Expression}
    (h : TRun π g' ρ₀ τ (.inBlock g' l cs tr ρ)) :
    ∃ b, g'.blocks.lookup l = some b ∧ tr = b.transfer := by
  have key : ∀ c₀ τ c, ReflTransTrace (coreCFGStep π) c₀ τ c →
      (∀ fr l cs tr ρ, c₀ = .inBlock fr l cs tr ρ → ∃ b, fr.blocks.lookup l = some b ∧
        tr = b.transfer) →
      ∀ fr l cs tr ρ, c = .inBlock fr l cs tr ρ → ∃ b, fr.blocks.lookup l = some b ∧
        tr = b.transfer := by
    intro c₀ τ c hr
    induction hr with
    | refl => exact fun h => h
    | step x e y rest z hst _ ih =>
      intro hx
      refine ih fun fr l cs tr ρ hy => ?_
      cases hst <;> cases hy
      · exact ⟨_, ‹_›, rfl⟩
      · exact hx _ _ _ _ _ rfl
  exact key _ _ _ h (fun _ _ _ _ _ h => nomatch h) _ _ _ _ _ rfl

/-- The output runs the entry checks of the pre-header of a cut header `h`, in any store. -/
private theorem pre_checks {π params g g' d ρ₀ h blk} (H : SimHyps π params g g' d ρ₀)
    (hh : d.hdr h = Bool.true) (hb : g.blocks.lookup h = some blk) (σ : SemanticStore Expression) :
    ∃ c, ReflTransTrace (coreCFGStep π) (.atBlock g' (d.pre h) ⟨σ, ρ₀.factory⟩)
      (evA h (d.invs h) (d.emd h) ρ₀.factory σ) c := by
  obtain ⟨md', hpre⟩ := H.shape.preBlk h blk hh hb
  have e : preCmds h (d.invs h) (d.hmd h) (d.M h) (d.emd h) (d.amd h) = (d.invs h).mapIdx (fun i inv =>
      .cmd (.check s!"{cfgLoopElimAssertPrefix}{s!"entry_{h}"}_{i}" inv
        (d.emd h i inv))) ++ (havocMark h (d.hmd h) ::
      (Transform.createHavocCmds (d.M h) (d.hmd h) ++ (d.invs h).mapIdx fun i inv =>
        .cmd (.assume s!"{cfgLoopElimAssumePrefix}invariant_{h}_{i}" inv (d.amd h i inv)))) := by
    unfold preCmds
    simp only [List.append_assoc, List.cons_append]
    rfl
  have h0 := fetchStep (π := π) (ρ := ⟨σ, ρ₀.factory⟩) hpre
  dsimp only at h0
  rw [e] at h0
  exact ⟨_, .step _ _ _ _ _ h0 (run_checks _ (d.invs h)
    (fun i _ => s!"{cfgLoopElimAssertPrefix}{s!"entry_{h}"}_{i}")
    (fun i inv => d.emd h i inv))⟩

/-- The conditions `as` of the check-only assertions that end a trace `τ ++ as.map Event.check`
    hold in a world where the assumptions of `τ` hold, when every assertion occurrence of that
    trace holds where the assumptions before it do. -/
private theorem checks_hold {I : ConditionInterp Expression} {wd : I.World} :
    ∀ {τ : Trace Expression} {as : List (EventArg Expression)},
    (∀ pre a post, (τ ++ as.map Event.check = pre ++ .assert a :: post ∨
        τ ++ as.map Event.check = pre ++ .check a :: post) →
      Trace.AssumptionsHold Expression I wd pre → I.holds wd a) →
    Trace.AssumptionsHold Expression I wd τ → ∀ a ∈ as, I.holds wd a
  | _, [], _, _, _, h => nomatch h
  | τ, a :: as, hv, hτ, c, hc => by
    have ha : I.holds wd a := hv τ a (as.map Event.check) (.inr (by simp)) hτ
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ha
    · refine checks_hold (τ := τ ++ [.check a])
        (fun pre b post h => hv pre b post (by simpa using h)) (fun d hd => ?_) c hc
      rcases List.mem_append.mp hd with hd | hd
      · exact hτ d hd
      · simp at hd

/-- The invariants `invs` captured in store `σ` hold in a world where their checks in `σ` do,
    under an interpretation that gives conditions with the same value the same truth. -/
private theorem invs_hold' {I : ConditionInterp Expression} {wd : I.World}
    (hstable : I.StableUnder (EventArg.SameValue (WellFormedSemanticEval (P := Expression))))
    {fac : Expression.Factory} (hfac : WellFormedSemanticEval (P := Expression) fac)
    {σ : SemanticStore Expression} {invs : List Expression.Expr}
    (lab : Nat → Expression.Expr → String) (mdf : Nat → Expression.Expr → MetaData Expression)
    (h : ∀ a ∈ invs.mapIdx (fun i inv =>
      (⟨fac, σ, lab i inv, inv, mdf i inv⟩ : EventArg Expression)), I.holds wd a)
    (labS : Nat → Expression.Expr → String) (mdS : Nat → Expression.Expr → MetaData Expression) :
    ∀ a ∈ invs.mapIdx (fun i inv =>
      (⟨fac, σ, labS i inv, inv, mdS i inv⟩ : EventArg Expression)), I.holds wd a := by
  intro c hc
  obtain ⟨i, hi, he⟩ := List.mem_mapIdx.mp hc
  cases he
  exact (hstable wd ⟨fac, σ, lab i _, _, mdf i _⟩ ⟨fac, σ, labS i _, _, mdS i _⟩
    ⟨hfac, rfl, rfl, rfl⟩).1
    (h _ (List.mem_mapIdx.mpr ⟨i, hi, rfl⟩))

/-- The assumptions of the invariants `invs` in store `σ` hold in a world where their checks in
    `σ` do, under an interpretation that gives conditions with the same value the same truth. -/
private theorem invs_hold {I : ConditionInterp Expression} {wd : I.World}
    (hstable : I.StableUnder (EventArg.SameValue (WellFormedSemanticEval (P := Expression))))
    {fac : Expression.Factory} (hfac : WellFormedSemanticEval (P := Expression) fac)
    {σ : SemanticStore Expression} {invs : List Expression.Expr}
    (lab : Nat → Expression.Expr → String) (mdf : Nat → Expression.Expr → MetaData Expression)
    (h : ∀ a ∈ invs.mapIdx (fun i inv =>
      (⟨fac, σ, lab i inv, inv, mdf i inv⟩ : EventArg Expression)), I.holds wd a)
    (labS : Nat → Expression.Expr → String) (mdS : Nat → Expression.Expr → MetaData Expression) :
    Trace.AssumptionsHold Expression I wd
      (invs.mapIdx fun i inv => .assume ⟨fac, σ, labS i inv, inv, mdS i inv⟩) := by
  intro c hc
  obtain ⟨i, hi, he⟩ := List.mem_mapIdx.mp hc
  cases he
  exact invs_hold' hstable hfac lab mdf h labS mdS _ (List.mem_mapIdx.mpr ⟨i, hi, rfl⟩)

/-- The entry checks of a pre-header carry no assumption. -/
private theorem evA_assumptionsHold {I : ConditionInterp Expression} {wd : I.World}
    {h invs md fac σ} :
    Trace.AssumptionsHold Expression I wd (evA h invs md fac σ) := fun c hc => by
  obtain ⟨_, _, he⟩ := List.mem_map.mp hc
  cases he

/-- The block a back edge of the input goes to in the output checks the invariants of its
    header and stops (`BackBlk`), for each block `l` of the input and each of its back edges. -/
private abbrev BackHyp (g g' : DetCFG) (d : CutData) : Prop :=
  ∀ l blk f md, g.blocks.lookup l = some blk →
    g'.blocks.lookup l = some ⟨blk.cmds, TransferCmd.mapTargets f blk.transfer, md⟩ →
    ∀ t ∈ blk.transfer.targets, d.BE l t = Bool.true →
    ∃ (lab : Nat → String) (md₁ : Nat → MetaData Expression) (lab' : String),
      g'.blocks.lookup (f t) = some (BackBlk (d.invs t) lab md₁ lab' (d.hmd t))

/-- At the fetch of the entry block, the invariant assumptions the simulation adds when the entry
    is a cut header hold in `wd`, when every assertion of every run of the output holds in `wd`
    where the assumptions before it do. -/
private theorem startJ {π params g g' d ρ₀ blk} (H : SimHyps π params g g' d ρ₀)
    {I : ConditionInterp Expression} {wd : I.World}
    (hstable : I.StableUnder (EventArg.SameValue (WellFormedSemanticEval (P := Expression))))
    (hvw : ∀ τ c'', TRun π g' ρ₀ τ c'' → ∀ pre a post,
      (τ = pre ++ .assert a :: post ∨ τ = pre ++ .check a :: post) →
      Trace.AssumptionsHold Expression I wd pre → I.holds wd a)
    (hb : g.blocks.lookup g.entry = some blk) :
    Trace.AssumptionsHold Expression I wd (if d.hdr g.entry = Bool.true then
        [] ++ evA g.entry (d.invs g.entry) (d.emd g.entry) ρ₀.factory ρ₀.store ++
          evS g.entry (d.invs g.entry) (d.amd g.entry) ρ₀.factory ρ₀.store else []) := by
  by_cases hh : d.hdr g.entry = Bool.true
  · rw [ite_eq_left hh]
    have hent : g'.entry = d.pre g.entry := by rw [H.shape.entry]; simp [hh]
    obtain ⟨c₁, hc₁⟩ := pre_checks H hh hb ρ₀.store
    have hrun : TRun π g' ρ₀ ([] ++ evA g.entry (d.invs g.entry) (d.emd g.entry) ρ₀.factory
        ρ₀.store) c₁ := by
      show ReflTransTrace (coreCFGStep π) (CFGConfig.atBlock g' g'.entry ρ₀) _ _
      rw [hent]; exact hc₁
    have hA := checks_hold (hvw _ _ hrun) (fun _ h => nomatch h)
    exact Trace.AssumptionsHold.append (by rw [List.nil_append]; exact evA_assumptionsHold)
      (invs_hold hstable H.wf.toWellFormedSemanticEval _ _ hA _ _)
  · rw [ite_eq_right hh]
    exact fun _ h => nomatch h

/-- At the fetch of a block reached by an edge, the invariant assumptions the simulation adds
    when the block is a cut header hold in `wd` where the assumptions of the input's trace do,
    when the intermediate trace's do there and every assertion of every run of the output holds
    in `wd` where the assumptions before it do. -/
private theorem arrJ {π params g g' d ρ₀ t mid l blk f t' t₀ ρ blk₀}
    (H : SimHyps π params g g' d ρ₀) (hback : BackHyp g g' d) {I : ConditionInterp Expression}
    {wd : I.World}
    (hstable : I.StableUnder (EventArg.SameValue (WellFormedSemanticEval (P := Expression))))
    (htrue : I.TrueStutterHolds (WellFormedSemanticEval (P := Expression)))
    (hvw : ∀ τ c'', TRun π g' ρ₀ τ c'' → ∀ pre a post,
      (τ = pre ++ .assert a :: post ∨ τ = pre ++ .check a :: post) →
      Trace.AssumptionsHold Expression I wd pre → I.holds wd a)
    (hfac : ρ.factory = ρ₀.factory) (hblk : g.blocks.lookup l = some blk)
    (ht' : TRun π g' ρ₀ t' (.inBlock g' l [] (TransferCmd.mapTargets f blk.transfer) ρ)) (hr2 : R2 mid t')
    (hf : FProp d l f) (hstep : coreCFGStep π (.inBlock g l [] blk.transfer ρ) [] (.atBlock g t₀ ρ))
    (hb₀ : g.blocks.lookup t₀ = some blk₀)
    (hJ : Trace.AssumptionsHold Expression I wd t → Trace.AssumptionsHold Expression I wd mid) :
    Trace.AssumptionsHold Expression I wd t → Trace.AssumptionsHold Expression I wd
      (if d.hdr t₀ = Bool.true then mid ++ evA t₀ (d.invs t₀) (d.emd t₀) ρ₀.factory ρ.store ++
        evS t₀ (d.invs t₀) (d.amd t₀) ρ₀.factory ρ.store else mid) := by
  intro hA
  have hWF := H.wf.toWellFormedSemanticEval
  obtain ⟨σρ, fρ⟩ := ρ
  dsimp only at hfac
  subst hfac
  have hAt' := Trace.mayDropEvents_insertsTrueAssumes_assumptionsHold htrue hr2 (hJ hA)
  by_cases hh : d.hdr t₀ = Bool.true
  · rw [ite_eq_left hh]
    obtain ⟨htgt, hstep'⟩ := goto_retarget (g' := g') hstep
    -- The invariants hold in `σρ`, whatever the labels and metadata of their conditions.
    suffices hI : ∀ (labS : Nat → Expression.Expr → String)
        (mdS : Nat → Expression.Expr → MetaData Expression),
        ∀ a ∈ (d.invs t₀).mapIdx (fun i inv =>
          (⟨ρ₀.factory, σρ, labS i inv, inv, mdS i inv⟩ : EventArg Expression)), I.holds wd a by
      refine Trace.AssumptionsHold.append
        (Trace.AssumptionsHold.append (hJ hA) evA_assumptionsHold) fun c hc => ?_
      obtain ⟨i, hi, he⟩ := List.mem_mapIdx.mp hc
      cases he
      exact hI (fun i _ => s!"{cfgLoopElimAssumePrefix}invariant_{t₀}_{i}") (d.amd t₀) _
        (List.mem_mapIdx.mpr ⟨i, hi, rfl⟩)
    intro labS mdS
    cases hbe : d.BE l t₀ with
    | false =>
      have hft : f t₀ = d.pre t₀ := by rw [hf t₀ hbe]; simp [hh]
      obtain ⟨c₁, hc₁⟩ := pre_checks H hh hb₀ σρ
      have hrun := ht'.trans _ (.step _ _ _ _ _ (hstep' f) (hft ▸ hc₁))
      have hrun' : TRun π g' ρ₀ (t' ++ evA t₀ (d.invs t₀) (d.emd t₀) ρ₀.factory σρ) c₁ := by
        simpa using hrun
      exact invs_hold' hstable hWF _ _ (checks_hold (hvw _ _ hrun') hAt') _ _
    | true =>
      obtain ⟨b, hb', htr⟩ := trun_inBlock ht'
      obtain ⟨f₀, md₀, hlk₀, -⟩ := H.shape.orig l blk hblk
      obtain rfl := Option.some.inj (hb'.symm.trans hlk₀)
      have hlk' : g'.blocks.lookup l = some ⟨blk.cmds, TransferCmd.mapTargets f blk.transfer, md₀⟩ := by
        rw [hlk₀, htr]
      obtain ⟨lab, md₁, lab', hbk⟩ := hback l blk f md₀ hblk hlk' t₀ htgt hbe
      have hrun := ht'.trans _ (.step _ _ _ _ _ (hstep' f)
        (.step _ _ _ _ _ (fetchStep hbk) (run_checks _ (d.invs t₀) (fun i _ => lab i)
          (fun i _ => md₁ i))))
      obtain ⟨c₁, hrun'⟩ : ∃ c₁, TRun π g' ρ₀ (t' ++ ((d.invs t₀).mapIdx fun i inv =>
          (⟨ρ₀.factory, σρ, lab i, inv, md₁ i⟩ : EventArg Expression)).map Event.check) c₁ :=
        ⟨_, by simpa using hrun⟩
      exact invs_hold' hstable hWF _ _ (checks_hold (hvw _ _ hrun') hAt') _ _
  · rw [ite_eq_right hh]
    exact hJ hA

/-- Every step of the input keeps the simulation with explicit intermediate traces, and keeps the
    assumptions of the intermediate trace holding in `wd` where those of the input's trace do,
    when every assertion of every run of the output holds in `wd` where the assumptions before
    it do. -/
private theorem simJ_step {π params g g' d ρ₀ t c e c' mid w} (H : SimHyps π params g g' d ρ₀)
    (hback : BackHyp g g' d) {I : ConditionInterp Expression} {wd : I.World}
    (hstable : I.StableUnder (EventArg.SameValue (WellFormedSemanticEval (P := Expression))))
    (htrue : I.TrueStutterHolds (WellFormedSemanticEval (P := Expression)))
    (hvw : ∀ τ c'', TRun π g' ρ₀ τ c'' → ∀ pre a post,
      (τ = pre ++ .assert a :: post ∨ τ = pre ++ .check a :: post) →
      Trace.AssumptionsHold Expression I wd pre → I.holds wd a)
    (hs : SimAt π g g' d ρ₀ t c mid w)
    (hJ : Trace.AssumptionsHold Expression I wd t → Trace.AssumptionsHold Expression I wd mid)
    (hstep : coreCFGStep π c e c') :
    ∃ mid' w', SimAt π g g' d ρ₀ (t ++ e) c' mid' w' ∧
      (Trace.AssumptionsHold Expression I wd (t ++ e) →
        Trace.AssumptionsHold Expression I wd mid') := by
  have hWF := H.wf.toWellFormedSemanticEval
  cases hstep with
  | fetch hb =>
    rw [List.append_nil]
    obtain ⟨hr1, hev, hfac, hwfs, hdefd, hlast, hw, hg, hpos⟩ := hs
    subst hg
    rcases hpos with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨l, blk, f, t', hl, hblk, hcomp, ht', hr2, hf,
        hst, hrecs⟩
    · exact ⟨_, _, simAt_fetch_start H hb, fun _ => startJ H hstable hvw hb⟩
    · exact ⟨_, _, simAt_fetch_arr H hr1 hev hfac hwfs hdefd hlast hw hl hblk hcomp ht' hr2 hf
        hst hrecs hb, arrJ H hback hstable htrue hvw hfac hblk ht' hr2 hf hst hb hJ⟩
  | step_cmd he =>
    refine ⟨_, _, simAt_cmd H hs he, fun hA => ?_⟩
    rw [Trace.AssumptionsHold_append] at hA ⊢
    exact ⟨hJ hA.1, hA.2⟩
  | goto_true hc =>
    rw [List.append_nil]
    exact ⟨_, _, simAt_goto H hs (.goto_true hc), hJ⟩
  | goto_false hc =>
    rw [List.append_nil]
    exact ⟨_, _, simAt_goto H hs (.goto_false hc), hJ⟩
  | nondet_true =>
    rw [List.append_nil]
    exact ⟨_, _, simAt_goto H hs .nondet_true, hJ⟩
  | nondet_false =>
    rw [List.append_nil]
    exact ⟨_, _, simAt_goto H hs .nondet_false, hJ⟩
  | finish =>
    obtain ⟨hr1, hev, hfac, hwfs, hdefd, hlast, hw, -⟩ := hs
    exact ⟨mid, w, ⟨by simpa using hr1, by simpa using hev, hfac, hwfs, hdefd, hlast, hw, trivial⟩,
      by simpa using hJ⟩

/-- After every run of the input from `ρ₀`, the simulation holds with an intermediate trace whose
    assumptions hold in `wd` where those of the input's trace do, when every assertion of every
    run of the output holds in `wd` where the assumptions before it do. -/
private theorem simJ_run {π params g g' d ρ₀ t c} (H : SimHyps π params g g' d ρ₀)
    (hback : BackHyp g g' d) {I : ConditionInterp Expression} {wd : I.World}
    (hstable : I.StableUnder (EventArg.SameValue (WellFormedSemanticEval (P := Expression))))
    (htrue : I.TrueStutterHolds (WellFormedSemanticEval (P := Expression)))
    (hvw : ∀ τ c'', TRun π g' ρ₀ τ c'' → ∀ pre a post,
      (τ = pre ++ .assert a :: post ∨ τ = pre ++ .check a :: post) →
      Trace.AssumptionsHold Expression I wd pre → I.holds wd a)
    (hrun : ReflTransTrace (coreCFGStep π) (.atBlock g g.entry ρ₀) t c) :
    ∃ mid w, SimAt π g g' d ρ₀ t c mid w ∧
      (Trace.AssumptionsHold Expression I wd t → Trace.AssumptionsHold Expression I wd mid) := by
  have key : ∀ b u c, ReflTransTrace (coreCFGStep π) b u c →
      ∀ t mid w, SimAt π g g' d ρ₀ t b mid w →
      (Trace.AssumptionsHold Expression I wd t → Trace.AssumptionsHold Expression I wd mid) →
      ∃ mid w, SimAt π g g' d ρ₀ (t ++ u) c mid w ∧
        (Trace.AssumptionsHold Expression I wd (t ++ u) →
          Trace.AssumptionsHold Expression I wd mid) := by
    intro b u c h
    induction h with
    | refl => exact fun t mid w hs hJ => ⟨mid, w, by simpa using hs, by simpa using hJ⟩
    | step _ e _ rest _ hst _ ih =>
      intro t mid w hs hJ
      obtain ⟨mid', w', hs', hJ'⟩ := simJ_step H hback hstable htrue hvw hs hJ hst
      rw [← List.append_assoc]
      exact ih _ mid' w' hs' hJ'
  simpa using key _ _ _ hrun [] [] [g.entry] (simAt_start H) fun _ _ h => absurd h List.not_mem_nil

/-- An occurrence of an event in the trace of a run is emitted by one of its steps. -/
private theorem ReflTransTrace.split_at {A : Type _} {E : Type _} {r : A → List E → A → Prop}
    {a c : A} {t : List E} (h : ReflTransTrace r a t c) :
    ∀ {pre : List E} {x : E} {post : List E}, t = pre ++ x :: post →
      ∃ t₀ b e b' e₀ e₁, ReflTransTrace r a t₀ b ∧ r b e b' ∧ e = e₀ ++ x :: e₁ ∧
        pre = t₀ ++ e₀ := by
  induction h with
  | refl => intro pre x post h; simp at h
  | step x' e₁ y rest z hst _ ih =>
    intro pre x post h
    rcases List.append_eq_append_iff.mp h with ⟨a', rfl, h2⟩ | ⟨c', rfl, h2⟩
    · obtain ⟨t₀, b, e, b', e₀, e₂, hr, hb, he, hp⟩ := ih h2
      exact ⟨e₁ ++ t₀, b, e, b', e₀, e₂, .step _ _ _ _ _ hst hr, hb, he, by simp [hp]⟩
    · cases c' with
      | nil =>
        obtain ⟨t₀, b, e, b', e₀, e₂, hr, hb, he, hp⟩ := ih (pre := []) (by simpa using h2.symm)
        exact ⟨pre ++ [] ++ t₀, b, e, b', e₀, e₂, .step _ _ _ _ _ hst hr, hb, he, by simp [← hp]⟩
      | cons c₀ c' =>
        obtain ⟨hx, hp⟩ := List.cons.inj h2
        subst hx hp
        exact ⟨[], x', pre ++ x :: c', y, pre, c', .refl _, hst, rfl, by simp⟩

/-- **An assertion of the input holds where the output's do.**  Let `g'` have the shape
    `CutShape` of a CFG `g` satisfying `WF.WFCFGProp`, with each back edge going to a block checking
    the invariants of its header, and accept every entry of `g`. For an interpretation that gives
    conditions with the same value the same truth and under which conditions evaluating to `true`
    hold, and a world `wd`: if every assertion and check of every run of `g'` from an entry `ρ₀`
    holds in `wd` where the assumptions before it do, then so does every assertion and check of
    every run of `g` from `ρ₀`. -/
private theorem assertHolds_of_cutShape {g g' : DetCFG} {d : CutData} (p : Program)
    (proc : Procedure) (params : InitEnvWFParams) (hshape : CutShape g g' d)
    (hback : BackHyp g g' d) (hwf : WF.WFCFGProp p proc g) {I : ConditionInterp Expression}
    (hstable : I.StableUnder (EventArg.SameValue (WellFormedSemanticEval (P := Expression))))
    (htrue : I.TrueStutterHolds (WellFormedSemanticEval (P := Expression)))
    {ρ₀ : Imperative.Env Expression} (hinit : CFGInitEnvWF params g ρ₀) (wd : I.World)
    (hvw : ∀ cfg τ, (EventLang.coreCFG π).traceStar ((EventLang.coreCFG π).stmtCfg g' ρ₀) τ cfg →
      ∀ pre a post, (τ = pre ++ .assert a :: post ∨ τ = pre ++ .check a :: post) →
        Trace.AssumptionsHold Expression I wd pre → I.holds wd a) :
    ∀ cfg τ, (EventLang.coreCFG π).traceStar ((EventLang.coreCFG π).stmtCfg g ρ₀) τ cfg →
      ∀ pre a post, (τ = pre ++ .assert a :: post ∨ τ = pre ++ .check a :: post) →
        Trace.AssumptionsHold Expression I wd pre → I.holds wd a := by
  intro cfg τ hrun pre a post hτ hpre
  obtain ⟨ev, hev, hτ⟩ : ∃ ev : Event Expression, (ev = .assert a ∨ ev = .check a) ∧
      τ = pre ++ ev :: post := by
    rcases hτ with h | h
    · exact ⟨_, .inl rfl, h⟩
    · exact ⟨_, .inr rfl, h⟩
  have H : SimHyps π params g g' d ρ₀ := ⟨hshape, hwf.uniqueLabels,
    CFG.domSound g hwf.uniqueLabels hwf.entryExists, hwf.domScoped, hinit⟩
  change ReflTransTrace (coreCFGStep π) (.atBlock g g.entry ρ₀) τ _ at hrun
  obtain ⟨t₀, b, e, b', e₀, e₁, hr₀, hb, rfl, rfl⟩ := ReflTransTrace.split_at hrun hτ
  obtain ⟨mid, w, hs, hJ⟩ := simJ_run H hback hstable htrue
    (fun τ c'' h pre a post hτ => hvw c'' τ h pre a post hτ) hr₀
  rw [Trace.AssumptionsHold_append] at hpre
  generalize hem : e₀ ++ ev :: e₁ = em at hb
  cases hb with
  | step_cmd he =>
    obtain ⟨-, -, hfac, -, -, -, -, rfl, blk, done, f, t', -, -, -, -, -, -, ht', hr2, -, -⟩ := hs
    have hr := ht'.trans _ (.step _ _ _ _ _ (.step_cmd he) (.refl _))
    rw [List.append_nil, ← hem] at hr
    refine hvw _ _ hr (t' ++ e₀) a e₁ (by rcases hev with rfl | rfl <;> simp) ?_
    rw [Trace.AssumptionsHold_append]
    exact ⟨Trace.mayDropEvents_insertsTrueAssumes_assumptionsHold htrue hr2 (hJ hpre.1), hpre.2⟩
  | _ => simp at hem

/-- **Cutting loops into a body of shape `CutShape` over-approximates traces.**  For a
    transformation `T` of CFG bodies whose every output has the shape `CutShape` of its input
    with distinct labels, and accepts every entry environment the input accepts: for a CFG `g`
    satisfying `WF.WFCFGProp p proc g`, sending `g` to `T g` over-approximates traces with the
    relations of `CFGLoopElimCorrect.overapproximatesTraces`. -/
private theorem overapproximatesTraces_of_cutShape (T : DetCFG → Option DetCFG) (p : Program)
    (proc : Procedure) (params : InitEnvWFParams)
    (hshape : ∀ {g g'}, T g = some g' → g.labels.Nodup → ∃ d, CutShape g g' d)
    (henv : ∀ {g g' ρ₀}, T g = some g' → g.labels.Nodup → CFGInitEnvWF params g ρ₀ →
      CFGInitEnvWF params g' ρ₀) :
    OverapproximatesTraces2UptoWhen
      (RComp
        (RComp (Trace.InsertsAsserts (WellFormedSemanticEval (P := Expression)))
          (Trace.InsertsCheckedAssumes (WellFormedSemanticEval (P := Expression)) CutCheck []))
        (Trace.HasExtraEvents
          (Trace.PreservesLastEvent (RComp Trace.MayDropEvents
            (Trace.InsertsTrueAssumes (WellFormedSemanticEval (P := Expression)))))
          (Trace.InsertsTrueAssumes (WellFormedSemanticEval (P := Expression)) [])))
      (RComp
        (RComp (Trace.InsertsAsserts (WellFormedSemanticEval (P := Expression)))
          (Trace.InsertsCheckedAssumes (WellFormedSemanticEval (P := Expression)) CutCheck []))
        (RComp Trace.MayDropEvents
          (Trace.InsertsTrueAssumes (WellFormedSemanticEval (P := Expression)))))
      -- Both executions start from the same environment.
      (· = ·)
      -- Completed runs end in the same environment.
      (· = ·)
      (EventLang.coreCFG π) (EventLang.coreCFG π)
      T
      (fun g => WF.WFCFGProp p proc g)
      params params := by
  intro g g' hT hwfcfg ρ₀ ρ₀' hρ hwf
  have hnd := hwfcfg.uniqueLabels
  subst hρ
  obtain ⟨d, hshape⟩ := hshape hT hnd
  have H : SimHyps π params g g' d ρ₀ :=
    ⟨hshape, hnd, CFG.domSound g hnd hwfcfg.entryExists, hwfcfg.domScoped, hwf⟩
  -- A completed run ends with a `finish` from a block whose simulation the output follows.
  have hterm : ∀ ρ' trace,
      (EventLang.coreCFG π).traceStar ((EventLang.coreCFG π).stmtCfg g ρ₀) trace
        (.terminal ρ') →
      ∃ ρ'' trace', (EventLang.coreCFG π).traceStar ((EventLang.coreCFG π).stmtCfg g' ρ₀) trace'
          (.terminal ρ'') ∧ ρ' = ρ'' ∧ RComp R1 R2 trace trace' := by
    intro ρ' trace hrun
    change ReflTransTrace (coreCFGStep π) (.atBlock g g.entry ρ₀) trace _ at hrun
    rcases ReflTransTrace.last_step hrun with ⟨hc, -⟩ | ⟨t₀, b, e, hrun₀, hb, rfl⟩
    · cases hc
    · cases hb with
      | finish =>
        obtain ⟨mid, w, hr1, -, -, -, -, -, -, -, blk, done, f, t', -, -, htr, -, -, -, ht', hr2,
            -, -⟩ :=
          sim_run H hrun₀
        rw [List.append_nil]
        refine ⟨_, t', ?_, rfl, mid, hr1, hr2⟩
        change ReflTransTrace (coreCFGStep π) (.atBlock g' g'.entry ρ₀) _ _
        simpa using ht'.trans _ (.step _ _ _ _ _ .finish (.refl _))
  refine ⟨fun cfg trace hrun => ?_, hterm, fun _ ρ' trace hrun => hterm ρ' trace hrun,
    henv hT hnd hwf⟩
  change ReflTransTrace (coreCFGStep π) (.atBlock g g.entry ρ₀) trace _ at hrun
  rcases ReflTransTrace.last_emit hrun with rfl | ⟨t₀, b, e, b', hrun₀, hb, hne, rfl⟩
  · exact ⟨_, [], .refl _, [], ⟨[], .nil, .nil⟩, [], [], rfl, .inl ⟨rfl, rfl⟩, .nil⟩
  · cases hb with
    | step_cmd he =>
      obtain ⟨mid, w, hr1, -, hfac, -, -, -, -, -, blk, done, f, t', -, -, -, -, -, -, ht', hr2, -,
          -⟩ :=
        sim_run H hrun₀
      obtain ⟨-, -, -, hev',
          -⟩ := sim_run H (hrun₀.trans _ (.step _ _ _ _ _ (.step_cmd he) (.refl _)))
      have hWF : ∀ ev ∈ e, WellFormedSemanticEval (P := Expression) ev.condition.factory :=
        fun ev hev =>
            (hev' ev (List.mem_append_right _ (by simpa using
                hev))).symm ▸ hwf.toWellFormedSemanticEval
      obtain ⟨e₀, x, rfl⟩ := List.eq_nil_or_concat e |>.resolve_left hne
      simp only [List.concat_eq_append] at *
      have hr := ht'.trans _ (.step _ _ _ _ _ (.step_cmd he) (.refl _))
      rw [List.append_nil] at hr
      exact ⟨_, _, hr, mid ++ (e₀ ++ [x]), R1.append hr1 hWF,
        t' ++ (e₀ ++ [x]), [], by simp, .inr ⟨mid ++ e₀, t' ++ e₀, x, by simp, by simp,
          Trace.mayDropEvents_insertsTrueAssumes_append hr2
            (Trace.mayDropEvents_insertsTrueAssumes_refl e₀)⟩, .nil⟩
    | _ => exact absurd rfl hne

/-- A terminating run of the input from `ρ₀` has a terminating run of the output from `ρ₀` ending
    in the same environment, whose assumptions hold in `wd` where the input's do, when every
    assertion of every run of the output holds in `wd` where the assumptions before it do. -/
private theorem terminal_assumptions {g g' : DetCFG} {d : CutData} (params : InitEnvWFParams)
    (hshape : CutShape g g' d) (hback : BackHyp g g' d) (hwf : WF.WFCFGProp p proc g)
    {I : ConditionInterp Expression}
    (hstable : I.StableUnder (EventArg.SameValue (WellFormedSemanticEval (P := Expression))))
    (htrue : I.TrueStutterHolds (WellFormedSemanticEval (P := Expression)))
    {ρ₀ ρ' : Imperative.Env Expression} (hinit : CFGInitEnvWF params g ρ₀) {wd : I.World}
    (hvw : ∀ τ c'', TRun π g' ρ₀ τ c'' → ∀ pre a post,
      (τ = pre ++ .assert a :: post ∨ τ = pre ++ .check a :: post) →
      Trace.AssumptionsHold Expression I wd pre → I.holds wd a)
    {t : Trace Expression} (hrun : ReflTransTrace (coreCFGStep π) (.atBlock g g.entry ρ₀) t
      (.terminal ρ')) :
    ∃ t', TRun π g' ρ₀ t' (.terminal ρ') ∧
      (Trace.AssumptionsHold Expression I wd t → Trace.AssumptionsHold Expression I wd t') := by
  have H : SimHyps π params g g' d ρ₀ := ⟨hshape, hwf.uniqueLabels,
    CFG.domSound g hwf.uniqueLabels hwf.entryExists, hwf.domScoped, hinit⟩
  rcases ReflTransTrace.last_step hrun with ⟨hc, -⟩ | ⟨t₀, b, e, hrun₀, hb, rfl⟩
  · cases hc
  · cases hb with
    | finish =>
      obtain ⟨mid, w, hs, hJ⟩ := simJ_run H hback hstable htrue hvw hrun₀
      obtain ⟨-, -, -, -, -, -, -, rfl, blk, done, f, t', -, -, -, -, -, -, ht', hr2, -, -⟩ := hs
      refine ⟨t', by simpa using ht'.trans _ (.step _ _ _ _ _ .finish (.refl _)), fun hA => ?_⟩
      exact Trace.mayDropEvents_insertsTrueAssumes_assumptionsHold htrue hr2
        (hJ (by simpa using hA))

end Simulation

end

end Core.CFGLoopElim
