/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicit.HeapExplicitPassCheck
public import Strata.Languages.Cortex.TrivialPassesCorrect
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.AST
import all Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitPassCheck
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitSim
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsCall
import Strata.DL.Imperative.CmdSemanticsProps

/-! # Programs whose expressions are rewritten to the same erasure

A program context whose procedures have their expressions rewritten by a map `g` and that has no
state-reading function (`ctxMap`) runs as the original context when the commands, guards and
contracts the relation runs erase alike in both (`ctxAgrees`): every run of the original from a
configuration whose store binds the heap variable is a run of the rewritten one, from the
configuration with the rewritten blocks, with the same events and the same final state.

## Key theorems

- `runs_ctxMap`: the simulation of the runs.
- `runs_entry`, `initEnvWF_m`: the runs of an entry and of its rewrite, and the well-formedness
  of their initial environment.

## Key definitions

- `exprProcMap`, `ctxMap`, `mapEntry`: the rewritten procedures, program context and entry.
- `GRel`, `CRel`: the CFGs and the configurations of the two contexts.
-/

namespace Cortex.HeapExplicit

open Imperative Lambda Strata.Logic Cortex.Sem

public section

/-- The procedure `pr` with every expression of its contract and of its body mapped by `g`, as
`UnorderedProgram.mapExprs` maps it. -/
@[expose] def exprProcMap (g : Expr → Expr) (pr : Procedure) : Procedure :=
  { pr with
    requires := pr.requires.map fun pre => { pre with cond := g pre.cond }
    ensures := pr.ensures.map fun post => { post with cond := g post.cond }
    body := pr.body.map (mapBody (fun c => [mapCmdExprs g id c]) g) }

/-- The program context `Γ` with its procedures mapped by `exprProcMap g` and without state-reading
functions. -/
abbrev ctxMap (g : Expr → Expr) (Γ : UnorderedProgram) : UnorderedProgram :=
  { Γ with procedures := Γ.procedures.map (exprProcMap g), stateFunctions := [] }

/-- The entry `e` with every expression of its body mapped by `g`, as `exprProcMap` maps those of
a procedure, and every condition of its postconditions mapped by `gE`, by default `g`. -/
@[expose] def mapEntry (g : Expr → Expr) (e : Entry) (gE : Expr → Expr := g) : Entry :=
  { frame := { e.frame with body := mapBody (fun c => [mapCmdExprs g id c]) g e.frame.body }
    ensures := e.ensures.map fun post => { post with cond := gE post.cond } }

/-- The blocks `b'` of the second context run as the blocks `b` of the first: their commands agree
(`cmdAgrees`), their transfers agree (`transferAgrees`), and they have the same handlers and
`throws` clause. -/
@[expose] def BRel (Γ Γ' : UnorderedProgram) (b b' : IBlock) : Prop :=
  List.Rel₂ (fun c c' => cmdAgrees Γ Γ' c c' = true) b.cmds b'.cmds ∧
    transferAgrees Γ Γ' b.transfer b'.transfer = true ∧ b'.handlers = b.handlers ∧
    b'.throws = b.throws

/-- The CFG `g'` of the second context runs as the CFG `g` of the first: the same entry, and
blocks of the same labels related by `BRel`, position by position. -/
@[expose] def GRel (Γ Γ' : UnorderedProgram) (g g' : CFG Label IBlock) : Prop :=
  g'.entry = g.entry ∧
    List.Rel₂ (fun lb lb' => lb'.1 = lb.1 ∧ BRel Γ Γ' lb.2 lb'.2) g.blocks g'.blocks

/-- The state binds the heap variable. -/
@[expose] def HeapBound (s : CState) : Prop := (s.env.store heapIdent).isSome = true

/-- The configuration `c'` of the second context runs as the configuration `c` of the first:
related CFGs (`GRel`), the same label and state, agreeing remaining commands and transfer, and a
state that binds the heap variable; or the same end. -/
@[expose] def CRel (Γ Γ' : UnorderedProgram) : CConfig → CConfig → Prop
  | .atBlock g t s, .atBlock g' t' s' => GRel Γ Γ' g g' ∧ t' = t ∧ s' = s ∧ HeapBound s
  | .inBlock g t cs tr s, .inBlock g' t' cs' tr' s' =>
    GRel Γ Γ' g g' ∧ t' = t ∧ List.Rel₂ (fun c c' => cmdAgrees Γ Γ' c c' = true) cs cs' ∧
      transferAgrees Γ Γ' tr tr' = true ∧ s' = s ∧ HeapBound s
  | .returned s, .returned s' => s' = s
  | .raised s v, .raised s' v' => s' = s ∧ v' = v
  | _, _ => False

end -- public section

/-! ## Lists -/

/-- Lists that agree by `R` are related by `R` position by position. -/
private theorem listAgrees_rel₂ {α β : Type} {R : α → β → Bool} :
    ∀ {l : List α} {l' : List β}, listAgrees R l l' = true →
      List.Rel₂ (fun a b => R a b = true) l l'
  | [], [], _ => .nil
  | a :: l, b :: l', h => by
    simp only [listAgrees, List.length_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      decide_eq_true_eq, Nat.add_right_cancel_iff] at h
    exact .cons h.2.1 (listAgrees_rel₂ (by
      simp only [listAgrees, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h.1, h.2.2⟩))
  | [], _ :: _, h | _ :: _, [], h => by simp [listAgrees] at h

/-- A list related to its image by `f` relates each of its elements to its image. -/
private theorem rel₂_map_right {α β : Type} {R : α → β → Prop} {f : α → β} :
    ∀ {l : List α}, List.Rel₂ R l (l.map f) → ∀ a ∈ l, R a (f a)
  | [], _, _, ha => nomatch ha
  | _ :: _, .cons hb ht, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hb
    · exact rel₂_map_right ht a ha

/-- The images of a list by `f` and `f'` are related by `R` when each element's are. -/
private theorem rel₂_map_map {α β γ : Type} {R : β → γ → Prop} {f : α → β} {f' : α → γ} :
    ∀ {l : List α}, (∀ a ∈ l, R (f a) (f' a)) → List.Rel₂ R (l.map f) (l.map f')
  | [], _ => .nil
  | a :: _, h => .cons (h a (.head _)) (rel₂_map_map fun b hb => h b (.tail _ hb))

/-- The lookup of a label in lists of blocks related position by position, with the same labels,
finds related blocks. -/
private theorem lookup_rel {β β' : Type} {P : β → β' → Prop} :
    ∀ {l : List (Label × β)} {l' : List (Label × β')},
      List.Rel₂ (fun a b => b.1 = a.1 ∧ P a.2 b.2) l l' →
      ∀ {t b}, l.lookup t = some b → ∃ b', l'.lookup t = some b' ∧ P b b'
  | [], [], .nil, _, _, h => nomatch h
  | (k, x) :: _, (k', y) :: _, .cons ⟨hk, hp⟩ ht, t, b, h => by
    obtain rfl : k' = k := hk
    by_cases htk : t = k'
    · subst htk
      simp only [List.lookup, beq_self_eq_true] at h ⊢
      exact ⟨y, rfl, Option.some.inj h ▸ hp⟩
    · simp only [List.lookup, beq_false_of_ne htk] at h ⊢
      exact lookup_rel ht h

/-! ## Agreeing commands and transfers -/

section Agree

variable {Γ Γ' : UnorderedProgram}

/-- Agreeing commands have the same metadata. -/
private theorem cmdAgrees_md {c c' : IRCmd} (h : cmdAgrees Γ Γ' c c' = true) :
    Sem.IRCmd.md c' = Sem.IRCmd.md c := by
  simp only [cmdAgrees, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

/-- A base command that writes only variables writes no other location. -/
private theorem noLocWrite_of {b : Cmd CortexExpression} (h : varWrite b = true) :
    NoLocWrite b := by
  rintro l r md rfl hl
  simp only [varWrite] at h
  exact absurd hl (Option.isSome_iff_ne_none.1 h)

/-- A command that agrees with a base command is a base command of the same erasure, and both
write only variables. -/
private theorem cmdAgrees_cmd {b : Cmd CortexExpression} {c' : IRCmd}
    (h : cmdAgrees Γ Γ' (.cmd b) c' = true) :
    ∃ b', c' = .cmd b' ∧ eraseCmd Γ' b' = eraseCmd Γ b ∧ NoLocWrite b ∧ NoLocWrite b' := by
  cases c' <;> simp only [cmdAgrees, Bool.and_eq_true, decide_eq_true_eq, Bool.and_false,
    Bool.false_eq_true] at h
  exact ⟨_, rfl, h.2.1.1, noLocWrite_of h.2.1.2, noLocWrite_of h.2.2⟩

end Agree


/-! ## The rewritten context -/

section Ctx

variable {Γ : UnorderedProgram} {g : Expr → Expr}

/-- The rewritten context finds the rewritten procedure of each name. -/
private theorem findProcedure_m (n : ProcName) :
    (ctxMap g Γ).findProcedure? n = (Γ.findProcedure? n).map (exprProcMap g) := by
  simp only [UnorderedProgram.findProcedure?, List.find?_map]; rfl

/-- The erasure of types does not read procedures or state-reading functions. -/
private theorem eraseMono_m : eraseMono (ctxMap g Γ) = eraseMono Γ := eraseMono_congr rfl rfl

/-- Subtyping does not read procedures or state-reading functions. -/
private theorem isSubtypeTy_m : (ctxMap g Γ).isSubtypeTy = Γ.isSubtypeTy := by
  funext a b; exact isSubtypeTy_congr (p := ctxMap g Γ) (q := Γ) rfl rfl rfl rfl a b

/-- The handler of an exception does not read procedures or state-reading functions. -/
private theorem handlerFor_m : IBlock.handlerFor? (ctxMap g Γ) = IBlock.handlerFor? Γ := by
  funext b t; simp only [IBlock.handlerFor?, Handler.catches, isSubtypeTy_m]

/-- A type test does not read procedures or state-reading functions. -/
private theorem typeTest_m : TypeTest (ctxMap g Γ) = TypeTest Γ := by
  funext f v t b; simp only [TypeTest, isSubtypeTy_m]; rfl

/-- Dispatch does not read procedures beyond their names. -/
private theorem dispatch_m : (ctxMap g Γ).dispatch = Γ.dispatch := by
  have hiso : ∀ n, ((ctxMap g Γ).findProcedure? n).isSome = (Γ.findProcedure? n).isSome :=
    fun n => by rw [findProcedure_m, Option.isSome_map]
  have hsub : (ctxMap g Γ).isSubtype = Γ.isSubtype := isSubtype_congr (p := ctxMap g Γ) (q := Γ) rfl
  have hanc : (ctxMap g Γ).ancestors = Γ.ancestors := by
    have hgo : ∀ k fr sn, UnorderedProgram.ancestors.go (ctxMap g Γ) k fr sn =
        UnorderedProgram.ancestors.go Γ k fr sn := by
      intro k
      induction k with
      | zero => intro fr sn; rfl
      | succ k ih =>
        intro fr sn; cases fr <;> simp only [UnorderedProgram.ancestors.go, ih] <;> rfl
    funext n; simp only [UnorderedProgram.ancestors, hgo]; rfl
  funext o m t
  simp only [UnorderedProgram.dispatch, UnorderedProgram.dispatchTargets,
    UnorderedProgram.overriders, hiso, isSubtypeTy_m, hanc, hsub]

/-- A rewritten procedure is abstract when the procedure is. -/
private theorem isAbstract_m (p : Procedure) : (exprProcMap g p).isAbstract = p.isAbstract := by
  cases hb : p.body <;> simp only [exprProcMap, Procedure.isAbstract, hb, Option.map] <;>
    rfl

/-- A rewritten procedure has the globals a call passes when it agrees. -/
private theorem callFrame_m {p : Procedure} {args args' : List Expr} {lhs} {f σ σ₀}
    (hcg : callGlobals (ctxMap g Γ) (exprProcMap g p) = callGlobals Γ p)
    (ha : args'.map (eraseExpr (ctxMap g Γ)) = args.map (eraseExpr Γ))
    (h : CallFrame Γ f σ p args lhs σ₀) :
    CallFrame (ctxMap g Γ) f σ (exprProcMap g p) args' lhs σ₀ := by
  simp only [CallFrame, hcg, ha]; exact h

/-- The globals copied back after a call of an agreeing procedure are those of the procedure. -/
private theorem globalsBack_m {p : Procedure} {f σ σE σ'}
    (hcg : callGlobals (ctxMap g Γ) (exprProcMap g p) = callGlobals Γ p)
    (h : GlobalsBack Γ f p σ σE σ') : GlobalsBack (ctxMap g Γ) f (exprProcMap g p) σ σE σ' := by
  simp only [GlobalsBack, hcg]; exact h

end Ctx

/-! ## Events -/

section Events

variable {Γ : UnorderedProgram} {g : Expr → Expr}

/-- Evaluation of expressions that erase alike agrees. -/
private theorem ceval_of {Γ' : UnorderedProgram} {e e' : Expr}
    (h : eraseExpr Γ' e' = eraseExpr Γ e) (f : Fac) (σ : Store) :
    ceval Γ' f σ e' = ceval Γ f σ e := by
  simp only [ceval, h]

/-- The events of checks that erase alike agree. -/
private theorem checkEvents_of {Γ' : UnorderedProgram} {cs cs' : List (Cmd CortexExpression)}
    (h : cs'.map (eraseCmd Γ') = cs.map (eraseCmd Γ)) (f : Fac) (σ : Store) :
    checkEvents Γ' cs' f σ = checkEvents Γ cs f σ := by
  have he : ∀ (Δ : UnorderedProgram) (l : List (Cmd CortexExpression)), checkEvents Δ l f σ =
      (l.map (eraseCmd Δ)).flatMap fun c => Cmd.emittedEvents (P := Core.Expression) c f σ :=
    fun _ _ => by rw [List.flatMap_map]; rfl
  rw [he, he, h]

/-- The events of checks that erase alike, each in the store it reads, agree. -/
private theorem stateCheckEvents_of {Γ' : UnorderedProgram} {cs cs' : List (Cmd CortexExpression)}
    (h : cs'.map (eraseCmd Γ') = cs.map (eraseCmd Γ)) (s : CState) :
    stateCheckEvents Γ' cs' s = stateCheckEvents Γ cs s := by
  have he : ∀ (Δ : UnorderedProgram) (l : List (Cmd CortexExpression)), stateCheckEvents Δ l s =
      (l.map (eraseCmd Δ)).flatMap fun c => Cmd.emittedEvents (P := Core.Expression) c
        s.env.factory (if c.readsHeap then s.checkStore (heapStore s.env.store s.heap)
          else s.env.store) :=
    fun _ _ => by
      rw [List.flatMap_map]
      simp only [stateCheckEvents, checkEvents, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
  rw [he, he, h]

/-- The precondition events of a call of a rewritten procedure whose conditions erase alike are
those of the procedure. -/
private theorem requiresEvents_m {p : Procedure}
    (hr : ∀ pre ∈ p.requires, eraseExpr (ctxMap g Γ) (g pre.cond) = eraseExpr Γ pre.cond)
    (md : MD) (f : Fac) (σ : Store) :
    requiresEvents (ctxMap g Γ) (exprProcMap g p) md f σ = requiresEvents Γ p md f σ := by
  simp only [requiresEvents, exprProcMap, List.map_map]
  exact List.map_congr_left fun pre hp => by simp only [Function.comp, hr pre hp]; rfl

/-- The events of rewritten postconditions whose conditions erase alike are those of the
postconditions. -/
private theorem postEventsAt_m {mk : EventArg Core.Expression → Event Core.Expression}
    {L : List Postcondition} {gE : Expr → Expr}
    (hr : ∀ post ∈ L, eraseExpr (ctxMap g Γ) (gE post.cond) = eraseExpr Γ post.cond)
    (f : Fac) (σ : Store) :
    postEventsAt mk (ctxMap g Γ) f σ (L.map fun post => { post with cond := gE post.cond }) =
      postEventsAt mk Γ f σ L := by
  simp only [postEventsAt, List.map_map]
  exact List.map_congr_left fun post hp => by simp only [Function.comp, hr post hp]

/-- The postcondition events of a normal return with rewritten postconditions whose conditions
erase alike are those of the postconditions. -/
private theorem ensuresEvents_m {L : List Postcondition} {gE : Expr → Expr}
    (hr : ∀ post ∈ L, eraseExpr (ctxMap g Γ) (gE post.cond) = eraseExpr Γ post.cond)
    (ins outs : List Core.Expression.Ident) (σ₀ : Store) (s : CState) :
    ensuresEvents (ctxMap g Γ) (L.map fun post => { post with cond := gE post.cond }) ins outs σ₀
      s = ensuresEvents Γ L ins outs σ₀ s := by
  unfold ensuresEvents
  rw [List.filter_map]
  exact postEventsAt_m (fun post hp => hr post (List.mem_filter.1 hp).1) _ _

/-- The assumed postconditions of a call of a rewritten procedure whose conditions erase alike are
those of the procedure. -/
private theorem assumeEnsuresEvents_m {p : Procedure}
    (hr : ∀ post ∈ p.ensures, eraseExpr (ctxMap g Γ) (g post.cond) = eraseExpr Γ post.cond)
    (f : Fac) (σ₀ : Store) (h₀ : SemValue) (σ₁ : Store) :
    assumeEnsuresEvents (ctxMap g Γ) (exprProcMap g p) f σ₀ h₀ σ₁ =
      assumeEnsuresEvents Γ p f σ₀ h₀ σ₁ := by
  unfold assumeEnsuresEvents
  exact postEventsAt_m hr _ _

end Events

/-! ## Inversions -/

section Inv

variable {Γ Γ' : UnorderedProgram}

/-- A command that agrees with a type test is the type test of an object that erases alike. -/
private theorem cmdAgrees_instanceOf {x : Core.Expression.Ident} {o : Expr} {t : LTy} {md : MD}
    {c' : IRCmd} (h : cmdAgrees Γ Γ' (.instanceOf x o t md) c' = true) :
    ∃ o', c' = .instanceOf x o' t md ∧ eraseExpr Γ' o' = eraseExpr Γ o := by
  have hm := cmdAgrees_md h
  cases c' <;> simp only [cmdAgrees, sameErase, Bool.and_eq_true, decide_eq_true_eq,
    Bool.and_false, Bool.false_eq_true, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  obtain ⟨-, ⟨rfl, rfl⟩, he⟩ := h
  exact ⟨_, by simp only [Sem.IRCmd.md] at hm; rw [hm], he⟩

/-- A command that agrees with a call is a call of the same procedure into the same targets with
arguments that erase alike. -/
private theorem cmdAgrees_call {lhs : List Core.Expression.Ident} {q : ProcName} {args : List Expr}
    {md : MD} {c' : IRCmd} (h : cmdAgrees Γ Γ' (.call lhs q args md) c' = true) :
    ∃ args', c' = .call lhs q args' md ∧ args'.map (eraseExpr Γ') = args.map (eraseExpr Γ) := by
  have hm := cmdAgrees_md h
  cases c' <;> simp only [cmdAgrees, sameErase, Bool.and_eq_true, decide_eq_true_eq,
    Bool.and_false, Bool.false_eq_true] at h
  obtain ⟨-, ⟨rfl, rfl⟩, he⟩ := h
  exact ⟨_, by simp only [Sem.IRCmd.md] at hm; rw [hm], he⟩

/-- A command that agrees with a virtual call is a virtual call of the same method into the same
targets with arguments, and checks of the arguments, that erase alike. -/
private theorem cmdAgrees_virtualCall {lhs : List Core.Expression.Ident} {o : TypeName}
    {m : String} {args : List Expr} {md : MD} {c' : IRCmd}
    (h : cmdAgrees Γ Γ' (.virtualCall lhs o m args md) c' = true) :
    ∃ args', c' = .virtualCall lhs o m args' md ∧
      args'.map (eraseExpr Γ') = args.map (eraseExpr Γ) ∧
      (callPreChecks Γ' (implName o m) args' md).map (eraseCmd Γ') =
        (callPreChecks Γ (implName o m) args md).map (eraseCmd Γ) := by
  have hm := cmdAgrees_md h
  cases c' <;> simp only [cmdAgrees, sameErase, Bool.and_eq_true, decide_eq_true_eq,
    Bool.and_false, Bool.false_eq_true] at h
  simp only [Sem.IRCmd.md] at hm
  subst hm
  obtain ⟨-, ⟨⟨⟨rfl, rfl⟩, rfl⟩, he⟩, hc⟩ := h
  exact ⟨_, rfl, he, hc⟩

/-- A command that agrees with a throw is a throw of a value that erases alike. -/
private theorem cmdAgrees_throw {e : Expr} {md : MD} {c' : IRCmd}
    (h : cmdAgrees Γ Γ' (.throw e md) c' = true) :
    ∃ e', c' = .throw e' md ∧ eraseExpr Γ' e' = eraseExpr Γ e := by
  have hm := cmdAgrees_md h
  cases c' <;> simp only [cmdAgrees, sameErase, Bool.and_eq_true, decide_eq_true_eq,
    Bool.and_false, Bool.false_eq_true, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  exact ⟨_, by simp only [Sem.IRCmd.md] at hm; rw [hm], h.2⟩

/-- A command that agrees with a snapshot is the snapshot of the same label. -/
private theorem cmdAgrees_snapshot {l : String} {md : MD} {c' : IRCmd}
    (h : cmdAgrees Γ Γ' (.snapshot l md) c' = true) : c' = .snapshot l md := by
  have hm := cmdAgrees_md h
  cases c' <;> simp only [cmdAgrees, Bool.and_eq_true, decide_eq_true_eq, Bool.and_false,
    Bool.false_eq_true] at h
  simp only [Sem.IRCmd.md] at hm
  rw [h.2, hm]

/-- A transfer that agrees with a jump jumps to the same labels on a guard that erases alike. -/
private theorem transferAgrees_goto {c : ExprOrNondet CortexExpression} {lt lf : Label}
    {md : MetaData CortexExpression} {tr' : TransferCmd Label CortexExpression}
    (h : transferAgrees Γ Γ' (.goto c lt lf md) tr' = true) :
    ∃ c' md', tr' = .goto c' lt lf md' ∧ eraseRhs Γ' c' = eraseRhs Γ c := by
  cases tr' <;> simp only [transferAgrees, Bool.and_eq_true, decide_eq_true_eq,
    Bool.false_eq_true] at h
  all_goals obtain ⟨⟨rfl, rfl⟩, he⟩ := h
  all_goals exact ⟨_, _, rfl, he⟩

/-- A transfer that agrees with `finish` is a `finish`. -/
private theorem transferAgrees_finish {md : MetaData CortexExpression}
    {tr' : TransferCmd Label CortexExpression}
    (h : transferAgrees Γ Γ' (.finish md) tr' = true) : ∃ md', tr' = .finish md' := by
  cases tr' <;> simp only [transferAgrees, Bool.false_eq_true] at h
  exact ⟨_, rfl⟩

/-- A guard that erases as a deterministic guard is a deterministic guard. -/
private theorem eraseRhs_det {c' : ExprOrNondet CortexExpression} {e : Expr}
    (h : eraseRhs Γ' c' = eraseRhs Γ (.det e)) :
    ∃ e', c' = .det e' ∧ eraseExpr Γ' e' = eraseExpr Γ e := by
  cases c' <;> simp only [eraseRhs, ExprOrNondet.det.injEq, reduceCtorEq] at h
  exact ⟨_, rfl, h⟩

/-- A guard that erases as a nondeterministic guard is a nondeterministic guard. -/
private theorem eraseRhs_nondet {c' : ExprOrNondet CortexExpression}
    (h : eraseRhs Γ' c' = eraseRhs Γ .nondet) : c' = .nondet := by
  cases c' <;> simp only [eraseRhs, reduceCtorEq] at h
  rfl

end Inv

/-! ## Facts of the check -/

section Facts

variable {Γ : UnorderedProgram} {g : Expr → Expr}

/-- The constraint of a type that no constrained type has is absent. -/
private theorem pred_none' {cs : List ConstrainedDecl} {t : String} (ht : ∀ k ∈ cs, k.name ≠ t)
    (e : Expr) (co : Bool) : pred cs t e co = none := by
  have hf : cs.find? (·.name == t) = none := by
    rw [List.find?_eq_none]; intro k hk; simpa using ht k hk
  simp [pred, atomsFuel, hf, conjoin]

/-- Each procedure agrees with its rewrite when the contexts agree. -/
private theorem ctxAgrees_proc (hA : ctxAgrees Γ (ctxMap g Γ) = true) {p : Procedure}
    (hp : p ∈ Γ.procedures) : procAgrees Γ (ctxMap g Γ) p (exprProcMap g p) = true := by
  simp only [ctxAgrees, Bool.and_eq_true] at hA
  exact rel₂_map_right (listAgrees_rel₂ hA.1.1.1) p hp

/-- The rewritten context has the array types of the context when they agree. -/
private theorem ctxAgrees_arrayTys (hA : ctxAgrees Γ (ctxMap g Γ) = true) :
    arrayTys (ctxMap g Γ) = arrayTys Γ := by
  simp only [ctxAgrees, Bool.and_eq_true, decide_eq_true_eq] at hA
  exact hA.1.1.2

/-- The erased types of the fields do not read procedures or state-reading functions. -/
private theorem fieldMonoTy_m : fieldMonoTy (ctxMap g Γ) = fieldMonoTy Γ := by
  funext d; simp only [fieldMonoTy, eraseMono_m]

/-- The erased element types of the rewritten context are those of the context when they
agree. -/
private theorem elemTys_m (hA : ctxAgrees Γ (ctxMap g Γ) = true) :
    elemTys (ctxMap g Γ) = elemTys Γ := by
  simp only [elemTys, ctxAgrees_arrayTys hA, eraseMono_m]

/-- A heap is closed in the rewritten context when it is in the context and they agree. -/
private theorem heapClosed_m (hA : ctxAgrees Γ (ctxMap g Γ) = true) :
    HeapClosed (ctxMap g Γ) = HeapClosed Γ := by
  funext f h; simp only [HeapClosed, fieldMonoTy_m, elemTys_m hA]; rfl

/-- The checked constraints of the rewritten context are those of the context when they
agree. -/
private theorem checkedConstraint_m (hA : ctxAgrees Γ (ctxMap g Γ) = true) :
    CheckedConstraint (ctxMap g Γ) = CheckedConstraint Γ := by
  funext f t w
  simp only [ctxAgrees, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hA
  have hrt : readTy (ctxMap g Γ) (mangle t) = readTy Γ (mangle t) := by
    by_cases hk : ∃ k ∈ Γ.constrained, k.name = mangle t
    · obtain ⟨k, hk, hkt⟩ := hk
      rw [← hkt]
      exact (hA.2 k hk).1
    · have hn : ∀ k ∈ Γ.constrained, k.name ≠ mangle t := fun k hk' h => hk ⟨k, hk', h⟩
      rw [readTy_none (Γ := ctxMap g Γ) hn, readTy_none hn]
  have hpe : ∀ u, readTy Γ (mangle t) = some u →
      (pred Γ.constrained u (mkFvar "$w") (checkedOnly := true)).map (eraseExpr (ctxMap g Γ)) =
      (pred Γ.constrained u (mkFvar "$w") (checkedOnly := true)).map (eraseExpr Γ) := by
    intro u hu
    obtain ⟨k, hk, rfl⟩ := readTy_mem hu
    exact (hA.2 k hk).2
  simp only [CheckedConstraint, hrt]
  apply propext
  constructor
  · intro h u p hu hp hfree
    have he := hpe u hu
    rw [hp] at he
    simp only [Option.map_some, Option.some.injEq] at he
    rw [← he] at hfree ⊢
    exact h u p hu hp hfree
  · intro h u p hu hp hfree
    have he := hpe u hu
    rw [hp] at he
    simp only [Option.map_some, Option.some.injEq] at he
    rw [he] at hfree ⊢
    exact h u p hu hp hfree

/-- The heap that a callee without a body returns is the same in the rewritten context when the
contexts agree. -/
private theorem cortexGrows_m (hA : ctxAgrees Γ (ctxMap g Γ) = true) :
    CortexGrows (ctxMap g Γ) = CortexGrows Γ := by
  have hoc : ObjConstrained (ctxMap g Γ) = ObjConstrained Γ := by
    funext f h o
    simp only [ObjConstrained, fieldMonoTy_m, isSubtypeTy_m, checkedConstraint_m hA]; rfl
  funext f h h'
  simp only [CortexGrows, heapClosed_m hA, HeapConstrained, hoc]; rfl

/-- What a call of a procedure that agrees with its rewrite reads: the globals it passes, the
erasures of its contract and of the checks of its inputs, and the agreement of its body, entered
with the heap variable among the globals passed. -/
private theorem procAgrees_facts {p : Procedure}
    (h : procAgrees Γ (ctxMap g Γ) p (exprProcMap g p) = true) :
    callGlobals (ctxMap g Γ) (exprProcMap g p) = callGlobals Γ p ∧
    (∀ pre ∈ p.requires, eraseExpr (ctxMap g Γ) (g pre.cond) = eraseExpr Γ pre.cond) ∧
    (∀ post ∈ p.ensures, eraseExpr (ctxMap g Γ) (g post.cond) = eraseExpr Γ post.cond) ∧
    (entryChecks (ctxMap g Γ) (exprProcMap g p)).map (eraseCmd (ctxMap g Γ)) =
      (entryChecks Γ p).map (eraseCmd Γ) ∧
    ∀ b, p.body = some b →
      frAgrees Γ (ctxMap g Γ) (procFrame Γ p b)
        (procFrame (ctxMap g Γ) (exprProcMap g p) (mapBody (fun c => [mapCmdExprs g id c]) g b))
        = true ∧ heapIdent ∈ callGlobals Γ p := by
  simp only [procAgrees, sameErase, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hcg, hr⟩, he⟩, hc⟩, hb⟩ := h
  simp only [exprProcMap, List.map_map] at hr he
  refine ⟨hcg, fun pre hp => List.map_inj_left.1 hr pre hp,
    fun post hp => List.map_inj_left.1 he post hp, hc, fun b hpb => ?_⟩
  have hb' : (exprProcMap g p).body = some (mapBody (fun c => [mapCmdExprs g id c]) g b) := by
    simp only [exprProcMap, hpb, Option.map_some]
  rw [hpb, hb'] at hb
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using hb

end Facts

/-! ## Frames -/

/-- The CFG of a frame whose body is rewritten by `g`, with the same `throws` clause and blocks
that agree (`frAgrees`), runs as the CFG of the frame. -/
private theorem gRel_frCfg {Γ Γ' : UnorderedProgram} {g : Expr → Expr} {fr fr' : Fr}
    (hb : fr'.body = mapBody (fun c => [mapCmdExprs g id c]) g fr.body)
    (ht : fr'.throws = fr.throws) (h : frAgrees Γ Γ' fr fr' = true) :
    GRel Γ Γ' (fr.cfg Γ) (fr'.cfg Γ') := by
  have hl := listAgrees_rel₂ h
  rw [hb] at hl
  have hp := rel₂_map_right hl
  refine ⟨by simp only [Fr.cfg, hb]; rfl, ?_⟩
  simp only [Fr.cfg, hb, mapBody, List.map_map]
  refine rel₂_map_map fun lb hlb => ?_
  obtain ⟨t, blk⟩ := lb
  have hpl := hp _ hlb
  simp only [Bool.and_eq_true] at hpl
  exact ⟨rfl, listAgrees_rel₂ hpl.1, hpl.2, rfl, ht⟩

/-! ## Configurations -/

section Cfg

variable {Γ Γ' : UnorderedProgram}

/-- A configuration related to one inside a block is inside the related block, at the same label
and state. -/
private theorem cRel_inBlock {g : CFG Label IBlock} {t : Label} {cs : List IRCmd}
    {tr : TransferCmd Label CortexExpression} {s : CState} {c' : CConfig}
    (h : CRel Γ Γ' (.inBlock g t cs tr s) c') :
    ∃ g' cs' tr', c' = .inBlock g' t cs' tr' s ∧ GRel Γ Γ' g g' ∧
      List.Rel₂ (fun c c' => cmdAgrees Γ Γ' c c' = true) cs cs' ∧
      transferAgrees Γ Γ' tr tr' = true ∧ HeapBound s := by
  cases c' <;> simp only [CRel] at h
  obtain ⟨hg, rfl, hcs, htr, rfl, hb⟩ := h
  exact ⟨_, _, _, rfl, hg, hcs, htr, hb⟩

/-- A configuration related to one before a block is before the same block of the related CFG, in
the same state. -/
private theorem cRel_atBlock {g : CFG Label IBlock} {t : Label} {s : CState} {c' : CConfig}
    (h : CRel Γ Γ' (.atBlock g t s) c') :
    ∃ g', c' = .atBlock g' t s ∧ GRel Γ Γ' g g' ∧ HeapBound s := by
  cases c' <;> simp only [CRel] at h
  obtain ⟨hg, rfl, rfl, hb⟩ := h
  exact ⟨_, rfl, hg, hb⟩

/-- A configuration related to a normal return is the same return. -/
private theorem cRel_returned {s : CState} {c' : CConfig} (h : CRel Γ Γ' (.returned s) c') :
    c' = .returned s := by
  cases c' <;> simp only [CRel] at h
  rw [h]

/-- A configuration related to an exception is the same exception. -/
private theorem cRel_raised {s : CState} {v : SemValue} {c' : CConfig}
    (h : CRel Γ Γ' (.raised s v) c') : c' = .raised s v := by
  cases c' <;> simp only [CRel] at h
  rw [h.1, h.2]

/-- Configurations before the same block of related CFGs are related. -/
private theorem cRel_at {g g' : CFG Label IBlock} {t : Label} {s : CState} (hg : GRel Γ Γ' g g')
    (hb : HeapBound s) : CRel Γ Γ' (.atBlock g t s) (.atBlock g' t s) := by
  unfold CRel; exact ⟨hg, rfl, rfl, hb⟩

/-- Configurations inside the same block of related CFGs, with agreeing commands and transfers,
are related. -/
private theorem cRel_in {g g' : CFG Label IBlock} {t : Label} {cs cs' : List IRCmd}
    {tr tr' : TransferCmd Label CortexExpression} {s : CState} (hg : GRel Γ Γ' g g')
    (hcs : List.Rel₂ (fun c c' => cmdAgrees Γ Γ' c c' = true) cs cs')
    (htr : transferAgrees Γ Γ' tr tr' = true) (hb : HeapBound s) :
    CRel Γ Γ' (.inBlock g t cs tr s) (.inBlock g' t cs' tr' s) := by
  unfold CRel; exact ⟨hg, rfl, hcs, htr, rfl, hb⟩

/-- A normal return is related to itself. -/
private theorem cRel_ret (s : CState) : CRel Γ Γ' (.returned s) (.returned s) := by
  simp only [CRel]

/-- An exception is related to itself. -/
private theorem cRel_exn (s : CState) (v : SemValue) : CRel Γ Γ' (.raised s v) (.raised s v) := by
  unfold CRel; exact ⟨rfl, rfl⟩

end Cfg

/-! ## Stores that bind the heap variable -/

/-- The callee's entry store binds the globals a call passes. -/
private theorem callFrame_bound {Γ : UnorderedProgram} {f : Fac} {σ σ₀ : Store} {p : Procedure}
    {args : List Expr} {lhs : List Core.Expression.Ident} {x : Core.Expression.Ident}
    (hx : x ∈ callGlobals Γ p) (h : CallFrame Γ f σ p args lhs σ₀) : (σ₀ x).isSome = true := by
  obtain ⟨_, _, _, σG, σI, -, hG, -, hI, -, h0⟩ := h
  have h1 := (initStates_bound hG x hx).1
  have h2 : (σI x).isSome = true := by rw [initStates_keepBound hI h1]; exact h1
  rw [initStates_keepBound h0 h2]; exact h2

/-- The globals copied back keep the names the caller's store binds. -/
private theorem globalsBack_isSome {Γ : UnorderedProgram} {f : Fac} {p : Procedure}
    {σ σE σ' : Store} {y : Core.Expression.Ident} (h : GlobalsBack Γ f p σ σE σ')
    (hy : (σ y).isSome = true) : (σ' y).isSome = true := by
  obtain ⟨_, -, hu⟩ := h
  exact updateStates_isSome hu hy

/-- An update keeps the names the store binds. -/
private theorem update_isSome {σ : Store} {x y : Core.Expression.Ident} {v : SemValue}
    (hy : (σ y).isSome = true) : ((σ.update x v) y).isSome = true := by
  simp only [SemanticStore.update]
  split
  · rfl
  · exact hy

/-- A procedure that is not abstract has a body. -/
private theorem body_of_notAbstract {p : Procedure} (h : p.isAbstract = false) :
    ∃ b, p.body = some b := by
  cases hb : p.body with
  | none => simp [Procedure.isAbstract, hb] at h
  | some b => exact ⟨b, rfl⟩

/-! ## Uncaught exceptions and handlers -/

section Exn

variable {Γ : UnorderedProgram} {g : Expr → Expr}

/-- The events of an exception that escapes are the same for agreeing commands. -/
private theorem uncaughtEvents_m {c c' : IRCmd} (h : cmdAgrees Γ (ctxMap g Γ) c c' = true)
    (f : Fac) (σ : Store) :
    uncaughtEvents (ctxMap g Γ) f σ c' = uncaughtEvents Γ f σ c := by
  have hcs : ∀ q, raiseSummary.callSummary (ctxMap g Γ) q = raiseSummary.callSummary Γ q :=
    fun q => by
      simp only [raiseSummary.callSummary, findProcedure_m]
      cases Γ.findProcedure? q <;> rfl
  have hr : raiseSummary (ctxMap g Γ) c' = raiseSummary Γ c := by
    cases c <;> cases c' <;> simp_all [cmdAgrees, raiseSummary]
  simp only [uncaughtEvents, hr, cmdAgrees_md h]

/-- The handler of an exception in a block related to another is the handler in the other. -/
private theorem handlerFor_rel {b b' : IBlock} (h : BRel Γ (ctxMap g Γ) b b') :
    IBlock.handlerFor? (ctxMap g Γ) b' = IBlock.handlerFor? Γ b := by
  funext ty; simp only [IBlock.handlerFor?, Handler.catches, isSubtypeTy_m, h.2.2.1]

end Exn

/-! ## The simulation -/

public section

/-- **Runs of a context are runs of its rewrite.** When the commands, guards and contracts that
the relation runs erase alike in the context `Γ` and in its rewrite `ctxMap g Γ` (`ctxAgrees`),
every run of `Γ` from a configuration related to one of the rewrite (`CRel`), which binds the heap
variable, is a run of the rewrite with the same events, to a related configuration. By mutual
induction over commands, calls and bodies. -/
theorem runs_ctxMap {Γ : UnorderedProgram} {g : Expr → Expr}
    (hA : ctxAgrees Γ (ctxMap g Γ) = true) {c c₁ : CConfig} {evs : Trace Core.Expression}
    (h : ReflTransTrace (StepCortex Γ (EvalIRCmd Γ)) c evs c₁) {c' : CConfig}
    (hc : CRel Γ (ctxMap g Γ) c c') :
    ∃ c₁', ReflTransTrace (StepCortex (ctxMap g Γ) (EvalIRCmd (ctxMap g Γ))) c' evs c₁' ∧
      CRel Γ (ctxMap g Γ) c₁ c₁' := by
  refine (EvalIRCmd.rec_1
    (motive_1 := fun s c s' evs _ => HeapBound s → ∀ c', cmdAgrees Γ (ctxMap g Γ) c c' = true →
      EvalIRCmd (ctxMap g Γ) s c' s' evs ∧ HeapBound s')
    (motive_2 := fun s lhs n args md s' evs _ => HeapBound s → ∀ args',
      args'.map (eraseExpr (ctxMap g Γ)) = args.map (eraseExpr Γ) →
      CallProc (ctxMap g Γ) s lhs n args' md s' evs ∧ HeapBound s')
    (motive_3 := fun p s₀ evs r _ => procAgrees Γ (ctxMap g Γ) p (exprProcMap g p) = true →
      HeapBound s₀ → RunBody (ctxMap g Γ) (exprProcMap g p) s₀ evs r)
    (motive_4 := fun c evs c₁ _ => ∀ c', CRel Γ (ctxMap g Γ) c c' → ∃ c₁',
      ReflTransTrace (StepCortex (ctxMap g Γ) (EvalIRCmd (ctxMap g Γ))) c' evs c₁' ∧
        CRel Γ (ctxMap g Γ) c₁ c₁')
    (motive_5 := fun c evs c₁ _ => ∀ c', CRel Γ (ctxMap g Γ) c c' → ∃ c₁',
      StepCortex (ctxMap g Γ) (EvalIRCmd (ctxMap g Γ)) c' evs c₁' ∧ CRel Γ (ctxMap g Γ) c₁ c₁')
    (motive_6 := fun c evs c₁ _ => ∀ c', CRel Γ (ctxMap g Γ) c c' → ∃ c₁',
      StepCortex (ctxMap g Γ) (EvalIRCmd (ctxMap g Γ)) c' evs c₁' ∧ CRel Γ (ctxMap g Γ) c₁ c₁')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ h) c' hc
  · intro s c s' evs hev hw hr _ _ hb c' hc
    obtain ⟨b', rfl, he, -, hn'⟩ := cmdAgrees_cmd hc
    refine ⟨.baseState (by rw [he]; exact hev) hw (by rw [he]; exact hr) hn'
      (.inr (Option.isSome_iff_ne_none.1 hb)), ?_⟩
    obtain ⟨σ', hσ, rfl⟩ := evalCState_iff.1 hev
    exact evalCmdE_preserves_isSome hσ hb
  · intro s c σ evs hr hev hb c' hc
    obtain ⟨b', rfl, he, -, -⟩ := cmdAgrees_cmd hc
    exact ⟨.check (by rw [he]; exact hr) (by rw [he]; exact hev), hb⟩
  · intro s c σ' evs _ hn _ _ _ _ hb
    exact absurd hn (Option.isSome_iff_ne_none.1 hb)
  · intro s loc rhs md s' hn _ _ c' hc
    obtain ⟨-, -, -, hnl, -⟩ := cmdAgrees_cmd hc
    exact (hnl _ _ _ rfl hn).elim
  · intros; rename_i c' hc
    exact absurd hc (by cases c' <;> simp [cmdAgrees])
  · intro s x obj ty md v mty b σ' hm ho htt hv hu hb c' hc
    obtain ⟨o', rfl, he⟩ := cmdAgrees_instanceOf hc
    exact ⟨.instanceOf hm (by rw [ceval_of he]; exact ho) (by rw [typeTest_m]; exact htt) hv hu,
      UpdateState_preserves_isSome hu hb⟩
  · intros; rename_i c' hc
    exact absurd hc (by cases c' <;> simp [cmdAgrees])
  · intros; rename_i c' hc
    exact absurd hc (by cases c' <;> simp [cmdAgrees])
  · intros; rename_i c' hc
    exact absurd hc (by cases c' <;> simp [cmdAgrees])
  · intros; rename_i c' hc
    exact absurd hc (by cases c' <;> simp [cmdAgrees])
  · intros; rename_i c' hc
    exact absurd hc (by cases c' <;> simp [cmdAgrees])
  · intro s e md v ho hs hb c' hc
    obtain ⟨e', rfl, he⟩ := cmdAgrees_throw hc
    exact ⟨.throw (by rw [ceval_of he]; exact ho) hs, hb⟩
  · intro s l md hb c' hc
    rw [cmdAgrees_snapshot hc]
    exact ⟨.snapshot, hb⟩
  · intro s lhs n args md s' evs _ ih hb c' hc
    obtain ⟨args', rfl, he⟩ := cmdAgrees_call hc
    obtain ⟨h', hb'⟩ := ih hb args' he
    exact ⟨.call h', hb'⟩
  · intro s lhs owner meth r rs md v t s' evs ho hd _ ih hb c' hc
    obtain ⟨args', rfl, he, hpc⟩ := cmdAgrees_virtualCall hc
    obtain ⟨r', rs', rfl⟩ : ∃ r' rs', args' = r' :: rs' := by
      cases args' with
      | nil => simp at he
      | cons r' rs' => exact ⟨_, _, rfl⟩
    have hr : eraseExpr (ctxMap g Γ) r' = eraseExpr Γ r := (List.cons.inj he).1
    obtain ⟨h', hb'⟩ := ih hb _ he
    refine ⟨?_, hb'⟩
    rw [← stateCheckEvents_of hpc]
    exact .virtualCall (by rw [ceval_of hr]; exact ho) hd (by rw [dispatch_m]; exact h')
  · intro s lhs n args md p σ₀ evs sE outs σG σ' hfp habs hcf hs₀ hnu _ hnd hrd hgb hrel hup ih
      hb args' he
    have hpa := ctxAgrees_proc hA (List.mem_of_find?_eq_some hfp)
    obtain ⟨hcg, hreq, hens, hent, hbody⟩ := procAgrees_facts hpa
    obtain ⟨b, hpb⟩ := body_of_notAbstract habs
    refine ⟨?_, updateStates_isSome hup (globalsBack_isSome hgb hb)⟩
    rw [← requiresEvents_m hreq, ← checkEvents_of hent, ← ensuresEvents_m hens]
    exact .normal (by rw [findProcedure_m, hfp]; rfl) (by rw [isAbstract_m]; exact habs)
      (callFrame_m hcg he hcf) hs₀ (fun hn pre hpre hfree => by
        obtain ⟨pre₀, hp₀, rfl⟩ := List.mem_map.1 hpre
        rw [hreq pre₀ hp₀]; exact hnu hn pre₀ hp₀ hfree)
      (ih hpa (callFrame_bound (hbody b hpb).2 hcf)) hnd hrd (globalsBack_m hcg hgb) hrel hup
  · intro s lhs n args md p σ₀ evs sE v σG hfp habs hcf hs₀ hnu _ hnd hgb ih hb args' he
    have hpa := ctxAgrees_proc hA (List.mem_of_find?_eq_some hfp)
    obtain ⟨hcg, hreq, -, hent, hbody⟩ := procAgrees_facts hpa
    obtain ⟨b, hpb⟩ := body_of_notAbstract habs
    refine ⟨?_, globalsBack_isSome hgb hb⟩
    rw [← requiresEvents_m hreq, ← checkEvents_of hent]
    exact .raised (by rw [findProcedure_m, hfp]; rfl) (by rw [isAbstract_m]; exact habs)
      (callFrame_m hcg he hcf) hs₀ (fun hn pre hpre hfree => by
        obtain ⟨pre₀, hp₀, rfl⟩ := List.mem_map.1 hpre
        rw [hreq pre₀ hp₀]; exact hnu hn pre₀ hp₀ hfree)
      (ih hpa (callFrame_bound (hbody b hpb).2 hcf)) hnd (globalsBack_m hcg hgb)
  · intro s lhs n args md p σ₀ σ₁ outs σG σ' h' hfp habs hcf hs₀ hhav hh hgr hs₁ hnd hrd hgb hrel
      hup hb args' he
    have hpa := ctxAgrees_proc hA (List.mem_of_find?_eq_some hfp)
    obtain ⟨hcg, hreq, hens, hent, -⟩ := procAgrees_facts hpa
    refine ⟨?_, updateStates_isSome hup (globalsBack_isSome hgb hb)⟩
    rw [← requiresEvents_m hreq, ← checkEvents_of hent, ← assumeEnsuresEvents_m hens]
    exact .abstract (by rw [findProcedure_m, hfp]; rfl) (by rw [isAbstract_m]; exact habs)
      (callFrame_m hcg he hcf) hs₀ hhav hh (by rw [cortexGrows_m hA]; exact hgr) hs₁ hnd hrd
      (globalsBack_m hcg hgb) hrel hup
  · intro p b s₀ evs sE hpb _ ih hpa hb₀
    have hg := gRel_frCfg (fr := procFrame Γ p b) (fr' := procFrame (ctxMap g Γ) (exprProcMap g p)
      (mapBody (fun c => [mapCmdExprs g id c]) g b)) rfl rfl
      ((procAgrees_facts hpa).2.2.2.2 b hpb).1
    obtain ⟨c₁', hrun, hrel⟩ := ih _ (cRel_at (t := b.cfg.entry) hg hb₀)
    rw [cRel_returned hrel] at hrun
    exact .returned (by simp only [exprProcMap, hpb, Option.map_some]) hrun
  · intro p b s₀ evs sE v hpb _ ih hpa hb₀
    have hg := gRel_frCfg (fr := procFrame Γ p b) (fr' := procFrame (ctxMap g Γ) (exprProcMap g p)
      (mapBody (fun c => [mapCmdExprs g id c]) g b)) rfl rfl
      ((procAgrees_facts hpa).2.2.2.2 b hpb).1
    obtain ⟨c₁', hrun, hrel⟩ := ih _ (cRel_at (t := b.cfg.entry) hg hb₀)
    rw [cRel_raised hrel] at hrun
    exact .raised (by simp only [exprProcMap, hpb, Option.map_some]) hrun
  · exact fun c c' hc => ⟨c', .refl _, hc⟩
  · intro x e y r z _ _ ih ih' c' hc
    obtain ⟨y', h₁, hy⟩ := ih c' hc
    obtain ⟨z', h₂, hz⟩ := ih' y' hy
    exact ⟨z', .step _ _ _ _ _ h₁ h₂, hz⟩
  · exact fun _ ih => ih
  · intro cfg t c cs tr s s' v evs ty h blk _ hx hty hl hhf hst ih c' hc
    obtain ⟨g', cs'', tr', rfl, hg, hcs, htr, hb⟩ := cRel_inBlock hc
    cases hcs with
    | cons hc₀ hcs =>
      obtain ⟨blk', hl', hbr⟩ := lookup_rel hg.2 hl
      obtain ⟨h', hb'⟩ := ih hb _ hc₀
      exact ⟨_, .cmd_caught h' hx hty hl' (by rw [handlerFor_rel hbr]; exact hhf) hst,
        cRel_at hg (update_isSome hb')⟩
  · intro cfg t c cs tr s s' v evs ty th blk _ hx hty hl hhf hth ih c' hc
    obtain ⟨g', cs'', tr', rfl, hg, hcs, htr, hb⟩ := cRel_inBlock hc
    cases hcs with
    | cons hc₀ hcs =>
      obtain ⟨blk', hl', hbr⟩ := lookup_rel hg.2 hl
      obtain ⟨h', -⟩ := ih hb _ hc₀
      exact ⟨_, .cmd_uncaught_throws h' hx hty hl' (by rw [handlerFor_rel hbr]; exact hhf)
        (by rw [hbr.2.2.2]; exact hth), cRel_exn _ _⟩
  · intro cfg t c cs tr s s' v evs ty blk _ hx hty hl hhf hth ih c' hc
    obtain ⟨g', cs'', tr', rfl, hg, hcs, htr, hb⟩ := cRel_inBlock hc
    cases hcs with
    | cons hc₀ hcs =>
      obtain ⟨blk', hl', hbr⟩ := lookup_rel hg.2 hl
      obtain ⟨h', -⟩ := ih hb _ hc₀
      refine ⟨_, ?_, cRel_ret _⟩
      rw [← uncaughtEvents_m hc₀]
      exact .cmd_uncaught_nothrows h' hx hty hl' (by rw [handlerFor_rel hbr]; exact hhf)
        (by rw [hbr.2.2.2]; exact hth)
  · intro cfg t lhs args md cs tr s p a n x ty pre y w σ' hfp hin ha hn hpre hun hl hst hsafe hu
      c' hc
    obtain ⟨g', cs'', tr', rfl, hg, hcs, htr, hb⟩ := cRel_inBlock hc
    cases hcs with
    | cons hc₀ hcs =>
      obtain ⟨args', rfl, he⟩ := cmdAgrees_call hc₀
      subst ha
      obtain ⟨a', rfl⟩ : ∃ a', args' = [a'] := by
        cases args' with
        | nil => simp at he
        | cons a' t =>
          cases t with
          | nil => exact ⟨a', rfl⟩
          | cons => simp at he
      have hea : eraseExpr (ctxMap g Γ) a' = eraseExpr Γ a := (List.cons.inj he).1
      have hreq := (procAgrees_facts (ctxAgrees_proc hA (List.mem_of_find?_eq_some hfp))).2.1
      have hev : unwrapEvent (ctxMap g Γ) s.env.factory x n { pre with cond := g pre.cond } md =
          unwrapEvent Γ s.env.factory x n pre md := by
        simp only [unwrapEvent, hreq pre hpre]; rfl
      rw [← hev]
      exact ⟨_, .unwrapNull (p := exprProcMap g p) (by rw [findProcedure_m, hfp]; rfl) hin rfl
        (by rw [ceval_of hea]; exact hn)
        (List.mem_map_of_mem (f := fun pre : Precondition => { pre with cond := g pre.cond }) hpre)
        (by simp only [UnwrapFails, hreq pre hpre]; exact hun) hl hst hsafe hu,
        cRel_in hg hcs htr (UpdateState_preserves_isSome hu hb)⟩
  · intro cfg t f m b hl c' hc
    obtain ⟨g', rfl, hg, hb⟩ := cRel_atBlock hc
    obtain ⟨b', hl', hbr⟩ := lookup_rel hg.2 hl
    exact ⟨_, .base (.fetch hl'), cRel_in hg hbr.1 hbr.2.1 hb⟩
  · intro cfg t c cs tr f m m' evs _ ih c' hc
    obtain ⟨g', cs'', tr', rfl, hg, hcs, htr, hb⟩ := cRel_inBlock hc
    cases hcs with
    | cons hc₀ hcs =>
      obtain ⟨h', hb'⟩ := ih hb _ hc₀
      exact ⟨_, .base (.step_cmd h'), cRel_in hg hcs htr hb'⟩
  · intro cfg t c lt lf md f m hcond c' hc
    obtain ⟨g', cs'', tr', rfl, hg, hcs, htr, hb⟩ := cRel_inBlock hc
    cases hcs
    obtain ⟨c'', md', rfl, he⟩ := transferAgrees_goto htr
    obtain ⟨e', rfl, he'⟩ := eraseRhs_det he
    refine ⟨_, .base (.goto_true ?_), cRel_at hg hb⟩
    simp only [cortexGuard, CFGBranchCond, ceval_of he']
    exact hcond
  · intro cfg t c lt lf md f m hcond c' hc
    obtain ⟨g', cs'', tr', rfl, hg, hcs, htr, hb⟩ := cRel_inBlock hc
    cases hcs
    obtain ⟨c'', md', rfl, he⟩ := transferAgrees_goto htr
    obtain ⟨e', rfl, he'⟩ := eraseRhs_det he
    refine ⟨_, .base (.goto_false ?_), cRel_at hg hb⟩
    simp only [cortexGuard, CFGBranchCond, ceval_of he']
    exact hcond
  · intro cfg t lt lf md f m c' hc
    obtain ⟨g', cs'', tr', rfl, hg, hcs, htr, hb⟩ := cRel_inBlock hc
    cases hcs
    obtain ⟨c'', md', rfl, he⟩ := transferAgrees_goto htr
    rw [eraseRhs_nondet he]
    exact ⟨_, .base .nondet_true, cRel_at hg hb⟩
  · intro cfg t lt lf md f m c' hc
    obtain ⟨g', cs'', tr', rfl, hg, hcs, htr, hb⟩ := cRel_inBlock hc
    cases hcs
    obtain ⟨c'', md', rfl, he⟩ := transferAgrees_goto htr
    rw [eraseRhs_nondet he]
    exact ⟨_, .base .nondet_false, cRel_at hg hb⟩
  · intro cfg t md f m c' hc
    obtain ⟨g', cs'', tr', rfl, hg, hcs, htr, hb⟩ := cRel_inBlock hc
    cases hcs
    obtain ⟨md', rfl⟩ := transferAgrees_finish htr
    exact ⟨_, .base .finish, cRel_ret _⟩

/-- The handler table of a rewritten body is well formed in the rewritten context as that of the
body is in the context: the rewrite keeps the labels of the blocks and the handlers. -/
private theorem checkHandlers_m {Γ : UnorderedProgram} {g : Expr → Expr} (b : Body) :
    (mapBody (fun c => [mapCmdExprs g id c]) g b).checkHandlers (ctxMap g Γ) =
      b.checkHandlers Γ := by
  simp only [Body.checkHandlers, CFG.labels, mapBody, List.map_map]; rfl

/-- The erasure of types does not read procedures or state-reading functions. -/
private theorem eraseTy_m {Γ : UnorderedProgram} {g : Expr → Expr} :
    eraseTy (ctxMap g Γ) = eraseTy Γ := by
  funext t; cases t; simp only [eraseTy, eraseMono_m]

/-- **Runs of an entry are runs of its rewrite.** When the contexts agree (`ctxAgrees`), the frame
of the entry `e` agrees with its rewrite (`frameAgrees`) and each postcondition of `e` erases as
its rewrite by `gE`, every run of `e` from an environment whose store binds the heap variable is a
run of the rewrite `mapEntry g e gE` from that environment with the same events, and a run that
ends has one that ends in the same environment. -/
theorem runs_entry {Γ : UnorderedProgram} {g gE : Expr → Expr}
    {extra : List Core.Expression.Ident} (hA : ctxAgrees Γ (ctxMap g Γ) = true) {e : Entry}
    (hF : frameAgrees Γ (ctxMap g Γ) extra e.frame (mapEntry g e gE).frame = true)
    (hens : ∀ post ∈ e.ensures, eraseExpr (ctxMap g Γ) (gE post.cond) = eraseExpr Γ post.cond)
    {ρ₀ : Imperative.Env Core.Expression} (hh : (ρ₀.store heapIdent).isSome = true)
    {τ : Trace Core.Expression} {d : ProcConfig}
    (h : ReflTransTrace (StepProc Γ (EvalIRCmd Γ))
      (.running e.ensures e.frame.inputs e.frame.outputs ρ₀.store (e.frame.entryCfg Γ ρ₀)) τ d) :
    ∃ d', ReflTransTrace (StepProc (ctxMap g Γ) (EvalIRCmd (ctxMap g Γ)))
      (.running (mapEntry g e gE).ensures (mapEntry g e gE).frame.inputs
        (mapEntry g e gE).frame.outputs ρ₀.store
        ((mapEntry g e gE).frame.entryCfg (ctxMap g Γ) ρ₀)) τ d' ∧
      ∀ ρ, d = .done ρ → d' = .done ρ := by
  simp only [frameAgrees, Bool.and_eq_true] at hF
  obtain ⟨⟨⟨hfr, hck⟩, -⟩, -⟩ := hF
  have hc : CRel Γ (ctxMap g Γ) (e.frame.entryCfg Γ ρ₀)
      ((mapEntry g e gE).frame.entryCfg (ctxMap g Γ) ρ₀) := by
    refine cRel_in (gRel_frCfg rfl rfl hfr) (listAgrees_rel₂ hck) ?_ hh
    simp only [TransferCmd.jump, TransferCmd.condGoto, transferAgrees, eraseRhs, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨⟨rfl, rfl⟩, decide_eq_true (congrArg ExprOrNondet.det rfl)⟩
  rcases StepProc.run_cases h with ⟨c, rfl, h'⟩ | ⟨s, evs₁, rfl, h', rfl⟩
  · obtain ⟨c₁', h'', -⟩ := runs_ctxMap hA h' hc
    exact ⟨_, StepProc.run_running h'', fun _ h => nomatch h⟩
  · obtain ⟨c₁', h'', hr⟩ := runs_ctxMap hA h' hc
    rw [cRel_returned hr] at h''
    refine ⟨_, ?_, fun _ h => h⟩
    rw [← ensuresEvents_m (g := g) hens]
    exact StepProc.run_done h''

/-- **The well-formedness of the initial environment of an entry carries over to its rewrite**,
in the rewritten context, when the contexts agree (`ctxAgrees`), the entry's frame agrees with its
rewrite (`frameAgrees`) and the store binds the variables of `extra`, which the rewrite may read
where the entry does not. -/
theorem initEnvWF_m {Γ : UnorderedProgram} {g gE : Expr → Expr}
    {extra : List Core.Expression.Ident} (hA : ctxAgrees Γ (ctxMap g Γ) = true) {e : Entry}
    (hE : frameAgrees Γ (ctxMap g Γ) extra e.frame (mapEntry g e gE).frame = true)
    {params : Core.Logic.InitEnvWFParams} {ρ : Imperative.Env Core.Expression}
    (hx : ∀ x ∈ extra, (ρ.store x).isSome = true) (h : CortexInitEnvWF Γ params e.frame ρ) :
    CortexInitEnvWF (ctxMap g Γ) params (mapEntry g e gE).frame ρ := by
  simp only [frameAgrees, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hE
  obtain ⟨⟨-, hdecl⟩, hused⟩ := hE
  have harr : ArrayTysKept Γ (Γ.procedures.map (exprProcMap g)) := fun t => by
    rw [show arrayTys { Γ with procedures := Γ.procedures.map (exprProcMap g) } =
      arrayTys (ctxMap g Γ) from rfl, ctxAgrees_arrayTys hA]
  have hfp : ∀ {p}, (ctxMap g Γ).findProcedure? e.frame.proc = some p →
      ∃ q, Γ.findProcedure? e.frame.proc = some q ∧ p = exprProcMap g q := fun hp => by
    rw [findProcedure_m] at hp
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact ⟨q, hq, rfl⟩
  exact {
    toWellFormedSemanticEval := h.toWellFormedSemanticEval
    storeWellDefined := h.storeWellDefined
    refTag := { refTag_procs harr h.refTag with }
    heapApi := { h.heapApi with
      declared := by
        simp only [heapApiNames, ctxAgrees_arrayTys hA]; exact h.heapApi.declared
      elemFrame := by simpa only [elemTys_m hA] using h.heapApi.elemFrame
      elemReadWriteSame := by simpa only [elemTys_m hA] using h.heapApi.elemReadWriteSame
      elemReadWriteOther := by simpa only [elemTys_m hA] using h.heapApi.elemReadWriteOther
      elemWriteOnlyModifies := by simpa only [elemTys_m hA] using h.heapApi.elemWriteOnlyModifies
      elemWriteKeepsAllocated := by
        simpa only [elemTys_m hA] using h.heapApi.elemWriteKeepsAllocated
      elemIdsDistinct := by simpa only [elemTys_m hA] using h.heapApi.elemIdsDistinct
      elemFieldIdsDistinct := by
        rw [elemTys_m hA, fieldMonoTy_m]; exact h.heapApi.elemFieldIdsDistinct
      fieldIdsDistinct := by rw [fieldMonoTy_m]; exact h.heapApi.fieldIdsDistinct
      frame := by rw [fieldMonoTy_m]; exact h.heapApi.frame
      readWriteSame := by rw [fieldMonoTy_m]; exact h.heapApi.readWriteSame
      writeOnlyModifies := by rw [fieldMonoTy_m]; exact h.heapApi.writeOnlyModifies
      writeKeepsAllocated := by rw [fieldMonoTy_m]; exact h.heapApi.writeKeepsAllocated
      closed := fun h' hh => by rw [heapClosed_m hA]; exact h.heapApi.closed h' hh }
    procsWF := fun p hp b hb => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.1 hb
      rw [checkHandlers_m]
      exact h.procsWF q hq b' hb'
    entryHandlers := by
      show (mapBody _ g e.frame.body).checkHandlers (ctxMap g Γ) = .ok ()
      rw [checkHandlers_m]; exact h.entryHandlers
    entryReadsDefined := fun x hu hnd => by
      rw [hdecl] at hnd
      rcases hused x hu with hd | hd | hd
      · exact absurd hd hnd
      · exact h.entryReadsDefined x hd hnd
      · exact hx x hd
    entryDeclaredUndefined := fun x hd => h.entryDeclaredUndefined x (hdecl ▸ hd)
    globalsTyped := by rw [eraseTy_m]; exact h.globalsTyped
    paramsTyped := fun p hp xt hxt v hv => by
      obtain ⟨q, hq, rfl⟩ := hfp hp
      rw [eraseTy_m]; exact h.paramsTyped q hq xt hxt v hv
    inputsBound := Frame.inputsBound_of (st := e.frame) rfl (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := hfp hp
      exact ⟨q, hq, rfl⟩) (fun _ h => h) h.inputsBound
    entryHeap := h.entryHeap
    entryRefsBound := fun p hp hin x hxr => by
      obtain ⟨q, hq, rfl⟩ := hfp hp
      have hr : refInputs (ctxMap g Γ) (exprProcMap g q) = refInputs Γ q := by
        simp only [refInputs, safeMono?, eraseTy_m]; rfl
      exact h.entryRefsBound q hq hin x (hr ▸ hxr)
    reservedFresh := h.reservedFresh }

end -- public section
end Cortex.HeapExplicit
