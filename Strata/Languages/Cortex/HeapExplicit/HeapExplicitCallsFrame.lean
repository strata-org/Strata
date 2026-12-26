/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsCmd
import Strata.Util.StringProps
import all Init.Data.String.TakeDrop
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.SafeRefsProps
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicit
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitProps
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitSim
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitNew
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsProc
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsRel
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsStep
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsEvents
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsCall
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsEntry
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsCallSim
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsAbstract
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsCmd

/-! # The blocks of a lowered body

A lowered body's entry label is new, so each block of the input's body is a block of its
lowering, with its commands lowered and its transfer kept.

## Key results

- `freshLabel_not_mem`, `lowered_lookup`, `lowered_entry`.
- `FrameOK`: the facts about a frame and its lowering the simulation of its steps reads.
- `block_rest`: the commands of a block and of its lowering are related (`Rest`).
-/

namespace Cortex.HeapExplicit

open Imperative Lambda Cortex.Sem

public section

/-- The search of `freshLabel` returns a label not in `used`, or every candidate it tries is in
`used`. -/
private theorem freshLabel_go (base : String) (used : List String) : ∀ fuel i,
    freshLabel.go base used i fuel ∉ used ∨ ∀ j < fuel, s!"{base}{i + j}" ∈ used := by
  intro fuel
  induction fuel with
  | zero => exact fun _ => .inr nofun
  | succ k ih =>
    intro i
    simp only [freshLabel.go]
    split
    · rename_i hc
      refine (ih (i + 1)).imp id fun h j hj => ?_
      cases j with
      | zero => simpa using hc
      | succ j => rw [show i + (j + 1) = i + 1 + j by omega]; exact h j (by omega)
    · rename_i hc; exact .inl (by simpa using hc)

/-- `freshLabel` returns a label not in `used`. -/
theorem freshLabel_not_mem (base : String) (used : List String) :
    freshLabel base used ∉ used := by
  unfold freshLabel
  split
  · rename_i hc; simpa using hc
  · rcases freshLabel_go base used (used.length + 1) 1 with h | h
    · exact h
    exfalso
    have hnd : ((List.range (used.length + 1)).map fun j => s!"{base}{1 + j}").Nodup := by
      refine List.nodup_range.map _ fun a b hne hab => hne ?_
      have hl := congrArg String.toList hab
      simp only [String.toList_append] at hl
      have hn := Nat.toString_injective (String.toList_injective (List.append_cancel_left hl))
      omega
    have hle := hnd.length_le_of_subset fun s hs => by
      simp only [List.mem_map, List.mem_range] at hs
      obtain ⟨j, hj, rfl⟩ := hs; exact h j hj
    simp at hle; omega

/-- A block's lowering: its commands lowered, its transfer kept. -/
@[expose] def BlockLowered (Γ : UnorderedProgram) (rv : List (String × LMonoTy))
    (blk blk' : LBlock) : Prop :=
  blk'.transfer = blk.transfer ∧ ∃ css, List.Rel₂ (fun c cs => lowerCmd Γ rv c = .ok cs)
    blk.cmds css ∧ blk'.cmds = css.flatten

/-- The commands of the entry block of the lowering of `b` with the inputs `refIns` assumed
safe at their types: the assumptions that they are safe, and the declarations of the
temporaries. -/
@[expose] def entryDecls (Γ : UnorderedProgram) (refIns : List (Core.Expression.Ident × LMonoTy))
    (b : Body) : List IRCmd :=
  refIns.map (fun (x, t) => assumeSafe t x .empty) ++
    (bodyTemps Γ b).map fun (x, t) => .cmd (.init (ident x) (mono t) .nondet .empty)

/-- The entry block of a lowered body, which its blocks do not label, assumes the inputs
`refIns` safe, declares the temporaries and jumps to the input's entry. -/
theorem lowered_entry {Γ : UnorderedProgram}
    {refIns refPars : List (Core.Expression.Ident × LMonoTy)}
    {b b' : Body} (h : lowerBody Γ refIns refPars b = .ok b') :
    b'.cfg.entry ∉ b.cfg.labels ∧ b'.handlers = b.handlers ∧
      List.lookup b'.cfg.entry b'.cfg.blocks = some { cmds := entryDecls Γ refIns b, transfer := .jump b.cfg.entry } := by
  unfold lowerBody at h
  obtain ⟨blocks, -, h⟩ := (Except.bind_is_ok _ _ _).mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  refine ⟨freshLabel_not_mem _ _, rfl, ?_⟩
  simp [List.lookup, bodyTemps, entryDecls]

/-- A block of the input's body is a block of its lowering, lowered. -/
theorem lowered_lookup {Γ : UnorderedProgram}
    {refIns refPars : List (Core.Expression.Ident × LMonoTy)}
    {b b' : Body} (h : lowerBody Γ refIns refPars b = .ok b') {t : Label} {blk : LBlock}
    (ht : List.lookup t b.cfg.blocks = some blk) :
    ∃ blk', List.lookup t b'.cfg.blocks = some blk' ∧
      BlockLowered Γ (bodyRefVars Γ refPars b) blk blk' := by
  obtain ⟨hne, -⟩ := lowered_entry h
  obtain ⟨blocks, hr, -, -, htl, -⟩ := lowerBody_ok h
  have hmem : t ∈ b.cfg.labels := by
    simp only [CFG.labels, List.mem_map]
    exact ⟨(t, blk), List.mem_of_lookup_eq_some ht, rfl⟩
  have hl : List.lookup t b'.cfg.blocks = List.lookup t blocks := by
    unfold lowerBody at h
    obtain ⟨bs, -, h⟩ := (Except.bind_is_ok _ _ _).mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp only [List.tail_cons] at htl
    subst htl
    have hq1 : (t == freshLabel s!"{pfx}$entry" b.cfg.labels) = false :=
      beq_false_of_ne fun he => hne (he ▸ hmem)
    simp [List.lookup, hq1]
  rw [hl]
  clear hl hmem htl h hne
  generalize b.cfg.blocks = bs at ht hr
  induction hr with
  | nil => cases ht
  | @cons lb lb' _ _ hh _ ih =>
    obtain ⟨h1, h2, css, hcss, h3⟩ := hh
    obtain ⟨l, bk⟩ := lb
    obtain ⟨l', bk'⟩ := lb'
    simp only at h1 h2 h3 hcss
    subst h1
    by_cases htl : t = l'
    · subst htl
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at ht ⊢
      subst ht
      exact ⟨_, rfl, h2, css, hcss, h3⟩
    · simp only [List.lookup, beq_false_of_ne htl] at ht ⊢
      exact ih ht

/-! ## Checks -/

/-- A guarded check names, of the names with the prefix `$heap`, only `$heap` when the check
does and the guard has no such prefix. Its state-reading functions have plain names. -/
theorem guardCheck_chk {Γ : UnorderedProgram}
    (hS : Γ.sfNamesPlain = true) {v : String} (hv : ¬ pfx.isPrefixOf v)
    (hvo : Core.CoreIdent.oldStr.isPrefixOf v = false)
    {c : Cmd CortexExpression} (hc : ChkCmd Γ (.cmd c)) : ChkCmd Γ (.cmd (guardCheck v c)) := by
  obtain ⟨l, e, md, he, hoff, hu⟩ := hc
  have hy {y ty} (hy : (y, ty) ∈ (eraseExpr Γ (mkOr (mkFvar v) e)).freeVars) :
      y = ⟨v, ()⟩ ∨ (y, ty) ∈ (eraseExpr Γ e).freeVars := by
    simp only [UnorderedProgram.findStateFunc?_eq_none_of_not_plain hS (n := "Bool.Or") (by decide),
        eraseExpr, mkOr, mkApp, mkFvar,
        List.foldl, LocExpr.lower,
      Location.lower, LExpr.freeVars_read_identifier, LExpr.freeVars_op, LExpr.freeVars_app,
      List.nil_append, List.mem_append, List.mem_singleton, Prod.mk.injEq] at hy
    exact hy.imp (·.1) id
  have hg : ExprHeapRead (eraseExpr Γ (mkOr (mkFvar v) e)) := fun y ty h =>
    (hy h).elim (fun h => .inl (h ▸ hv)) (hoff y ty)
  have hgu : ExprUnres (eraseExpr Γ (mkOr (mkFvar v) e)) := fun y ty h =>
    (hy h).elim (fun h => by
      subst h; rw [stampVar?_of_ne_oldIdent (ne_oldIdent_of_noOld (y := ⟨v, ()⟩) hvo)]; rfl)
      (hu y ty)
  rcases he with h | h <;> cases h
  · exact ⟨_, _, _, .inl rfl, hg, hgu⟩
  · exact ⟨_, _, _, .inr rfl, hg, hgu⟩

/-- The checks after a call into targets without the prefix `$heap` name no such variable. Its
state-reading functions have plain names. -/
theorem callPostChecks_chk {Γ : UnorderedProgram}
    (hS : Γ.sfNamesPlain = true) (hp : PredOff Γ) {vars : List (String × String)}
    {lhs : List Core.Expression.Ident} {q : ProcName} {md : MD} (hl : NamesOff lhs)
    (hlo : ∀ x ∈ lhs, Core.CoreIdent.oldStr.isPrefixOf x.name = false) :
    ∀ c ∈ callPostChecks (Program.unordered Γ).ctx vars lhs q md, ChkCmd Γ (.cmd c) := by
  have hpost : ∀ c ∈ ((procConstrained (Program.unordered Γ).ctx q).2.zip lhs).flatMap
      (fun (t?, x) => (match t? with
        | some t => checkOf (Program.unordered Γ).ctx false t (mkFvar x.name) md
        | none => []) ++ if vars.lookup x.name == t? then [] else
          checkVar (Program.unordered Γ).ctx vars true x md), ChkCmd Γ (.cmd c) := by
    intro c hc
    simp only [List.mem_append, List.mem_flatMap] at hc
    obtain ⟨⟨t?, x⟩, hm, hc⟩ := hc
    have hx := reservedName_of_noOld (hl x (List.of_mem_zip hm).2) (hlo x (List.of_mem_zip hm).2)
    rcases hc with hc | hc
    · cases t? with
      | none => cases hc
      | some t => exact checkOfVar_chk hp hx c hc
    · split at hc
      · cases hc
      · exact checkVar_chk hp hx c hc
  intro c hc
  simp only [callPostChecks] at hc
  split at hc
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    refine guardCheck_chk hS ?_ (Bool.eq_false_iff.2 fun h => ?_) (hpost c₀ hc₀) <;>
      unfold String.isPrefixOf at * <;> rw [String.startsWith_string_iff] at * <;>
      simp [pfx, Core.CoreIdent.oldStr] at *
  · exact hpost c hc

/-! ## Frames -/

/-- A heap command is well typed for the declared types `ann`: the receiver of a field access or
of an array access and the exception a `throw` raises name only declared variables and
type-check at `$Composite` with them, and the variable an allocation writes is declared at
`$Composite`. -/
@[expose] def HeapCmdTyped (Γ : UnorderedProgram) (ann : Core.Expression.Ident → Option LMonoTy) :
    IRCmd → Prop
  | .writeField o _ _ _ | .throw o _ =>
    (∀ x ∈ HasFvars.getFvars (P := Core.Expression) (eraseExpr Γ o), (ann x).isSome) ∧
      LExpr.typeCheck [] ((eraseExpr Γ o).annotateFvars ann) = some compositeTy
  | .readElem _ a _ _ _ | .writeElem a _ _ _ _ | .arrayLength _ a _ =>
    (∀ x ∈ HasFvars.getFvars (P := Core.Expression) (eraseExpr Γ a), (ann x).isSome) ∧
      LExpr.typeCheck [] ((eraseExpr Γ a).annotateFvars ann) = some compositeTy
  | .new x _ _ _ | .newArray x _ _ _ => ann x = some compositeTy
  | _ => True

/-- The initializers of an allocation `x := new k(inits)` name no variable with the prefix `$heap`
and do not read `x`. -/
@[expose] def NewInitsOff (Γ : UnorderedProgram) : IRCmd → Prop
  | .new x k inits _ => ∀ rd ∈ newFields Γ k, ∀ e, inits.lookup rd.1 = some e →
      ∀ y ty, (y, ty) ∈ (eraseExpr Γ e).freeVars → ¬ pfx.isPrefixOf y.name ∧ y ≠ x
  | _ => True

/-- The facts about the running frame `fr` and its lowering `fr'` that the simulation of their
steps reads, for the inputs `refIns` and parameters `refPars` assumed safe, with their types, and
the declared types `ann`: the frames are related (`FrameRel`), the temporaries of the body have
the prefix `$heap` and are not `$heap`, the globals that `safeMono?` maps to a type are assumed
safe by the body at that type, `ann` gives each global its erased type, each call of the body is
well typed, each `init` of the body declares its variable at the type `ann` gives it, `ann`
gives a handler's binder only the type `$Composite` and each variable the body assumes safe the
type it is assumed safe at, and each heap command is well typed and each allocation's
initializers off the heap's names. -/
structure FrameOK (Γ Γ' : UnorderedProgram)
    (refIns refPars : List (Core.Expression.Ident × LMonoTy))
    (ann : Core.Expression.Ident → Option LMonoTy) (fr fr' : Fr) : Prop where
  rel : FrameRel Γ Γ' refIns refPars fr fr'
  temps : ∀ p ∈ bodyTemps Γ fr.body, pfx.isPrefixOf p.1 ∧ ident p.1 ≠ ident heapVar
  gref : GlobalsRef Γ (bodyRefVars Γ refPars fr.body)
  gann : GlobalsAnn Γ ann
  typed : ∀ c ∈ bodyCmds fr.body, CallCmdTyped Γ ann c
  inits : ∀ c ∈ bodyCmds fr.body, ∀ x t e md, c = .cmd (.init x t e md) → ∀ m, ann x = some m →
    (eraseTy (Program.unordered Γ).ctx t).toMonoType? = some m
  binders : ∀ h ∈ fr.body.handlers, ∀ m, ann h.binder = some m → m = compositeTy
  rvAnn : ∀ y m, (bodyRefVars Γ refPars fr.body).lookup y = some m → ann ⟨y, ()⟩ = some m
  heapTyped : ∀ c ∈ bodyCmds fr.body, HeapCmdTyped Γ ann c
  newInits : ∀ c ∈ bodyCmds fr.body, NewInitsOff Γ c

/-- The facts about the input program that the simulation reads and that the checks of `run`
establish (`run_heapInputOK`): every heap command of a body is well typed for the types the body
declares (`HeapCmdTyped`), and the initializers of every allocation, its default values included,
name no variable with the prefix `$heap` and do not read the variable it writes
(`NewInitsOff`). -/
@[expose] def HeapInputOK (Γ : UnorderedProgram) : Prop :=
  ∀ p ∈ Γ.procedures, ∀ b, p.body = some b → ∀ c ∈ bodyCmds b,
    HeapCmdTyped Γ (declAnn Γ p b) c ∧ NewInitsOff Γ c

/-- Every command of the bodies of a program without a refusal of `inputError?` passes
`heapCmdTyped`, `newInitsOff` and `newCanon`. -/
theorem inputError_none {Γ : UnorderedProgram} (h : inputError? Γ = none) :
    ∀ p ∈ Γ.procedures, ∀ b, p.body = some b →
      ∀ c ∈ bodyCmds b, heapCmdTyped Γ p b c = true ∧ newInitsOff Γ c = true ∧
        newCanon Γ c = true := by
  unfold inputError? at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  intro p hp b hb c hc
  have h1 := List.findSome?_eq_none_iff.1 h p hp
  rw [hb] at h1
  have h2 := List.findSome?_eq_none_iff.1 h1 c hc
  revert h2
  (repeat' split) <;> simp_all


/-- **The checks of `run` establish `HeapInputOK`**: a program the pass accepts has its heap
commands over objects, and the values of its `new`s off the heap's names and the target. -/
theorem run_heapInputOK {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') : HeapInputOK Γ := by
  intro p hp b hb c hcb
  obtain ⟨ht, ho, -⟩ := inputError_none (run_inputError hrun) p hp b hb c hcb
  refine ⟨?_, ?_⟩
  · cases c with
    | cmd b =>
      cases b with
      | set l r md => cases l <;> cases r <;> simp_all [heapCmdTyped, refTyped, HeapCmdTyped]
      | _ => simp_all [heapCmdTyped, HeapCmdTyped]
    | _ => simp_all [heapCmdTyped, refTyped, HeapCmdTyped]
  · cases c with
    | new x k inits md =>
      intro rd hrd e he y ty hy
      simp only [newInitsOff, List.all_eq_true] at ho
      have h := ho rd hrd
      rw [he] at h
      simp only [Option.all_some, List.all_eq_true] at h
      simpa using h _ hy
    | _ => trivial

/-- Checks of the input that the output runs too relate the commands before others related. -/
theorem Rest.checks {Γ Γ' : UnorderedProgram} {vars vars' : List (String × String)}
    {ts : List (String × LMonoTy)} {rv : List (String × LMonoTy)} {K : IRCmd → Prop}
    {rest rest' : List IRCmd}
    (h : Rest Γ Γ' vars vars' ts rv K rest rest') :
    ∀ cs : List IRCmd, (∀ c ∈ cs, ChkCmd Γ c) → Rest Γ Γ' vars vars' ts rv K (cs ++ rest) (cs ++ rest')
  | [], _ => h
  | c :: cs, hc => .check (hc c (.head _)) (Rest.checks h cs fun c' h' => hc c' (.tail _ h'))

/-- Check-only assertions keep their form under the checks of `checkedCmd`. -/
private theorem asserts_checked {Γ : UnorderedProgram} {vars : List (String × String)} :
    ∀ {l : List (Cmd CortexExpression)}, (∀ c ∈ l, ∃ lab e m, c = .check lab e m) →
      (l.map IRCmd.cmd).flatMap (checkedCmd Γ vars) = l.map IRCmd.cmd
  | [], _ => rfl
  | c :: l, h => by
    obtain ⟨lab, e, m, rfl⟩ := h c (.head _)
    simp only [List.map_cons, List.flatMap_cons, asserts_checked fun c hc => h c (.tail _ hc)]
    rfl

/-- The checks before an allocation are the same in the part of a program the relation reads. -/
private theorem newChecks_ctx (Γ : UnorderedProgram) (c : TypeName)
    (inits : List (FieldRef × Expr)) (md : MD) :
    newChecks (Program.unordered Γ).ctx c inits md = newChecks Γ c inits md := by
  simp only [newChecks, listedFields_ctx, checkOf_congr (Γ := Γ) (Γ' := (Program.unordered Γ).ctx)
    rfl rfl]

/-- The checks before an allocation whose initializers name no variable with the prefix `$heap`
are checks that name none. -/
private theorem newChecks_chk {Γ : UnorderedProgram} (hp : PredOff Γ) {c : TypeName}
    {inits : List (FieldRef × Expr)} {md : MD}
    (he : ∀ r e, inits.lookup r = some e → ExprOffHeap (eraseExpr Γ e))
    (hep : ∀ r e, inits.lookup r = some e → e.timePure = true)
    (hu : ∀ r e, inits.lookup r = some e → ExprUnres (eraseExpr Γ e)) :
    ∀ b ∈ newChecks Γ c inits md, ChkCmd Γ (.cmd b) := by
  intro b hb
  obtain ⟨⟨r, d⟩, -, hb⟩ := List.mem_flatMap.mp hb
  cases hl : inits.lookup r with
  | none => simp [hl] at hb
  | some e =>
    simp only [hl] at hb
    exact checkOf_chk hp (he r e hl) (hep r e hl) (hu r e hl) b
      (checkOf_congr (Γ := Γ) (Γ' := (Program.unordered Γ).ctx) rfl rfl ▸ hb)

/-- A call that runs has a callee. -/
theorem evalCall_found {Γ : UnorderedProgram} {s s₁ : CState} {lhs : List Core.Expression.Ident}
    {q : ProcName} {args : List Expr} {md : MD} {evs : Trace Core.Expression}
    (h : EvalIRCmd Γ s (.call lhs q args md) s₁ evs) : ∃ p, Γ.findProcedure? q = some p := by
  cases h with
  | call h => cases h <;> exact ⟨_, ‹_›⟩

/-- The commands of a block of the running frame, each with its checks, are related to those of
its lowering, before commands related. -/
theorem block_rest {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {refIns refPars : List (Core.Expression.Ident × LMonoTy)}
    {ann : Core.Expression.Ident → Option LMonoTy} {fr fr' : Fr}
    (hok : FrameOK Γ Γ' refIns refPars ann fr fr') {lb : Label × LBlock}
    (hlb : lb ∈ fr.body.cfg.blocks) :
    ∀ (cmds : List IRCmd) (css : List (List IRCmd)), (∀ c ∈ cmds, c ∈ lb.2.cmds) →
      List.Rel₂ (fun c cs => lowerCmd Γ (bodyRefVars Γ refPars fr.body) c = .ok cs) cmds css →
      ∀ {rest rest' : List IRCmd}, Rest Γ Γ' fr.vars fr'.vars (bodyTemps Γ fr.body)
        (bodyRefVars Γ refPars fr.body) (· ∈ bodyCmds fr.body) rest rest' →
      Rest Γ Γ' fr.vars fr'.vars (bodyTemps Γ fr.body) (bodyRefVars Γ refPars fr.body)
        (· ∈ bodyCmds fr.body) (cmds.flatMap (checkedCmd (Program.unordered Γ).ctx fr.vars) ++ rest)
        (css.flatten.flatMap (checkedCmd (Program.unordered Γ').ctx fr'.vars) ++ rest')
  | [], [], _, .nil, _, _, h => h
  | c :: cmds, cs :: css, hsub, .cons hc hr, rest, rest', h => by
    have ih := block_rest hrun hok hlb cmds css (fun c' h' => hsub c' (.tail _ h')) hr h
    have hp := run_predOff hrun
    have hK : c ∈ bodyCmds fr.body :=
      List.mem_flatMap.mpr ⟨lb, hlb, hsub c (.head _)⟩
    have hoff : CmdOff Γ c := hok.rel.cmdsOff lb hlb c (hsub c (.head _))
    have hv := hok.rel.vars
    simp only [List.flatMap_cons, List.flatten_cons, List.flatMap_append, List.append_assoc]
    have htemps : ∀ p ∈ temps Γ c, p ∈ bodyTemps Γ fr.body := fun p hp =>
      List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨lb, hlb,
        List.mem_flatMap.mpr ⟨c, hsub c (.head _), hp⟩⟩)
    have hlocal (hk : LocalCmd c) := Rest.lowered hK hk hoff htemps hc ih
    cases c with
    | call lhs q args md =>
      simp only [lowerCmd, Except.ok.injEq] at hc
      subst hc
      obtain ⟨hl, ha⟩ := callOff hoff
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, checkedCmd,
        callPreChecks_lowered hrun, List.append_assoc, List.cons_append]
      refine Rest.checks (.call hK (.inl ⟨_, _, _, _, rfl⟩) hoff ?_ ?_ ?_ ih) _ ?_
      · intro c hc
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        exact callPostChecks_chk (run_sfNamesPlain hrun) hp hl (fun x hx =>
          hoff.oldAssigned _ (by simp only [assignedNames]; exact List.mem_map_of_mem hx)) c₀ hc₀
      · intro s s₁ evs he
        obtain ⟨p, hfp⟩ := evalCall_found he
        have hpq : p.name = q := by have hq2 := List.find?_some hfp; simpa using hq2
        have hq : q ≠ heapNewName := fun hq =>
          run_no_heapNew hrun p (List.mem_of_find?_eq_some hfp) (hpq.trans hq)
        rw [callPostChecks_lowered hrun hq (fun a ha he =>
          run_no_arrayProc hrun p (List.mem_of_find?_eq_some hfp) a ha (he.trans hpq.symm)) hv hl]
      · intro _ _ _ he
        cases he
        rw [callPostChecks_lowered hrun (by decide) (fun a ha he =>
          dollar_not_mem_arrayProcs ha (by rw [he]; decide)) hv hl]
      · intro c hc
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        exact callPreChecks_chk hp ha
          (fun e he => hoff.timePure id e (by simpa [IRCmd.exprs] using he))
          (fun e he => hoff.exprUnres (by simp [ReadsOK]) (by simpa [IRCmd.exprs] using he)) c₀ hc₀
    | virtualCall lhs o m args md =>
      simp only [lowerCmd, Except.ok.injEq] at hc
      subst hc
      obtain ⟨hl, -⟩ := vcallOff hoff
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, checkedCmd,
        List.cons_append,
        callPostChecks_lowered hrun (implName_ne_heapNew o m) (implName_not_arrayProc o m) hv hl]
      refine .call hK (.inr ⟨_, _, _, _, _, rfl⟩) hoff (fun c hc => ?_) (fun _ _ _ _ => rfl)
        (fun _ _ _ h => nomatch h) ih
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact callPostChecks_chk (run_sfNamesPlain hrun) hp hl (fun x hx =>
        hoff.oldAssigned _ (by simp only [assignedNames]; exact List.mem_map_of_mem hx)) c₀ hc₀
    | cmd b =>
      by_cases hw : ∃ o r e md, b = .set (.field o r) (.det e) md
      case neg => exact hlocal (by unfold LocalCmd; split <;> simp_all)
      obtain ⟨o, r, e, md, rfl⟩ := hw
      obtain ⟨d, hd⟩ : ∃ d, Γ.findField? r = some d := by
        cases hd : Γ.findField? r with
        | none => simp [lowerCmd, hd] at hc
        | some d => exact ⟨d, rfl⟩
      simp only [lowerCmd, hd, Except.ok.injEq] at hc
      subst hc
      have he : ExprOffHeap (eraseExpr Γ e) := hoff.exprOff nofun (by simp [IRCmd.exprs])
      have hcc :
          checkedCmd (Program.unordered Γ).ctx fr.vars (.cmd (.set (.field o r) (.det e) md)) =
          (checkOf Γ true (mangle (fieldDeclTy d)) e md).map .cmd ++
            [.cmd (.set (.field o r) (.det e) md)] := by
        simp only [checkedCmd, show (Program.unordered Γ).ctx.findField? r = some d from hd,
          checkOf_congr (Γ := Γ) (Γ' := (Program.unordered Γ).ctx) rfl rfl]
      rw [hcc, writeCmds, List.flatMap_append, asserts_checked checkOf_assert, List.append_assoc,
        List.append_assoc, List.singleton_append, List.flatMap_singleton]
      refine Rest.checks (.write hK hoff hd ih) _ fun c hc => ?_
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact checkOf_chk hp he (hoff.timePure id _ (by simp [IRCmd.exprs]))
        (hoff.exprUnres nofun (by simp [IRCmd.exprs])) c₀
        (checkOf_congr (Γ := Γ) (Γ' := (Program.unordered Γ).ctx) rfl rfl ▸ hc₀)
    | new x k inits md =>
      obtain ⟨wss, -, hcs⟩ := lowerCmd_new hc
      subst hcs
      rw [List.flatMap_append, asserts_checked newChecks_assert, List.append_assoc]
      have hcc : checkedCmd (Program.unordered Γ).ctx fr.vars (.new x k inits md) =
          (newChecks Γ k inits md).map .cmd ++ [.new x k inits md] := by
        simp only [checkedCmd, newChecks_ctx]
      rw [hcc, List.append_assoc, List.singleton_append]
      refine Rest.checks (Rest.new hK (hoff.assigned x.name (by simp [assignedNames])) hoff hc
        (hok.newInits _ hK) ih) _ fun c hc => ?_
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact newChecks_chk hp (fun r e hl => hoff.exprOff nofun
        (List.mem_map.mpr ⟨(r, e), List.mem_of_lookup_eq_some hl, rfl⟩))
        (fun r e hl => hoff.timePure id _
          (List.mem_map.mpr ⟨(r, e), List.mem_of_lookup_eq_some hl, rfl⟩))
        (fun r e hl => hoff.exprUnres nofun
          (List.mem_map.mpr ⟨(r, e), List.mem_of_lookup_eq_some hl, rfl⟩)) c₀ hc₀
    | throw e md =>
      simp only [lowerCmd, Except.ok.injEq] at hc
      subst hc
      exact .throw hK hoff ih
    | newArray x ety n md =>
      simpa only [checkedCmd, List.flatMap_append, List.append_assoc, List.singleton_append] using
        Rest.newArray hK (hoff.assigned x.name (by simp [assignedNames]))
          (htemps _ (by simp [temps])) hoff hc ih
    | _ => exact hlocal trivial

/-- The commands the relation runs for a block of the running frame are related to those it runs
for the block's lowering. -/
theorem fetch_rest {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {refIns refPars : List (Core.Expression.Ident × LMonoTy)}
    {ann : Core.Expression.Ident → Option LMonoTy}
    {fr fr' : Fr} (hok : FrameOK Γ Γ' refIns refPars ann fr fr') {t : Label} {blk blk' : LBlock}
    (hl : List.lookup t fr.body.cfg.blocks = some blk)
    (hbl : BlockLowered Γ (bodyRefVars Γ refPars fr.body) blk blk') :
    Rest Γ Γ' fr.vars fr'.vars (bodyTemps Γ fr.body) (bodyRefVars Γ refPars fr.body)
      (· ∈ bodyCmds fr.body) (fr.blockCmds (Program.unordered Γ).ctx blk)
      (fr'.blockCmds (Program.unordered Γ').ctx blk') := by
  obtain ⟨htr, css, hcss, hcmds⟩ := hbl
  have hlb := List.mem_of_lookup_eq_some hl
  have htail : Rest Γ Γ' fr.vars fr'.vars (bodyTemps Γ fr.body) (bodyRefVars Γ refPars fr.body)
      (· ∈ bodyCmds fr.body)
      (match blk.transfer with
        | .finish _ => fr.exits.map .cmd
        | .goto .. => [])
      (match blk'.transfer with
        | .finish _ => fr'.exits.map .cmd
        | .goto .. => []) := by
    rw [htr, hok.rel.exits]
    split
    · simpa using Rest.checks .nil (fr.exits.map .cmd) fun c hc => by
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        exact hok.rel.exitsChk c₀ hc₀
    all_goals exact .nil
  simp only [Fr.blockCmds, hcmds]
  exact block_rest hrun hok hlb blk.cmds css (fun _ h => h) hcss htail

end -- public section

end Cortex.HeapExplicit
