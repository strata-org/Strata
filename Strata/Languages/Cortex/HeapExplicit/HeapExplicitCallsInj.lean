/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsFrame
import Strata.Util.StringProps
import Strata.Util.ExceptProps
import all Init.Data.String.TakeDrop
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import all Strata.DL.Lambda.IntBoolFactory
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
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsFrame

/-! # The shape of the lowering of a command

The lowering of each command, by its kind, and facts on the first command of a lowering of a
command that names no variable with the prefix `$heap`.

## Key results

- `fieldConst_inj`, `lower_shape`, `lowered_blocks`.
-/

namespace Cortex.HeapExplicit

open Imperative Lambda Cortex.Sem

public section

/-- A list split at its first `.`. -/
theorem dot_split : ∀ (m m' l l' : List Char), '.' ∉ m → '.' ∉ m' →
    m ++ '.' :: l = m' ++ '.' :: l' → m = m' ∧ l = l'
  | [], [], _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], c :: m', _, _, _, hm', h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) hm'
  | c :: m, [], _, _, hm, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) hm
  | c :: m, c' :: m', l, l', hm, hm', h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := dot_split m m' l l' (fun h => hm (.tail _ h)) (fun h => hm' (.tail _ h)) h.2
    exact ⟨by rw [h.1, h1], h2⟩

/-- A name `a.b` with `b` free of `.` determines `a` and `b`. -/
theorem dotted_inj {a b a' b' : String} (hb : '.' ∉ b.toList) (hb' : '.' ∉ b'.toList)
    (h : s!"{a}.{b}" = s!"{a'}.{b'}") : a = a' ∧ b = b' := by
  have h := congrArg (fun s : String => s.toList.reverse) h
  simp only [toString, String.toList_append, List.reverse_append] at h
  have h' : b.toList.reverse ++ '.' :: a.toList.reverse =
      b'.toList.reverse ++ '.' :: a'.toList.reverse := by simpa using h
  obtain ⟨h1, h2⟩ := dot_split _ _ _ _ (by simpa using hb) (by simpa using hb') h'
  exact ⟨String.toList_injective (List.reverse_inj.mp h2),
    String.toList_injective (List.reverse_inj.mp h1)⟩

/-- The constant of a field whose name has no `.` determines the field and its type. -/
theorem fieldConst_inj {r r' : FieldRef} {t t' : LMonoTy} (hr : '.' ∉ r.field.toList)
    (hr' : '.' ∉ r'.field.toList) (h : fieldConst r t = fieldConst r' t') : r = r' ∧ t = t' := by
  obtain ⟨o, fl⟩ := r
  obtain ⟨o', fl'⟩ := r'
  simp only [fieldConst] at h
  injection h with h0 h1 h2
  injection h1 with h1
  obtain ⟨rfl, rfl⟩ := dotted_inj hr hr' h1
  exact ⟨rfl, by simpa [fieldTy] using h2⟩

/-! ## The lowering of a command -/

/-- The command is an element read, an element write, a length read or an array allocation. -/
@[expose] def ArrCmd : IRCmd → Prop
  | .readElem .. | .writeElem .. | .arrayLength .. | .newArray .. => True
  | _ => False

/-- The lowering of a field read (`lowerCmd_readField`). -/
@[expose] def readFieldCmds (Γ : UnorderedProgram) (x : Core.Expression.Ident) (o : Expr)
    (r : FieldRef) (d : FieldDecl) (md : MD) : List IRCmd :=
  (if hasSafeT (fieldMonoTy Γ d) then
    [.cmd (.assume "allocated" (readSafeT (fieldMonoTy Γ d) o r) md)] else []) ++
  [.cast x (mangle (fieldDeclTy d)) (readT (fieldMonoTy Γ d) (mkFvar heapVar) o
    (fieldConst r (fieldMonoTy Γ d))) .assume md]

/-- The lowering of an element read (`lowerCmd_readElem`). -/
@[expose] def readElemCmds (Γ : UnorderedProgram) (x : Core.Expression.Ident) (a i : Expr)
    (m : LMonoTy) (md : MD) : List IRCmd :=
  [.cmd (.assume (elemLabel m) trueT md),
    .cmd (.assert "index-out-of-range" (inBoundsT a i) md)] ++
  (if hasSafeT (eraseMono Γ m) then [.cmd (.assume "allocated" (safeT (eraseMono Γ m)
    (mkFvar heapVar) (elemAtT (eraseMono Γ m) (mkFvar heapVar) a i)) md)] else []) ++
  [.cast x (mangle m) (elemAtT (eraseMono Γ m) (mkFvar heapVar) a i) .assume md]

/-- The lowering of an element write (`lowerCmd_writeElem`). -/
@[expose] def writeElemCmds (Γ : UnorderedProgram) (a i v : Expr) (m : LMonoTy) (md : MD) :
    List IRCmd :=
  [.cmd (.assume (elemLabel m) trueT md),
    .cmd (.assert "index-out-of-range" (inBoundsT a i) md)] ++
  (checkOf Γ true (mangle m) v md).map .cmd ++
  [setTo heapVar (elemPutT (eraseMono Γ m) (mkFvar heapVar) a i v) md]

/-- The lowering of a length read (`lowerCmd_arrayLength`). -/
@[expose] def lengthCmds (x : Core.Expression.Ident) (a : Expr) (md : MD) : List IRCmd :=
  [.cmd (.set x (.det (lengthT a)) md)]

/-- The lowering of an array allocation (`lowerCmd_newArray`). -/
@[expose] def newArrayCmds (x : Core.Expression.Ident) (m : LMonoTy) (n : Expr) (md : MD) :
    List IRCmd :=
  [setTo lenVar n md, .cmd (.assert "negative-array-length" nonNegT md),
    .call [ident heapVar, x] heapNewName [mkFvar heapVar, arrayTagT m] md,
    .cmd (.assume "length" (.eq Core.coreLoc (lengthT (mkFvar x.name)) (mkFvar lenVar)) md),
    .cmd (.assume "Heap.closed" (closedT (mkFvar heapVar)) md)]

/-- The lowering of a command: a base command followed by assumptions, a field read, a field
write, an allocation, an element read, an element write, a length read, an array allocation, or a
command kept, which is no base command. -/
theorem lower_shape {Γ : UnorderedProgram} {rv : List (String × LMonoTy)}
    {c : IRCmd} {l : List IRCmd}
    (h : lowerCmd Γ rv c = .ok l) :
    (∃ b, c = .cmd b ∧ l = .cmd b :: nondetAssume Γ rv b) ∨
    (∃ x o r md d, c = .readField x o r md ∧ Γ.findField? r = some d ∧
      l = readFieldCmds Γ x o r d md) ∨
    (∃ o r e md d, c = .writeField o r e md ∧ Γ.findField? r = some d ∧
      l = writeCmds Γ r d o e md) ∨
    (∃ x k inits md tl, c = .new x k inits md ∧ l = (newChecks Γ k inits md).map .cmd ++
      .call [ident heapVar, x] heapNewName [mkFvar heapVar, tagConst k] md :: tl) ∨
    (∃ x a i m md, c = .readElem x a i (.forAll [] m) md ∧ l = readElemCmds Γ x a i m md) ∨
    (∃ a i v m md, c = .writeElem a i v (.forAll [] m) md ∧ l = writeElemCmds Γ a i v m md) ∨
    (∃ x a md, c = .arrayLength x a md ∧ l = lengthCmds x a md) ∨
    (∃ x m n md, c = .newArray x (.forAll [] m) n md ∧ l = newArrayCmds x m n md) ∨
    (l = [c] ∧ ∀ b, c ≠ .cmd b) := by
  cases c with
  | cmd b => exact .inl ⟨b, rfl, by rw [lowerCmd_cmd] at h; cases h; rfl⟩
  | readField x o r md =>
    obtain ⟨d, hd, rfl⟩ := lowerCmd_readField h
    exact .inr (.inl ⟨x, o, r, md, d, rfl, hd, rfl⟩)
  | writeField o r e md =>
    obtain ⟨d, hd, rfl⟩ := lowerCmd_writeField h
    exact .inr (.inr (.inl ⟨o, r, e, md, d, rfl, hd, rfl⟩))
  | new x k inits md =>
    obtain ⟨wss, -, rfl⟩ := lowerCmd_new h
    exact .inr (.inr (.inr (.inl ⟨x, k, inits, md, _, rfl, rfl⟩)))
  | readElem x a i ety md =>
    obtain ⟨m, rfl, rfl⟩ := lowerCmd_readElem h
    exact .inr (.inr (.inr (.inr (.inl ⟨x, a, i, m, md, rfl, rfl⟩))))
  | writeElem a i v ety md =>
    obtain ⟨m, rfl, rfl⟩ := lowerCmd_writeElem h
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨a, i, v, m, md, rfl, rfl⟩)))))
  | arrayLength x a md =>
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨x, a, md, rfl, lowerCmd_arrayLength h⟩))))))
  | newArray x ety n md =>
    obtain ⟨m, rfl, rfl⟩ := lowerCmd_newArray h
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨x, m, n, md, rfl, rfl⟩)))))))
  | _ =>
    simp only [lowerCmd, Except.ok.injEq] at h
    first
      | (subst h; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, nofun⟩))))))))
      | cases h

/-- The lowering of a command that is no array command (`ArrCmd`): a base command followed by
assumptions, a field read, a field write, an allocation, or a command kept, which is no base
command. -/
theorem lower_shape_nonArr {Γ : UnorderedProgram} {rv : List (String × LMonoTy)}
    {c : IRCmd} {l : List IRCmd}
    (h : lowerCmd Γ rv c = .ok l) (ha : ¬ ArrCmd c) :
    (∃ b, c = .cmd b ∧ l = .cmd b :: nondetAssume Γ rv b) ∨
    (∃ x o r md d, c = .readField x o r md ∧ Γ.findField? r = some d ∧
      l = readFieldCmds Γ x o r d md) ∨
    (∃ o r e md d, c = .writeField o r e md ∧ Γ.findField? r = some d ∧
      l = writeCmds Γ r d o e md) ∨
    (∃ x k inits md tl, c = .new x k inits md ∧ l = (newChecks Γ k inits md).map .cmd ++
      .call [ident heapVar, x] heapNewName [mkFvar heapVar, tagConst k] md :: tl) ∨
    (l = [c] ∧ ∀ b, c ≠ .cmd b) := by
  rcases lower_shape h with h | h | h | h | ⟨_, _, _, _, _, rfl, -⟩ | ⟨_, _, _, _, _, rfl, -⟩ |
    ⟨_, _, _, rfl, -⟩ | ⟨_, _, _, _, rfl, -⟩ | h
  all_goals first
    | exact (ha trivial).elim
    | exact .inl h
    | exact .inr (.inl h)
    | exact .inr (.inr (.inl h))
    | exact .inr (.inr (.inr (.inl h)))
    | exact .inr (.inr (.inr (.inr h)))

/-- The assumptions after a base command: none, or the assumption that the variable it chooses
is safe at some type, for every list of variables assumed safe the same variable. -/
theorem nondet_cases (Γ : UnorderedProgram) (rv : List (String × LMonoTy))
    (b : Cmd Core.Expression) :
    nondetAssume Γ rv b = [] ∨ ∃ m x md, nondetAssume Γ rv b = [assumeSafe m x md] ∧
      ∀ rv', nondetAssume Γ rv' b = [] ∨ ∃ m', nondetAssume Γ rv' b = [assumeSafe m' x md] := by
  cases b with
  | init x t e md =>
    cases e
    · exact .inl rfl
    · simp only [nondetAssume]
      split
      · split
        · exact .inl rfl
        · exact .inr ⟨_, x, md, rfl, fun _ => .inr ⟨_, rfl⟩⟩
      · exact .inl rfl
  | set x e md =>
    cases e
    · exact .inl rfl
    · simp only [nondetAssume]
      split
      · refine .inr ⟨_, x, md, rfl, fun rv' => ?_⟩
        split
        · exact .inr ⟨_, rfl⟩
        · exact .inl rfl
      · exact .inl rfl
  | _ => exact .inl rfl

/-- A command that names no variable with the prefix `$heap` assigns none. -/
theorem setTo_off {Γ : UnorderedProgram} {x : String} {e : Expr} {md : MD}
    (hx : pfx.isPrefixOf x) (h : CmdOff Γ (setTo x e md)) : False :=
  h.2 x (by simp [setTo, assignedNames, ident]) hx

/-- An assertion of a constraint is none, or one assertion. -/
theorem checkOf_cases (Γ : UnorderedProgram) (t : String) (e : Expr) (md : MD) :
    checkOf Γ true t e md = [] ∨ ∃ l p, checkOf Γ true t e md = [.assert l p md] := by
  simp only [checkOf]
  split
  · exact .inl rfl
  · exact .inr ⟨_, _, rfl⟩

/-- The safety fact of a value determines the value. -/
private theorem safeT_val {t t' : LMonoTy} {H E E' : Expr} (h : safeT t H E = safeT t' H E') :
    E = E' := by
  have hop : (Lambda.boolOrFunc (T := Core.CoreLParams)).opExpr =
      .op default ⟨"Bool.Or", default⟩ (some (LMonoTy.arrow .bool (.arrow .bool .bool))) := rfl
  unfold safeT at h
  split at h <;> split at h <;>
    simp only [orT, hop, isNullT, allocatedT, nullableValueT, apiCall, mkApp, List.foldl] at h
  all_goals injection h with _ h1 h2
  all_goals first
    | exact h2
    | (injection h2 with _ _ h3; injection h3)
    | (injection h1 with _ h4 _; injection h4 with _ h5; injection h5 with h6; simp at h6; done)

/-- The label that names an element type is not `allocated`. -/
private theorem elemLabel_ne (m : LMonoTy) : elemLabel m ≠ "allocated" := by
  intro h
  have h := congrArg (fun s : String => s.toList.take 4) h
  simp [elemLabel, String.toList_append] at h

/-- A command that is no assertion heads the lowering of an allocation only as its call. -/
private theorem newCmds_head {Γ : UnorderedProgram} {k : TypeName}
    {inits : List (FieldRef × Expr)} {md : MD} {c y : IRCmd} {t tl : List IRCmd}
    (hc : ∀ l e m, c ≠ .cmd (.assert l e m))
    (h : c :: t = (newChecks Γ k inits md).map .cmd ++ y :: tl) : c = y := by
  cases hn : newChecks Γ k inits md with
  | nil => rw [hn] at h; exact (List.cons.inj h).1
  | cons b bs =>
    obtain ⟨l, e, m, rfl⟩ := newChecks_assert b (by rw [hn]; exact List.mem_cons_self)
    rw [hn] at h
    exact absurd (List.cons.inj h).1 (hc l e m)

/-- The first command of the lowering of a command that names no variable with the prefix
`$heap` is no assumption that a variable is safe. -/
theorem head_notSafe {Γ : UnorderedProgram} {rv : List (String × LMonoTy)} {c y : IRCmd}
    {t : List IRCmd} (h : lowerCmd Γ rv c = .ok (y :: t)) (hc : CmdOff Γ c) (m : LMonoTy)
    (x : Core.Expression.Ident) (md : MD) :
    y ≠ assumeSafe m x md := by
  intro he
  subst he
  rcases lower_shape h with ⟨b, rfl, hl⟩ | ⟨_, _, _, _, _, -, -, hl⟩ | ⟨_, _, w, mw, dw, -, -, hl⟩ |
    ⟨_, _, _, _, _, -, hl⟩ | ⟨_, _, _, _, _, -, hl⟩ | ⟨_, _, _, _, _, -, hl⟩ | ⟨_, _, _, -, hl⟩ |
    ⟨_, _, _, _, -, hl⟩ | ⟨hl, hnc⟩
  · simp only [List.cons.injEq, assumeSafe, IRCmd.cmd.injEq] at hl
    obtain ⟨rfl, -⟩ := hl
    have hmem : (ident heapVar, (none : Option LMonoTy)) ∈ (entryAllocatedT x m).freeVars := by
      unfold entryAllocatedT safeT
      split <;> simp [orT, isNullT, nullableValueT, WFLFunc.opExpr, LFunc.opExpr,
        LFuncDefined.opExpr, allocatedT, apiCall, mkApp, mkFvar, LExpr.freeVars,
        readHeapVar, heapVar, ident]
    have hq2 := hc.1 (entryAllocatedT x m) (by simp [IRCmd.exprs]) (ident heapVar) none (by
      simp only [eraseExpr, LExpr.freeVars_replaceUserProvidedType, List.mem_map]
      exact ⟨_, hmem, rfl⟩)
    exact hq2 pfx_heapVar
  all_goals first
    | (simp only [List.cons.injEq] at hl; exact hnc _ hl.1.symm)
    | (simp [assumeSafe] at hl; done)
    | (have he := newCmds_head (fun _ _ _ h => by simp [assumeSafe] at h) hl
       simp [assumeSafe] at he; done)
    | (simp [setTo, assumeSafe, lengthCmds, newArrayCmds] at hl; done)
    | (simp only [assumeSafe, readElemCmds, writeElemCmds, List.cons_append, List.cons.injEq,
        IRCmd.cmd.injEq, Cmd.assume.injEq] at hl
       exact elemLabel_ne _ hl.1.1.symm)
    | (simp only [assumeSafe, readFieldCmds] at hl
       split at hl <;> simp only [List.cons_append, List.nil_append, List.cons.injEq,
         IRCmd.cmd.injEq, Cmd.assume.injEq, reduceCtorEq, false_and] at hl
       have hv := safeT_val hl.1.2.1
       simp [mkFvar, readT, apiCall, mkApp] at hv)
    | (rcases checkOf_cases Γ (mangle (fieldDeclTy dw)) w mw with hk | ⟨_, _, hk⟩ <;>
        rw [writeCmds, hk] at hl <;> simp [assumeSafe, writeSet, setTo] at hl)

/-- A read of a field determines the field constant read. -/
theorem readT_inj {t₁ t₂ : LMonoTy} {h o f₁ f₂ : Expr} (he : readT t₁ h o f₁ = readT t₂ h o f₂) :
    f₁ = f₂ := by
  simp only [readT, apiCall, mkApp, List.foldl] at he
  injection he with _ _ hf

/-- A write of a field determines the field constant written and the value. -/
theorem writeT_inj {t₁ t₂ : LMonoTy} {h o f₁ f₂ e₁ e₂ : Expr}
    (he : writeT t₁ h o f₁ e₁ = writeT t₂ h o f₂ e₂) : f₁ = f₂ ∧ e₁ = e₂ := by
  simp only [writeT, apiCall, mkApp, List.foldl] at he
  injection he with _ hl he
  injection hl with _ _ hf
  exact ⟨hf, he⟩

/-- The tag constant of a class determines the class. -/
theorem tagConst_inj {c₁ c₂ : TypeName} (he : tagConst c₁ = tagConst c₂) : c₁ = c₂ := by
  simp only [tagConst] at he
  injection he with _ hn
  injection hn with hn
  have hq3 := congrArg String.toList hn
  simp only [toString, String.toList_append] at hq3
  exact String.toList_injective (List.append_cancel_right hq3)

/-- The lowering of a command is never empty. -/
theorem lower_ne_nil {Γ : UnorderedProgram} {rv : List (String × LMonoTy)}
    {c : IRCmd} {l : List IRCmd}
    (h : lowerCmd Γ rv c = .ok l) : l ≠ [] := by
  rcases lower_shape h with ⟨_, -, rfl⟩ | ⟨_, _, _, _, _, -, -, rfl⟩ | ⟨_, _, _, _, _, -, -, rfl⟩ |
    ⟨_, _, _, _, _, -, rfl⟩ | ⟨_, _, _, _, _, -, rfl⟩ | ⟨_, _, _, _, _, -, rfl⟩ | ⟨_, _, _, -, rfl⟩ |
    ⟨_, _, _, _, -, rfl⟩ | ⟨rfl, -⟩ <;>
    simp [readFieldCmds, writeCmds, readElemCmds, writeElemCmds, lengthCmds, newArrayCmds]

/-- The field reads and writes of a program whose field names have no `.` name the field by
its constant. -/
@[expose] def FieldsDotFree (Γ : UnorderedProgram) : Prop :=
  ∀ r d, Γ.findField? r = some d → '.' ∉ r.field.toList

/-- The lowering of commands that name no variable with the prefix `$heap` starts with no
assumption that a variable is safe. -/
theorem flatten_notSafe {Γ : UnorderedProgram} {rv : List (String × LMonoTy)} :
    ∀ {cs : List IRCmd} {css : List (List IRCmd)},
      List.Rel₂ (fun c l => lowerCmd Γ rv c = .ok l) cs css → (∀ c ∈ cs, CmdOff Γ c) →
      ∀ y t, css.flatten = y :: t → ∀ m x md, y ≠ assumeSafe m x md
  | _, _, .nil, _, _, _, h => nomatch h
  | c :: _, l :: _, .cons hl _, ho, y, t, h => by
    obtain ⟨y', t', rfl⟩ := List.exists_cons_of_ne_nil (lower_ne_nil hl)
    simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact head_notSafe hl (ho c (.head _))

/-- The lowered blocks of the body `b`. -/
theorem lowered_blocks {Γ : UnorderedProgram}
    {refIns refPars : List (Core.Expression.Ident × LMonoTy)}
    {b b' : Body} (h : lowerBody Γ refIns refPars b = .ok b') :
    ∃ blocks, b' = Body.mk (CFG.mk b'.cfg.entry ((b'.cfg.entry, BasicBlock.mk (entryDecls Γ refIns b)
        (.jump b.cfg.entry) .empty) :: blocks)) b.handlers b.isOpaque b.invariants ∧
      List.Rel₂ (fun (lb lb' : Label × LBlock) => lb'.1 = lb.1 ∧ ∃ css,
        List.Rel₂ (fun c l => lowerCmd Γ (bodyRefVars Γ refPars b) c = .ok l) lb.2.cmds css ∧
        lb'.2 = { lb.2 with cmds := css.flatten }) b.cfg.blocks blocks := by
  unfold lowerBody at h
  obtain ⟨blocks, hb, h⟩ := (Except.bind_is_ok _ _ _).mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  refine ⟨blocks, rfl, ?_⟩
  refine (mapM_except_rel₂ _ _ _ hb).imp fun {lb lb'} hl => ?_
  obtain ⟨cmds, hc, hl⟩ := (Except.bind_is_ok _ _ _).mp hl
  simp only [pure, Except.pure, Except.ok.injEq] at hl
  subst hl
  obtain ⟨css, hrel, rfl⟩ := flatMapM_except_ok _ _ _ hc
  exact ⟨rfl, css, hrel, rfl⟩

end -- public section

end Cortex.HeapExplicit
