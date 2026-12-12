/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicitCallsFrame
import Strata.Util.StringProps
import Strata.Util.ExceptProps
import all Init.Data.String.TakeDrop
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.SafeRefsProps
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.HeapExplicit
import all Strata.Languages.Cortex.HeapExplicitProps
import all Strata.Languages.Cortex.HeapExplicitSim
import all Strata.Languages.Cortex.HeapExplicitNew
import all Strata.Languages.Cortex.HeapExplicitCallsProc
import all Strata.Languages.Cortex.HeapExplicitCallsRel
import all Strata.Languages.Cortex.HeapExplicitCallsStep
import all Strata.Languages.Cortex.HeapExplicitCallsEvents
import all Strata.Languages.Cortex.HeapExplicitCallsCall
import all Strata.Languages.Cortex.HeapExplicitCallsEntry
import all Strata.Languages.Cortex.HeapExplicitCallsCallSim
import all Strata.Languages.Cortex.HeapExplicitCallsAbstract
import all Strata.Languages.Cortex.HeapExplicitCallsCmd
import all Strata.Languages.Cortex.HeapExplicitCallsFrame

/-! # The lowering of a body is injective

On the bodies of a program the pass accepts, whose commands name no variable with the prefix
`$heap` and whose field names have no `.`, the lowering is injective: each command the pass
inserts names a variable with the prefix `$heap` or follows a command it lowers, so the
lowered commands determine the commands they lower.

## Key results

- `fieldConst_inj`, `chunk_eq`, `lowerBody_inj`.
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

/-- The lowering of an element read (`lowerCmd_readElem`). -/
@[expose] def readElemCmds (Γ : UnorderedProgram) (x : Core.Expression.Ident) (a i : Expr)
    (m : LMonoTy) (md : MD) : List IRCmd :=
  [setTo objVar a md, .cmd (.assume (elemLabel m) trueT md), setTo idxVar i md,
    .cmd (.assert "index-out-of-range" inBoundsT md)] ++
  (if eraseMono Γ m = refTy then [.cmd (.assume "allocated" (nullOrAllocatedT (mkFvar heapVar)
    (elemAtT (eraseMono Γ m) (mkFvar heapVar) (mkFvar objVar) (mkFvar idxVar))) md)] else []) ++
  [.cast x (mangle m) (elemAtT (eraseMono Γ m) (mkFvar heapVar) (mkFvar objVar) (mkFvar idxVar))
    .assume md]

/-- The lowering of an element write (`lowerCmd_writeElem`). -/
@[expose] def writeElemCmds (Γ : UnorderedProgram) (a i v : Expr) (m : LMonoTy) (md : MD) :
    List IRCmd :=
  [setTo objVar a md, .cmd (.assume (elemLabel m) trueT md), setTo idxVar i md,
    .cmd (.assert "index-out-of-range" inBoundsT md), setTo elemValVar v md] ++
  (checkOf Γ true (mangle m) (mkFvar elemValVar) md).map .cmd ++
  [setTo heapVar (elemPutT (eraseMono Γ m) (mkFvar heapVar) (mkFvar objVar) (mkFvar idxVar)
    (mkFvar elemValVar)) md]

/-- The lowering of a length read (`lowerCmd_arrayLength`). -/
@[expose] def lengthCmds (x : Core.Expression.Ident) (a : Expr) (md : MD) : List IRCmd :=
  [setTo objVar a md, .cmd (.set x (.det (lengthT (mkFvar objVar))) md)]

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
theorem lower_shape {Γ : UnorderedProgram} {rv : List String} {c : IRCmd} {l : List IRCmd}
    (h : lowerCmd Γ rv c = .ok l) :
    (∃ b, c = .cmd b ∧ l = .cmd b :: nondetAssume Γ rv b) ∨
    (∃ x o r md d, c = .readField x o r md ∧ Γ.findField? r = some d ∧
      l = [setTo objVar o md] ++
        (if fieldMonoTy Γ d = refTy then [.cmd (.assume "allocated" (readAllocatedT r) md)]
          else []) ++
        [.cast x (mangle (fieldDeclTy d)) (readT (fieldMonoTy Γ d) (mkFvar heapVar)
          (mkFvar objVar) (fieldConst r (fieldMonoTy Γ d))) .assume md]) ∨
    (∃ o r e md d, c = .writeField o r e md ∧ Γ.findField? r = some d ∧
      l = [setTo objVar o md] ++ (checkOf Γ true (mangle (fieldDeclTy d)) e md).map .cmd ++
        [setTo heapVar (writeT (fieldMonoTy Γ d) (mkFvar heapVar) (mkFvar objVar)
          (fieldConst r (fieldMonoTy Γ d)) e) md]) ∨
    (∃ x k inits md tl, c = .new x k inits md ∧
      l = .call [ident heapVar, x] heapNewName [mkFvar heapVar, tagConst k] md :: tl) ∨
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
    obtain ⟨m, rfl, -, rfl⟩ := lowerCmd_writeElem h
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
theorem lower_shape_nonArr {Γ : UnorderedProgram} {rv : List String} {c : IRCmd} {l : List IRCmd}
    (h : lowerCmd Γ rv c = .ok l) (ha : ¬ ArrCmd c) :
    (∃ b, c = .cmd b ∧ l = .cmd b :: nondetAssume Γ rv b) ∨
    (∃ x o r md d, c = .readField x o r md ∧ Γ.findField? r = some d ∧
      l = [setTo objVar o md] ++
        (if fieldMonoTy Γ d = refTy then [.cmd (.assume "allocated" (readAllocatedT r) md)]
          else []) ++
        [.cast x (mangle (fieldDeclTy d)) (readT (fieldMonoTy Γ d) (mkFvar heapVar)
          (mkFvar objVar) (fieldConst r (fieldMonoTy Γ d))) .assume md]) ∨
    (∃ o r e md d, c = .writeField o r e md ∧ Γ.findField? r = some d ∧
      l = [setTo objVar o md] ++ (checkOf Γ true (mangle (fieldDeclTy d)) e md).map .cmd ++
        [setTo heapVar (writeT (fieldMonoTy Γ d) (mkFvar heapVar) (mkFvar objVar)
          (fieldConst r (fieldMonoTy Γ d)) e) md]) ∨
    (∃ x k inits md tl, c = .new x k inits md ∧
      l = .call [ident heapVar, x] heapNewName [mkFvar heapVar, tagConst k] md :: tl) ∨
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
is safe. -/
theorem nondet_cases (Γ : UnorderedProgram) (rv : List String) (b : Cmd Core.Expression) :
    nondetAssume Γ rv b = [] ∨ ∃ x md, nondetAssume Γ rv b = [assumeSafe x md] ∧
      ∀ rv', nondetAssume Γ rv' b = [] ∨ nondetAssume Γ rv' b = [assumeSafe x md] := by
  cases b with
  | init x t e md =>
    cases e
    · exact .inl rfl
    · simp only [nondetAssume]
      split
      · exact .inr ⟨x, md, rfl, fun _ => .inr rfl⟩
      · exact .inl rfl
  | set x e md =>
    cases e
    · exact .inl rfl
    · simp only [nondetAssume]
      split
      · exact .inr ⟨x, md, rfl, fun rv' => by split <;> simp⟩
      · exact .inl rfl
  | _ => exact .inl rfl

/-- A command that names no variable with the prefix `$heap` assigns none. -/
theorem setTo_off {Γ : UnorderedProgram} {x : String} {e : Expr} {md : MD}
    (hx : pfx.isPrefixOf x) (h : CmdOff Γ (setTo x e md)) : False :=
  h.2 x (by simp [setTo, assignedNames, ident]) hx

/-- A command that names no variable with the prefix `$heap` is no call that assigns `$heap`. -/
private theorem heapCall_off {Γ : UnorderedProgram} {x : Core.Expression.Ident} {f : String}
    {args : List Expr} {md : MD} (h : CmdOff Γ (.call [ident heapVar, x] f args md)) : False :=
  h.2 heapVar (by simp [assignedNames, ident]) pfx_heapVar

/-- The first command of the lowering of a command that names no variable with the prefix
`$heap` is no assumption that a variable is safe. -/
theorem head_notSafe {Γ : UnorderedProgram} {rv : List String} {c y : IRCmd} {t : List IRCmd}
    (h : lowerCmd Γ rv c = .ok (y :: t)) (hc : CmdOff Γ c) (x : Core.Expression.Ident) (md : MD) :
    y ≠ assumeSafe x md := by
  intro he
  subst he
  rcases lower_shape h with ⟨b, rfl, hl⟩ | ⟨_, _, _, _, _, -, -, hl⟩ | ⟨_, _, _, _, _, -, -, hl⟩ |
    ⟨_, _, _, _, _, -, hl⟩ | ⟨_, _, _, _, _, -, hl⟩ | ⟨_, _, _, _, _, -, hl⟩ | ⟨_, _, _, -, hl⟩ |
    ⟨_, _, _, _, -, hl⟩ | ⟨hl, hnc⟩
  · simp only [List.cons.injEq, assumeSafe, IRCmd.cmd.injEq] at hl
    obtain ⟨rfl, -⟩ := hl
    have hmem : (ident heapVar, (none : Option LMonoTy)) ∈ (entryAllocatedT x).freeVars := by
      simp [entryAllocatedT, nullOrAllocatedT, orT, WFLFunc.opExpr, LFunc.opExpr,
        LFuncDefined.opExpr, allocatedT, apiCall, mkApp, mkFvar, nullRef, LExpr.freeVars,
        readHeapVar, heapVar, ident]
    have hq2 := hc.1 (entryAllocatedT x) (by simp [IRCmd.exprs]) (ident heapVar) none (by
      simp only [eraseExpr, LExpr.freeVars_replaceUserProvidedType, List.mem_map]
      exact ⟨_, hmem, rfl⟩)
    exact hq2 pfx_heapVar
  all_goals first
    | (simp only [List.cons.injEq] at hl; exact hnc _ hl.1.symm)
    | (simp [setTo, assumeSafe] at hl; done)
    | (simp [setTo, assumeSafe, readElemCmds, writeElemCmds, lengthCmds, newArrayCmds] at hl; done)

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

/-- An assertion of a constraint is none, or one assertion. -/
theorem checkOf_cases (Γ : UnorderedProgram) (t : String) (e : Expr) (md : MD) :
    checkOf Γ true t e md = [] ∨ ∃ l p, checkOf Γ true t e md = [.assert l p md] := by
  simp only [checkOf]
  split
  · exact .inl rfl
  · exact .inr ⟨_, _, rfl⟩

/-- The lowering of a command is never empty. -/
theorem lower_ne_nil {Γ : UnorderedProgram} {rv : List String} {c : IRCmd} {l : List IRCmd}
    (h : lowerCmd Γ rv c = .ok l) : l ≠ [] := by
  rcases lower_shape h with ⟨_, -, rfl⟩ | ⟨_, _, _, _, _, -, -, rfl⟩ | ⟨_, _, _, _, _, -, -, rfl⟩ |
    ⟨_, _, _, _, _, -, rfl⟩ | ⟨_, _, _, _, _, -, rfl⟩ | ⟨_, _, _, _, _, -, rfl⟩ | ⟨_, _, _, -, rfl⟩ |
    ⟨_, _, _, _, -, rfl⟩ | ⟨rfl, -⟩ <;> simp [readElemCmds, writeElemCmds, lengthCmds, newArrayCmds]

/-- The first command of the lowering of a command that names no variable with the prefix
`$heap` assigns no `$heap`. -/
theorem head_notHeapSet {Γ : UnorderedProgram} {rv : List String} {c y : IRCmd} {t : List IRCmd}
    (h : lowerCmd Γ rv c = .ok (y :: t)) (hc : CmdOff Γ c) (E : Expr) (md : MD) :
    y ≠ setTo heapVar E md := by
  intro he
  subst he
  rcases lower_shape h with ⟨b, rfl, hl⟩ | ⟨_, _, _, _, _, -, -, hl⟩ | ⟨_, _, _, _, _, -, -, hl⟩ |
    ⟨_, _, _, _, _, -, hl⟩ | ⟨_, _, _, _, _, -, hl⟩ | ⟨_, _, _, _, _, -, hl⟩ | ⟨_, _, _, -, hl⟩ |
    ⟨_, _, _, _, -, hl⟩ | ⟨hl, hnc⟩
  · exact setTo_off pfx_heapVar ((List.cons.inj hl).1 ▸ hc)
  all_goals first
    | (simp only [List.cons.injEq] at hl; exact hnc _ hl.1.symm)
    | (simp [readElemCmds, writeElemCmds, lengthCmds, newArrayCmds, setTo, ident, objVar, heapVar,
        lenVar, readObjVar, readHeapVar] at hl; done)

/-- The lowering of commands that name no variable with the prefix `$heap` starts with no
assignment of `$heap`. -/
theorem flatten_notHeapSet {Γ : UnorderedProgram} {rv : List String} :
    ∀ {cs : List IRCmd} {css : List (List IRCmd)},
      List.Rel₂ (fun c l => lowerCmd Γ rv c = .ok l) cs css → (∀ c ∈ cs, CmdOff Γ c) →
      ∀ y t, css.flatten = y :: t → ∀ E md, y ≠ setTo heapVar E md
  | _, _, .nil, _, _, _, h => nomatch h
  | c :: _, l :: _, .cons hl _, ho, y, t, h => by
    obtain ⟨y', t', rfl⟩ := List.exists_cons_of_ne_nil (lower_ne_nil hl)
    simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact head_notHeapSet hl (ho c (.head _))

/-- The commands `L` start with no write of a field of a new object (`writeCmds`). -/
@[expose] def NoWrites (Γ : UnorderedProgram) (L : List IRCmd) : Prop :=
  ∀ r d e md T, L ≠ writeCmds Γ r d e md ++ T

/-- The lowering of commands that name no variable with the prefix `$heap` starts with no write of
a field of a new object: a write starts with an assertion and an assignment of `$heap`, or with
the assignment, and no lowered command starts with the assignment or is an assertion followed by
more commands. -/
theorem flatten_notWrites {Γ : UnorderedProgram} {rv : List String} {cs : List IRCmd}
    {css : List (List IRCmd)} (hr : List.Rel₂ (fun c l => lowerCmd Γ rv c = .ok l) cs css)
    (ho : ∀ c ∈ cs, CmdOff Γ c) : NoWrites Γ css.flatten := by
  intro r d e md T h
  simp only [writeCmds] at h
  rcases checkOf_cases Γ (mangle (fieldDeclTy d)) e md with h1 | ⟨l, p, h1⟩ <;>
    rw [h1] at h <;> simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append] at h
  · exact flatten_notHeapSet hr ho _ _ h _ _ rfl
  · cases hr with
    | nil => cases h
    | @cons c l₀ cs' css' hl hr' =>
      have ho' : ∀ c ∈ cs', CmdOff Γ c := fun c h => ho c (.tail _ h)
      rcases lower_shape hl with ⟨b, rfl, rfl⟩ | ⟨_, _, _, _, _, -, -, rfl⟩ |
        ⟨_, _, _, _, _, -, -, rfl⟩ | ⟨_, _, _, _, _, -, rfl⟩ | ⟨_, _, _, _, _, -, rfl⟩ |
        ⟨_, _, _, _, _, -, rfl⟩ | ⟨_, _, _, -, rfl⟩ | ⟨_, _, _, _, -, rfl⟩ | ⟨rfl, hnc⟩
      · simp only [List.flatten_cons, List.cons_append, List.cons.injEq, IRCmd.cmd.injEq] at h
        obtain ⟨rfl, h⟩ := h
        exact flatten_notHeapSet hr' ho' _ _ (by simpa [nondetAssume] using h) _ _ rfl
      all_goals first
        | (simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at h
           exact hnc _ h.1)
        | (simp [setTo, readElemCmds, writeElemCmds, lengthCmds, newArrayCmds] at h; done)

/-- The field reads and writes of a program whose field names have no `.` name the field by
its constant. -/
@[expose] def FieldsDotFree (Γ : UnorderedProgram) : Prop :=
  ∀ r d, Γ.findField? r = some d → '.' ∉ r.field.toList

/-- Two assignments are equal only with the same variable, value and metadata. -/
private theorem setTo_name {x y : String} {e e' : Expr} {md md' : MD}
    (h : setTo x e md = setTo y e' md') : x = y ∧ e = e' ∧ md = md' := by
  simp only [setTo, ident, IRCmd.cmd.injEq, Cmd.set.injEq, ExprOrNondet.det.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by injection h1, h2, h3⟩

/-- The commands that write a field with a value determine the field, of a name without `.`, the
value, and the commands that follow. -/
private theorem writeCmds_eq {Γ : UnorderedProgram} {r₁ r₂ : FieldRef} {d₁ d₂ : FieldDecl}
    {e₁ e₂ : Expr} {md : MD} {L₁ L₂ : List IRCmd} (hr₁ : '.' ∉ r₁.field.toList)
    (hr₂ : '.' ∉ r₂.field.toList)
    (h : writeCmds Γ r₁ d₁ e₁ md ++ L₁ = writeCmds Γ r₂ d₂ e₂ md ++ L₂) :
    r₁ = r₂ ∧ e₁ = e₂ ∧ L₁ = L₂ := by
  have key : ∀ {L₁ L₂ : List IRCmd}, setTo heapVar (writeT (fieldMonoTy Γ d₁) (mkFvar heapVar)
      (mkFvar objVar) (fieldConst r₁ (fieldMonoTy Γ d₁)) e₁) md :: L₁ = setTo heapVar
      (writeT (fieldMonoTy Γ d₂) (mkFvar heapVar) (mkFvar objVar)
        (fieldConst r₂ (fieldMonoTy Γ d₂)) e₂) md :: L₂ → r₁ = r₂ ∧ e₁ = e₂ ∧ L₁ = L₂ :=
    fun h => by
      obtain ⟨hs, rfl⟩ := List.cons.inj h
      obtain ⟨hf, rfl⟩ := writeT_inj (setTo_name hs).2.1
      exact ⟨(fieldConst_inj hr₁ hr₂ hf).1, rfl, rfl⟩
  simp only [writeCmds, List.append_assoc] at h
  rcases checkOf_cases Γ (mangle (fieldDeclTy d₁)) e₁ md with h1 | ⟨l₁, p₁, h1⟩ <;>
  rcases checkOf_cases Γ (mangle (fieldDeclTy d₂)) e₂ md with h2 | ⟨l₂, p₂, h2⟩ <;>
  rw [h1, h2] at h <;>
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at h
  · exact key h
  · simp [setTo] at h
  · simp [setTo] at h
  · exact key (List.cons.inj h).2

/-- The writes of the fields `fs` of a `new` with the initializers `inits`, at metadata `md`:
per field, the commands that write it with its initializer. -/
private abbrev NewWritesOf (inits : List (FieldRef × Expr)) (md : MD) (Γ : UnorderedProgram)
    (rd : FieldRef × FieldDecl) (ws : List IRCmd) : Prop :=
  ∃ e, inits.lookup rd.1 = some e ∧ ws = writeCmds Γ rd.1 rd.2 e md

/-- The initializers of the fields `fs`, in their order. -/
private abbrev initsOf (fs : List (FieldRef × FieldDecl)) (inits : List (FieldRef × Expr)) :
    List (FieldRef × Expr) :=
  fs.filterMap fun rd => (inits.lookup rd.1).map (rd.1, ·)

/-- The writes of the fields of two `new`s, of names without `.`, each followed by commands that
start with no write of a field (`NoWrites`), that are equal give the same fields the same values,
and the commands that follow are equal. -/
private theorem newWrites_eq {Γ : UnorderedProgram} {i₁ i₂ : List (FieldRef × Expr)} {md : MD} :
    ∀ {fs₁ fs₂ : List (FieldRef × FieldDecl)} {w₁ w₂ : List (List IRCmd)} {L₁ L₂ : List IRCmd},
      List.Rel₂ (NewWritesOf i₁ md Γ) fs₁ w₁ → List.Rel₂ (NewWritesOf i₂ md Γ) fs₂ w₂ →
      (∀ rd ∈ fs₁, '.' ∉ rd.1.field.toList) → (∀ rd ∈ fs₂, '.' ∉ rd.1.field.toList) →
      NoWrites Γ L₁ → NoWrites Γ L₂ → w₁.flatten ++ L₁ = w₂.flatten ++ L₂ →
      initsOf fs₁ i₁ = initsOf fs₂ i₂ ∧ L₁ = L₂
  | [], [], _, _, _, _, .nil, .nil, _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], _ :: _, _, _, _, _, .nil, .cons ⟨_, _, rfl⟩ _, _, _, m₁, _, h => by
    simp only [List.flatten_nil, List.nil_append, List.flatten_cons, List.append_assoc] at h
    exact absurd h (m₁ _ _ _ _ _)
  | _ :: _, [], _, _, _, _, .cons ⟨_, _, rfl⟩ _, .nil, _, _, _, m₂, h => by
    simp only [List.flatten_nil, List.nil_append, List.flatten_cons, List.append_assoc] at h
    exact absurd h.symm (m₂ _ _ _ _ _)
  | _ :: _, _ :: _, _, _, _, _, .cons ⟨e₁, he₁, rfl⟩ r₁, .cons ⟨e₂, he₂, rfl⟩ r₂, d₁, d₂, m₁,
      m₂, h => by
    simp only [List.flatten_cons, List.append_assoc] at h
    obtain ⟨hr, rfl, hL⟩ := writeCmds_eq (d₁ _ (.head _)) (d₂ _ (.head _)) h
    obtain ⟨hf, rfl⟩ := newWrites_eq r₁ r₂ (fun rd h => d₁ rd (.tail _ h))
      (fun rd h => d₂ rd (.tail _ h)) m₁ m₂ hL
    refine ⟨?_, rfl⟩
    simp only [initsOf, List.filterMap_cons, he₁, he₂, Option.map_some] at hf ⊢
    rw [hr, hf]

/-- The canonical initializers of a `new` are those of the fields it lists. -/
private theorem canon_listed (Γ : UnorderedProgram) (k : TypeName) (i : List (FieldRef × Expr)) :
    canonInits Γ k i = initsOf (listedFields Γ k i) i := by
  unfold canonInits listedFields initsOf
  induction newFields Γ k with
  | nil => rfl
  | cons rd fs ih => cases h : i.lookup rd.1 <;> simp [h, ih]

/-- The fields a `new` lists have names without `.` when its initializers do. -/
private theorem listed_dotFree {Γ : UnorderedProgram} {k : TypeName} {i : List (FieldRef × Expr)}
    (hi : (i.all fun ri => !ri.1.field.toList.contains '.') = true) :
    ∀ rd ∈ listedFields Γ k i, '.' ∉ rd.1.field.toList := fun rd hrd => by
  obtain ⟨e, he⟩ : ∃ e, (rd.1, e) ∈ i := by simpa using (List.mem_filter.mp hrd).2
  simpa using List.all_eq_true.mp hi _ he

/-- The label that names an element type determines it. -/
private theorem elemLabel_inj {m m' : LMonoTy} (h : elemLabel m = elemLabel m') : m = m' := by
  have h := congrArg String.toList h
  simp only [elemLabel, String.toList_append, String.toList_ofList, List.append_cancel_left_eq] at h
  exact (tyCode_inj (r := []) (r' := []) (by simpa using h)).1

/-- An array command (`ArrCmd`) and a command, both naming no variable with the prefix `$heap`,
whose lowerings, each followed by commands, are equal, are equal, and so are the commands that
follow. -/
private theorem arr_chunk_eq {Γ : UnorderedProgram} {rv₁ rv₂ : List String} {c₁ c₂ : IRCmd}
    {l₁ l₂ L₁ L₂ : List IRCmd} (h₁ : lowerCmd Γ rv₁ c₁ = .ok l₁)
    (h₂ : lowerCmd Γ rv₂ c₂ = .ok l₂) (o₁ : CmdOff Γ c₁) (o₂ : CmdOff Γ c₂) (ha : ArrCmd c₁)
    (he : l₁ ++ L₁ = l₂ ++ L₂) : c₁ = c₂ ∧ L₁ = L₂ := by
  have hO := pfx_isPrefixOf "$obj"
  have hL := pfx_isPrefixOf "$len"
  cases c₁ <;> try exact ha.elim
  all_goals first
    | obtain ⟨m₁, rfl, rfl⟩ := lowerCmd_readElem h₁
    | obtain ⟨m₁, rfl, -, rfl⟩ := lowerCmd_writeElem h₁
    | obtain rfl := lowerCmd_arrayLength h₁
    | obtain ⟨m₁, rfl, rfl⟩ := lowerCmd_newArray h₁
  all_goals
    rcases lower_shape h₂ with ⟨b₂, rfl, rfl⟩ |
      ⟨x₂, e₂, r₂, md₂, d₂, rfl, hd₂, rfl⟩ | ⟨e₂, r₂, w₂, md₂, d₂, rfl, hd₂, rfl⟩ |
      ⟨x₂, k₂, i₂', md₂, tl₂, rfl, rfl⟩ | ⟨x₂, a₂, i₂, m₂, md₂, rfl, rfl⟩ |
      ⟨a₂, i₂, v₂, m₂, md₂, rfl, rfl⟩ | ⟨x₂, a₂, md₂, rfl, rfl⟩ | ⟨x₂, m₂, n₂, md₂, rfl, rfl⟩ |
      ⟨rfl, hk₂⟩
  all_goals
    simp only [readElemCmds, writeElemCmds, lengthCmds, newArrayCmds, List.cons_append,
      List.append_assoc, List.nil_append, List.cons.injEq] at he
  all_goals first
    | exact (setTo_off hO (he.1.symm ▸ o₂)).elim
    | exact (setTo_off hL (he.1.symm ▸ o₂)).elim
    | exact (hk₂ _ he.1.symm).elim
    | (simp [setTo] at he; done)
    | (have h := (setTo_name he.1).1
       simp [objVar, readObjVar, lenVar] at h; done)
    | (obtain ⟨-, he⟩ := he
       first
         | ((repeat' split at he) <;>
              simp [setTo, trueT, readAllocatedT, nullOrAllocatedT, orT, mkApp] at he; done)
         | (rcases checkOf_cases Γ (mangle (fieldDeclTy d₂)) w₂ md₂ with hc | ⟨l, p, hc⟩ <;>
              rw [hc] at he <;> simp [setTo, trueT, writeT, lengthT, apiCall, mkApp] at he; done)
         | (simp [setTo, trueT] at he; done)
         | (split at he <;> simp [setTo, trueT] at he; done))
    | (obtain ⟨h1, h3, h4, -, h5⟩ := he
       obtain ⟨-, rfl, rfl⟩ := setTo_name h1
       simp only [IRCmd.cmd.injEq, Cmd.assume.injEq] at h3
       obtain rfl := elemLabel_inj h3.1
       obtain ⟨-, rfl, -⟩ := setTo_name h4
       split at h5 <;> simp only [List.cons_append, List.nil_append, List.cons.injEq,
         IRCmd.cast.injEq] at h5 <;> simp_all)
    | (obtain ⟨h1, h3, h4, -, h6, h5⟩ := he
       obtain ⟨-, rfl, rfl⟩ := setTo_name h1
       simp only [IRCmd.cmd.injEq, Cmd.assume.injEq] at h3
       obtain rfl := elemLabel_inj h3.1
       obtain ⟨-, rfl, -⟩ := setTo_name h4
       obtain ⟨-, rfl, -⟩ := setTo_name h6
       simp only [List.append_cancel_left_eq, List.cons.injEq] at h5
       exact ⟨rfl, h5.2⟩)
    | (obtain ⟨h1, h3, h5⟩ := he
       obtain ⟨-, rfl, rfl⟩ := setTo_name h1
       simp only [IRCmd.cmd.injEq, Cmd.set.injEq] at h3
       obtain ⟨rfl, -⟩ := h3
       exact ⟨rfl, h5⟩)
    | (obtain ⟨h1, -, h3, -, -, h5⟩ := he
       obtain ⟨-, rfl, rfl⟩ := setTo_name h1
       simp only [IRCmd.call.injEq, List.cons.injEq, true_and, and_true] at h3
       obtain ⟨hx, hn⟩ := h3
       subst hx
       obtain rfl := arrayTagName_inj
         (congrArg (fun e : Expr => match e with | .op _ k _ => k.name | _ => "") hn)
       exact ⟨rfl, h5⟩)

/-- Two commands that name no variable with the prefix `$heap` and whose `new`s have canonical
initializers (`newCanon`), whose lowerings, each followed by commands that start with no
assumption that a variable is safe and no write of a field (`NoWrites`), are equal, are equal,
and so are the commands that follow. -/
theorem chunk_eq {Γ : UnorderedProgram} (hdot : FieldsDotFree Γ) {rv₁ rv₂ : List String}
    {c₁ c₂ : IRCmd} {l₁ l₂ L₁ L₂ : List IRCmd} (h₁ : lowerCmd Γ rv₁ c₁ = .ok l₁)
    (h₂ : lowerCmd Γ rv₂ c₂ = .ok l₂) (o₁ : CmdOff Γ c₁) (o₂ : CmdOff Γ c₂)
    (q₁ : newCanon Γ c₁ = true) (q₂ : newCanon Γ c₂ = true)
    (n₁ : ∀ y t, L₁ = y :: t → ∀ x md, y ≠ assumeSafe x md)
    (n₂ : ∀ y t, L₂ = y :: t → ∀ x md, y ≠ assumeSafe x md) (m₁ : NoWrites Γ L₁)
    (m₂ : NoWrites Γ L₂) (he : l₁ ++ L₁ = l₂ ++ L₂) :
    c₁ = c₂ ∧ L₁ = L₂ := by
  by_cases ha₁ : ArrCmd c₁
  · exact arr_chunk_eq h₁ h₂ o₁ o₂ ha₁ he
  by_cases ha₂ : ArrCmd c₂
  · exact (arr_chunk_eq h₂ h₁ o₂ o₁ ha₂ he.symm).imp Eq.symm Eq.symm
  have hO := pfx_isPrefixOf "$obj"
  rcases lower_shape_nonArr h₁ ha₁ with ⟨b₁, rfl, rfl⟩ |
    ⟨x₁, e₁, r₁, md₁, d₁, rfl, hd₁, rfl⟩ | ⟨e₁, r₁, w₁, md₁, d₁, rfl, hd₁, rfl⟩ |
    ⟨x₁, k₁', i₁, md₁, tl₁, rfl, rfl⟩ | ⟨rfl, hk₁⟩ <;>
  rcases lower_shape_nonArr h₂ ha₂ with ⟨b₂, rfl, rfl⟩ |
    ⟨x₂, e₂, r₂, md₂, d₂, rfl, hd₂, rfl⟩ | ⟨e₂, r₂, w₂, md₂, d₂, rfl, hd₂, rfl⟩ |
    ⟨x₂, k₂', i₂, md₂, tl₂, rfl, rfl⟩ | ⟨rfl, hk₂⟩ <;>
  simp only [List.cons_append, List.append_assoc, List.nil_append, List.cons.injEq,
    IRCmd.cmd.injEq] at he
  all_goals first
    | exact (setTo_off hO (he.1 ▸ o₁)).elim
    | exact (setTo_off hO (he.1 ▸ o₂)).elim
    | exact (heapCall_off (he.1 ▸ o₁)).elim
    | exact (heapCall_off (he.1 ▸ o₂)).elim
    | exact (hk₂ _ he.1.symm).elim
    | exact (hk₁ _ he.1).elim
    | (simp [setTo] at he; done)
    | exact he
    | skip
  · obtain ⟨rfl, he⟩ := he
    refine ⟨rfl, ?_⟩
    rcases nondet_cases Γ rv₁ b₁ with h | ⟨x, md, h, hr⟩
    · rcases nondet_cases Γ rv₂ b₁ with h' | ⟨x', md', h', -⟩
      · simpa [h, h'] using he
      · rw [h, h'] at he
        exact absurd rfl (n₁ _ _ (by simpa using he) x' md')
    · rcases hr rv₂ with h' | h'
      · rw [h, h'] at he
        exact absurd rfl (n₂ _ _ (by simpa using he.symm) x md)
      · simpa [h, h'] using he
  · obtain ⟨h1, he⟩ := he
    obtain ⟨-, rfl, rfl⟩ := setTo_name h1
    have hcast : ∀ {x₁ x₂ : Core.Expression.Ident} {T₁ T₂ : String} {E₁ E₂ : Expr},
        IRCmd.cast x₁ T₁ E₁ .assume md₁ = IRCmd.cast x₂ T₂ E₂ .assume md₁ →
        x₁ = x₂ ∧ E₁ = E₂ := fun h => by simp only [IRCmd.cast.injEq] at h; exact ⟨h.1, h.2.2.1⟩
    have hfin : ∀ {x₁' x₂' : Core.Expression.Ident} {T₁ T₂ : String},
        IRCmd.cast x₁' T₁ (readT (fieldMonoTy Γ d₁) (mkFvar heapVar) (mkFvar objVar)
          (fieldConst r₁ (fieldMonoTy Γ d₁))) .assume md₁ =
        IRCmd.cast x₂' T₂ (readT (fieldMonoTy Γ d₂) (mkFvar heapVar) (mkFvar objVar)
          (fieldConst r₂ (fieldMonoTy Γ d₂))) .assume md₁ → x₁' = x₂' ∧ r₁ = r₂ := fun h => by
      obtain ⟨hx, hE⟩ := hcast h
      exact ⟨hx, (fieldConst_inj (hdot r₁ d₁ hd₁) (hdot r₂ d₂ hd₂) (readT_inj hE)).1⟩
    split at he <;> split at he <;>
      simp only [List.cons_append, List.nil_append, List.cons.injEq, reduceCtorEq,
        false_and, IRCmd.cmd.injEq] at he
    all_goals
      obtain ⟨hc, rfl⟩ : _ ∧ L₁ = L₂ := by first | exact he | exact he.2
      obtain ⟨rfl, rfl⟩ := hfin hc
      exact ⟨rfl, rfl⟩
  · obtain ⟨-, he⟩ := he
    split at he <;>
      rcases checkOf_cases Γ (mangle (fieldDeclTy d₂)) w₂ md₂ with hc | ⟨l, p, hc⟩ <;>
      rw [hc] at he <;> simp [setTo] at he
  · obtain ⟨-, he⟩ := he
    rcases checkOf_cases Γ (mangle (fieldDeclTy d₁)) w₁ md₁ with hc | ⟨l, p, hc⟩ <;>
      rw [hc] at he <;> split at he <;> simp [setTo] at he
  · obtain ⟨h1, he⟩ := he
    simp only [setTo, IRCmd.cmd.injEq, Cmd.set.injEq, ExprOrNondet.det.injEq, true_and] at h1
    obtain ⟨rfl, rfl⟩ := h1
    have hfin : ∀ {L₁ L₂ : List IRCmd}, setTo heapVar (writeT (fieldMonoTy Γ d₁) (mkFvar heapVar)
        (mkFvar objVar) (fieldConst r₁ (fieldMonoTy Γ d₁)) w₁) md₁ :: L₁ =
        setTo heapVar (writeT (fieldMonoTy Γ d₂) (mkFvar heapVar) (mkFvar objVar)
          (fieldConst r₂ (fieldMonoTy Γ d₂)) w₂) md₁ :: L₂ →
        IRCmd.writeField e₁ r₁ w₁ md₁ = .writeField e₁ r₂ w₂ md₁ ∧ L₁ = L₂ := fun h => by
      simp only [List.cons.injEq, setTo, IRCmd.cmd.injEq, Cmd.set.injEq, ExprOrNondet.det.injEq,
        true_and, and_true] at h
      obtain ⟨hw, rfl⟩ := h
      obtain ⟨hf, rfl⟩ := writeT_inj hw
      obtain ⟨rfl, -⟩ := fieldConst_inj (hdot r₁ d₁ hd₁) (hdot r₂ d₂ hd₂) hf
      exact ⟨rfl, rfl⟩
    rcases checkOf_cases Γ (mangle (fieldDeclTy d₁)) w₁ md₁ with hc₁ | ⟨l₁, p₁, hc₁⟩ <;>
    rcases checkOf_cases Γ (mangle (fieldDeclTy d₂)) w₂ md₁ with hc₂ | ⟨l₂, p₂, hc₂⟩ <;>
    rw [hc₁, hc₂] at he <;>
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at he
    · exact hfin he
    · simp [setTo] at he
    · simp [setTo] at he
    · exact hfin (List.cons.inj he).2
  · obtain ⟨h2, he⟩ := he
    obtain ⟨hl, -, ha, hm⟩ := IRCmd.call.inj h2
    obtain ⟨-, hl⟩ := List.cons.inj hl
    obtain ⟨-, ha⟩ := List.cons.inj ha
    obtain ⟨hk, -⟩ := List.cons.inj ha
    obtain ⟨hx, -⟩ := List.cons.inj hl
    subst hm hx
    obtain rfl := tagConst_inj hk
    obtain ⟨ws₁, hw₁, ht₁⟩ := lowerCmd_new h₁
    obtain ⟨ws₂, hw₂, ht₂⟩ := lowerCmd_new h₂
    simp only [List.cons.injEq, true_and] at ht₁ ht₂
    subst ht₁ ht₂
    replace he := (List.cons.inj he).2
    simp only [newCanon, Bool.and_eq_true, decide_eq_true_eq] at q₁ q₂
    obtain ⟨hf, rfl⟩ := newWrites_eq hw₁ hw₂ (listed_dotFree q₁.2) (listed_dotFree q₂.2) m₁ m₂ he
    rw [q₁.1, q₂.1, canon_listed, canon_listed, hf]
    exact ⟨rfl, rfl⟩


/-- The lowering of commands that name no variable with the prefix `$heap` starts with no
assumption that a variable is safe. -/
theorem flatten_notSafe {Γ : UnorderedProgram} {rv : List String} :
    ∀ {cs : List IRCmd} {css : List (List IRCmd)},
      List.Rel₂ (fun c l => lowerCmd Γ rv c = .ok l) cs css → (∀ c ∈ cs, CmdOff Γ c) →
      ∀ y t, css.flatten = y :: t → ∀ x md, y ≠ assumeSafe x md
  | _, _, .nil, _, _, _, h => nomatch h
  | c :: _, l :: _, .cons hl _, ho, y, t, h => by
    obtain ⟨y', t', rfl⟩ := List.exists_cons_of_ne_nil (lower_ne_nil hl)
    simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact head_notSafe hl (ho c (.head _))

/-- Commands that name no variable with the prefix `$heap`, whose `new`s have canonical
initializers (`newCanon`), and that have the same lowering are equal. -/
theorem cmds_inj {Γ : UnorderedProgram} (hdot : FieldsDotFree Γ) {rv₁ rv₂ : List String} :
    ∀ {cs₁ cs₂ : List IRCmd} {css₁ css₂ : List (List IRCmd)},
      List.Rel₂ (fun c l => lowerCmd Γ rv₁ c = .ok l) cs₁ css₁ →
      List.Rel₂ (fun c l => lowerCmd Γ rv₂ c = .ok l) cs₂ css₂ →
      (∀ c ∈ cs₁, CmdOff Γ c ∧ newCanon Γ c = true) →
      (∀ c ∈ cs₂, CmdOff Γ c ∧ newCanon Γ c = true) → css₁.flatten = css₂.flatten → cs₁ = cs₂
  | _, _, _, _, .nil, .nil, _, _, _ => rfl
  | _, _, _, _, .nil, .cons hl _, _, _, he => by
    simp only [List.flatten_nil, List.flatten_cons] at he
    exact absurd (List.append_eq_nil_iff.mp he.symm).1 (lower_ne_nil hl)
  | _, _, _, _, .cons hl _, .nil, _, _, he => by
    simp only [List.flatten_nil, List.flatten_cons] at he
    exact absurd (List.append_eq_nil_iff.mp he).1 (lower_ne_nil hl)
  | c₁ :: t₁, c₂ :: t₂, _ :: _, _ :: _, .cons hl₁ hr₁, .cons hl₂ hr₂, ho₁, ho₂, he => by
    simp only [List.flatten_cons] at he
    have ht₁ : ∀ c ∈ t₁, CmdOff Γ c ∧ newCanon Γ c = true := fun c h => ho₁ c (.tail _ h)
    have ht₂ : ∀ c ∈ t₂, CmdOff Γ c ∧ newCanon Γ c = true := fun c h => ho₂ c (.tail _ h)
    obtain ⟨rfl, hL⟩ := chunk_eq hdot hl₁ hl₂ (ho₁ _ (.head _)).1 (ho₂ _ (.head _)).1
      (ho₁ _ (.head _)).2 (ho₂ _ (.head _)).2 (flatten_notSafe hr₁ fun c h => (ht₁ c h).1)
      (flatten_notSafe hr₂ fun c h => (ht₂ c h).1) (flatten_notWrites hr₁ fun c h => (ht₁ c h).1)
      (flatten_notWrites hr₂ fun c h => (ht₂ c h).1) he
    rw [cmds_inj hdot hr₁ hr₂ ht₁ ht₂ hL]

/-- The lowered blocks of the body `b`. -/
theorem lowered_blocks {Γ : UnorderedProgram} {refIns refPars : List Core.Expression.Ident}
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

/-- **The lowering is injective** on bodies that name no variable with the prefix `$heap` and
whose `new`s have canonical initializers (`newCanon`), in a program whose field names have no
`.`. -/
theorem lowerBody_inj {Γ : UnorderedProgram} (hdot : FieldsDotFree Γ)
    {r₁ q₁ r₂ q₂ : List Core.Expression.Ident} {b₁ b₂ b' : Body}
    (h₁ : lowerBody Γ r₁ q₁ b₁ = .ok b') (h₂ : lowerBody Γ r₂ q₂ b₂ = .ok b')
    (o₁ : ∀ lb ∈ b₁.cfg.blocks, ∀ c ∈ lb.2.cmds, CmdOff Γ c)
    (o₂ : ∀ lb ∈ b₂.cfg.blocks, ∀ c ∈ lb.2.cmds, CmdOff Γ c)
    (n₁ : ∀ lb ∈ b₁.cfg.blocks, ∀ c ∈ lb.2.cmds, newCanon Γ c = true)
    (n₂ : ∀ lb ∈ b₂.cfg.blocks, ∀ c ∈ lb.2.cmds, newCanon Γ c = true) : b₁ = b₂ := by
  obtain ⟨bl₁, he₁, hr₁⟩ := lowered_blocks h₁
  obtain ⟨bl₂, he₂, hr₂⟩ := lowered_blocks h₂
  have he := he₁.symm.trans he₂
  obtain ⟨⟨e₁, bs₁⟩, hs₁, op₁, iv₁⟩ := b₁
  obtain ⟨⟨e₂, bs₂⟩, hs₂, op₂, iv₂⟩ := b₂
  injection he with hcfg hhs hop hiv
  injection hcfg with _ hbl
  injection hbl with hhd htl
  injection hhd with _ hblk
  injection hblk with hdec htr
  clear hdec
  simp only [TransferCmd.jump_eq_condGoto] at htr
  injection htr with _ he'
  simp only at he' hhs hop hiv htl
  subst he' hhs hop hiv htl
  simp only [Body.mk.injEq, CFG.mk.injEq, true_and, and_true]
  clear he₁ he₂ h₁ h₂
  simp only at hr₁ hr₂ o₁ o₂ n₁ n₂
  generalize bodyRefVars Γ q₁ _ = rv₁ at hr₁
  generalize bodyRefVars Γ q₂ _ = rv₂ at hr₂
  induction hr₁ generalizing bs₂ with
  | nil => cases hr₂; rfl
  | @cons lb₁ lb' _ _ hh₁ _ ih =>
    cases hr₂ with
    | @cons lb₂ _ _ _ hh₂ hr₂' =>
      obtain ⟨hl₁, css₁, hc₁, hb₁⟩ := hh₁
      obtain ⟨hl₂, css₂, hc₂, hb₂⟩ := hh₂
      have hb := hb₁.symm.trans hb₂
      have hcmds := cmds_inj hdot hc₁ hc₂ (fun c h => ⟨o₁ lb₁ (.head _) c h, n₁ lb₁ (.head _) c h⟩)
        (fun c h => ⟨o₂ lb₂ (.head _) c h, n₂ lb₂ (.head _) c h⟩)
        (congrArg (·.cmds) hb)
      have hblk : lb₁.2 = lb₂.2 := by
        have ht := congrArg (·.transfer) hb
        have hm := congrArg (·.md) hb
        rcases lb₁ with ⟨_, c₁, t₁, m₁⟩
        rcases lb₂ with ⟨_, c₂, t₂, m₂⟩
        simp only at ht hm hcmds ⊢
        rw [hcmds, ht, hm]
      rw [ih (fun lb h c hc => o₁ lb (.tail _ h) c hc) (fun lb h c hc => n₁ lb (.tail _ h) c hc) _
        (fun lb h c hc => o₂ lb (.tail _ h) c hc) (fun lb h c hc => n₂ lb (.tail _ h) c hc) hr₂']
      rw [List.cons.injEq]
      exact ⟨Prod.ext (hl₁.symm.trans hl₂) hblk, rfl⟩

end -- public section

end Cortex.HeapExplicit
