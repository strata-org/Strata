/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.NamesAvoid

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.LoopElim
import all Strata.Transform.CoreTransformProps
import Strata.Languages.Core.Analysis.WPPipelineSoundness.InternalNamesSubset
import Strata.Languages.Core.ProgramProps
import Strata.Languages.Core.CoreGenProps
import all Strata.Transform.LoopElimProps
import all Strata.Transform.LoopElim
import all Strata.Transform.CoreTransform
import all Strata.Languages.Core.Program
import all Strata.Languages.Core.NameSets
import all Strata.Languages.Core.CoreGen
import all Strata.Languages.Core.MarkerLabels
import all Strata.DL.Imperative.Stmt
import all Strata.Languages.Core.Statement

/-! # The block labels of loop elimination's output do not shadow each other

The encoding of a loop numbered `n` adds two blocks, labelled `havocLabel n` and `arbLabel n`, the
second enclosing the loop's body. Loop elimination draws `n` from the generator, which never draws
a number twice, and labels under a prefix that no internal name of the program starts with
(`LoopElim.chosenPrefix`). So when no block of a procedure body is labelled like an enclosing block
(`BlockLabelsOK`), as type checking ensures (`blockLabelsOK_of_wt`), none of its output is
(`loopElimPhase_labelsOK`), from a well-formed generator.

Key definitions: `havocLabel`, `arbLabel`, `StmtLabelsOK`, `BlockLabelsOK`, `StmtHasLabel`,
`LabOK`, `DeclLabels`, `NoShadow`.
Key theorems: `StmtLabelsOK.relabel`, `blockLabelsOK_of_wt`, `loopPassive_labelsOK`,
`loopPassive_labels_inv`, `mem_internalNames_of_hasLabel`, `loopElim_labels`,
`loopElimPhase_labelsOK`, `havocLabel_ne_arbLabel`, `LabOK.mono`, `DeclLabels.mono`. -/

public section

namespace Core.Specification.Analysis.WPPipeline.LoopElim

open Core Imperative Lambda

variable {lp : String}

/-! ## The labels of the encoding -/

/-- The label of the havoc block of the encoding of loop `n` under the label prefix `lp`. -/
@[expose] def havocLabel (lp n : String) : String := s!"{loopElimBlockPrefix lp}havoc_{n}"

/-- The label of the block of the encoding of loop `n` under the label prefix `lp` that encloses
    the loop's body. -/
@[expose] def arbLabel (lp n : String) : String :=
  s!"{loopElimBlockPrefix lp}arbitrary_iter_facts_{n}"

/-- The characters of the havoc-block label of loop `n` are those of the block prefix of `lp`,
    then `havoc_`, then those of `n`. -/
private theorem havocLabel_toList (n : String) :
    (havocLabel lp n).toList =
      (loopElimBlockPrefix lp).toList ++ "havoc_".toList ++ n.toList := by
  simp [havocLabel, toString]

/-- The characters of the body-block label of loop `n` are those of the block prefix of `lp`,
    then `arbitrary_iter_facts_`, then those of `n`. -/
private theorem arbLabel_toList (n : String) :
    (arbLabel lp n).toList =
      (loopElimBlockPrefix lp).toList ++ "arbitrary_iter_facts_".toList ++ n.toList := by
  simp [arbLabel, toString]

/-- Under one label prefix, loops with the same havoc-block label have the same name. -/
private theorem havocLabel_inj {n m : String} (h : havocLabel lp n = havocLabel lp m) : n = m := by
  simpa [havocLabel, toString] using h

/-- Under one label prefix, loops with the same body-block label have the same name. -/
private theorem arbLabel_inj {n m : String} (h : arbLabel lp n = arbLabel lp m) : n = m := by
  simpa [arbLabel, toString] using h

/-- Under one label prefix, no havoc-block label of a loop is the body-block label of a loop. -/
theorem havocLabel_ne_arbLabel (n m : String) : havocLabel lp n ≠ arbLabel lp m := fun h => by
  have h' := congrArg String.toList h
  rw [havocLabel_toList, arbLabel_toList, List.append_assoc, List.append_assoc] at h'
  simp [show "havoc_".toList = 'h' :: "avoc_".toList by decide,
    show "arbitrary_iter_facts_".toList = 'a' :: "rbitrary_iter_facts_".toList by decide] at h'

/-- The two labels of the encoding of loop `n` under the label prefix `lp` start with `pfx` when
    `pfx` is a prefix of `loopElimBlockPrefix lp`. -/
private theorem labels_startsWith {pfx : String}
    (hp : pfx.toList <+: (loopElimBlockPrefix lp).toList)
    (n : String) :
    (havocLabel lp n).startsWith pfx = Bool.true ∧ (arbLabel lp n).startsWith pfx = Bool.true := by
  simp only [String.startsWith_string_iff, havocLabel_toList, arbLabel_toList, List.append_assoc]
  exact ⟨hp.trans (List.prefix_append _ _), hp.trans (List.prefix_append _ _)⟩

/-! ## Labels that do not shadow enclosing ones -/

mutual
/-- `s`, enclosed by the blocks labelled `L`, labels each of its blocks with a label `A` accepts
    and that labels none of the blocks enclosing it. -/
inductive StmtLabelsOK (A : String → Prop) : List String → Statement → Prop where
  | cmd {L : List String} (c : Command) : StmtLabelsOK A L (.cmd c)
  | exit {L : List String} (l : String) (md : MetaData Expression) :
      StmtLabelsOK A L (.exit l md)
  | block {L : List String} {l : String} {ss : List Statement} {md : MetaData Expression} :
      A l → l ∉ L → BlockLabelsOK A (l :: L) ss → StmtLabelsOK A L (.block l ss md)
  | ite {L : List String} {c : ExprOrNondet Expression} {t e : List Statement}
      {md : MetaData Expression} :
      BlockLabelsOK A L t → BlockLabelsOK A L e → StmtLabelsOK A L (.ite c t e md)
  | loop {L : List String} {g : ExprOrNondet Expression} {m : Option Expression.Expr}
      {inv : List (String × Expression.Expr)} {b : List Statement} {md : MetaData Expression} :
      BlockLabelsOK A L b → StmtLabelsOK A L (.loop g m inv b md)

/-- `StmtLabelsOK` of every statement of the list. -/
inductive BlockLabelsOK (A : String → Prop) : List String → List Statement → Prop where
  | nil {L : List String} : BlockLabelsOK A L []
  | cons {L : List String} {s : Statement} {ss : List Statement} :
      StmtLabelsOK A L s → BlockLabelsOK A L ss → BlockLabelsOK A L (s :: ss)
end

mutual
/-- **`StmtLabelsOK` for a weaker predicate on labels and fewer enclosing labels**: an enclosing
    label of the second list that the first predicate accepts is in the first list. -/
private theorem StmtLabelsOK.relabel {A A' : String → Prop} (hA : ∀ l, A l → A' l) :
    ∀ {L L' : List String} {s : Statement}, StmtLabelsOK A L s →
      (∀ l, A l → l ∈ L' → l ∈ L) → StmtLabelsOK A' L' s
  | _, _, _, .cmd c, _ => .cmd c
  | _, _, _, .exit l md, _ => .exit l md
  | _, _, _, .block ha hl hb, hL => .block (hA _ ha) (fun h => hl (hL _ ha h))
      (BlockLabelsOK.relabel hA hb fun x hx h =>
        List.mem_cons.2 ((List.mem_cons.1 h).imp_right (hL x hx)))
  | _, _, _, .ite ht he, hL =>
    .ite (BlockLabelsOK.relabel hA ht hL) (BlockLabelsOK.relabel hA he hL)
  | _, _, _, .loop hb, hL => .loop (BlockLabelsOK.relabel hA hb hL)

/-- **A list keeps its block labels apart from the enclosing ones under a weaker predicate and
    fewer enclosing labels** (`BlockLabelsOK`): an enclosing label of the second list that the
    first predicate accepts is in the first list. -/
theorem BlockLabelsOK.relabel {A A' : String → Prop} (hA : ∀ l, A l → A' l) :
    ∀ {L L' : List String} {ss : List Statement}, BlockLabelsOK A L ss →
      (∀ l, A l → l ∈ L' → l ∈ L) → BlockLabelsOK A' L' ss
  | _, _, _, .nil, _ => .nil
  | _, _, _, .cons hs hr, hL =>
    .cons (StmtLabelsOK.relabel hA hs hL) (BlockLabelsOK.relabel hA hr hL)
end

/-- A list that labels its blocks apart from the enclosing labels with labels `A` accepts
    (`BlockLabelsOK`) does so for every predicate weaker than `A`. -/
private theorem BlockLabelsOK.mono {A A' : String → Prop} (hA : ∀ l, A l → A' l) {L : List String}
    {ss : List Statement} (h : BlockLabelsOK A L ss) : BlockLabelsOK A' L ss :=
  h.relabel hA fun _ _ h => h

/-- Two lists that label their blocks apart from the enclosing labels `L` with labels `A` accepts
    (`BlockLabelsOK`) have a concatenation that does so. -/
private theorem BlockLabelsOK.append {A : String → Prop} {L : List String} :
    ∀ {a b : List Statement}, BlockLabelsOK A L a → BlockLabelsOK A L b → BlockLabelsOK A L (a ++ b)
  | _, _, .nil, hb => hb
  | _, _, .cons hs hr, hb => .cons hs (hr.append hb)

/-- A list of commands has `BlockLabelsOK`: it has no block, so it labels no block with a label
    that `A` rejects or that labels an enclosing block. -/
private theorem blockLabelsOK_cmds {A : String → Prop} {L : List String} :
    ∀ {l : List Statement}, (∀ s ∈ l, ∃ c, s = .cmd c) → BlockLabelsOK A L l
  | [], _ => .nil
  | s :: l, h => by
    obtain ⟨c, rfl⟩ := h s List.mem_cons_self
    exact .cons (.cmd c) (blockLabelsOK_cmds fun s hs => h s (List.mem_cons_of_mem _ hs))

/-- The encoding of a loop adds blocks only with the labels `havocLabel` and `arbLabel` of its
    number. -/
private theorem encoding_cmds (n : String) (g : ExprOrNondet Expression) (M : List Expression.Ident)
    (md : MetaData Expression) :
    (∀ s ∈ (M.map fun x => Stmt.cmd (P := Expression)
      (HasHavoc.havoc (P := Expression) (CmdT := Command) x md)), ∃ c, s = .cmd c) ∧
    (∀ s ∈ LoopElim.enterAssume (C := Command) n g md, ∃ c, s = .cmd c) ∧
    (∀ s ∈ LoopElim.exitAssume (C := Command) n g md, ∃ c, s = .cmd c) := by
  refine ⟨fun s hs => (List.mem_map.1 hs).elim fun _ h => ⟨_, h.2.symm⟩, fun s hs => ?_,
    fun s hs => ?_⟩
  all_goals cases g <;> simp only [LoopElim.enterAssume, LoopElim.exitAssume,
    List.mem_singleton] at hs <;> exact ⟨_, hs⟩

/-- **The encoding of a loop numbered `n` labels its blocks soundly** (`StmtLabelsOK`), that is,
    it labels each of its blocks with a label `A` accepts and that labels no enclosing block, when
    its body does so inside the block labelled `arbLabel n`, and the two labels of `n` are accepted
    and do not label an enclosing block. -/
theorem loopPassive_labelsOK {A : String → Prop} {L : List String} {n : String}
    {g : ExprOrNondet Expression} {M : List Expression.Ident} {b : List Statement}
    {md : MetaData Expression} (hA₁ : A (havocLabel lp n)) (hA₂ : A (arbLabel lp n))
    (h₁ : havocLabel lp n ∉ L) (h₂ : arbLabel lp n ∉ L)
    (hb : BlockLabelsOK A (arbLabel lp n :: L) b) :
    StmtLabelsOK A L (Stmt.loopPassive lp n g M b md) := by
  obtain ⟨hM, hen, hex⟩ := encoding_cmds n g M md
  have hhv : ∀ L', havocLabel lp n ∉ L' →
      StmtLabelsOK A L' (LoopElim.havocBlock lp (C := Command) n M md) := fun L' h =>
    .block hA₁ h (blockLabelsOK_cmds hM)
  refine .ite (.cons (.block hA₂ h₂ (.cons (hhv _ ?_) ((blockLabelsOK_cmds hen).append hb)))
    (.cons (hhv _ h₁) (blockLabelsOK_cmds hex))) .nil
  exact fun h => (List.mem_cons.1 h).elim (havocLabel_ne_arbLabel n n) h₁

/-- **What `StmtLabelsOK` of the encoding of a loop numbered `n` says**: neither label of `n`
    labels an enclosing block, they differ, and the body has `BlockLabelsOK` inside the block
    labelled `arbLabel n`. -/
theorem loopPassive_labels_inv {A : String → Prop} {L : List String} {n : String}
    {g : ExprOrNondet Expression} {M : List Expression.Ident} {b : List Statement}
    {md : MetaData Expression} (h : StmtLabelsOK A L (Stmt.loopPassive lp n g M b md)) :
    havocLabel lp n ∉ L ∧ arbLabel lp n ∉ L ∧ BlockLabelsOK A (arbLabel lp n :: L) b := by
  have hen : ∀ {L' rest}, BlockLabelsOK A L' (LoopElim.enterAssume (C := Command) n g md ++ rest) →
      BlockLabelsOK A L' rest := fun h => by
    cases g <;> simp only [LoopElim.enterAssume, List.singleton_append] at h <;>
      exact (match h with | .cons _ hr => hr)
  simp only [Stmt.loopPassive, LoopElim.havocBlock, List.singleton_append] at h
  match h with
  | .ite (.cons (.block _ ha (.cons _ hr)) (.cons (.block _ hh _) _)) _ => exact ⟨hh, ha, hen hr⟩

/-! ## Labels of type-checked bodies -/

mutual
/-- `l` labels a block of `s`. -/
inductive StmtHasLabel (l : String) : Statement → Prop where
  | here {ss : List Statement} {md : MetaData Expression} : StmtHasLabel l (.block l ss md)
  | block {l' : String} {ss : List Statement} {md : MetaData Expression} :
      BlockHasLabel l ss → StmtHasLabel l (.block l' ss md)
  | iteT {c : ExprOrNondet Expression} {t e : List Statement} {md : MetaData Expression} :
      BlockHasLabel l t → StmtHasLabel l (.ite c t e md)
  | iteE {c : ExprOrNondet Expression} {t e : List Statement} {md : MetaData Expression} :
      BlockHasLabel l e → StmtHasLabel l (.ite c t e md)
  | loop {g : ExprOrNondet Expression} {m : Option Expression.Expr}
      {inv : List (String × Expression.Expr)} {b : List Statement} {md : MetaData Expression} :
      BlockHasLabel l b → StmtHasLabel l (.loop g m inv b md)

/-- `l` labels a block of a statement of the list. -/
inductive BlockHasLabel (l : String) : List Statement → Prop where
  | head {s : Statement} {ss : List Statement} : StmtHasLabel l s → BlockHasLabel l (s :: ss)
  | tail {s : Statement} {ss : List Statement} : BlockHasLabel l ss → BlockHasLabel l (s :: ss)
end

open TypeSpec in
mutual
/-- **A statement typed by the type checker's rules labels no block like an enclosing one**
    (`StmtLabelsOK`), for any predicate accepting its labels. -/
private theorem stmtLabelsOK_of_wt {A : String → Prop} {P : Program} :
    ∀ {C : LContext CoreLParams} {ts ts' : TypeScopes} {L : List String} {s : Statement},
    StatementWellTyped P C ts L s ts' → (∀ l, StmtHasLabel l s → A l) → StmtLabelsOK A L s
  | _, _, _, _, _, .cmd _ _ _ _ _ _, _ => .cmd _
  | _, _, _, _, _, .block _ _ _ _ _ _ _ _ hl hb _, hA =>
    .block (hA _ .here) hl (blockLabelsOK_of_wt hb fun l h => hA l (.block h))
  | _, _, _, _, _, .ite_det _ _ _ _ _ _ _ _ _ _ _ ht he _, hA
  | _, _, _, _, _, .ite_nondet _ _ _ _ _ _ _ _ _ ht he _, hA =>
    .ite (blockLabelsOK_of_wt ht fun l h => hA l (.iteT h))
      (blockLabelsOK_of_wt he fun l h => hA l (.iteE h))
  | _, _, _, _, _, .loop _ _ _ _ _ _ _ _ _ _ _ _ _ hb _, hA =>
    .loop (blockLabelsOK_of_wt hb fun l h => hA l (.loop h))
  | _, _, _, _, _, .exit _ _ _ _ _ _ _ _, _ => .exit _ _

/-- **A statement list typed by the type checker's rules labels no block like an enclosing one**
    (`BlockLabelsOK`), for any predicate accepting its labels. -/
theorem blockLabelsOK_of_wt {A : String → Prop} {P : Program} :
    ∀ {C : LContext CoreLParams} {ts ts' : TypeScopes} {L : List String} {ss : Statements},
    StatementsWellTyped P C ts L ss ts' → (∀ l, BlockHasLabel l ss → A l) →
      BlockLabelsOK A L ss
  | _, _, _, _, _, .nil _ _ _ _ _, _ => .nil
  | _, _, _, _, _, .cons _ _ _ _ _ _ _ hs hss, hA =>
    .cons (stmtLabelsOK_of_wt hs fun l h => hA l (.head h))
      (blockLabelsOK_of_wt hss fun l h => hA l (.tail h))
end

/-! ## Labels of the program are its internal names -/

section Names
open Program.InternalNames

mutual
/-- An internal label of a block of a statement is collected with the statement's names. -/
private theorem stmt_mem_of_hasLabel {l : String} (hi : Strata.Name.isInternal l = Bool.true) :
    ∀ {s : Statement} {acc : Acc}, StmtHasLabel l s → l ∈ stmt acc s
  | .block _ ss _, _, .here => (block_unionLike ss _ _).2 (.inl (mem_add.2 (.inr ⟨rfl, hi⟩)))
  | .block _ _ _, _, .block h => block_mem_of_hasLabel hi h
  | .ite _ _ e _, _, .iteT h => (block_unionLike e _ _).2 (.inl (block_mem_of_hasLabel hi h))
  | .ite _ _ _ _, _, .iteE h => block_mem_of_hasLabel hi h
  | .loop _ _ _ _ _, _, .loop h => block_mem_of_hasLabel hi h

/-- An internal label of a block of a statement list is collected with the list's names. -/
private theorem block_mem_of_hasLabel {l : String} (hi : Strata.Name.isInternal l = Bool.true) :
    ∀ {ss : List Statement} {acc : Acc}, BlockHasLabel l ss → l ∈ block acc ss
  | _ :: ss, _, .head h => (block_unionLike ss _ _).2 (.inl (stmt_mem_of_hasLabel hi h))
  | _ :: _, _, .tail h => (block_mem_of_hasLabel hi h :)
end

/-- **An internal label of a block of a procedure body of `p` is an internal name of `p`.** -/
theorem mem_internalNames_of_hasLabel {p : Program} {q : Procedure} {md : MetaData Expression}
    (hd : Decl.proc q md ∈ p.decls) {ss : List Statement} {o : Bool}
    (hb : q.body = .structured ss o) {l : String} (hl : BlockHasLabel l ss)
    (hi : Strata.Name.isInternal l = Bool.true) : l ∈ p.internalNames := by
  refine (Program.mem_internalNames p l).2 ⟨hi, _, hd, ?_⟩
  simp only [decl, procedure, body, hb]
  exact block_mem_of_hasLabel hi hl

end Names

/-! ## Labels of the output of loop elimination -/

section Run
variable {taken : Std.HashSet String}

/-- The generator state `γ'` extends `γ`: it has drawn every name `γ` has, and is well formed
    when `γ` is. -/
@[expose] def GenExt (γ γ' : CoreGenState) : Prop :=
  (γ.WF → γ'.WF) ∧ ∀ x ∈ γ.generated, x ∈ γ'.generated

/-- Every generator state extends itself. -/
private theorem GenExt.refl (γ : CoreGenState) : GenExt γ γ := ⟨id, fun _ h => h⟩

/-- Extension of generator states is transitive. -/
private theorem GenExt.trans {γ₁ γ₂ γ₃ : CoreGenState} (h₁ : GenExt γ₁ γ₂) (h₂ : GenExt γ₂ γ₃) :
    GenExt γ₁ γ₃ := ⟨fun h => h₂.1 (h₁.1 h), fun x hx => h₂.2 x (h₁.2 x hx)⟩

/-- The label `l` is neither the havoc-block nor the body-block label under `lp` of a loop whose
    name is not in `taken`. -/
@[expose] def LabAvoid (lp : String) (taken : Std.HashSet String) (l : String) : Prop :=
  ∀ n, n ∉ taken → l ≠ havocLabel lp n ∧ l ≠ arbLabel lp n

/-- A label that is `LabAvoid`, or a label of a loop number the generator state `γ` has drawn. -/
@[expose] def LabOK (lp : String) (taken : Std.HashSet String) (γ : CoreGenState) (l : String) :
    Prop :=
  LabAvoid lp taken l ∨
    ∃ n, (⟨n, ()⟩ : CoreIdent) ∈ γ.generated ∧ (l = havocLabel lp n ∨ l = arbLabel lp n)

/-- A label that is `LabOK` at a generator state is `LabOK` at every state extending it. -/
theorem LabOK.mono {γ γ' : CoreGenState} (h : GenExt γ γ') {l : String} :
    LabOK lp taken γ l → LabOK lp taken γ' l
  | .inl h' => .inl h'
  | .inr ⟨n, hn, he⟩ => .inr ⟨n, h.2 _ hn, he⟩

/-- A `LabOK` label is no label of a number outside `taken` that the generator has not drawn. -/
private theorem LabOK.fresh {γ : CoreGenState} {l n : String} (hl : LabOK lp taken γ l)
    (hn : (⟨n, ()⟩ : CoreIdent) ∉ γ.generated) (ht : n ∉ taken) :
    l ≠ havocLabel lp n ∧ l ≠ arbLabel lp n := by
  rcases hl with hl | ⟨k, hk, rfl | rfl⟩
  · exact hl n ht
  · exact ⟨fun h => hn (havocLabel_inj h ▸ hk), havocLabel_ne_arbLabel k n⟩
  · exact ⟨fun h => havocLabel_ne_arbLabel n k h.symm, fun h => hn (arbLabel_inj h ▸ hk)⟩

/-- What `removeLoop` returns on a statement `s`, from the generator state `γ`: for a loop without
    invariants and measure, its passive encoding over its unchanged body, numbered by the name it
    draws avoiding `taken`; nothing when `s` is not a loop, the generator state unchanged. -/
private theorem removeLoop_postGen (s : Statement) (γ : CoreGenState) :
    Transform.PostGen (· = γ) (removeLoop lp taken s) fun o γ' => match o with
      | some ss => ∃ g bss md n, s = .loop g none [] bss md ∧
          ss = [Stmt.loopPassive lp n g (Block.carriedVars bss) bss md] ∧
          CoreGenState.genAvoiding taken ("loop" : CoreIdent) γ = (⟨n, ()⟩, γ')
      | none => (∀ g m inv bss md, s ≠ .loop g m inv bss md) ∧ γ' = γ := by
  unfold removeLoop
  split
  · rename_i g m inv bss md
    dsimp only
    split
    · exact Transform.PostGen.throw
    · rename_i hinv
      refine Transform.PostGen.bind (Q₁ := fun n γ' =>
        CoreGenState.genAvoiding taken ("loop" : CoreIdent) γ = (⟨n, ()⟩, γ'))
        (fun σ a σ' hσ hr => by
          obtain ⟨rfl, rfl⟩ := Transform.ok_pair_inj (show (Except.ok _, _) = _ from hr)
          subst hσ
          rfl) fun n => ?_
      simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem,
        Option.isSome_iff_exists, not_or, not_exists] at hinv
      obtain rfl : inv = [] := List.eq_nil_iff_forall_not_mem.2 hinv.1
      obtain rfl : m = none := Option.eq_none_iff_forall_ne_some.2 hinv.2
      split
      · exact Transform.PostGen.throw
      · exact Transform.PostGen.bind (.modify (by intro; rfl) fun _ h => h) fun _ =>
          Transform.PostGen.pure fun _ h => ⟨g, bss, md, n, rfl, rfl, h⟩
  next hne => exact Transform.PostGen.pure fun _ h => ⟨hne, h⟩

/-- What one pass of `runStmtsRec (removeLoop lp taken)` over `ss` from the generator state `γ` to
    `γ'` keeps of the labels of `ss`: from a well-formed `γ`, when `ss` and its enclosing labels
    `L` have labels `LabOK` at `γ` and `ss` has `BlockLabelsOK` within `L`, so does the output,
    at `γ'`. -/
@[expose] def PassLabels (lp : String) (taken : Std.HashSet String) (ss : List Statement)
    (γ : CoreGenState) (r : Bool × List Statement) (γ' : CoreGenState) : Prop :=
  γ.WF → ∀ L, (∀ l ∈ L, LabOK lp taken γ l) → BlockLabelsOK (LabOK lp taken γ) L ss →
    BlockLabelsOK (LabOK lp taken γ') L r.2

/-- `PassLabels` holds for any wider pair of generator states. -/
private theorem PassLabels.widen {ss : List Statement} {γ₀ γ γ' γ₁ : CoreGenState}
    {r : Bool × List Statement} (h₀ : GenExt γ₀ γ) (h₁ : GenExt γ' γ₁)
    (h : PassLabels lp taken ss γ r γ') : PassLabels lp taken ss γ₀ r γ₁ := fun hwf L hL hs =>
  (h (h₀.1 hwf) L (fun l hl => (hL l hl).mono h₀) (hs.mono fun _ h => h.mono h₀)).mono
    fun _ h => h.mono h₁

/-- One pass of `runStmtsRec (removeLoop lp taken)` over a list of size below `fuel` keeps its
    labels (`PassLabels`), extending the generator state. -/
private theorem runStmtsRec_labels_aux : ∀ (fuel : Nat) (ss : List Statement) (γ : CoreGenState),
    sizeOf ss < fuel →
    Transform.PostGen (· = γ) (Transform.runStmtsRec (removeLoop lp taken) ss) fun r γ' =>
      GenExt γ γ' ∧ PassLabels lp taken ss γ r γ'
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, [], γ, _ => by
    rw [Transform.runStmtsRec_eq]
    exact Transform.PostGen.pure fun _ h => h ▸ ⟨GenExt.refl _, fun _ _ _ _ => .nil⟩
  | fuel + 1, s :: rest, γ, hsz => by
    have ih := runStmtsRec_labels_aux fuel
    simp only [List.cons.sizeOf_spec] at hsz
    rw [Transform.runStmtsRec_eq]
    dsimp only
    refine Transform.PostGen.bind (Q₁ := fun r γ₁ => GenExt γ γ₁ ∧ (γ.WF →
        ∀ L, (∀ l ∈ L, LabOK lp taken γ l) → StmtLabelsOK (LabOK lp taken γ) L s →
          BlockLabelsOK (LabOK lp taken γ₁) L r.2)) ?_ fun r => ?_
    · refine Transform.PostGen.bind (removeLoop_postGen s γ) fun o => ?_
      cases o with
      | some ss =>
        refine Transform.PostGen.pure fun γ' ⟨g, bss, md, n, hs, hss, hgen⟩ => ?_
        subst hs hss
        have hext : GenExt γ γ' :=
          ⟨fun hwf => (CoreGenState.genAvoiding_spec taken _ hwf hgen).1,
            fun _ hx => CoreGenState.genAvoiding_generated taken _ hgen hx⟩
        refine ⟨hext, fun hwf L hL (.loop hb) => ?_⟩
        obtain ⟨-, hmem, hfresh, -, hnt, -⟩ := CoreGenState.genAvoiding_spec taken _ hwf hgen
        have hfr : ∀ l, LabOK lp taken γ l → l ≠ havocLabel lp n ∧ l ≠ arbLabel lp n :=
          fun l h => h.fresh hfresh hnt
        exact .cons (loopPassive_labelsOK (.inr ⟨n, hmem, .inl rfl⟩) (.inr ⟨n, hmem, .inr rfl⟩)
          (fun h => (hfr _ (hL _ h)).1 rfl) (fun h => (hfr _ (hL _ h)).2 rfl)
          (hb.relabel (fun _ h => h.mono hext) fun l h hm =>
            (List.mem_cons.1 hm).resolve_left (hfr _ h).2)) .nil
      | none =>
        refine Transform.PostGen.of_forall fun γ₁ ⟨hnl, hγ⟩ => ?_
        subst hγ
        cases s with
        | cmd _ | exit _ _ => exact Transform.PostGen.pure fun _ h => h ▸
            ⟨GenExt.refl _, fun _ _ _ hs => .cons hs .nil⟩
        | loop g m inv b md => exact absurd rfl (hnl g m inv b md)
        | block l b md =>
          simp only [Stmt.block.sizeOf_spec] at hsz
          refine Transform.PostGen.bind (ih b _ (by omega)) fun r => Transform.PostGen.pure
            fun γ' ⟨hle, hb⟩ => ⟨hle, fun hwf L hL (.block ha hl hbb) =>
              .cons (.block (ha.mono hle) hl (hb hwf _ (List.forall_mem_cons.2 ⟨ha, hL⟩) hbb)) .nil⟩
        | ite c t e md =>
          simp only [Stmt.ite.sizeOf_spec] at hsz
          refine Transform.PostGen.bind (ih t _ (by omega)) fun r => ?_
          refine Transform.PostGen.of_forall fun γ₂ ⟨hle₁, ht⟩ => ?_
          refine Transform.PostGen.bind (ih e γ₂ (by omega)) fun r' => Transform.PostGen.pure
            fun γ' ⟨hle₂, he⟩ => ⟨hle₁.trans hle₂, fun hwf L hL (.ite hts hes) =>
              .cons (.ite (ht.widen (.refl _) hle₂ hwf L hL hts)
                (he.widen hle₁ (.refl _) hwf L hL hes)) .nil⟩
    · refine Transform.PostGen.of_forall fun γ₁ ⟨hle₁, hr⟩ => ?_
      refine Transform.PostGen.bind (ih rest γ₁ (by omega)) fun r' => Transform.PostGen.pure
        fun γ' ⟨hle₂, hr'⟩ => ⟨hle₁.trans hle₂, fun hwf L hL (.cons hs₁ hs₂) =>
          ((hr hwf L hL hs₁).mono fun _ h => h.mono hle₂).append
            (hr'.widen hle₁ (.refl _) hwf L hL hs₂)⟩

/-- One pass of `runStmtsRec (removeLoop lp taken)` keeps the labels of a list (`PassLabels`). -/
private theorem runStmtsRec_labels (ss : List Statement) (γ : CoreGenState) :
    Transform.PostGen (· = γ) (Transform.runStmtsRec (removeLoop lp taken) ss) fun r γ' =>
      GenExt γ γ' ∧ PassLabels lp taken ss γ r γ' :=
  runStmtsRec_labels_aux _ ss γ (Nat.lt_succ_self _)

/-- The structured procedure body of `d'` has `BlockLabelsOK` at `LabOK taken γ` when that of
    `d` has it at `LabAvoid taken`. -/
@[expose] def DeclLabels (lp : String) (taken : Std.HashSet String) (γ : CoreGenState)
    (d d' : Decl) : Prop :=
  ∀ q md ss o, d = .proc q md → q.body = .structured ss o →
    BlockLabelsOK (LabAvoid lp taken) [] ss →
    ∀ q' md' ss' o', d' = .proc q' md' → q'.body = .structured ss' o' →
      BlockLabelsOK (LabOK lp taken γ) [] ss'

/-- Declarations related by `DeclLabels` at a generator state are related by it at every state
    extending that one. -/
theorem DeclLabels.mono {γ γ' : CoreGenState} (h : GenExt γ γ') {d d' : Decl}
    (hd : DeclLabels lp taken γ d d') : DeclLabels lp taken γ' d d' :=
  fun q md ss o h₁ h₂ h₃ q' md' ss' o' h₄ h₅ =>
    (hd q md ss o h₁ h₂ h₃ q' md' ss' o' h₄ h₅).mono fun _ h' => h'.mono h

/-- Every declaration has `DeclLabels` with itself. -/
private theorem declLabels_refl (γ : CoreGenState) (d : Decl) : DeclLabels lp taken γ d d := by
  intro q md ss o hd hb h₀ q' md' ss' o' hd' hb'
  subst hd
  cases hd'
  obtain ⟨rfl, rfl⟩ : ss = ss' ∧ o = o' := by simpa [hb] using hb'
  exact h₀.mono fun _ h => .inl h

/-- After one pass of `runProgram (removeLoop lp taken)`, a declaration with `DeclLabels` from `d`
    still has it. -/
private theorem declLabels_step {γ₀ γ₁ : CoreGenState} (hwf : γ₀.WF) (hle : GenExt γ₀ γ₁)
    {d d₁ : Decl} {r : Bool × Decl} (h₁ : DeclLabels lp taken γ₀ d d₁)
    (h₂ : Transform.DeclStep (fun ss r => PassLabels lp taken ss γ₀ r γ₁) d₁ r) :
    DeclLabels lp taken γ₁ d r.2 := by
  have key : r.2 = d₁ ∨ ∃ q₁ md₁ ss₁ ss₁' opq, d₁ = .proc q₁ md₁ ∧
      q₁.body = .structured ss₁ opq ∧ PassLabels lp taken ss₁ γ₀ (Bool.true, ss₁') γ₁ ∧
      r.2 = .proc { q₁ with body := .structured ss₁' opq } md₁ := by
    cases d₁
    case proc q₁ md₁ =>
      rcases h₂ with ⟨ss₁, ss₁', opq, hb₁, hq, hr⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩
      · rcases r with ⟨_ | _, d'⟩
        · exact .inl (by simpa using hr)
        · exact .inr ⟨q₁, md₁, ss₁, ss₁', opq, rfl, hb₁, hq, by simpa using hr⟩
      all_goals exact .inl rfl
    all_goals exact .inl (congrArg Prod.snd (show r = (Bool.false, _) from h₂))
  intro q md ss o hd hb h₀ q' md' ss' o' hd' hb'
  rcases key with hr | ⟨q₁, md₁, ss₁, ss₁', opq, rfl, hb₁, hq, hr⟩
  · exact DeclLabels.mono hle h₁ q md ss o hd hb h₀ q' md' ss' o' (hr ▸ hd') hb'
  · cases hr.symm.trans hd'
    obtain ⟨rfl, rfl⟩ : ss₁' = ss' ∧ opq = o' := by simpa using hb'
    exact hq hwf [] nofun (h₁ q md ss o hd hb h₀ q₁ _ ss₁ opq rfl hb₁)

/-- The invariant of the iteration of loop elimination from `p`: the generator state is well
    formed, and the bodies of `q` have `DeclLabels` from those of `p`. -/
private def IterLabels (lp : String) (taken : Std.HashSet String) (p q : Program)
    (γ : CoreGenState) : Prop :=
  γ.WF ∧ List.Rel₂ (DeclLabels lp taken γ) p.decls q.decls

/-- **Loop elimination labels no block like an enclosing one**: a successful run of
    `Core.loopElim p taken` from a well-formed generator state returns a program whose procedure
    bodies have `DeclLabels` from those of `p`, at the generator state it ends in. -/
theorem loopElim_labels {p p' : Program} {c : Bool} {σ σ' : Transform.CoreTransformState}
    (h : Core.loopElim p taken lp σ = (.ok (c, p'), σ')) (hwf : σ.genState.WF) :
    List.Rel₂ (DeclLabels lp taken σ'.genState) p.decls p'.decls := by
  have hstep : ∀ q, Transform.PostGen (IterLabels lp taken p q)
      (Transform.runProgram (removeLoop lp taken) q (cfgCmd := some fun _ => pure none))
      fun r γ => IterLabels lp taken p r.2 γ ∧ (r.1 = Bool.true → numLoops r.2 < numLoops q) ∧
        (r.1 = Bool.false → numLoops r.2 = 0) := by
    intro q σ a σ' ⟨hw, h₃⟩ hr
    obtain ⟨-, rs₀, hrs₀, hdecls₀, hc₀⟩ := Transform.runProgram_postGen (le := Transform.GenLe)
      (Q := Core.LoopElim.PassPost lp) Transform.GenLe.refl Transform.GenLe.trans
      Core.LoopElim.PassPost.widen Core.LoopElim.runStmtsRec_removeLoop
      (fun _ hh g γ => by cases hh; exact Transform.runCFGCmds_keep g γ) (fun _ hh => by cases hh)
      q σ.genState σ a σ' rfl hr
    obtain ⟨-, -, hlt, hz⟩ := Transform.rel₂_declStep_bodyRel (R := fun _ _ _ => True)
      (fun _ => trivial) (fun _ _ => trivial) (fun h => h.2.2)
      (Decl.BodyRel.refl (fun _ => trivial) q.decls) hrs₀
    obtain ⟨hle, rs, hrs, hdecls, -⟩ := Transform.runProgram_postGen (le := GenExt)
      (Q := PassLabels lp taken) GenExt.refl GenExt.trans PassLabels.widen runStmtsRec_labels
      (fun _ hh g γ => by cases hh; exact Transform.runCFGCmds_keep g γ) (fun _ hh => by cases hh)
      q σ.genState σ a σ' rfl hr
    refine ⟨⟨hle.1 hw, ?_⟩, ?_⟩
    · rw [hdecls]
      exact (h₃.comp hrs).map_right _ fun _ _ ⟨_, ha, hb⟩ => declLabels_step hw hle ha hb
    · rw [Core.LoopElim.numLoops_eq_sum, Core.LoopElim.numLoops_eq_sum, hdecls₀, hc₀]
      exact ⟨hlt, hz⟩
  exact (Transform.runProgramUntil_postGen hstep (Nat.lt_succ_self (numLoops p)) σ _ σ'
    ⟨hwf, List.Rel₂.refl (declLabels_refl _) _⟩ h).1.2

/-- A run of `withClaimedPrefixes` is a run of its transformation at whether the prefixes are
    free, from a state with the generator of the first, whose output has the declarations of the
    run's output. -/
private theorem withClaimedPrefixes_run_free {pass : String} {pfxs : List String} {p : Program}
    {t : Bool → Transform.CoreTransformM (Bool × Program)}
    {recorded : Bool → Program → List String} {s s' : Transform.CoreTransformState}
    {changed : Bool} {out : Program}
    (h : (Transform.withClaimedPrefixes pass pfxs p t recorded).run s =
      (.ok (changed, out), s')) :
    ∃ free s₀ out₀, (Transform.claimedPrefixesCheck s.identPrefixesTrusted p pfxs).2 = free ∧
      (t free).run s₀ = (.ok (changed, out₀), s') ∧ s₀.genState = s.genState ∧
      out.decls = out₀.decls := by
  unfold Transform.withClaimedPrefixes at h
  simp only [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, pure, ExceptT.pure,
      StateT.bind, ExceptT.bindCont, get, getThe,
      MonadStateOf.get, StateT.get, ExceptT.lift, liftM, monadLift,
      modify, modifyGet, MonadStateOf.modifyGet,
      MonadLift.monadLift, Functor.map, StateT.map] at h
  generalize hkf : Transform.claimedPrefixesCheck s.identPrefixesTrusted p pfxs = kf at h
  obtain ⟨known, free⟩ := kf
  refine ⟨free, ?_⟩
  cases free <;>
    simp only [↓reduceIte, Bool.false_eq_true, StateT.bind,
      StateT.map, StateT.modifyGet, ExceptT.bindCont, pure_bind] at h
  all_goals
    generalize hr : t _ _ = r at h
    obtain ⟨_ | ⟨c, o⟩, σ⟩ := r
    · cases h
    · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨_, o, rfl, hr, rfl, rfl⟩

/-- A run of the loop-elimination phase is a run of `Core.loopElim` avoiding no loop number, from
    a state with the generator of the first, whose output has the declarations of the phase's
    output. -/
private theorem loopElimPhase_run_free {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p') :
    ∃ c p₀ s₀,
      Core.loopElim p {} (LoopElim.chosenPrefix p) s₀ = (.ok (c, p₀), s') ∧
        s₀.genState = s.genState ∧
      p'.decls = p₀.decls := by
  obtain ⟨c, h⟩ := h
  have hT : loopElimPipelinePhase.transform p = Transform.withClaimedPrefixes "loopElim"
      [] p (fun _ => do
        rejectMarkerLabels "loop elimination" loopElimAssumePrefix p
        Core.loopElim p {} (LoopElim.chosenPrefix p))
      (recorded := fun changed _ =>
        if changed then [LoopElim.chosenPrefix p, loopElimAssumePrefix] else []) := rfl
  rw [hT] at h
  obtain ⟨-, s₀, p₀, -, h₀, hg, hd⟩ := withClaimedPrefixes_run_free h
  refine ⟨c, p₀, s₀, ?_, hg, hd⟩
  revert h₀
  simp only [rejectMarkerLabels]
  split
  · simp only [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, StateT.bind, throw, throwThe,
      MonadExceptOf.throw, pure, StateT.pure, ExceptT.bindCont]
    nofun
  · simp [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.bind, pure,
      ExceptT.pure, StateT.pure]

/-- A statement list in which no block is labelled like an enclosing one, for every predicate
    accepting its labels (as type checking ensures, `blockLabelsOK_of_wt`). -/
@[expose] def NoShadow (ss : List Statement) : Prop :=
  ∀ A : String → Prop, (∀ l, BlockHasLabel l ss → A l) → BlockLabelsOK A [] ss

/-- **A procedure body of the output of the loop-elimination phase is that of a procedure of its
    input with its loops eliminated, labelling no block like an enclosing one when the input body
    does not** (`NoShadow`), from a well-formed generator state. -/
theorem loopElimPhase_labelsOK {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : loopElimPipelinePhase.Runs s p s' p') (hwf : s.genState.WF)
    {q' : Procedure} {md : MetaData Expression}
    {ss' : List Statement} {o : Bool} (hq' : Decl.proc q' md ∈ p'.decls)
    (hb' : q'.body = .structured ss' o) :
    ∃ q ss, Decl.proc q md ∈ p.decls ∧ q.body = .structured ss o ∧
      Imperative.LoopElim.BlockRel (LoopElim.chosenPrefix p) ss ss' ∧
      q' = { q with body := .structured ss' o } ∧
      (NoShadow ss → BlockLabelsOK (fun _ => True) [] ss') := by
  obtain ⟨c, p₀, s₀, h₀, hg, hd⟩ := loopElimPhase_run_free h
  have hrel := (loopElim_blockRelU h₀).and (loopElim_labels h₀ (hg ▸ hwf))
  obtain ⟨d, hd, hR, hL⟩ := hrel.exists_of_mem_right (hd ▸ hq')
  cases d
  case proc q md₀ =>
    rcases hbq : q.body with ⟨ss, o₀⟩ | ⟨g, o₀⟩ | _ <;> simp only [hbq] at hR
    · obtain ⟨ss'', hr, he⟩ := hR
      cases he
      obtain ⟨rfl, rfl⟩ : ss'' = ss' ∧ o₀ = o := by simpa using hb'
      refine ⟨q, ss, hd, hbq, hr, rfl, fun hns => ?_⟩
      refine (hL q _ ss _ rfl hbq (hns _ fun l hl n _ => ?_) _ _ _ _ rfl hb').mono
        fun _ _ => trivial
      have hlp : (LoopElim.chosenPrefix p).toList <+:
          (loopElimBlockPrefix (LoopElim.chosenPrefix p)).toList := by
        simp [loopElimBlockPrefix, String.toList_append]
      have hint : l.startsWith (LoopElim.chosenPrefix p) = Bool.true →
          l.startsWith Strata.Name.internalMarker = Bool.true → False := fun hx hm =>
        Bool.false_ne_true ((Program.freshPrefix_free
          (mem_internalNames_of_hasLabel hd hbq hl hm)).symm.trans hx)
      have hs := labels_startsWith (pfx := LoopElim.chosenPrefix p) hlp n
      have hi := labels_startsWith (lp := LoopElim.chosenPrefix p)
        (pfx := Strata.Name.internalMarker)
        (((by decide : Strata.Name.internalMarker.toList <+: loopElimPrefix.toList).trans
          (Program.freshPrefix_prefix p loopElimPrefix)).trans hlp) n
      exact ⟨fun e => hint (e ▸ hs.1) (e ▸ hi.1), fun e => hint (e ▸ hs.2) (e ▸ hi.2)⟩
    all_goals
      cases hR
      simp [hbq] at hb'
  all_goals cases hR

end Run

end Core.Specification.Analysis.WPPipeline.LoopElim

end -- public section
