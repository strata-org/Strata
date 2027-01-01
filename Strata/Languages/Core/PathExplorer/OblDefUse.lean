/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.OblDecls
public import Strata.Transform.CoreSpecification
import all Strata.Languages.Core.PathExplorer.OblDecls
import all Strata.Languages.Core.SymExecTreeProps
import all Strata.Languages.Core.PathExplorer.TreeRun.Scope
import all Strata.DL.Imperative.Stmt
import Strata.DL.Lambda.LExprWFProps
import Strata.DL.Imperative.StmtProps
import Strata.Util.ListUtilsProps
import Strata.Languages.Core.ExpressionsProps
import Strata.Languages.Core.Logic.LangDefProps

/-! # The obligation procedure reads each name after declaring or defining it, at its type

`oblProcBody_listReads`: for a typed run whose tree is shaped (`TreeShaped`), with an empty root
start, under any merge policy, the body of the obligation procedure (`oblProcBody`) is def-use well
formed from no defined name (`Block.defUseWellFormed`), the condition the reference semantics' entry
gate (`BlockInitEnvWF.defUseOk`) asks of it. The body is passive and in tree form, so this follows
from `Block.readsDefined` (`Block.defUseWellFormed_of_readsDefined`):
- the declarations `blockVarDecls` writes come first and declare every name an expression of
  the body reads and no definition defines (`TreeVarsOK`), in particular every havoc symbol;
- `nodeStmts` writes each point's definitions and path-condition entries on the way to it,
  in the order the run recorded them (`TreeShaped`), each definition before the entries and
  definitions that read its symbol (`nodeStmts_reads`);
- the block of a check no path reached reads only its obligation, which is closed
  (`RunTyped.unreached_closed`).

`oblProcBody_fvarTypes`: under the same conditions, every annotated free variable the body reads
carries the type its declaration or definition declares (`Block.fvarTypesWellAnnotated`, the
gate's `fvarTypesOk` from the empty store): along a list that reads only defined names, the
annotations agree with one typing of all of them (`fvarTypes_of_readsDefined`), here the one
annotation the run gives each name.

`oblProcBody_initEnvWF` and `oblProcBody_blockInitEnvWF`: the body, as a list and as a block,
meets the entry gate (`BlockInitEnvWF`) from the empty store; `oblProcBody_exitsCovered`: it has
no escaping `exit`.

Key definition: `ListReads`. Key theorems: `oblProcBody_listReads`, `oblProcBody_fvarTypes`,
`oblProcBody_initEnvWF`, `oblProcBody_blockInitEnvWF`, `oblProcBody_exitsCovered`.
-/

open Imperative Lambda

namespace Core.SymExec

public section
/-- The names defined after the commands `cs` run from the names `D`: each `init` adds its name. -/
private def cmdsAfter : List CoreIdent → List Command → List CoreIdent
  | D, [] => D
  | D, .cmd (.init x _ _ _) :: cs => cmdsAfter (x :: D) cs
  | D, _ :: cs => cmdsAfter D cs

/-- The commands `cs`, run from the names `D`, read only names defined before them, and each
    `init` defines a name not yet defined: `Block.readsDefined` on commands. -/
private def cmdsReads : List CoreIdent → List Command → Prop
  | _, [] => True
  | D, .cmd (.init x _ (.det e) _) :: cs =>
    x ∉ D ∧ (∀ y ∈ LExpr.LExpr.getVars e, y ∈ D) ∧ cmdsReads (x :: D) cs
  | D, .cmd (.init x _ .nondet _) :: cs => x ∉ D ∧ cmdsReads (x :: D) cs
  | D, .cmd (.assume _ e _) :: cs | D, .cmd (.assert _ e _) :: cs | D, .cmd (.check _ e _) :: cs
  | D, .cmd (.cover _ e _) :: cs => (∀ y ∈ LExpr.LExpr.getVars e, y ∈ D) ∧ cmdsReads D cs
  | D, _ :: cs => cmdsReads D cs

/-- `Block.readsDefined` of commands followed by `rest` holds when the commands read only defined
    names and `rest` reads only names defined after them. -/
private theorem readsDefined_cmds :
    ∀ (cs : List Command) (D : List CoreIdent) (rest : List Statement), cmdsReads D cs →
      Block.readsDefined (cmdsAfter D cs) rest = true →
      Block.readsDefined D (cs.map Stmt.cmd ++ rest) = true
  | [], _, _, _, h => h
  | .cmd (.init x _ (.det e) _) :: cs, D, rest, ⟨hx, he, hc⟩, h => by
    simp only [List.map_cons, List.cons_append, Block.readsDefined, Bool.and_eq_true,
      Bool.not_eq_true', List.all_eq_true, List.contains_iff_mem]
    exact ⟨⟨by simpa using hx, fun y hy => he y hy⟩, readsDefined_cmds cs _ rest hc h⟩
  | .cmd (.init x _ .nondet _) :: cs, D, rest, ⟨hx, hc⟩, h => by
    simp only [List.map_cons, List.cons_append, Block.readsDefined, Bool.and_eq_true,
      Bool.not_eq_true']
    exact ⟨by simpa using hx, readsDefined_cmds cs _ rest hc h⟩
  | .cmd (.set _ _ _) :: cs, D, rest, hc, h => by
    simp only [List.map_cons, List.cons_append, Block.readsDefined]
    exact readsDefined_cmds cs _ rest hc h
  | .cmd (.assume _ e _) :: cs, D, rest, ⟨he, hc⟩, h
  | .cmd (.assert _ e _) :: cs, D, rest, ⟨he, hc⟩, h
  | .cmd (.check _ e _) :: cs, D, rest, ⟨he, hc⟩, h
  | .cmd (.cover _ e _) :: cs, D, rest, ⟨he, hc⟩, h => by
    simp only [List.map_cons, List.cons_append, Block.readsDefined, Bool.and_eq_true,
      List.all_eq_true, List.contains_iff_mem]
    exact ⟨fun y hy => he y hy, readsDefined_cmds cs _ rest hc h⟩
  | .call _ _ _ _ :: cs, D, rest, hc, h => by
    simp only [List.map_cons, List.cons_append, Block.readsDefined]
    exact readsDefined_cmds cs _ rest hc h

/-- Running `a ++ b` from `D` reads as running `a`, then `b` from the names after `a`. -/
private theorem cmdsReads_append :
    ∀ (a b : List Command) (D : List CoreIdent), cmdsReads D a → cmdsReads (cmdsAfter D a) b →
      cmdsReads D (a ++ b) ∧ cmdsAfter D (a ++ b) = cmdsAfter (cmdsAfter D a) b
  | [], _, _, _, h => ⟨h, rfl⟩
  | .cmd (.init _ _ (.det _) _) :: a, b, _, ⟨hx, he, hc⟩, h =>
    let ih := cmdsReads_append a b _ hc h
    ⟨⟨hx, he, ih.1⟩, ih.2⟩
  | .cmd (.init _ _ .nondet _) :: a, b, _, ⟨hx, hc⟩, h =>
    let ih := cmdsReads_append a b _ hc h
    ⟨⟨hx, ih.1⟩, ih.2⟩
  | .cmd (.set _ _ _) :: a, b, D, hc, h => cmdsReads_append a b D hc h
  | .cmd (.assume _ _ _) :: a, b, D, ⟨he, hc⟩, h | .cmd (.assert _ _ _) :: a, b, D, ⟨he, hc⟩, h
  | .cmd (.check _ _ _) :: a, b, D, ⟨he, hc⟩, h | .cmd (.cover _ _ _) :: a, b, D, ⟨he, hc⟩, h =>
    let ih := cmdsReads_append a b D hc h
    ⟨⟨he, ih.1⟩, ih.2⟩
  | .call _ _ _ _ :: a, b, D, hc, h => cmdsReads_append a b D hc h

/-- The names `D` are those `Base` holds and the names of the symbols of the definitions
    `defs`. -/
private def DOK (Base : CoreIdent → Prop) (D : List CoreIdent) (defs : List Def) : Prop :=
  ∀ x, x ∈ D ↔ Base x ∨ ∃ d ∈ defs, d.symName? = some x

/-- What the commands writing the definitions `ds` (newest first) need, over the definitions
    `old` already written: each symbol is an annotated free variable whose name is not `Base`'s
    and is not an older definition's, and each value reads `Base` names or older definitions'
    names. -/
private def DefsReadOK (Base : CoreIdent → Prop) (ds old : List Def) : Prop :=
  (∀ d ∈ ds, ∃ x, d.symName? = some x) ∧ (∀ d ∈ ds, ∀ x, d.symName? = some x → ¬ Base x) ∧
    ∀ newer d older, ds ++ old = newer ++ d :: older → d ∈ ds →
      (∀ x, d.symName? = some x → ¬ ∃ d' ∈ older, d'.symName? = some x) ∧
      ∀ y ∈ LExpr.LExpr.getVars d.value, Base y ∨ ∃ d' ∈ older, d'.symName? = some y

/-- The commands writing the definitions `ds` (newest first), oldest first, over the written
    definitions `old`, read only defined names and leave the names of `ds ++ old` defined. -/
private theorem defCmds_reads {Base : CoreIdent → Prop} :
    ∀ (ds old : List Def) (D : List CoreIdent), DOK Base D old → DefsReadOK Base ds old →
      cmdsReads D (ds.reverse.flatMap defCmds) ∧
        DOK Base (cmdsAfter D (ds.reverse.flatMap defCmds)) (ds ++ old)
  | [], _, _, hD, _ => ⟨trivial, hD⟩
  | d :: ds, old, D, hD, ⟨hf, hb, hv⟩ => by
    have hv' : DefsReadOK Base ds old := ⟨fun d' h => hf d' (List.mem_cons_of_mem _ h),
      fun d' h => hb d' (List.mem_cons_of_mem _ h), fun newer d' older he hd' =>
        hv (d :: newer) d' older (by rw [List.cons_append, he]; rfl) (List.mem_cons_of_mem _ hd')⟩
    obtain ⟨h1, h2⟩ := defCmds_reads ds old D hD hv'
    obtain ⟨x, hx0⟩ := hf d List.mem_cons_self
    obtain ⟨m, ty, hsym⟩ : ∃ m ty, d.sym = .read m x (some ty) := by
      unfold Def.symName? at hx0
      split at hx0
      · cases hx0; exact ⟨_, _, ‹_›⟩
      · cases hx0
    have hdc : defCmds d = [CmdExt.cmd (Cmd.init x (LTy.forAll [] ty) (.det d.value) #[])] := by
      simp only [defCmds, hsym]
    obtain ⟨hnew, hval⟩ := hv [] d (ds ++ old) rfl List.mem_cons_self
    have hrd : cmdsReads (cmdsAfter D (ds.reverse.flatMap defCmds)) (defCmds d) := by
      rw [hdc]
      refine ⟨fun hx => ?_, fun y hy => (h2 y).2 (hval y hy), trivial⟩
      rcases (h2 x).1 hx with hx | hx
      · exact hb d List.mem_cons_self x hx0 hx
      · exact hnew x hx0 hx
    have hsplit : (d :: ds).reverse.flatMap defCmds = ds.reverse.flatMap defCmds ++ defCmds d := by
      simp
    rw [hsplit]
    obtain ⟨h3, h4⟩ := cmdsReads_append _ _ D h1 hrd
    refine ⟨h3, ?_⟩
    rw [h4, hdc]
    intro y
    simp only [cmdsAfter, List.mem_cons, h2 y]
    constructor
    · rintro (rfl | hy | ⟨d', hd', hy⟩)
      · exact Or.inr ⟨d, List.mem_cons_self, hx0⟩
      · exact Or.inl hy
      · exact Or.inr ⟨d', List.mem_cons_of_mem _ hd', hy⟩
    · rintro (hy | ⟨d', hd', hy⟩)
      · exact Or.inr (Or.inl hy)
      · rcases List.mem_cons.1 hd' with rfl | hd'
        · rw [hx0] at hy
          cases hy
          exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨d', hd', hy⟩)

/-- `assume`s of conditions that read only defined names read only defined names and define
    none. -/
private theorem assumeCmds_reads {D : List CoreIdent} :
    ∀ (qs : List PCEntry),
      (∀ q ∈ qs, ∀ y ∈ LExpr.LExpr.getVars q.2.1, y ∈ D) →
      cmdsReads D (qs.map fun (l, e, md) => CmdExt.cmd (Cmd.assume l e md)) ∧
        cmdsAfter D (qs.map fun (l, e, md) => CmdExt.cmd (Cmd.assume l e md)) = D
  | [], _ => ⟨trivial, rfl⟩
  | (l, e, md) :: qs, h =>
    let ih := assumeCmds_reads qs fun q hq => h q (List.mem_cons_of_mem _ hq)
    ⟨⟨h (l, e, md) List.mem_cons_self, ih.1⟩, ih.2⟩

/-- **The entries written from the point `W` to the point `Y` it extends** read only defined
    names and leave the names of `Y`'s definitions defined, when `Y`'s new definitions meet
    `DefsReadOK` over `W`'s and `Y`'s path condition reads `Base` names or `Y`'s definitions'
    names. -/
private theorem entryCmds_reads {Base : CoreIdent → Prop} {W Y : Snap} (hext : SnapExt W Y)
    {D : List CoreIdent} (hD : DOK Base D W.2)
    (hdefs : DefsReadOK Base (Y.2.take (Y.2.length - W.2.length)) W.2)
    (hpc : ∀ q ∈ Y.1, ∀ y ∈ LExpr.LExpr.getVars q.2.1, Base y ∨ ∃ d ∈ Y.2, d.symName? = some y) :
    cmdsReads D (entryCmds Y.1 W.1.length Y.2 W.2.length) ∧
      DOK Base (cmdsAfter D (entryCmds Y.1 W.1.length Y.2 W.2.length)) Y.2 := by
  have hY2 : Y.2 = Y.2.take (Y.2.length - W.2.length) ++ W.2 := List.eq_take_append_of_suffix hext.2
  obtain ⟨h1, h2⟩ := defCmds_reads _ W.2 D hD hdefs
  rw [← hY2] at h2
  obtain ⟨h3, h4⟩ := assumeCmds_reads (D := cmdsAfter D
      ((Y.2.take (Y.2.length - W.2.length)).reverse.flatMap defCmds))
    ((Y.1.take (Y.1.length - W.1.length)).reverse) fun q hq y hy =>
      (h2 y).2 (hpc q (List.mem_of_mem_take (List.mem_reverse.1 hq)) y hy)
  obtain ⟨h5, h6⟩ := cmdsReads_append _ _ D h1 h3
  unfold entryCmds
  refine ⟨h5, ?_⟩
  rw [h6, h4]
  exact h2

/-- What the commands writing the point `Y` need: its path condition reads `Base` names or its
    definitions' names, and its definitions name annotated free variables, not `Base`'s nor an
    older definition's, with values reading `Base` names or older definitions' names. -/
private def PtReads (Base : CoreIdent → Prop) (Y : Snap) : Prop :=
  (∀ q ∈ Y.1, ∀ y ∈ LExpr.LExpr.getVars q.2.1, Base y ∨ ∃ d ∈ Y.2, d.symName? = some y) ∧
    ∀ newer d older, Y.2 = newer ++ d :: older →
      (∃ x, d.symName? = some x) ∧
      (∀ x, d.symName? = some x → ¬ Base x ∧ ¬ ∃ d' ∈ older, d'.symName? = some x) ∧
      ∀ y ∈ LExpr.LExpr.getVars d.value, Base y ∨ ∃ d' ∈ older, d'.symName? = some y

/-- The new definitions of a point `PtReads` over a point it extends meet `DefsReadOK`. -/
private theorem defsReadOK_of_pt {Base : CoreIdent → Prop} {W Y : Snap} (hext : SnapExt W Y)
    (h : PtReads Base Y) : DefsReadOK Base (Y.2.take (Y.2.length - W.2.length)) W.2 := by
  have hY2 : Y.2 = Y.2.take (Y.2.length - W.2.length) ++ W.2 := List.eq_take_append_of_suffix hext.2
  have hmem : ∀ d ∈ Y.2.take (Y.2.length - W.2.length), ∃ newer older,
      Y.2 = newer ++ d :: older := fun d hd =>
    List.mem_iff_append.1 (List.mem_of_mem_take hd)
  refine ⟨fun d hd => ?_, fun d hd x hx => ?_, fun newer d older he _ => ?_⟩
  · obtain ⟨newer, older, he⟩ := hmem d hd
    exact (h.2 newer d older he).1
  · obtain ⟨newer, older, he⟩ := hmem d hd
    exact ((h.2 newer d older he).2.1 x hx).1
  · obtain ⟨-, h2, h3⟩ := h.2 newer d older (hY2.trans he)
    exact ⟨fun x hx => (h2 x hx).2, h3⟩

/-- What the commands writing the tree of `r` need: every node's start and every obligation's
    point is `PtReads`, and every obligation's condition reads `Base` names or its
    definitions' names. -/
private def TreeReads (Base : CoreIdent → Prop) (r : Result) : Prop :=
  ∀ (i : Nat) (n : Node), r.nodes[i]? = some n → PtReads Base n.startSnap ∧
    ∀ o ∈ n.obls.toList, PtReads Base o.snap ∧
      ∀ y ∈ LExpr.LExpr.getVars o.cond, Base y ∨ ∃ d ∈ o.defs, d.symName? = some y

/-- The check of an obligation whose condition reads defined names reads only defined names and
    defines none. -/
private theorem checkCmd_reads {D : List CoreIdent} {o : Obl}
    (h : ∀ y ∈ LExpr.LExpr.getVars o.cond, y ∈ D) :
    cmdsReads D [checkCmd o] ∧ cmdsAfter D [checkCmd o] = D := by
  unfold checkCmd OblKind.checkCmd
  split <;> exact ⟨⟨h, trivial⟩, rfl⟩

/-- The commands writing obligations `l`, each `PtReads` with a condition reading defined
    names, from a written point `W` the first extends, in a chain of extensions, read only
    defined names and leave the names of the last point's definitions defined. -/
private theorem oblCmds_reads {Base : CoreIdent → Prop} :
    ∀ (l : List Obl) (W : Snap) (D : List CoreIdent),
      (∀ a b, (a, b) ∈ (W :: l.map Obl.snap).zip (l.map Obl.snap) → SnapExt a b) →
      (∀ o ∈ l, PtReads Base o.snap ∧
        ∀ y ∈ LExpr.LExpr.getVars o.cond, Base y ∨ ∃ d ∈ o.defs, d.symName? = some y) →
      DOK Base D W.2 →
      cmdsReads D (oblCmds W l) ∧ DOK Base (cmdsAfter D (oblCmds W l)) (lastPt W l).2
  | [], _, _, _, _, hD => ⟨trivial, hD⟩
  | o :: l, W, D, hch, ho, hD => by
    have hext : SnapExt W o.snap := hch W o.snap (by simp)
    obtain ⟨hpt, hcond⟩ := ho o List.mem_cons_self
    obtain ⟨h1, h2⟩ := entryCmds_reads hext hD (defsReadOK_of_pt hext hpt) hpt.1
    obtain ⟨h3, h4⟩ := checkCmd_reads (D := cmdsAfter D (entryCmds o.pc W.1.length o.defs
      W.2.length)) fun y hy => (h2 y).2 (hcond y hy)
    obtain ⟨h5, h6⟩ := cmdsReads_append _ _ D h1 h3
    have hch' : ∀ a b, (a, b) ∈ (o.snap :: l.map Obl.snap).zip (l.map Obl.snap) →
        SnapExt a b := by
      intro a b hab
      cases l with
      | nil => simp at hab
      | cons o' l => exact hch a b (by simpa using Or.inr hab)
    have hD2 : cmdsAfter D (entryCmds o.pc W.1.length o.defs W.2.length ++ [checkCmd o]) =
        cmdsAfter D (entryCmds o.pc W.1.length o.defs W.2.length) := h6.trans h4
    obtain ⟨h7, h8⟩ := oblCmds_reads l o.snap
      (cmdsAfter D (entryCmds o.pc W.1.length o.defs W.2.length ++ [checkCmd o])) hch'
      (fun o' h => ho o' (List.mem_cons_of_mem _ h)) (by rw [hD2]; exact h2)
    obtain ⟨h9, h10⟩ := cmdsReads_append _ _ D h5 h7
    have hlist : oblCmds W (o :: l) =
        (entryCmds o.pc W.1.length o.defs W.2.length ++ [checkCmd o]) ++ oblCmds o.snap l := by
      simp [oblCmds]
    rw [hlist]
    refine ⟨h9, ?_⟩
    have h11 : cmdsAfter D (entryCmds o.pc W.1.length o.defs W.2.length ++ [checkCmd o] ++
        oblCmds o.snap l) = cmdsAfter (cmdsAfter D (entryCmds o.pc W.1.length o.defs
          W.2.length ++ [checkCmd o])) (oblCmds o.snap l) := h10
    rw [h11]
    exact h8

/-- A command of the passive form the obligation procedure writes: an `init`, `assume`,
    `check` or `cover`. -/
private def PassiveCmd (c : Command) : Prop :=
  (∃ x ty e md, c = .cmd (.init x ty e md)) ∨ (∃ l e md, c = .cmd (.assume l e md)) ∨
    (∃ l e md, c = .cmd (.check l e md)) ∨ ∃ l e md, c = .cmd (.cover l e md)

/-- Passive commands in front of a list keep its tree and passive forms. -/
private theorem forms_cmds :
    ∀ (cs : List Command) (rest : List Statement), (∀ c ∈ cs, PassiveCmd c) →
      Block.treeForm (cs.map Stmt.cmd ++ rest) = Block.treeForm rest ∧
        Block.passiveForm (cs.map Stmt.cmd ++ rest) = Block.passiveForm rest
  | [], _, _ => ⟨rfl, rfl⟩
  | c :: cs, rest, h => by
    have ih := forms_cmds cs rest fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    rcases h c List.mem_cons_self with ⟨x, ty, e, md, rfl⟩ | ⟨l, e, md, rfl⟩ |
      ⟨l, e, md, rfl⟩ | ⟨l, e, md, rfl⟩ <;>
    · simp only [List.map_cons, List.cons_append]
      rw [Block.treeForm, Block.passiveForm]
      exact ih

/-- The commands of a point's entries are passive. -/
private theorem passive_entryCmds {pc : List PCEntry} {a : Nat}
    {defs : List Def} {b : Nat} : ∀ c ∈ entryCmds pc a defs b, PassiveCmd c := by
  intro c hc
  rcases mem_entryCmds hc with ⟨d, -, hc⟩ | ⟨q, -, rfl⟩
  · obtain ⟨-, x, ty, -, rfl⟩ := mem_defCmds hc
    exact Or.inl ⟨_, _, _, _, rfl⟩
  · exact Or.inr (Or.inl ⟨_, _, _, rfl⟩)

/-- The commands writing obligations are passive. -/
private theorem passive_oblCmds : ∀ (W : Snap) (l : List Obl), ∀ c ∈ oblCmds W l, PassiveCmd c
  | _, [] => fun _ h => by cases h
  | W, o :: l => by
    intro c hc
    simp only [oblCmds, List.mem_append, List.mem_cons] at hc
    rcases hc with hc | rfl | hc
    · exact passive_entryCmds c hc
    · unfold checkCmd OblKind.checkCmd
      split
      · exact Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl⟩))
    · exact passive_oblCmds o.snap l c hc

/-- Nesting branches as `if *`s keeps a property closed under `if *`. -/
private theorem fork_prop (branch : Nat → List Statement) (Q : List Statement → Prop)
    (hQ : ∀ a b, Q a → Q b → Q [Stmt.ite .nondet a b #[]]) (L : List Nat)
    (hb : ∀ j ∈ L, Q (branch j)) :
    ∀ (js : List Nat) (acc : List Statement), (∀ j ∈ js, j ∈ L) → Q acc →
      Q (js.foldl (fun acc j' => [Stmt.ite .nondet (branch j') acc #[]]) acc)
  | [], _, _, h => h
  | j :: js, acc, hjs, h => by
    simp only [List.foldl_cons]
    exact fork_prop branch Q hQ L hb js _ (fun k hk => hjs k (List.mem_cons_of_mem _ hk))
      (hQ _ _ (hb j (hjs j List.mem_cons_self)) h)

/-- What the statements of a list must satisfy for the obligation procedure, from the defined
    names `D`: `Block.readsDefined`, in tree form and passive. -/
@[expose] def ListReads (D : List CoreIdent) (ss : List Statement) : Prop :=
  Block.readsDefined D ss = true ∧ Block.treeForm ss = true ∧ Block.passiveForm ss = true

/-- The empty list is `ListReads`. -/
private theorem listReads_nil (D : List CoreIdent) : ListReads D [] :=
  ⟨by rw [Block.readsDefined], by rw [Block.treeForm], by rw [Block.passiveForm]⟩

/-- `ListReads` is closed under `if *` of two lists. -/
private theorem listReads_ite {D : List CoreIdent} {a b : List Statement} (ha : ListReads D a)
    (hb : ListReads D b) : ListReads D [Stmt.ite .nondet a b #[]] := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Block.readsDefined, ha.1, hb.1, Bool.and_self]
  · rw [Block.treeForm]
    simp only [List.isEmpty_nil, ha.2.1, hb.2.1, Bool.and_self]
  · rw [Block.passiveForm]
    simp [ha.2.2, hb.2.2, Block.passiveForm]

/-- A fork's statements are `ListReads` when its branches and its merged continuation are. -/
private theorem listReads_forkAlts {D : List CoreIdent} {b : List Statement}
    {k : Option (List Statement)} (hb : ListReads D b) (hk : ∀ cs, k = some cs → ListReads D cs) :
    ListReads D (forkAlts b k) := by
  cases k with
  | none => exact hb
  | some cs => exact listReads_ite hb (hk cs rfl)

/-- Passive commands that read only defined names, in front of a list that reads only names
    defined after them, keep `ListReads`. -/
private theorem listReads_cmds {D : List CoreIdent} {cs : List Command} {rest : List Statement}
    (hp : ∀ c ∈ cs, PassiveCmd c) (hc : cmdsReads D cs) (hr : ListReads (cmdsAfter D cs) rest) :
    ListReads D (cs.map Stmt.cmd ++ rest) := by
  obtain ⟨h1, h2⟩ := forms_cmds cs rest hp
  exact ⟨readsDefined_cmds cs D rest hc hr.1, h1 ▸ hr.2.1, h2 ▸ hr.2.2⟩

/-- **The statements `nodeStmts` writes for node `i` read only defined names**, in tree form and
    passive, for a shaped tree whose points and obligations meet `TreeReads`, from a written point
    `W` that `i`'s start extends and the names `D` defined there. -/
private theorem nodeStmts_reads {Base : CoreIdent → Prop} {r : Result} (hs : TreeShaped r.nodes)
    (ht : TreeReads Base r) :
    ∀ (fuel i : Nat) (n : Node) (W : Snap) (D : List CoreIdent), r.nodes[i]? = some n →
      SnapExt W n.startSnap → DOK Base D W.2 →
      ListReads D (nodeStmts r (childrenArr r) fuel i W.1.length W.2.length) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i n W D hn _ _
    rw [nodeStmts.eq_def, hn]
    refine ⟨?_, ?_, ?_⟩ <;> simp [Block.readsDefined, Block.treeForm, Block.passiveForm,
      HasFvars.getFvars, Core.false, LExpr.boolConst]
  | succ fuel ih =>
    intro i n W D hn hW hD
    obtain ⟨hstart, hobls⟩ := ht i n hn
    have hchain := zip_ext hW (L := n.obls.toList.map Obl.snap)
      (fun a b h => hs.inNode i n hn a b h)
    obtain ⟨ho1, ho2⟩ := oblCmds_reads n.obls.toList W D hchain hobls hD
    rw [nodeStmts.eq_def, hn]
    dsimp only
    rw [foldl_oblStep_eq_oblCmds (fun _ _ _ _ => rfl)]
    refine listReads_cmds (passive_oblCmds W n.obls.toList) ho1 ?_
    let D' := cmdsAfter D (oblCmds W n.obls.toList)
    let L := (childrenArr r)[i]?.getD []
    have hbranch : ∀ j ∈ L, ListReads D' (match r.nodes[j]? with
        | none => []
        | some c => newEntries c.startPc (lastPt W n.obls.toList).1.length c.startDefs
            (lastPt W n.obls.toList).2.length ++
          nodeStmts r (childrenArr r) fuel j c.startPc.length c.startDefs.length) := by
      intro j hj
      split
      · exact listReads_nil _
      · rename_i c hc
        have hp := parent_of_mem_childrenArr hj
        rw [hc] at hp
        obtain ⟨-, np, hnp, hext⟩ := hs.parent j c i hc hp
        rw [show np = n from Option.some.inj (hnp.symm.trans hn)] at hext
        have hlast : SnapExt (lastPt W n.obls.toList) c.startSnap := by
          rw [lastPt_eq]
          have hl : n.lastSnap = (n.obls.toList.getLast?.map Obl.snap).getD n.startSnap := by
            rw [Array.getLast?_toList]; rfl
          rw [hl] at hext
          cases hg : n.obls.toList.getLast? with
          | none => rw [hg] at hext; exact hW.trans hext
          | some o' => rw [hg] at hext; exact hext
        obtain ⟨hc1, -⟩ := ht j c hc
        obtain ⟨he1, he2⟩ := entryCmds_reads hlast ho2 (defsReadOK_of_pt hlast hc1) hc1.1
        rw [newEntries_eq]
        exact listReads_cmds passive_entryCmds he1
          (ih j c c.startSnap _ hc (SnapExt.refl _) he2)
    refine listReads_forkAlts ?_ ?_
    · split
      · exact listReads_nil _
      · rename_i j js hjs
        have h1 : ∀ k ∈ L.reverse, k ∈ L := fun k hk => List.mem_reverse.1 hk
        rw [hjs] at h1
        exact fork_prop _ (ListReads D') (fun a b ha hb => listReads_ite ha hb) L hbranch js _
          (fun k hk => h1 k (List.mem_cons_of_mem _ hk)) (hbranch j (h1 j List.mem_cons_self))
    · -- The merged continuation, written as the fork's other alternative.
      intro cs hcs
      obtain ⟨k, hk, hc'⟩ := Option.bind_eq_some_iff.1 hcs
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hc'
      obtain ⟨-, c', hc'', -, hext⟩ := hs.cont i n k hn hk
      rw [show c' = c from Option.some.inj (hc''.symm.trans hc)] at hext
      have hlast := lastPt_ext hW hext
      obtain ⟨hc1, -⟩ := ht k c hc
      obtain ⟨he1, he2⟩ := entryCmds_reads hlast ho2 (defsReadOK_of_pt hlast hc1) hc1.1
      rw [newEntries_eq]
      exact listReads_cmds passive_entryCmds he1 (ih k c c.startSnap _ hc (SnapExt.refl _) he2)

/-- A name of a free variable of the symbol of a definition `DefForm` is the definition's
    name. -/
private theorem defVar_name {pre : String} {N : Nat} {defs : List Def} (hf : DefForm pre N defs)
    {d : Def} (hd : d ∈ defs) {p : CoreIdent × Option LMonoTy}
    (hp : p ∈ LExpr.freeVars d.sym) : d.symName? = some p.1 := by
  obtain ⟨-, ty, nm, hs⟩ := hf.1 d hd
  rw [hs] at hp
  rw [freeVars_mkSym hp]
  exact symName_of_form hs

/-- In definitions `DefForm`, a definition's name is no older definition's. -/
private theorem defForm_name_older {pre : String} {N : Nat} {newer older : List Def} {d : Def}
    (hf : DefForm pre N (newer ++ d :: older)) {x : CoreIdent} (hx : d.symName? = some x) :
    ¬ ∃ d' ∈ older, d'.symName? = some x := by
  rintro ⟨d', hd', hx'⟩
  obtain ⟨-, ty, nm, hs⟩ := hf.1 d (by simp)
  obtain ⟨-, ty', nm', hs'⟩ := hf.1 d' (by simp [hd'])
  rw [symName_of_form hs] at hx
  rw [symName_of_form hs'] at hx'
  have hidx := symIdent_index_inj _ _ _ _ _ ((Option.some.inj hx).trans (Option.some.inj hx').symm)
  have hnd := hf.2
  simp only [List.map_append, List.map_cons] at hnd
  have hnotin := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  exact hnotin (hidx ▸ List.mem_map_of_mem hd')

/-- The command of the declaration `PassiveVC.obVarDecl xt`. -/
private def obVarCmd (xt : CoreIdent × LMonoTy) : Command :=
  CmdExt.cmd (Cmd.init xt.1 (Lambda.LTy.forAll [] xt.2) .nondet .empty)

/-- The declarations `PassiveVC.obVarDecl` writes are commands (`obVarCmd`). -/
private theorem obVarDecls_eq (vs : List (CoreIdent × LMonoTy)) :
    vs.map PassiveVC.obVarDecl = (vs.map obVarCmd).map Stmt.cmd := by
  simp only [List.map_map]; rfl

/-- The declarations of distinct names outside `D` read nothing, define fresh names, and leave
    `D` and those names defined. -/
private theorem obVarCmds_reads :
    ∀ (vs : List (CoreIdent × LMonoTy)) (D : List CoreIdent), (vs.map (·.1)).Nodup →
      (∀ v ∈ vs, v.1 ∉ D) →
      cmdsReads D (vs.map obVarCmd) ∧
        ∀ x, x ∈ cmdsAfter D (vs.map obVarCmd) ↔ x ∈ D ∨ ∃ ty, (x, ty) ∈ vs
  | [], D, _, _ => ⟨trivial, fun x => by simp [cmdsAfter]⟩
  | v :: vs, D, hnd, hD => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    have ih := obVarCmds_reads vs (v.1 :: D) hnd.2 fun w hw hwD => by
      rcases List.mem_cons.1 hwD with h | h
      · exact hnd.1 ⟨w, hw, h⟩
      · exact hD w (List.mem_cons_of_mem _ hw) h
    refine ⟨⟨hD v List.mem_cons_self, ih.1⟩, fun x => ?_⟩
    simp only [List.map_cons, obVarCmd, cmdsAfter]
    rw [ih.2 x]
    simp only [List.mem_cons]
    constructor
    · rintro ((rfl | h) | ⟨ty, h⟩)
      · exact Or.inr ⟨v.2, Or.inl rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨ty, Or.inr h⟩
    · rintro (h | ⟨ty, rfl | h⟩)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨ty, h⟩

/-- Blocks each `ListReads` from `D`, as the branches of nested `if *`s, are `ListReads`. -/
private theorem nestBranches_reads {D : List CoreIdent} :
    ∀ bs : List (List Statement), (∀ b ∈ bs, ListReads D b) → ListReads D (nestBranches bs)
  | [], _ => listReads_nil D
  | [b], h => h b List.mem_cons_self
  | b :: b' :: bs, h => by
    simp only [nestBranches]
    have hfold : ∀ (l : List (List Statement)) (acc : List Statement),
        (∀ x ∈ l, ListReads D x) →
        ListReads D acc →
        ListReads D (l.foldl (fun acc block => [Stmt.ite .nondet acc block .empty]) acc) := by
      intro l
      induction l with
      | nil => exact fun _ _ h => h
      | cons x l ih =>
        intro acc hl hacc
        exact ih _ (fun y hy => hl y (List.mem_cons_of_mem _ hy))
          (listReads_ite hacc (hl x List.mem_cons_self))
    exact hfold _ b (fun x hx => h x (List.mem_cons_of_mem _ hx)) (h b List.mem_cons_self)

/-- The `assume`s of closed axioms read no name and define none. -/
private theorem axCmds_reads {D : List CoreIdent} {axioms : List PCEntry}
    (hcl : ∀ a ∈ axioms, LExpr.freeVars a.2.1 = []) :
    cmdsReads D (axioms.map fun (l, e, md) => CmdExt.cmd (Cmd.assume l e md)) ∧
      cmdsAfter D (axioms.map fun (l, e, md) => CmdExt.cmd (Cmd.assume l e md)) = D :=
  assumeCmds_reads axioms fun q hq y hy => by
    rw [getVars_eq_freeVars_idents, hcl q hq] at hy; simp at hy

/-- The `assume`s of axioms, as statements. -/
private theorem axStmts_eq (axioms : List PCEntry) :
    axioms.map (fun (l, e, md) => Statement.assume l e md) =
      (axioms.map fun (l, e, md) => CmdExt.cmd (Cmd.assume l e md)).map Stmt.cmd := by
  simp only [List.map_map]; rfl

/-- The assumes of axioms are passive. -/
private theorem passive_axCmds {axioms : List PCEntry} :
    ∀ c ∈ axioms.map (fun (l, e, md) => CmdExt.cmd (Cmd.assume l e md)), PassiveCmd c := by
  intro c hc
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc
  exact Or.inr (Or.inl ⟨_, _, _, rfl⟩)

/-- **The obligation procedure's body reads only defined names** (`ListReads`) from none: for a run
    whose tree is shaped, with an empty root start, and typed (`RunTyped`, so the checks no path
    reached have closed obligations), with closed axioms, the body (`oblProcBody`), passive and in
    tree form, reads each name after it declares or defines it, and defines each name once on each
    path. -/
theorem oblProcBody_listReads {pre : String} {r : Result} {pn : String}
    (hts : TreeShaped r.nodes)
    (hroot : ∀ n, r.nodes[0]? = some n → n.startSnap = ([], []))
    (hty : RunTyped pre r.nodes r.unreached) (axioms : List PCEntry)
    (hcl : ∀ a ∈ axioms, LExpr.freeVars a.2.1 = []) :
    ListReads [] (oblProcBody pn r axioms (symExecRestBlocks axioms r)) := by
  obtain ⟨vars, hdecl, hok, -⟩ := tree_blockVarDecls pn hts hroot hty axioms hcl
  have hun := hty.unreached_closed
  obtain ⟨G, Dg, N, hpts, hdis, -, -, -⟩ := hty
  obtain ⟨hwr, hchk⟩ := treeStmts_writes hts
  let axA : List Statement := axioms.map (fun (l, e, md) => Statement.assume l e md)
  let rest := symExecRestBlocks axioms r
  let ss := ((axA ++ r.treeStmts) :: rest).flatten
  have hss : ss = axA ++ r.treeStmts ++ rest.flatten := by simp [ss]
  let Base : CoreIdent → Prop := fun x => ∃ ty, (x, ty) ∈ vars
  -- What the tree program writes is collected.
  have hcollT : ∀ c, CmdDeepIn c r.treeStmts → ∀ e ∈ Statement.cmdExprs c,
      e ∈ stmtsCollect (fun e => [e]) (fun _ => []) ss := by
    intro c hc e he
    rw [hss]
    exact CmdDeepIn.collect (CmdDeepIn.append_iff.2 (Or.inl (CmdDeepIn.append_iff.2
        (Or.inr hc)))) e he
  -- The definitions of a node's points are `DefForm`.
  have hform : ∀ d, TreeDef r.nodes d → ∃ ty nm, d.sym = mkSym pre d.idx ty nm := by
    rintro d ⟨i, n, hi, hd⟩
    rcases hd with hd | ⟨o, ho, hd⟩
    · exact ((hpts i n hi).1.2.2.1 d hd).2
    · exact (((hpts i n hi).2 o ho).1.2.2.1 d hd).2
  -- A havoc name an expression of the body reads is declared.
  have hGB : ∀ e ∈ stmtsCollect (fun e => [e]) (fun _ => []) ss, ∀ p ∈ LExpr.freeVars e,
      G p → Base p.1 := by
    intro e he p hp hG
    by_cases hdef : p.1 ∈ Block.definedVars ss false
    · obtain ⟨d, hd, hx⟩ := hok.definedTree _ hdef
      obtain ⟨ty, nm, hs⟩ := hform d hd
      rw [symName_of_form hs] at hx
      exact absurd ⟨p, nm, hG, (Option.some.inj hx).symm⟩ (hdis d hd)
    · exact hok.covers e he p hp hdef
  -- The name of a definition of the tree is not declared.
  have hDB : ∀ d, TreeDef r.nodes d → ∀ x, d.symName? = some x → ¬ Base x := by
    rintro d hd x hx ⟨ty, hv⟩
    exact hok.notDefined _ hv (hok.treeDefined x ⟨d, hd, hx⟩)
  -- A written point whose names are `G`'s or its definitions' is `PtReads`.
  have hpt : ∀ Y, PointScoped pre G N Y → (∀ d ∈ Y.2, TreeDef r.nodes d) →
      (∀ q ∈ Y.1, q.2.1 ∈ stmtsCollect (fun e => [e]) (fun _ => []) ss) →
      (∀ d ∈ Y.2, d.value ∈ stmtsCollect (fun e => [e]) (fun _ => []) ss) →
      PtReads Base Y := by
    intro Y hP hYd hpcC hvC
    refine ⟨fun q hq y hy => ?_, fun newer d older he => ?_⟩
    · obtain ⟨t, hp⟩ := mem_getVars_iff.1 hy
      rcases (hP.1 q hq _ hp).1 with hg | ⟨d, hd, hpd⟩
      · exact Or.inl (hGB _ (hpcC q hq) _ hp hg)
      · exact Or.inr ⟨d, hd, defVar_name hP.2.2 hd hpd⟩
    · have hdY : d ∈ Y.2 := by rw [he]; simp
      obtain ⟨-, ty, nm, hs⟩ := hP.2.2.1 d hdY
      refine ⟨⟨_, symName_of_form hs⟩, fun x hx => ⟨hDB d (hYd d hdY) x hx, ?_⟩,
        fun y hy => ?_⟩
      · exact defForm_name_older (he ▸ hP.2.2) hx
      · obtain ⟨t, hp⟩ := mem_getVars_iff.1 hy
        rcases (hP.2.1 newer d older he _ hp).1 with hg | ⟨d', hd', hpd⟩
        · exact Or.inl (hGB _ (hvC d hdY) _ hp hg)
        · refine Or.inr ⟨d', hd', defVar_name hP.2.2 ?_ hpd⟩
          rw [he]; simp [hd']
  -- The points of the tree are written.
  have hwritten : ∀ Y, (OblPt r.nodes Y ∨ ChildPt r.nodes Y) →
      (∀ q ∈ Y.1, q.2.1 ∈ stmtsCollect (fun e => [e]) (fun _ => []) ss) ∧
      ∀ d ∈ Y.2, d.value ∈ stmtsCollect (fun e => [e]) (fun _ => []) ss := by
    intro Y hY
    refine ⟨fun q hq => hcollT _ ((hwr Y hY).2 q hq) _ (by
      simp [Statement.cmdExprs, Cmd.readExprs]), fun d hd => ?_⟩
    obtain ⟨-, ty, nm, hs⟩ : d.idx < N ∧ ∃ ty nm, d.sym = mkSym pre d.idx ty nm := by
      rcases hY with ⟨i, n, o, hi, ho, rfl⟩ | ⟨i, n, hi, -, rfl⟩
      · exact ((hpts i n hi).2 o ho).1.2.2.1 d hd
      · exact (hpts i n hi).1.2.2.1 d hd
    have hc : CmdExt.cmd (Cmd.init (symIdent pre d.idx nm) (Lambda.LTy.forAll [] ty)
        (.det d.value) #[]) ∈ defCmds d := by simp [defCmds, hs, mkSym_eq]
    exact hcollT _ ((hwr Y hY).1 d hd _ hc) _
      (by simp [Statement.cmdExprs, Cmd.readExprs, ExprOrNondet.toList])
  -- The tree meets `TreeReads`.
  have htr : TreeReads Base r := by
    intro i n hi
    refine ⟨?_, fun o ho => ⟨?_, fun y hy => ?_⟩⟩
    · cases hp : n.parent with
      | none =>
        rcases hts.roots i n hi hp with rfl | ⟨j, nj, hj, hc⟩
        · rw [hroot n hi]
          refine ⟨fun q hq => (by cases hq), fun newer d older he => ?_⟩
          cases newer <;> cases he
        · have hY : ChildPt r.nodes n.startSnap := ⟨i, n, hi, .inr ⟨j, nj, hj, hc⟩, rfl⟩
          exact hpt _ (hpts i n hi).1 (fun d hd => ⟨i, n, hi, Or.inl hd⟩)
            (hwritten _ (Or.inr hY)).1 (hwritten _ (Or.inr hY)).2
      | some p =>
        have hY : ChildPt r.nodes n.startSnap := ⟨i, n, hi, .inl ⟨p, hp⟩, rfl⟩
        exact hpt _ (hpts i n hi).1 (fun d hd => ⟨i, n, hi, Or.inl hd⟩) (hwritten _ (Or.inr hY)).1
          (hwritten _ (Or.inr hY)).2
    · have hY : OblPt r.nodes o.snap := ⟨i, n, o, hi, ho, rfl⟩
      exact hpt _ ((hpts i n hi).2 o ho).1 (fun d hd => ⟨i, n, hi, Or.inr ⟨o, ho, hd⟩⟩)
        (hwritten _ (Or.inl hY)).1 (hwritten _ (Or.inl hY)).2
    · obtain ⟨t, hp⟩ := mem_getVars_iff.1 hy
      have hO := (hpts i n hi).2 o ho
      rcases (hO.2 _ hp).1 with hg | ⟨d, hd, hpd⟩
      · refine Or.inl (hGB _ (hcollT _ (hchk i n hi o ho) _ ?_) _ hp hg)
        unfold checkCmd OblKind.checkCmd
        split <;> simp [Statement.cmdExprs, Cmd.readExprs]
      · exact Or.inr ⟨d, hd, defVar_name hO.1.2.2 hd hpd⟩
  -- The declarations.
  obtain ⟨hd1, hd2⟩ := obVarCmds_reads vars [] hok.nodup (fun _ _ h => by cases h)
  let D0 := cmdsAfter [] (vars.map obVarCmd)
  have hD0 : DOK Base D0 [] := fun x => by
    rw [hd2 x]
    simp [Base]
  -- Each block of the body.
  have hblocks : ∀ b ∈ (axA ++ r.treeStmts) :: rest, ListReads D0 b := by
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · simp only [axA]
      rw [axStmts_eq, treeStmts_eq]
      refine listReads_cmds passive_axCmds (axCmds_reads hcl).1 ?_
      rw [(axCmds_reads hcl).2]
      cases h0 : r.nodes[0]? with
      | none =>
        rw [nodeStmts.eq_def, h0]
        generalize r.nodes.size = f
        cases f <;> exact listReads_nil _
      | some n0 =>
        exact nodeStmts_reads hts htr r.nodes.size 0 n0 ([], []) D0 h0
          ⟨List.nil_suffix, List.nil_suffix⟩ hD0
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hb
      obtain ⟨c1, c2, c3⟩ := hun o ho
      let A := axioms.map (fun (l, e, md) => CmdExt.cmd (Cmd.assume l e md))
      let E := entryCmds o.pc 0 o.defs 0
      have heq : symExecBlock axA o = (A ++ E ++ [checkCmd o]).map Stmt.cmd ++ [] := by
        simp only [symExecBlock, axA, A, E, axStmts_eq, newEntries_eq, checkStmt_eq,
          List.map_append,
          List.map_cons, List.map_nil, List.append_nil]
      rw [heq]
      have hent : E =
          (o.pc.take o.pc.length).reverse.map fun (l, e, md) => CmdExt.cmd (Cmd.assume l e md) := by
        simp [E, entryCmds, c3]
      obtain ⟨a1, a2⟩ := axCmds_reads (D := D0) hcl
      obtain ⟨e1, e2⟩ := assumeCmds_reads (D := D0) (o.pc.take o.pc.length).reverse
        fun q hq y hy => by
          rw [getVars_eq_freeVars_idents,
            c1 q (List.mem_of_mem_take (List.mem_reverse.1 hq))] at hy
          simp at hy
      obtain ⟨k1, -⟩ := checkCmd_reads (D := D0) (o := o) fun y hy => by
        rw [getVars_eq_freeVars_idents, c2] at hy; simp at hy
      obtain ⟨m1, m2⟩ := cmdsReads_append A E D0 a1 (by rw [a2, hent]; exact e1)
      obtain ⟨m3, -⟩ := cmdsReads_append (A ++ E) [checkCmd o] D0 m1
        (by rw [m2, a2, hent, e2]; exact k1)
      refine listReads_cmds (fun c hc => ?_) m3 (listReads_nil _)
      rcases List.mem_append.1 hc with hc | hc
      · rcases List.mem_append.1 hc with hc | hc
        · exact passive_axCmds c hc
        · exact passive_entryCmds c hc
      · rw [List.mem_singleton] at hc
        subst hc
        exact passive_oblCmds o.snap [o] _ (by simp [oblCmds])
  show ListReads [] (oblProcBody pn r axioms rest)
  rw [oblProcBody_eq,
    show blockVarDecls pn ((axA ++ r.treeStmts) :: rest).flatten = vars.map PassiveVC.obVarDecl from
    hdecl, obVarDecls_eq]
  exact listReads_cmds (fun c hc => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hc
      exact Or.inl ⟨_, _, _, _, rfl⟩) hd1 (nestBranches_reads _ hblocks)

/-- A name a well-annotated free variable of an expression carries is one the expression
    reads. -/
private theorem mem_getVars_of_typedFvars {e : Expression.Expr} {x : CoreIdent}
    {ty : Expression.Ty} (h : (x, ty) ∈ Expression.typedFvars e) :
    x ∈ LExpr.LExpr.getVars e := by
  unfold Expression.typedFvars at h
  obtain ⟨⟨y, τ?⟩, hy, he⟩ := List.mem_filterMap.1 h
  cases τ? with
  | none => cases he
  | some τ =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    rw [Lambda.getVars_eq_freeVars_idents]
    exact List.mem_map_of_mem hy

/-- **Annotations agree with a typing along a list that reads only defined names.** For a
    passive list in tree form that reads only names defined before it from `D`
    (`Block.readsDefined`), a typing `A` giving every typed read and every typed definition of
    its commands their annotated types, and a typing `Γ` that agrees with `A` on `D`, the
    list's free-variable annotations agree with `Γ` extended by its definitions
    (`Block.fvarTypesWellAnnotated`). -/
private theorem fvarTypes_of_readsDefined (A : VarTyping Expression) :
    ∀ (ss : List Statement) {D : List CoreIdent} {Γ : VarTyping Expression},
      Block.readsDefined D ss = true → Block.treeForm ss = true →
      Block.passiveForm ss = true → (∀ x ∈ D, Γ x = A x) →
      (∀ c, CmdDeepIn c ss →
        (∀ p ∈ HasTypedVarsImp.typedReadVars (P := Expression) c, A p.1 = some p.2) ∧
        ∀ p ∈ HasTypedVarsImp.typedDefinedVars (P := Expression) c, A p.1 = some p.2) →
      Block.fvarTypesWellAnnotated Γ ss := by
  intro ss
  induction ss using Block.passiveForm.induct
  case case1 => intro _ _ _ _ _ _ _; trivial
  case case2 x ty e md rest ih =>
    intro D Γ hr hT hP hΓ hA
    obtain ⟨hAr, hAd⟩ := hA _ .head
    have hx : A x = some ty := hAd (x, ty) (by
      simp [HasTypedVarsImp.typedDefinedVars, CmdExt.typedDefinedVars, Cmd.typedDefinedVars])
    have hΓ' : ∀ y ∈ x :: D, (Γ.extend [(x, ty)]) y = A y := by
      intro y hy
      unfold VarTyping.extend
      by_cases hxy : x = y
      · subst hxy
        simp [hx]
      · have hb : (x == y) = false := beq_eq_false_iff_ne.2 hxy
        simp only [List.find?_cons, List.find?_nil, hb]
        exact hΓ y ((List.mem_cons.1 hy).resolve_left (Ne.symm hxy))
    rcases e with e | _ <;>
      simp only [Block.readsDefined, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
        List.contains_iff_mem] at hr
    · refine ⟨fun y t hy => ?_, ih hr.2 (by simpa [Block.treeForm] using hT)
        (by simpa [Block.passiveForm] using hP) hΓ' fun c hc => hA c (.tail hc)⟩
      have hyD : y ∈ D := hr.1.2 y (mem_getVars_of_typedFvars hy)
      rw [hΓ y hyD]
      exact hAr (y, t) hy
    · refine ⟨fun y t hy => ?_, ih hr.2 (by simpa [Block.treeForm] using hT)
        (by simpa [Block.passiveForm] using hP) hΓ' fun c hc => hA c (.tail hc)⟩
      simp [HasTypedVarsImp.typedReadVars, CmdExt.typedReadVars, Cmd.getTypedVars,
        ExprOrNondet.getTypedVars] at hy
  case case3 l e md rest ih | case4 l e md rest ih | case5 l e md rest ih
  | case7 l e md rest ih =>
    intro D Γ hr hT hP hΓ hA
    obtain ⟨hAr, -⟩ := hA _ .head
    simp only [Block.readsDefined, Bool.and_eq_true, List.all_eq_true,
      List.contains_iff_mem] at hr
    refine ⟨fun y t hy => ?_, ih hr.2 (by simpa [Block.treeForm] using hT)
      (by simpa [Block.passiveForm] using hP) (fun y hy => by
        simp only [VarTyping.extend, Stmt.typedDefinedVars, HasTypedVarsImp.typedDefinedVars,
          CmdExt.typedDefinedVars, Cmd.typedDefinedVars, List.find?_nil]
        exact hΓ y hy) fun c hc => hA c (.tail hc)⟩
    have hyD : y ∈ D := hr.1 y (mem_getVars_of_typedFvars hy)
    rw [hΓ y hyD]
    exact hAr (y, t) hy
  case case6 t e md rest ihT ihE _ =>
    intro D Γ hr hT hP hΓ hA
    simp only [Block.treeForm, List.isEmpty_iff, Bool.and_eq_true] at hT
    obtain ⟨⟨rfl, hT1⟩, hT2⟩ := hT
    simp only [Block.passiveForm, Bool.and_eq_true] at hP
    simp only [Block.readsDefined, Bool.and_eq_true] at hr
    refine ⟨⟨fun y t hy => by simp [ExprOrNondet.getTypedVars] at hy,
      ihT hr.1 hT1 hP.1.1 hΓ fun c hc => hA c (.thenB hc),
      ihE hr.2 hT2 hP.1.2 hΓ fun c hc => hA c (.elseB hc)⟩, trivial⟩
  case case8 =>
    intro D Γ hr hT hP
    simp_all [Block.passiveForm]

/-- A command of the branches nested as `if *`s is a command of one of them. -/
private theorem deepIn_nestBranches {c : Command} :
    ∀ {bs : List (List Statement)}, CmdDeepIn c (nestBranches bs) → ∃ b ∈ bs, CmdDeepIn c b
  | [], h => by cases h
  | [b], h => ⟨b, List.mem_cons_self, h⟩
  | b :: b' :: bs, h => by
    simp only [nestBranches] at h
    have hfold : ∀ (l : List (List Statement)) (acc : List Statement),
        CmdDeepIn c (l.foldl (fun acc block => [Stmt.ite .nondet acc block .empty]) acc) →
        CmdDeepIn c acc ∨ ∃ x ∈ l, CmdDeepIn c x := by
      intro l
      induction l with
      | nil => exact fun _ h => .inl h
      | cons x l ih =>
        intro acc h
        rcases ih _ h with h | ⟨y, hy, h⟩
        · cases h with
          | thenB h => exact .inl h
          | elseB h => exact .inr ⟨x, List.mem_cons_self, h⟩
          | tail h => cases h
        · exact .inr ⟨y, List.mem_cons_of_mem _ hy, h⟩
    rcases hfold _ b h with h | ⟨x, hx, h⟩
    · exact ⟨b, List.mem_cons_self, h⟩
    · exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

/-- A command of one of the lists is a command of their concatenation. -/
private theorem deepIn_flatten_of {c : Command} :
    ∀ {L : List (List Statement)} {b : List Statement},
      b ∈ L → CmdDeepIn c b → CmdDeepIn c L.flatten
  | b0 :: L, b, hb, h => by
    rw [List.flatten_cons]
    rcases List.mem_cons.1 hb with rfl | hb
    · exact CmdDeepIn.append_iff.2 (Or.inl h)
    · exact CmdDeepIn.append_iff.2 (Or.inr (deepIn_flatten_of hb h))

/-- What a command reads with annotations are the annotated free variables of the expressions it
    reads. -/
private theorem typedRead_sub {c : Command} {p : CoreIdent × Expression.Ty}
    (h : p ∈ HasTypedVarsImp.typedReadVars (P := Expression) c) :
    ∃ e ∈ Statement.cmdExprs c, p ∈ Expression.typedFvars e := by
  rcases c with (⟨x, ty, e | _, md⟩ | ⟨x, e | _, md⟩ | ⟨l, e, md⟩ | ⟨l, e, md⟩ | ⟨l, e, md⟩) |
    ⟨pn, ta, args, md⟩ <;>
  simp_all [HasTypedVarsImp.typedReadVars, CmdExt.typedReadVars, Cmd.getTypedVars,
    ExprOrNondet.getTypedVars, HasFvars.getTypedFvars, Statement.cmdExprs, Cmd.readExprs,
    ExprOrNondet.toList]

/-- The names of the obligation procedure's body, for a shaped tree whose root starts with no path
    condition or definitions, of a typed run, under closed axioms: a set giving each name one
    annotation holds every free variable of an expression of its commands, and every `init` declares
    a name of the set at its annotation. -/
private theorem oblProcBody_good {pre : String} {r : Result} {pn : String}
    (hts : TreeShaped r.nodes)
    (hroot : ∀ n, r.nodes[0]? = some n → n.startSnap = ([], []))
    (hty : RunTyped pre r.nodes r.unreached) (axioms : List PCEntry)
    (hcl : ∀ a ∈ axioms, LExpr.freeVars a.2.1 = []) :
    ∃ Good : NameSet, KnownFunctional Good ∧
      (∀ c, CmdDeepIn c (oblProcBody pn r axioms (symExecRestBlocks axioms r)) →
        ∀ e ∈ Statement.cmdExprs c, ∀ p ∈ LExpr.freeVars e, Good p) ∧
      ∀ c, CmdDeepIn c (oblProcBody pn r axioms (symExecRestBlocks axioms r)) →
        ∀ x ty e md, c = .cmd (.init x ty e md) → ∃ τ, ty = .forAll [] τ ∧ Good (x, some τ) := by
  obtain ⟨vars, hdecl, hok, -⟩ := tree_blockVarDecls pn hts hroot hty axioms hcl
  obtain ⟨Good, hkf, hgc, hgd⟩ := hok.good
  let axA : List Statement := axioms.map (fun (l, e, md) => Statement.assume l e md)
  let rest := symExecRestBlocks axioms r
  let ss := ((axA ++ r.treeStmts) :: rest).flatten
  have hss : ss = axA ++ r.treeStmts ++ rest.flatten := by simp [ss]
  have hbody : oblProcBody pn r axioms rest =
      (vars.map obVarCmd).map Stmt.cmd ++ nestBranches ((axA ++ r.treeStmts) :: rest) := by
    rw [oblProcBody_eq, show blockVarDecls pn
        ((axA ++ r.treeStmts) :: rest).flatten = vars.map PassiveVC.obVarDecl from
    hdecl, obVarDecls_eq]
  -- A command of the body is a declaration or a command of `ss`.
  have hcls : ∀ c, CmdDeepIn c (oblProcBody pn r axioms rest) →
      (∃ v ∈ vars, c = obVarCmd v) ∨ CmdDeepIn c ss := by
    intro c hc
    rw [hbody] at hc
    rcases CmdDeepIn.append_iff.1 hc with hc | hc
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (CmdDeepIn.cmds_iff.1 hc)
      exact .inl ⟨v, hv, rfl⟩
    · obtain ⟨b, hb, hc⟩ := deepIn_nestBranches hc
      exact .inr (deepIn_flatten_of hb hc)
  -- An `init` of `ss` declares a symbol of a definition of the tree at its annotation.
  have hinit : ∀ c, CmdDeepIn c ss → ∀ x ty e md, c = .cmd (.init x ty e md) →
      ∃ τ, ty = .forAll [] τ ∧ Good (x, some τ) := by
    intro c hc x ty e md hce
    subst hce
    have hpt : ∀ Y, (OblPt r.nodes Y ∨ ChildPt r.nodes Y) → ∀ a b,
        CmdExt.cmd (Cmd.init x ty e md) ∈ entryCmds Y.1 a Y.2 b →
        ∃ τ, ty = .forAll [] τ ∧ Good (x, some τ) := by
      intro Y hY a b hm
      rcases mem_entryCmds hm with ⟨d, hd, hm⟩ | ⟨q, -, hq⟩
      · obtain ⟨m, x', τ, hs, he⟩ := mem_defCmds hm
        simp only [CmdExt.cmd.injEq, Cmd.init.injEq] at he
        obtain ⟨rfl, rfl, -, -⟩ := he
        have hTD : TreeDef r.nodes d := by
          rcases hY with ⟨j, n, o, hj, ho, rfl⟩ | ⟨j, n, hj, -, rfl⟩
          · exact ⟨j, n, hj, Or.inr ⟨o, ho, hd⟩⟩
          · exact ⟨j, n, hj, Or.inl hd⟩
        exact ⟨τ, rfl, hgd d hTD (x, some τ) (by simp [hs])⟩
      · cases hq
    rw [hss] at hc
    rcases CmdDeepIn.append_iff.1 hc with hc | hc
    · rcases CmdDeepIn.append_iff.1 hc with hc | hc
      · simp only [axA, axStmts_eq] at hc
        obtain ⟨_, -, he⟩ := List.mem_map.1 (CmdDeepIn.cmds_iff.1 hc)
        cases he
      · rw [treeStmts_eq] at hc
        rcases (nodeStmts_sound r r.nodes.size 0 ([], [])).2 _ hc with
          ⟨Y, hY, a, b, hm⟩ | ⟨j, n, o, -, -, he⟩ | he
        · exact hpt Y hY a b hm
        · unfold checkCmd OblKind.checkCmd at he
          split at he <;> cases he
        · cases he
    · obtain ⟨blk, hblk, hc⟩ := deepIn_flatten hc
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hblk
      obtain ⟨-, -, c3⟩ := hty.unreached_closed o ho
      rw [show symExecBlock _ o = axA ++ newEntries o.pc 0 o.defs 0 ++ [checkStmt o] from rfl,
        newEntries_eq, checkStmt_eq] at hc
      rcases CmdDeepIn.append_iff.1 hc with hc | hc
      · rcases CmdDeepIn.append_iff.1 hc with hc | hc
        · simp only [axA, axStmts_eq] at hc
          obtain ⟨_, -, he⟩ := List.mem_map.1 (CmdDeepIn.cmds_iff.1 hc)
          cases he
        · rcases mem_entryCmds (CmdDeepIn.cmds_iff.1 hc) with ⟨d, hd, -⟩ | ⟨q, -, hq⟩
          · rw [c3] at hd; cases hd
          · cases hq
      · have hm := CmdDeepIn.cmds_iff.1 (show CmdDeepIn _ ([checkCmd o].map Stmt.cmd) from hc)
        rw [List.mem_singleton] at hm
        revert hm
        unfold checkCmd OblKind.checkCmd
        split <;> intro hm <;> cases hm
  refine ⟨Good, hkf, fun c hc e he p hp => ?_, fun c hc x ty e md hce => ?_⟩
  · rcases hcls c hc with ⟨v, -, rfl⟩ | hc
    · simp [obVarCmd, Statement.cmdExprs, Cmd.readExprs, ExprOrNondet.toList] at he
    · exact hgc e (CmdDeepIn.collect hc e he) p hp
  · rcases hcls c hc with ⟨v, hv, rfl⟩ | hc
    · simp only [obVarCmd, CmdExt.cmd.injEq, Cmd.init.injEq] at hce
      obtain ⟨rfl, rfl, -, -⟩ := hce
      obtain ⟨e, he, hve⟩ := hok.occurs v hv
      exact ⟨v.2, rfl, hgc e he _ hve⟩
    · exact hinit c hc x ty e md hce

/-- **The obligation procedure's body is well annotated** from the empty typing, for a shaped tree
    (`TreeShaped`) whose root starts with no path condition or definitions, of a typed run, under
    closed axioms: every annotated free variable it reads carries the type its declaration or
    definition declares it at (`Block.fvarTypesWellAnnotated`). -/
theorem oblProcBody_fvarTypes {pre : String} {r : Result} {pn : String}
    (hts : TreeShaped r.nodes)
    (hroot : ∀ n, r.nodes[0]? = some n → n.startSnap = ([], []))
    (hty : RunTyped pre r.nodes r.unreached) (axioms : List PCEntry)
    (hcl : ∀ a ∈ axioms, LExpr.freeVars a.2.1 = []) :
    Block.fvarTypesWellAnnotated (fun _ => none)
      (oblProcBody pn r axioms (symExecRestBlocks axioms r)) := by
  have hL := oblProcBody_listReads (pn := pn) hts hroot hty axioms hcl
  obtain ⟨Good, hkf, hgc, hgi⟩ := oblProcBody_good (pn := pn) hts hroot hty axioms hcl
  classical
  let A : VarTyping Expression := fun x =>
    if h : ∃ τ, Good (x, some τ) then some (LTy.forAll [] (Classical.choose h)) else none
  have hA : ∀ x τ, Good (x, some τ) → A x = some (LTy.forAll [] τ) := by
    intro x τ h
    have h' : ∃ τ, Good (x, some τ) := ⟨τ, h⟩
    have heq := hkf.1 x _ _ (Classical.choose_spec h') h
    simp only [Option.some.injEq] at heq
    simp only [A, h', ↓reduceDIte, heq]
  refine fvarTypes_of_readsDefined A _ hL.1 hL.2.1 hL.2.2 (fun x hx => by cases hx)
    fun c hc => ⟨fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨e, he, hpe⟩ := typedRead_sub hp
    obtain ⟨τ, h3, h2⟩ := Expression.mem_typedFvars_iff.1 hpe
    rw [h2]
    exact hA _ _ (hgc c hc e he _ h3)
  · rcases c with (⟨x, ty, e, md⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) |
        ⟨_, _, _, _⟩ <;>
      simp only [HasTypedVarsImp.typedDefinedVars, CmdExt.typedDefinedVars,
        Cmd.typedDefinedVars, List.mem_singleton, List.not_mem_nil] at hp
    subst hp
    obtain ⟨τ, rfl, hg⟩ := hgi _ hc x ty e md rfl
    exact hA _ _ hg

/-- A passive list has no loop measure and no `exit` label. -/
private theorem passive_measures_labels :
    ∀ ss : List Statement, Block.passiveForm ss = true →
      Block.measures ss = [] ∧ Block.labels ss = [] := by
  intro ss
  induction ss using Block.passiveForm.induct
  case case1 => intro _; exact ⟨rfl, rfl⟩
  case case2 _ _ _ _ rest ih | case3 _ _ _ rest ih | case4 _ _ _ rest ih
  | case5 _ _ _ rest ih | case7 _ _ _ rest ih =>
    intro h
    rw [Block.passiveForm] at h
    obtain ⟨h1, h2⟩ := ih h
    simp [Block.measures, Stmt.measures, Block.labels, Stmt.labels, h1, h2]
  case case6 t e _ rest ihT ihE ihR =>
    intro h
    rw [Block.passiveForm] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨t1, t2⟩ := ihT h.1.1
    obtain ⟨e1, e2⟩ := ihE h.1.2
    obtain ⟨r1, r2⟩ := ihR h.2
    simp [Block.measures, Stmt.measures, Block.labels, Stmt.labels, t1, t2, e1, e2, r1, r2]
  case case8 => intro h; simp_all [Block.passiveForm]

/-- A type a passive list declares a variable at is the type of one of its `init`s. -/
private theorem passive_initTypes :
    ∀ ss : List Statement, Block.passiveForm ss = true → ∀ ty ∈ Block.initTypes ss,
      ∃ x e md, CmdDeepIn (.cmd (.init x ty e md)) ss := by
  intro ss
  induction ss using Block.passiveForm.induct
  case case1 => intro _ ty h; cases h
  case case2 x ty0 e0 md0 rest ih =>
    intro h ty hty
    rw [Block.passiveForm] at h
    simp only [Block.initTypes, Stmt.initTypes, HasInitTypesImp.initTypes, CmdExt.initTypes,
      Cmd.initTypes, List.mem_append, List.mem_singleton] at hty
    rcases hty with rfl | hty
    · exact ⟨x, e0, md0, .head⟩
    · obtain ⟨x', e', md', h'⟩ := ih h ty hty
      exact ⟨x', e', md', .tail h'⟩
  case case3 _ _ _ rest ih | case4 _ _ _ rest ih | case5 _ _ _ rest ih
  | case7 _ _ _ rest ih =>
    intro h ty hty
    rw [Block.passiveForm] at h
    simp only [Block.initTypes, Stmt.initTypes, HasInitTypesImp.initTypes, CmdExt.initTypes,
      Cmd.initTypes, List.nil_append] at hty
    obtain ⟨x', e', md', h'⟩ := ih h ty hty
    exact ⟨x', e', md', .tail h'⟩
  case case6 t e _ rest ihT ihE ihR =>
    intro h ty hty
    rw [Block.passiveForm] at h
    simp only [Bool.and_eq_true] at h
    simp only [Block.initTypes, Stmt.initTypes, List.mem_append] at hty
    rcases hty with (hty | hty) | hty
    · obtain ⟨x', e', md', h'⟩ := ihT h.1.1 ty hty
      exact ⟨x', e', md', .thenB h'⟩
    · obtain ⟨x', e', md', h'⟩ := ihE h.1.2 ty hty
      exact ⟨x', e', md', .elseB h'⟩
    · obtain ⟨x', e', md', h'⟩ := ihR h.2 ty hty
      exact ⟨x', e', md', .tail h'⟩
  case case8 => intro h; simp_all [Block.passiveForm]

/-- The gate parameters an obligation procedure's entry is checked under: no reserved prefix,
    and every operator declared. -/
@[expose] def oblEntryParams : Core.Logic.InitEnvWFParams :=
  { prefixIdents := [], declaredFuncs := fun _ => true }

/-- A statement list in passive form has no `exit`. -/
private theorem passive_exitsCovered :
    ∀ ss : List Statement, Block.passiveForm ss = true → Block.exitsCoveredByBlocks [] ss := by
  intro ss
  induction ss using Block.passiveForm.induct
  case case1 => intro _; simp [Block.exitsCoveredByBlocks]
  case case2 _ _ _ _ rest ih | case3 _ _ _ rest ih | case4 _ _ _ rest ih
  | case5 _ _ _ rest ih | case7 _ _ _ rest ih =>
    intro h
    rw [Block.passiveForm] at h
    simp only [Block.exitsCoveredByBlocks, Stmt.exitsCoveredByBlocks, true_and]
    exact ih h
  case case6 t e _ rest ihT ihE ihR =>
    intro h
    rw [Block.passiveForm] at h
    simp only [Bool.and_eq_true] at h
    simp only [Block.exitsCoveredByBlocks, Stmt.exitsCoveredByBlocks]
    exact ⟨⟨ihT h.1.1, ihE h.1.2⟩, ihR h.2⟩
  case case8 => intro h; simp_all [Block.passiveForm]

/-- **The obligation procedure's body is well formed to run from the empty store**
    (`BlockInitEnvWF`), as a statement list, under gate parameters with no reserved identifier
    prefix and every operator declared (`oblEntryParams`, `PassiveVC.cfgTgtParams`), a factory
    whose evaluator is well formed and the conditions of `oblProcBody_listReads`. The body has
    no block label, so the reserved label prefixes do not matter. -/
theorem oblProcBody_initEnvWF {pre : String} {r : Result} {pn : String}
    (hts : TreeShaped r.nodes)
    (hroot : ∀ n, r.nodes[0]? = some n → n.startSnap = ([], []))
    (hty : RunTyped pre r.nodes r.unreached) (axioms : List PCEntry)
    (hcl : ∀ a ∈ axioms, LExpr.freeVars a.2.1 = [])
    {params : Core.Logic.InitEnvWFParams} (hpi : params.prefixIdents = [])
    (hdf : params.declaredFuncs = fun _ => true)
    {M : Expression.Factory} (hM : WellFormedSemanticEval (P := Expression) M) :
    Core.Logic.BlockInitEnvWF params
      (oblProcBody pn r axioms (symExecRestBlocks axioms r))
      { store := fun _ => none, factory := M } := by
  have hL := oblProcBody_listReads (pn := pn) hts hroot hty axioms hcl
  obtain ⟨d1, d2, d3, d4⟩ := Block.defUseWellFormed_of_readsDefined (df := fun _ => true) _ hL.1
    hL.2.1 hL.2.2 (dv := fun _ => false) (fun _ => by simp) (fun _ _ => rfl)
  obtain ⟨Good, hkf, -, hgi⟩ := oblProcBody_good (pn := pn) hts hroot hty axioms hcl
  obtain ⟨hmeas, hlab⟩ := passive_measures_labels _ hL.2.2
  obtain ⟨pi, pl, pt, df⟩ := params
  dsimp only at hpi hdf
  subst hpi hdf
  refine { toWellFormedSemanticEval := hM, storeWellDefined := fun _ _ h => (by cases h),
           readWritesDefined := ?_, defsUndefined := fun _ _ => rfl,
           definedVarsNotReserved := fun _ _ _ _ p hp => (by cases hp),
           reservedFresh := fun _ h => (by cases h),
           exitsNotReserved := fun l hl _ _ => absurd (hlab ▸ hl) List.not_mem_nil,
           defUseOk := ?_, initTypesInhabited := ?_, fvarTypesOk := ?_,
           factoryDeclared := fun _ _ => rfl, runtimeFactoryDeclared := fun _ _ => rfl,
           measuresTyped := ?_ }
  · intro x hx hnd
    rw [Block.touchedVars, Block.modifiedOrDefinedVars, List.mem_append, List.mem_append,
      d2] at hx
    rcases hx with (hx | hx) | hx
    · cases hx
    · exact absurd (d3 x hx) hnd
    · rcases d4 x hx with h | h
      · cases h
      · exact absurd h hnd
  · exact d1
  · intro ty hty
    obtain ⟨x, e, md, hd⟩ := passive_initTypes _ hL.2.2 ty hty
    obtain ⟨τ, rfl, hg⟩ := hgi _ hd x ty e md rfl
    obtain ⟨τ', hτ', hgr⟩ := hkf.2 _ hg
    cases hτ'
    exact exists_valueOfTy_of_ground M hgr
  · exact ⟨fun _ => none, fun _ _ h => (by cases h),
      oblProcBody_fvarTypes hts hroot hty axioms hcl⟩
  · intro m hm
    rw [hmeas] at hm
    cases hm

/-- **The obligation procedure's body is well formed to run from the empty store**
    as a block (`BlockInitEnvWF`, under `oblEntryParams`). -/
theorem oblProcBody_blockInitEnvWF {pre : String} {r : Result} {pn : String}
    (hts : TreeShaped r.nodes)
    (hroot : ∀ n, r.nodes[0]? = some n → n.startSnap = ([], []))
    (hty : RunTyped pre r.nodes r.unreached) (axioms : List PCEntry)
    (hcl : ∀ a ∈ axioms, LExpr.freeVars a.2.1 = [])
    {M : Expression.Factory} (hM : WellFormedSemanticEval (P := Expression) M) :
    Core.Logic.BlockInitEnvWF oblEntryParams
      [Stmt.block "" (oblProcBody pn r axioms (symExecRestBlocks axioms r)) #[]]
      { store := fun _ => none, factory := M } :=
  Core.Logic.blockInitEnvWF_block
    (oblProcBody_initEnvWF hts hroot hty axioms hcl rfl rfl hM)

/-- The obligation procedure's body has no `exit` that escapes it, for a shaped tree whose root
    starts with no path condition or definitions, of a typed run, under closed axioms: it is in
    passive form, which has no `exit`. -/
theorem oblProcBody_exitsCovered {pre : String} {r : Result} {pn : String}
    (hts : TreeShaped r.nodes)
    (hroot : ∀ n, r.nodes[0]? = some n → n.startSnap = ([], []))
    (hty : RunTyped pre r.nodes r.unreached) (axioms : List PCEntry)
    (hcl : ∀ a ∈ axioms, LExpr.freeVars a.2.1 = []) :
    Block.exitsCoveredByBlocks []
      (oblProcBody pn r axioms (symExecRestBlocks axioms r)) :=
  passive_exitsCovered _ (oblProcBody_listReads hts hroot hty axioms hcl).2.2

end

end Core.SymExec
