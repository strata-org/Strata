/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.LowerDispatch
public import Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.LowerDispatch
import all Strata.Languages.Cortex.Module
import Std.Data.String.ToNat

/-! # Properties of `LowerDispatch`

The shape of the body that `lowerBody` builds. Each block of the input body becomes a block at
the same label whose commands are the input's up to the first virtual call that tests a target;
such a call becomes a jump to a chain of blocks that test the receiver's class (`Chain`), each
calling one target and jumping to a fresh block that holds the remaining commands. A virtual
call that tests no target becomes the type test and the call of the owner's procedure in the
same block. `Seg` relates the commands of an input block to those of the output that run them.

The labels the pass makes (`freshName`) have the prefix `$dispatch` and are distinct, since each
has its own number.

## Key definitions

- `freshName`, `freshLabels`, `tested`, `testCmd`, `testId`: the labels and the commands the
  pass makes.
- `Chain`, `Seg`, `LookIn`: the blocks that run a block of the input.

## Key theorems

- `freshName_inj`, `freshName_pfx`: fresh labels are distinct and have the prefix `$dispatch`.
- `lowerBody_blocks`: each block of a body is run by the blocks of its lowering (`Seg`).
- `lowerBody_inits`, `lowerBody_declared`, `lowerBody_used`, `lowerBody_labels`: the variables
  and labels of a lowered body.
-/

namespace Cortex.LowerDispatch

open Imperative Lambda

public section

/-! ## Fresh labels -/

/-- The label `freshLabel` makes from the base `base` and the number `n`. -/
@[expose] def freshName (base : String) (n : Nat) : Label := s!"{base}$vd{n}"

/-- The bases of the labels the pass makes. -/
@[expose] def bases : List String :=
  ["$dispatch_default", "$dispatch", "$dispatch_test", "$dispatch_join"]

/-- The labels that the bases `bs` give from the number `n` on, one number per base. -/
@[expose] def freshLabels : Nat → List String → List Label
  | _, [] => []
  | n, b :: bs => freshName b n :: freshLabels (n + 1) bs

/-- The prefix of every label the pass makes. -/
@[expose] def labelPfx : String := "$dispatch"

/-- The characters of a fresh label: its base, `$vd`, then the digits of its number. -/
theorem freshName_toList (b : String) (n : Nat) :
    (freshName b n).toList = b.toList ++ '$' :: 'v' :: 'd' :: Nat.toDigits 10 n := by
  simp only [freshName, String.toList_append]
  show b.toList ++ "$vd".toList ++ n.repr.toList = _
  rw [Nat.toList_repr]
  simp

/-- Digits followed by `d` determine the digits and the rest. -/
private theorem digits_cancel : ∀ {a₁ a₂ r₁ r₂ : List Char}, (∀ c ∈ a₁, c.isDigit = true) →
    (∀ c ∈ a₂, c.isDigit = true) → a₁ ++ 'd' :: r₁ = a₂ ++ 'd' :: r₂ → a₁ = a₂
  | [], [], _, _, _, _, _ => rfl
  | [], c :: _, _, _, _, h₂, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact absurd (h₂ 'd' (.head _)) (by decide)
  | c :: _, [], _, _, h₁, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact absurd (h₁ 'd' (.head _)) (by decide)
  | c :: a₁, c' :: a₂, _, _, h₁, h₂, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [digits_cancel (fun x hx => h₁ x (.tail _ hx)) (fun x hx => h₂ x (.tail _ hx)) h]

/-- The digits of a number are digits. -/
private theorem toDigits_isDigit {n : Nat} {c : Char} (h : c ∈ (Nat.toDigits 10 n).reverse) :
    c.isDigit = true :=
  Nat.isDigit_of_mem_toDigits (by decide) (by decide) (List.mem_reverse.1 h)

/-- **Fresh labels with distinct numbers are distinct.** -/
theorem freshName_inj {b₁ b₂ : String} {n₁ n₂ : Nat} (h : freshName b₁ n₁ = freshName b₂ n₂) :
    n₁ = n₂ := by
  have h' := congrArg (fun s => s.toList.reverse) h
  simp only [freshName_toList, List.reverse_append, List.reverse_cons, List.append_assoc,
    List.cons_append] at h'
  have hd := digits_cancel (fun _ => toDigits_isDigit) (fun _ => toDigits_isDigit) h'
  have hr : n₁.repr.toList = n₂.repr.toList := by
    rw [Nat.toList_repr, Nat.toList_repr, ← List.reverse_reverse (Nat.toDigits 10 n₁), hd,
      List.reverse_reverse]
  exact Nat.repr_injective (String.toList_inj.1 hr)

/-- A fresh label has the prefix `$dispatch`. -/
theorem freshName_pfx {b : String} (hb : b ∈ bases) (n : Nat) :
    labelPfx.toList <+: (freshName b n).toList := by
  rw [freshName_toList]
  refine List.IsPrefix.trans ?_ (List.prefix_append _ _)
  simp only [bases, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> simp [labelPfx, List.IsPrefix]

/-- A fresh label has at least two `$`. -/
private theorem freshName_count {b : String} (hb : b ∈ bases) (n : Nat) :
    2 ≤ (freshName b n).toList.count '$' := by
  rw [freshName_toList, List.count_append, List.count_cons_self]
  have h1 : 1 ≤ b.toList.count '$' := by
    simp only [bases, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> simp
  simp only [List.count_cons]
  omega

/-- The entry label of a lowered body is no fresh label. -/
@[expose] def entryLabel : Label := "$dispatchEntry"

/-- The entry label of a lowered body is no fresh label. -/
theorem entryLabel_ne {b : String} (hb : b ∈ bases) (n : Nat) : entryLabel ≠ freshName b n := by
  intro h
  have h2 := freshName_count hb n
  rw [← h] at h2
  simp [entryLabel] at h2

/-- The fresh labels of a list of bases split at an append. -/
theorem freshLabels_append : ∀ (n : Nat) (xs ys : List String),
    freshLabels n (xs ++ ys) = freshLabels n xs ++ freshLabels (n + xs.length) ys
  | n, [], ys => by simp [freshLabels]
  | n, x :: xs, ys => by
    simp only [List.cons_append, freshLabels, freshLabels_append (n + 1) xs ys, List.length_cons]
    rw [show n + 1 + xs.length = n + (xs.length + 1) by omega]

/-- A fresh label of the bases `xs` from `n` has a base of `xs` and a number in
`[n, n + xs.length)`. -/
theorem mem_freshLabels : ∀ {n : Nat} {xs : List String} {t : Label}, t ∈ freshLabels n xs →
    ∃ b ∈ xs, ∃ k, n ≤ k ∧ k < n + xs.length ∧ t = freshName b k
  | _, [], _, h => nomatch h
  | n, x :: xs, t, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨x, .head _, n, Nat.le_refl _, by simp, rfl⟩
    · obtain ⟨b, hb, k, h1, h2, rfl⟩ := mem_freshLabels h
      exact ⟨b, .tail _ hb, k, by omega, by simp; omega, rfl⟩

/-- The fresh labels of a list of bases are distinct. -/
theorem freshLabels_nodup : ∀ (n : Nat) (xs : List String), (freshLabels n xs).Nodup
  | _, [] => .nil
  | n, x :: xs => by
    refine List.nodup_cons.2 ⟨fun h => ?_, freshLabels_nodup (n + 1) xs⟩
    obtain ⟨_, -, k, h1, -, he⟩ := mem_freshLabels h
    have := freshName_inj he
    omega

/-- The fresh labels have as many entries as bases. -/
theorem freshLabels_length : ∀ (n : Nat) (xs : List String), (freshLabels n xs).length = xs.length
  | _, [] => rfl
  | n, _ :: xs => by simp [freshLabels, freshLabels_length (n + 1) xs]

/-! ## Commands the pass makes -/

/-- The test variable as an identifier. -/
@[expose] def testId : Core.Expression.Ident := ident testVar

/-- The targets a virtual call of `owner`'s `meth` tests, in order: those of `dispatchTargets`
without the last ones whose procedure is the owner's, which the call of the owner's procedure
runs. -/
@[expose] def tested (Γ : UnorderedProgram) (owner : TypeName) (meth : String) :
    List (TypeName × ProcName) :=
  ((Γ.dispatchTargets owner meth).reverse.dropWhile (·.2 == implName owner meth)).reverse

/-- The type test against `d` of the receiver of a virtual call with arguments `args`. -/
@[expose] def testCmd (d : TypeName) (args : List Expr) (md : MD) : IRCmd :=
  .instanceOf testId (args.headD (mkFvar "")) (mono (tcon d)) md

/-- The block of a lowered body at its entry: the declaration of the test variable, then a jump
to the input body's entry. -/
@[expose] def initBlock (entry : Label) : LBlock :=
  { cmds := [.cmd (.init testId (mono .bool) .nondet .empty)], transfer := .goto entry }

/-! ## The blocks that run a block of the input -/

section Shape

variable (B : Label → List IRCmd → DetTransferCmd Label Core.Expression → Prop) (Ok : Label → Prop)

/-- The chain of type tests of a virtual call into `lhs` of `owner`'s `meth` with arguments
`args`, from the block `first`, testing the targets `ds` in order and jumping to `join` after the
call. The block of a tested target `(d, q)` tests the receiver against `d` and jumps to a block
that calls `q`, or to the chain of the next targets; the last block calls the owner's procedure.
`B t cs tr` states that the block at `t` has commands `cs` and transfer `tr`, and `Ok` holds of
the labels of the chain. -/
inductive Chain (lhs : List Core.Expression.Ident) (owner : TypeName) (meth : String)
    (args : List Expr) (md : MD) (join : Label) : Label → List (TypeName × ProcName) → Prop where
  | nil {first} : B first [.call lhs (implName owner meth) args md] (.goto join) → Ok first →
      Chain lhs owner meth args md join first []
  | cons {first yes next d q ds} :
      B first [testCmd d args md] (.condGoto (mkFvar testVar) yes next md) →
      B yes [.call lhs q args md] (.goto join) → Ok first → Ok yes →
      Chain lhs owner meth args md join next ds →
      Chain lhs owner meth args md join first ((d, q) :: ds)

/-- The commands `cs'`, with the transfer `tr'`, of the output's block at `t` run the remaining
commands `cs` of a block of the input whose transfer is `tr`, in a body whose test variable is
declared when `k`: a command that is no virtual call is kept; a virtual call that tests no target
becomes the type test against its owner and the call of the owner's procedure; a virtual call
that tests targets ends the block with a jump to its chain, whose calls jump to a block that runs
the remaining commands. `Ok` holds of every label. -/
inductive Seg (Γ : UnorderedProgram) (k : Bool) (tr : DetTransferCmd Label Core.Expression) :
    List IRCmd → Label → List IRCmd → DetTransferCmd Label Core.Expression → Prop where
  | nil {t} : Ok t → Seg Γ k tr [] t [] tr
  | cons {c cs t cs' tr'} : c.isVirtualCall = false → Seg Γ k tr cs t cs' tr' →
      Seg Γ k tr (c :: cs) t (c :: cs') tr'
  | inl {lhs owner meth args md cs t cs' tr'} : k = true → tested Γ owner meth = [] →
      Seg Γ k tr cs t cs' tr' →
      Seg Γ k tr (.virtualCall lhs owner meth args md :: cs) t
        (testCmd owner args md :: .call lhs (implName owner meth) args md :: cs') tr'
  | chain {lhs owner meth args md cs t first join cj trj} : k = true →
      tested Γ owner meth ≠ [] → Ok t →
      Chain B Ok lhs owner meth args md join first (tested Γ owner meth) →
      B join cj trj → Ok join → Seg Γ k tr cs join cj trj →
      Seg Γ k tr (.virtualCall lhs owner meth args md :: cs) t [] (.goto first)

end Shape

/-- A chain stays one for weaker block and label facts. -/
theorem Chain.mono {B B' : Label → List IRCmd → DetTransferCmd Label Core.Expression → Prop}
    {Ok Ok' : Label → Prop} (hB : ∀ t cs tr, Ok t → B t cs tr → B' t cs tr)
    (hO : ∀ t, Ok t → Ok' t) {lhs owner meth args md join first ds}
    (h : Chain B Ok lhs owner meth args md join first ds) :
    Chain B' Ok' lhs owner meth args md join first ds := by
  induction h with
  | nil hb ho => exact .nil (hB _ _ _ ho hb) (hO _ ho)
  | cons hf hy hof hoy _ ih =>
    exact .cons (hB _ _ _ hof hf) (hB _ _ _ hoy hy) (hO _ hof) (hO _ hoy) ih

/-- A segment stays one for weaker block and label facts. -/
theorem Seg.mono {B B' : Label → List IRCmd → DetTransferCmd Label Core.Expression → Prop}
    {Ok Ok' : Label → Prop} (hB : ∀ t cs tr, Ok t → B t cs tr → B' t cs tr)
    (hO : ∀ t, Ok t → Ok' t) {Γ k tr cs t cs' tr'} (h : Seg B Ok Γ k tr cs t cs' tr') :
    Seg B' Ok' Γ k tr cs t cs' tr' := by
  induction h with
  | nil ho => exact .nil (hO _ ho)
  | cons hc _ ih => exact .cons hc ih
  | inl hk ht _ ih => exact .inl hk ht ih
  | chain hk ht hot hch hj hoj _ ih =>
    exact .chain hk ht (hO _ hot) (hch.mono hB hO) (hB _ _ _ hoj hj) (hO _ hoj) ih

/-- The label of a segment satisfies `Ok`. -/
theorem Seg.ok {B : Label → List IRCmd → DetTransferCmd Label Core.Expression → Prop}
    {Ok : Label → Prop} {Γ k tr cs t cs' tr'} (h : Seg B Ok Γ k tr cs t cs' tr') : Ok t := by
  induction h with
  | nil ho => exact ho
  | cons _ _ ih => exact ih
  | inl _ _ _ ih => exact ih
  | chain _ _ hot => exact hot

/-- The list `N` holds a block at `t` with commands `cs` and transfer `tr`. -/
@[expose] def At (N : List (Label × LBlock)) (t : Label) (cs : List IRCmd)
    (tr : DetTransferCmd Label Core.Expression) : Prop :=
  ∃ blk, (t, blk) ∈ N ∧ blk.cmds = cs ∧ blk.transfer = tr

/-- The first block of `N` at `t` has commands `cs` and transfer `tr`. -/
@[expose] def LookIn (N : List (Label × LBlock)) (t : Label) (cs : List IRCmd)
    (tr : DetTransferCmd Label Core.Expression) : Prop :=
  ∃ blk, N.lookup t = some blk ∧ blk.cmds = cs ∧ blk.transfer = tr

/-! ## Runs of the pass's state -/

/-- The state `s'` after a run from `s` that pushed the blocks `N` and made labels with the bases
`xs`, all of origin `o`. -/
structure Grow (o : Label) (s s' : St) (N : List (Label × LBlock)) (xs : List String) : Prop where
  blocks : s'.blocks.toList = s.blocks.toList ++ N
  added : s'.added.toList = s.added.toList ++ (freshLabels s.fresh xs).map (o, ·)
  fresh : s'.fresh = s.fresh + xs.length
  bases : ∀ b ∈ xs, b ∈ bases

/-- Runs compose. -/
theorem Grow.trans {o : Label} {s s₁ s₂ : St} {N₁ N₂ : List (Label × LBlock)}
    {xs₁ xs₂ : List String} (h₁ : Grow o s s₁ N₁ xs₁) (h₂ : Grow o s₁ s₂ N₂ xs₂) :
    Grow o s s₂ (N₁ ++ N₂) (xs₁ ++ xs₂) where
  blocks := by rw [h₂.blocks, h₁.blocks, List.append_assoc]
  added := by rw [h₂.added, h₁.added, h₁.fresh, freshLabels_append, List.map_append,
    List.append_assoc]
  fresh := by rw [h₂.fresh, h₁.fresh, List.length_append, Nat.add_assoc]
  bases b hb := (List.mem_append.1 hb).elim (h₁.bases b) (h₂.bases b)

/-- The run of `freshLabel`. -/
theorem freshLabel_run (o base : String) (s : St) :
    (freshLabel o base).run s = (freshName base s.fresh,
      { s with fresh := s.fresh + 1, added := s.added.push (o, freshName base s.fresh) }) := (rfl)

/-- The run of `addBlock`. -/
theorem addBlock_run (l : Label) (b : LBlock) (s : St) :
    (addBlock l b).run s = ((), { s with blocks := s.blocks.push (l, b) }) := (rfl)

/-- A run of `freshLabel` makes one label. -/
theorem grow_fresh {o base : String} (hb : base ∈ bases) (s : St) :
    Grow o s ((freshLabel o base).run s).2 [] [base] where
  blocks := by simp [freshLabel_run]
  added := by simp [freshLabel_run, freshLabels]
  fresh := by simp [freshLabel_run]
  bases b h := by simp only [List.mem_singleton] at h; subst h; exact hb

/-- A run of `addBlock` pushes one block. -/
theorem grow_add (o l : Label) (b : LBlock) (s : St) :
    Grow o s ((addBlock l b).run s).2 [(l, b)] [] where
  blocks := by simp [addBlock_run]
  added := by simp [addBlock_run, freshLabels]
  fresh := by simp [addBlock_run]
  bases _ h := nomatch h

/-- The commands that `chain` puts in a block: a type test or a call, of the call's arguments and
targets. -/
@[expose] def ChainCmd (lhs : List Core.Expression.Ident) (args : List Expr) (md : MD) (c : IRCmd) :
    Prop :=
  (∃ d, c = testCmd d args md) ∨ ∃ q, c = .call lhs q args md

/-- The transfers of the blocks of a lowered body: the transfer `tr` of the input's block, a
jump, or a jump on the test variable. -/
@[expose] def TransferOK (tr t : DetTransferCmd Label Core.Expression) : Prop :=
  t = tr ∨ (∃ j, t = .goto j) ∨ ∃ y n md, t = .condGoto (mkFvar testVar) y n md

/-- **The run of `chain`.** It makes one fresh label per block it pushes, in order, and the
blocks form a chain (`Chain`) from the label it returns. -/
theorem chain_run (o : Label) (lhs : List Core.Expression.Ident) (owner : TypeName)
    (meth : String) (args : List Expr) (md : MD) (join : Label) :
    ∀ (ds : List (TypeName × ProcName)) (s : St), ∃ N xs,
      Grow o s ((chain o lhs owner meth args md join ds).run s).2 N xs ∧
      N.map Prod.fst = freshLabels s.fresh xs ∧
      Chain (At N) (· ∈ freshLabels s.fresh xs) lhs owner meth args md join
        ((chain o lhs owner meth args md join ds).run s).1 ds ∧
      ∀ lb ∈ N, (∀ c ∈ lb.2.cmds, ChainCmd lhs args md c) ∧
        TransferOK (.goto join) lb.2.transfer
  | [], s => by
    let B : LBlock := { cmds := [.call lhs (implName owner meth) args md], transfer := .goto join }
    let s₁ := ((freshLabel o "$dispatch_default").run s).2
    have hr : (chain o lhs owner meth args md join []).run s =
        (freshName "$dispatch_default" s.fresh, ((addBlock (freshName "$dispatch_default" s.fresh)
          B).run s₁).2) := by rw [chain]; rfl
    rw [hr]
    refine ⟨_, _, (grow_fresh (by simp [bases]) s).trans (grow_add o _ B s₁), rfl, ?_, ?_⟩
    · exact .nil ⟨B, .head _, rfl, rfl⟩ (by simp [freshLabels])
    · intro lb hlb
      simp only [List.nil_append, List.mem_singleton] at hlb
      subst hlb
      exact ⟨fun c hc => .inr ⟨_, List.mem_singleton.1 hc⟩, .inl rfl⟩
  | (d, q) :: ds, s => by
    obtain ⟨N, xs, hg, hl, hc, hb⟩ := chain_run o lhs owner meth args md join ds s
    generalize hr₀ : (chain o lhs owner meth args md join ds).run s = r at hg hl hc
    obtain ⟨next, s₁⟩ := r
    have hf₁ : s₁.fresh = s.fresh + xs.length := hg.fresh
    let yes := freshName "$dispatch" s₁.fresh
    let By : LBlock := { cmds := [.call lhs q args md], transfer := .goto join }
    let s₂ := ((freshLabel o "$dispatch").run s₁).2
    let s₃ := ((addBlock yes By).run s₂).2
    let test := freshName "$dispatch_test" s₃.fresh
    let Bt : LBlock := { cmds := [testCmd d args md],
                         transfer := .condGoto (mkFvar testVar) yes next md }
    let s₄ := ((freshLabel o "$dispatch_test").run s₃).2
    have hr : (chain o lhs owner meth args md join ((d, q) :: ds)).run s =
        (test, ((addBlock test Bt).run s₄).2) := by
      rw [chain, StateT.run_bind, hr₀]
      rfl
    rw [hr]
    have hg' := ((((hg.trans (grow_fresh (o := o) (by simp [bases]) s₁)).trans
      (grow_add o yes By s₂)).trans (grow_fresh (o := o) (by simp [bases]) s₃)).trans
      (grow_add o test Bt s₄))
    simp only [List.append_nil, List.append_assoc, List.singleton_append]
      at hg'
    have hF : freshLabels s.fresh (xs ++ ["$dispatch", "$dispatch_test"]) =
        freshLabels s.fresh xs ++ [yes, test] := by
      rw [freshLabels_append, ← hf₁]
      rfl
    refine ⟨_, _, hg', ?_, ?_, ?_⟩
    · rw [List.map_append, hl, hF]; rfl
    · rw [hF]
      refine .cons ⟨Bt, by simp, rfl, rfl⟩ ⟨By, by simp, rfl, rfl⟩ (by simp) (by simp)
        (hc.mono (fun t cs tr _ ⟨blk, hm, h1, h2⟩ => ⟨blk, List.mem_append_left _ hm, h1, h2⟩)
          fun t ht => List.mem_append_left _ ht)
    · intro lb hlb
      rcases List.mem_append.1 hlb with hlb | hlb
      · exact hb lb hlb
      · rcases List.mem_cons.1 hlb with rfl | hlb
        · exact ⟨fun c hc => .inr ⟨_, List.mem_singleton.1 hc⟩, .inl rfl⟩
        · rcases List.mem_singleton.1 hlb with rfl
          exact ⟨fun c hc => .inl ⟨_, List.mem_singleton.1 hc⟩, .inr (.inr ⟨_, _, _, rfl⟩)⟩

/-- The commands of a lowered block of the commands `cs`: a command of `cs` that is no virtual
call, or a type test or call of a virtual call of `cs`, with its arguments and targets. -/
@[expose] def FromCmds (cs : List IRCmd) (c : IRCmd) : Prop :=
  (c ∈ cs ∧ c.isVirtualCall = false) ∨ ∃ lhs owner meth args md,
    IRCmd.virtualCall lhs owner meth args md ∈ cs ∧ ChainCmd lhs args md c

/-- A function of commands that gives nothing for a virtual call and for the commands the pass
makes from one. -/
@[expose] def Kills {β : Type} (g : IRCmd → List β) : Prop :=
  (∀ lhs owner meth args md, g (.virtualCall lhs owner meth args md) = []) ∧
  (∀ lhs args md c, ChainCmd lhs args md c → g c = [])

/-- A command that is no virtual call. -/
theorem isVirtualCall_false {c : IRCmd} (h : c.isVirtualCall = true) :
    ∃ lhs owner meth args md, c = .virtualCall lhs owner meth args md := by
  cases c <;> simp_all [IRCmd.isVirtualCall]

/-- `splitBlock` on a command that is no virtual call pushes it. -/
theorem splitBlock_other (prog : UnorderedProgram) (o label : Label) (pre : Array IRCmd)
    {c : IRCmd} (cs : List IRCmd) (tr : DetTransferCmd Label Core.Expression)
    (hc : c.isVirtualCall = false) :
    splitBlock prog o label pre (c :: cs) tr = splitBlock prog o label (pre.push c) cs tr := by
  cases c <;> first | rfl | simp [IRCmd.isVirtualCall] at hc

/-- The blocks of the chain carry no values of a killing function. -/
private theorem flatMap_chain {β : Type} {g : IRCmd → List β} (hg : Kills g)
    {lhs : List Core.Expression.Ident} {args : List Expr} {md : MD} {N : List (Label × LBlock)}
    (hN : ∀ lb ∈ N, ∀ c ∈ lb.2.cmds, ChainCmd lhs args md c) :
    N.flatMap (fun lb => lb.2.cmds.flatMap g) = [] :=
  List.flatMap_eq_nil_iff.2 fun lb hlb =>
    List.flatMap_eq_nil_iff.2 fun c hc => hg.2 _ _ _ c (hN lb hlb c hc)

/-- **The run of `splitBlock`.** From a state whose numbers do not give the label `label`, the run
pushes blocks whose labels are `label` and the fresh labels it makes; the block at `label` holds
`pre` and the start of the lowering of `cs`, which runs `cs` (`Seg`); every command of a pushed
block comes from `pre` or `cs`, every transfer is `tr` or a jump; and a function `g` that kills
virtual calls and the commands the pass makes gives on the pushed blocks what it gives on `pre`
and `cs`. -/
theorem splitBlock_run {β : Type} (g : IRCmd → List β) (hg : Kills g) (prog : UnorderedProgram)
    (o : Label) (tr : DetTransferCmd Label Core.Expression) :
    ∀ (cs : List IRCmd) (label : Label) (pre : Array IRCmd) (s : St),
      (∀ b ∈ bases, ∀ k, s.fresh ≤ k → label ≠ freshName b k) →
      ∃ N xs, Grow o s ((splitBlock prog o label pre cs tr).run s).2 N xs ∧
        (N.map Prod.fst).Perm (label :: freshLabels s.fresh xs) ∧
        (∃ blk cs₀, (label, blk) ∈ N ∧ blk.cmds = pre.toList ++ cs₀ ∧
          Seg (At N) (fun t => t = label ∨ t ∈ freshLabels s.fresh xs) prog true tr cs label cs₀
            blk.transfer) ∧
        (∀ lb ∈ N, (∀ c ∈ lb.2.cmds, c ∈ pre.toList ∨ FromCmds cs c) ∧
          TransferOK tr lb.2.transfer) ∧
        N.flatMap (fun lb => lb.2.cmds.flatMap g) = pre.toList.flatMap g ++ cs.flatMap g
  | [], label, pre, s, _ => by
    let B : LBlock := { cmds := pre.toList, transfer := tr }
    have hr : splitBlock prog o label pre [] tr = addBlock label B := by rw [splitBlock]
    rw [hr]
    refine ⟨_, _, grow_add o label B s, by simp [freshLabels], ⟨B, [], .head _, by simp [B], ?_⟩,
      ?_, by simp [B]⟩
    · exact .nil (.inl rfl)
    · intro lb hlb
      simp only [List.mem_singleton] at hlb
      subst hlb
      exact ⟨fun c hc => .inl hc, .inl rfl⟩
  | c :: cs, label, pre, s, hlab => by
    by_cases hv : c.isVirtualCall = true
    · obtain ⟨lhs, owner, meth, args, md, rfl⟩ := isVirtualCall_false hv
      have hvc : ∀ (c' : IRCmd) (cs' : List IRCmd), FromCmds cs c' →
          FromCmds (.virtualCall lhs owner meth args md :: cs) c' := by
        rintro c' cs' (⟨h1, h2⟩ | ⟨a, b, m, r, d, h1, h2⟩)
        · exact .inl ⟨.tail _ h1, h2⟩
        · exact .inr ⟨a, b, m, r, d, .tail _ h1, h2⟩
      have hself : ∀ c', ChainCmd lhs args md c' →
          FromCmds (.virtualCall lhs owner meth args md :: cs) c' :=
        fun c' h => .inr ⟨lhs, owner, meth, args, md, .head _, h⟩
      cases ht : tested prog owner meth with
      | nil =>
        have hr : splitBlock prog o label pre (.virtualCall lhs owner meth args md :: cs) tr =
            splitBlock prog o label ((pre.push (testCmd owner args md)).push
              (.call lhs (implName owner meth) args md)) cs tr := by
          rw [splitBlock]
          have ht' := ht
          simp only [tested] at ht'
          simp only [ht']
          rfl
        rw [hr]
        obtain ⟨N, xs, hgr, hp, ⟨blk, cs₀, hm, hcmd, hseg⟩, hb, hf⟩ :=
          splitBlock_run g hg prog o tr cs label _ s hlab
        refine ⟨N, xs, hgr, hp, ⟨blk, _ :: _ :: cs₀, hm, by simp [hcmd], .inl rfl ht hseg⟩,
          fun lb hlb => ⟨fun c' hc' => ?_, (hb lb hlb).2⟩, ?_⟩
        · rcases (hb lb hlb).1 c' hc' with h | h
          · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at h
            rcases h with (h | rfl) | rfl
            · exact .inl h
            · exact .inr (hself _ (.inl ⟨owner, rfl⟩))
            · exact .inr (hself _ (.inr ⟨_, rfl⟩))
          · exact .inr (hvc c' cs h)
        · rw [hf]
          simp [hg.1, hg.2 lhs args md _ (.inl ⟨owner, rfl⟩), hg.2 lhs args md _ (.inr ⟨_, rfl⟩)]
      | cons dq ds =>
        let s₁ := ((freshLabel o "$dispatch_join").run s).2
        let join := freshName "$dispatch_join" s.fresh
        obtain ⟨Nc, xc, hgc, hlc, hcc, hbc⟩ :=
          chain_run o lhs owner meth args md join (dq :: ds) s₁
        generalize hrc : (chain o lhs owner meth args md join (dq :: ds)).run s₁ = rc at hgc hcc
        obtain ⟨first, s₂⟩ := rc
        let Bl : LBlock := { cmds := pre.toList, transfer := .goto first }
        let s₃ := ((addBlock label Bl).run s₂).2
        have hs₃ : s₃.fresh = s.fresh + 1 + xc.length := by
          show s₂.fresh = _; rw [hgc.fresh]; rfl
        have hjoin : ∀ b ∈ bases, ∀ k, s₃.fresh ≤ k → join ≠ freshName b k := fun b _ k hk he => by
          have := freshName_inj he; omega
        obtain ⟨Nr, xr, hgr, hpr, ⟨bj, cj, hmj, hcj, hsegj⟩, hbr, hfr⟩ :=
          splitBlock_run g hg prog o tr cs join #[] s₃ hjoin
        have hr : (splitBlock prog o label pre (.virtualCall lhs owner meth args md :: cs)
            tr).run s =
            (splitBlock prog o join #[] cs tr).run s₃ := by
          rw [splitBlock]
          have ht' := ht
          simp only [tested] at ht'
          simp only [ht']
          have hfr₀ : (freshLabel o "$dispatch_join").run s = pure (join, s₁) := rfl
          have hrc' : (chain o lhs owner meth args md join (dq :: ds)).run s₁ =
              pure (first, s₂) := hrc
          simp only [StateT.run_bind, hfr₀, hrc', pure_bind]
          rfl
        rw [hr]
        have hG := (((grow_fresh (o := o) (by simp [bases]) s).trans hgc).trans
          (grow_add o label Bl s₂)).trans hgr
        simp only [List.nil_append, List.append_nil, List.cons_append] at hG
        have hF : freshLabels s.fresh ("$dispatch_join" :: (xc ++ xr)) =
            join :: (freshLabels (s.fresh + 1) xc ++ freshLabels s₃.fresh xr) := by
          rw [freshLabels, freshLabels_append, hs₃]
        refine ⟨_, _, hG, ?_, ⟨Bl, [], ?_, by simp [Bl], ?_⟩, ?_, ?_⟩
        · have hlc' : Nc.map Prod.fst = freshLabels (s.fresh + 1) xc := hlc
          rw [hF, List.map_append, List.map_append, hlc']
          refine ((hpr.append_left _).trans ?_)
          rw [List.perm_iff_count]
          intro a
          simp only [List.count_append, List.count_cons, List.count_nil, List.map_cons,
            List.map_nil]
          omega
        · exact List.mem_append_left _ (List.mem_append_right _ (.head _))
        · refine .chain (cj := cj) (trj := bj.transfer) rfl
            (by rw [ht]; exact List.cons_ne_nil _ _) (.inl rfl) ?_
            ⟨bj, ?_, by rw [hcj]; simp, rfl⟩
            (by rw [hF]; exact .inr (.head _)) ?_
          · rw [ht]
            refine hcc.mono (fun t cs tr _ ⟨blk, hm, h1, h2⟩ =>
              ⟨blk, List.mem_append_left _ (List.mem_append_left _ hm), h1, h2⟩) fun t h => ?_
            rw [hF]; exact .inr (.tail _ (List.mem_append_left _ h))
          · exact List.mem_append_right _ hmj
          · refine hsegj.mono (fun t cs tr _ ⟨blk, hm, h1, h2⟩ =>
              ⟨blk, List.mem_append_right _ hm, h1, h2⟩) fun t h => ?_
            rw [hF]
            rcases h with rfl | h
            · exact .inr (.head _)
            · exact .inr (.tail _ (List.mem_append_right _ h))
        · intro lb hlb
          rcases List.mem_append.1 hlb with hlb | hlb
          · rcases List.mem_append.1 hlb with hlb | hlb
            · obtain ⟨h1, h2⟩ := hbc lb hlb
              exact ⟨fun c' hc' => .inr (hself c' (h1 c' hc')), by
                rcases h2 with h | h
                · exact .inr (.inl ⟨_, h⟩)
                · exact h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr h)⟩
            · simp only [List.mem_singleton] at hlb
              subst hlb
              exact ⟨fun c' hc' => .inl hc', .inr (.inl ⟨_, rfl⟩)⟩
          · obtain ⟨h1, h2⟩ := hbr lb hlb
            refine ⟨fun c' hc' => ?_, h2⟩
            rcases h1 c' hc' with h | h
            · simp at h
            · exact .inr (hvc c' cs h)
        · rw [List.flatMap_append, List.flatMap_append,
            flatMap_chain hg (fun lb hlb => (hbc lb hlb).1),
            hfr]
          simp [hg.1, Bl]
    · have hc : c.isVirtualCall = false := by simpa using hv
      rw [splitBlock_other prog o label pre cs tr hc]
      obtain ⟨N, xs, hgr, hp, ⟨blk, cs₀, hm, hcmd, hseg⟩, hb, hf⟩ :=
        splitBlock_run g hg prog o tr cs label (pre.push c) s hlab
      refine ⟨N, xs, hgr, hp, ⟨blk, c :: cs₀, hm, by simp [hcmd], .cons hc hseg⟩,
        fun lb hlb => ⟨fun c' hc' => ?_, (hb lb hlb).2⟩, by rw [hf]; simp⟩
      rcases (hb lb hlb).1 c' hc' with h | h
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl
        · exact .inl h
        · exact .inr (.inl ⟨.head _, hc⟩)
      · refine .inr ?_
        rcases h with ⟨h1, h2⟩ | ⟨a, b, m, r, d, h1, h2⟩
        · exact .inl ⟨.tail _ h1, h2⟩
        · exact .inr ⟨a, b, m, r, d, .tail _ h1, h2⟩

/-! ## The loop over the blocks -/

/-- The state after `splitBlock` ran on each block of `bs`, in order, from `s`. -/
@[expose] def loop (prog : UnorderedProgram) : List (Label × LBlock) → St → St
  | [], s => s
  | (l, blk) :: bs, s => loop prog bs ((splitBlock prog l l #[] blk.cmds blk.transfer).run s).2

/-- A lookup of a key that the first list holds once finds its block there. -/
theorem lookup_append_of_mem {N R : List (Label × LBlock)} (hnd : (N.map Prod.fst).Nodup)
    {t : Label} {blk : LBlock} (h : (t, blk) ∈ N) : (N ++ R).lookup t = some blk := by
  induction N with
  | nil => nomatch h
  | cons x N ih =>
    obtain ⟨hx, hnd⟩ := List.nodup_cons.1 hnd
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have hne : x.1 ≠ t := fun he => hx (he ▸ List.mem_map_of_mem h)
      simp only [List.cons_append, List.lookup]
      rw [show (t == x.1) = false by simpa using Ne.symm hne]
      exact ih hnd h

/-- A lookup of a key that the first list does not hold finds its block in the second. -/
theorem lookup_append_of_not_mem {N R : List (Label × LBlock)} {t : Label}
    (h : t ∉ N.map Prod.fst) : (N ++ R).lookup t = R.lookup t := by
  induction N with
  | nil => rfl
  | cons x N ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.cons_append, List.lookup]
    rw [show (t == x.1) = false by simpa using h.1]
    exact ih h.2

/-- A pair a lookup finds is in the list. -/
theorem mem_of_lookup {N : List (Label × LBlock)} {t : Label} {blk : LBlock}
    (h : N.lookup t = some blk) : (t, blk) ∈ N := by
  obtain ⟨l₁, l₂, he, -⟩ := List.lookup_eq_some_iff.1 h
  simp [he]

/-- Keys of a list of pairs that the second components determine. -/
theorem fst_eq_of_nodup : ∀ {A : List (Label × Label)}, (A.map Prod.snd).Nodup →
    ∀ {o o' t : Label}, (o, t) ∈ A → (o', t) ∈ A → o = o'
  | [], _, _, _, _, h, _ => nomatch h
  | a :: A, hnd, o, o', t, h, h' => by
    obtain ⟨ha, hnd⟩ := List.nodup_cons.1 hnd
    have hna : ∀ {x}, (x, t) ∈ A → a.2 ≠ t := fun hx he =>
      ha (he ▸ List.mem_map_of_mem (f := Prod.snd) hx)
    rcases List.mem_cons.1 h with h | h <;> rcases List.mem_cons.1 h' with h' | h'
    · rw [← h] at h'; cases h'; rfl
    · exact absurd (by rw [← h]) (hna h')
    · exact absurd (by rw [← h']) (hna h)
    · exact fst_eq_of_nodup hnd h h'

/-- **The loop over the blocks.** From a state, the loop over blocks whose labels are no fresh
labels pushes blocks `R` and adds labels `A`: the labels of `A` are fresh labels of the numbers
from the state's on, those of `R` are the blocks' labels and those of `A`; the first block of
`bs` at a label is run (`Seg`) by the first block of `R` there, through blocks of `R` at that
label or at labels `A` gives it as origin; every command and transfer of `R` comes from a block
of `bs`; and a killing function gives on `R` what it gives on `bs`. -/
theorem loop_spec {β : Type} (g : IRCmd → List β) (hg : Kills g) (prog : UnorderedProgram) :
    ∀ (bs : List (Label × LBlock)) (s : St), (∀ lb ∈ bs, ∀ b ∈ bases, ∀ k, lb.1 ≠ freshName b k) →
    ∃ R A xs, (loop prog bs s).blocks.toList = s.blocks.toList ++ R ∧
      (loop prog bs s).added.toList = s.added.toList ++ A ∧
      A.map Prod.snd = freshLabels s.fresh xs ∧ (∀ b ∈ xs, b ∈ bases) ∧
      (R.map Prod.fst).Perm (bs.map Prod.fst ++ freshLabels s.fresh xs) ∧
      (∀ l blk, bs.lookup l = some blk → ∃ blk', R.lookup l = some blk' ∧
        Seg (LookIn R) (fun t => t = l ∨ (l, t) ∈ A) prog true blk.transfer blk.cmds l
          blk'.cmds blk'.transfer) ∧
      (∀ lb' ∈ R, ∃ lb ∈ bs, (∀ c ∈ lb'.2.cmds, FromCmds lb.2.cmds c) ∧
        TransferOK lb.2.transfer lb'.2.transfer) ∧
      R.flatMap (fun lb => lb.2.cmds.flatMap g) = bs.flatMap (fun lb => lb.2.cmds.flatMap g)
  | [], s, _ => ⟨[], [], [], by simp [loop], by simp [loop], rfl, nofun, by simp [freshLabels],
      nofun, nofun, rfl⟩
  | (l, blk) :: bs, s, hfr => by
    have hl : ∀ b ∈ bases, ∀ k, l ≠ freshName b k := hfr _ (.head _)
    obtain ⟨N, x₁, hgr, hp, ⟨blkL, cs₀, hmL, hcL, hsegL⟩, hbN, hfN⟩ :=
      splitBlock_run g hg prog l blk.transfer blk.cmds l #[] s fun b hb k _ => hl b hb k
    obtain ⟨R', A', xs', hR', hA', hAl', hxs', hpR', hlkR, hbR', hfR'⟩ :=
      loop_spec g hg prog bs _ fun lb hlb => hfr lb (.tail _ hlb)
    simp only [loop]
    rw [hgr.fresh] at hAl' hpR'
    have hF : freshLabels s.fresh (x₁ ++ xs') =
        freshLabels s.fresh x₁ ++ freshLabels (s.fresh + x₁.length) xs' := freshLabels_append _ _ _
    have hnd := freshLabels_nodup s.fresh (x₁ ++ xs')
    rw [hF] at hnd
    have hdisj := (List.nodup_append.1 hnd).2.2
    have hNnd : (N.map Prod.fst).Nodup := by
      refine hp.nodup_iff.2 (List.nodup_cons.2 ⟨fun h => ?_, freshLabels_nodup _ _⟩)
      obtain ⟨b, hbx, k, -, -, he⟩ := mem_freshLabels h
      exact hl b (hgr.bases b hbx) k he
    have hfresh_ne : ∀ {t}, t ∈ freshLabels s.fresh x₁ ++ freshLabels (s.fresh + x₁.length) xs' →
        ∀ lb ∈ (l, blk) :: bs, t ≠ lb.1 := fun ht lb hlb he => by
      rw [← hF] at ht
      obtain ⟨b, hbx, k, -, -, he'⟩ := mem_freshLabels ht
      exact hfr lb hlb b ((List.mem_append.1 hbx).elim (hgr.bases b) (hxs' b)) k (he ▸ he')
    have hNmem : ∀ t, t ∈ N.map Prod.fst ↔ t = l ∨ t ∈ freshLabels s.fresh x₁ := fun t => by
      rw [hp.mem_iff]; simp
    refine ⟨N ++ R', (freshLabels s.fresh x₁).map (l, ·) ++ A', x₁ ++ xs', ?_, ?_, ?_,
      fun b hb => (List.mem_append.1 hb).elim (hgr.bases b) (hxs' b), ?_, ?_, ?_, ?_⟩
    · rw [hR', hgr.blocks, List.append_assoc]
    · rw [hA', hgr.added, List.append_assoc]
    · rw [List.map_append, hAl', hF]
      simp [List.map_map, Function.comp_def]
    · rw [List.map_append, hF]
      refine (hp.append hpR').trans ?_
      simp only [List.map_cons, List.cons_append]
      refine .cons _ ?_
      rw [List.perm_iff_count]
      intro a
      simp only [List.count_append]
      omega
    · intro l' blk' hlk
      by_cases hll : l' = l
      · subst hll
        simp only [List.lookup, beq_self_eq_true] at hlk
        cases hlk
        refine ⟨blkL, lookup_append_of_mem hNnd hmL, ?_⟩
        rw [hcL, Array.toList_empty, List.nil_append]
        refine hsegL.mono (fun t cs tr _ ⟨b', hm, h1, h2⟩ =>
          ⟨b', lookup_append_of_mem hNnd hm, h1, h2⟩) fun t ht => ?_
        rcases ht with rfl | ht
        · exact .inl rfl
        · exact .inr (List.mem_append_left _ (List.mem_map_of_mem ht))
      · have hlk' : bs.lookup l' = some blk' := by
          simp only [List.lookup] at hlk
          rwa [show (l' == l) = false by simpa using hll] at hlk
        obtain ⟨b'', hlR, hseg⟩ := hlkR l' blk' hlk'
        have hmem := mem_of_lookup hlk'
        have hl'N : l' ∉ N.map Prod.fst := fun h => by
          rcases (hNmem l').1 h with h | h
          · exact hll h
          · exact hfresh_ne (List.mem_append_left _ h) (l', blk') (.tail _ hmem) rfl
        refine ⟨b'', (lookup_append_of_not_mem hl'N).trans hlR, hseg.mono
          (fun t cs tr ht ⟨b₀, hm, h1, h2⟩ => ⟨b₀, (lookup_append_of_not_mem ?_).trans hm, h1, h2⟩)
          fun t ht => ht.imp id (List.mem_append_right _)⟩
        rcases ht with rfl | ht
        · exact hl'N
        · intro h
          have htA : t ∈ freshLabels (s.fresh + x₁.length) xs' := hAl' ▸ List.mem_map_of_mem ht
          rcases (hNmem t).1 h with rfl | h
          · exact hfresh_ne (List.mem_append_right _ htA) (t, blk) (.head _) rfl
          · exact hdisj t h t htA rfl
    · intro lb' hlb'
      rcases List.mem_append.1 hlb' with h | h
      · obtain ⟨h1, h2⟩ := hbN lb' h
        refine ⟨(l, blk), .head _, fun c hc => ?_, h2⟩
        rcases h1 c hc with h | h
        · simp at h
        · exact h
      · obtain ⟨lb, hlb, h1⟩ := hbR' lb' h
        exact ⟨lb, .tail _ hlb, h1⟩
    · rw [List.flatMap_append, hfN, hfR']
      simp

/-! ## The lowered body -/

/-- The lowering of a body with a virtual call, from the state the loop over its blocks ends in:
the entry block declaring the test variable, then the pushed blocks, with each handler covering
the labels the pass made from labels it covers. -/
@[expose] def lowerWith (b : Body) (st : St) : Body :=
  { b with
    cfg := { entry := entryLabel,
             blocks := (entryLabel, initBlock b.cfg.entry) :: st.blocks.toList }
    handlers := b.handlers.map fun h =>
      { h with covered := h.covered ++
          (st.added.toList.filter fun (o, _) => h.covered.contains o).map (·.2) } }

/-- The loop of `lowerBody` ends in the state of `loop`. -/
theorem forIn_loop (prog : UnorderedProgram) :
    ∀ (bs : List (Label × LBlock)) (s : St),
      ((forIn (m := M) bs PUnit.unit fun (x : Label × LBlock) (_ : PUnit) =>
        match x with
        | (l, blk) => do
          splitBlock prog l l #[] blk.cmds blk.transfer
          pure (ForInStep.yield PUnit.unit)).run s).2 = loop prog bs s
  | [], _ => rfl
  | (l, blk) :: bs, s => by
    rw [List.forIn_cons]
    exact forIn_loop prog bs _

/-- A body with a virtual call is lowered from the state the loop over its blocks ends in. -/
theorem lowerBody_eq (prog : UnorderedProgram) {b : Body} (hv : b.hasVirtualCall = true) :
    lowerBody prog b = lowerWith b (loop prog b.cfg.blocks {}) := by
  simp only [lowerBody, hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [← forIn_loop prog b.cfg.blocks {}]
  rfl

/-- A body without a virtual call is kept. -/
theorem lowerBody_of_not (prog : UnorderedProgram) {b : Body} (hv : b.hasVirtualCall = false) :
    lowerBody prog b = b := by
  simp [lowerBody, hv]

/-- A label of the input that has no prefix `$dispatch` is no fresh label. -/
theorem ne_freshName {l : Label} (hl : ¬ labelPfx.toList <+: l.toList) {b : String}
    (hb : b ∈ bases) (k : Nat) : l ≠ freshName b k := fun he =>
  hl (he ▸ freshName_pfx hb k)

/-- The entry label of a lowered body has the prefix `$dispatch`. -/
theorem entryLabel_pfx : labelPfx.toList <+: entryLabel.toList := by
  simp [labelPfx, entryLabel, List.IsPrefix]

/-- The facts about the loop's final state from the empty state that the theorems below read. -/
private theorem loop_facts {β : Type} (g : IRCmd → List β) (hg : Kills g) (prog : UnorderedProgram)
    (b : Body) (hlab : ∀ lb ∈ b.cfg.blocks, ¬ labelPfx.toList <+: lb.1.toList) :
    ∃ xs, (loop prog b.cfg.blocks {}).added.toList.map Prod.snd = freshLabels 0 xs ∧
      (∀ b ∈ xs, b ∈ bases) ∧
      ((loop prog b.cfg.blocks {}).blocks.toList.map Prod.fst).Perm
        (b.cfg.blocks.map Prod.fst ++ freshLabels 0 xs) ∧
      (∀ l blk, b.cfg.blocks.lookup l = some blk → ∃ blk',
        (loop prog b.cfg.blocks {}).blocks.toList.lookup l = some blk' ∧
        Seg (LookIn (loop prog b.cfg.blocks {}).blocks.toList)
          (fun t => t = l ∨ (l, t) ∈ (loop prog b.cfg.blocks {}).added.toList) prog true
          blk.transfer blk.cmds l blk'.cmds blk'.transfer) ∧
      (∀ lb' ∈ (loop prog b.cfg.blocks {}).blocks.toList, ∃ lb ∈ b.cfg.blocks,
        (∀ c ∈ lb'.2.cmds, FromCmds lb.2.cmds c) ∧ TransferOK lb.2.transfer lb'.2.transfer) ∧
      (loop prog b.cfg.blocks {}).blocks.toList.flatMap (fun lb => lb.2.cmds.flatMap g) =
        b.cfg.blocks.flatMap (fun lb => lb.2.cmds.flatMap g) := by
  obtain ⟨R, A, xs, hR, hA, hAl, hxs, hp, hlk, hb, hf⟩ := loop_spec g hg prog b.cfg.blocks {}
    fun lb hlb _ hbs k => ne_freshName (hlab lb hlb) hbs k
  rw [show ({} : St).blocks.toList = [] from rfl, List.nil_append] at hR
  rw [show ({} : St).added.toList = [] from rfl, List.nil_append] at hA
  rw [hR, hA]
  exact ⟨xs, hAl, hxs, hp, hlk, hb, hf⟩

/-- The killing function that gives nothing. -/
private theorem kills_nil : Kills (fun _ : IRCmd => ([] : List Unit)) :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

/-- The binder and the target of a handler. -/
@[expose] def hbt (h : Handler) : Core.Expression.Ident × Label := (h.binder, h.target)

/-- The output's body `b'` routes an exception raised at its label `t` as the input's body `b`
does at its label `l`: to a handler with the same binder and target, or to none. -/
@[expose] def CovEq (Γc : UnorderedProgram) (b b' : Body) (l t : Label) : Prop :=
  ∀ ty, (b'.handlerFor? Γc t ty).map hbt = (b.handlerFor? Γc l ty).map hbt

/-- The labels of the blocks of a body and those its handlers cover have no prefix
`$dispatch`. -/
@[expose] def LabelsFree (b : Body) : Prop :=
  (∀ lb ∈ b.cfg.blocks, ¬ labelPfx.toList <+: lb.1.toList) ∧
  ∀ h ∈ b.handlers, ∀ l ∈ h.covered, ¬ labelPfx.toList <+: l.toList

/-- A search through a map whose predicates agree with those of the list. -/
private theorem find?_map_congr {α γ : Type} {L : List α} {f : α → γ} {p : γ → Bool}
    {q : α → Bool} (h : ∀ a ∈ L, p (f a) = q a) : (L.map f).find? p = (L.find? q).map f := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons, List.find?_cons, h a (.head _)]
    cases q a
    · exact ih fun a' h' => h a' (.tail _ h')
    · rfl

/-- In a lowering, a label of the input, and a label the pass made from it, route exceptions as
the input's label does. -/
theorem lowerWith_covEq (Γc : UnorderedProgram) {b : Body} {st : St} (hfree : LabelsFree b)
    {xs : List String} (hxs : ∀ b ∈ xs, b ∈ bases)
    (hA : st.added.toList.map Prod.snd = freshLabels 0 xs) {l t : Label}
    (hl : ¬ labelPfx.toList <+: l.toList) (ht : t = l ∨ (l, t) ∈ st.added.toList) :
    CovEq Γc b (lowerWith b st) l t := by
  have hfr : ∀ p ∈ st.added.toList, labelPfx.toList <+: p.2.toList := fun p hp => by
    have hm : p.2 ∈ freshLabels 0 xs := hA ▸ List.mem_map_of_mem hp
    obtain ⟨b, hb, k, -, -, he⟩ := mem_freshLabels hm
    rw [he]; exact freshName_pfx (hxs b hb) k
  have hnd : (st.added.toList.map Prod.snd).Nodup := hA ▸ freshLabels_nodup 0 xs
  intro ty
  simp only [Body.handlerFor?, lowerWith]
  rw [find?_map_congr (q := fun h => h.covered.contains l && h.catches Γc ty), Option.map_map]
  · rfl
  · intro h hh
    simp only [Handler.catches]
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [List.contains_iff_mem, List.mem_append, List.mem_map, List.mem_filter]
    rcases ht with rfl | ht
    · refine ⟨fun h' => h'.elim id fun ⟨p, ⟨hp, _⟩, he⟩ => absurd (he ▸ hfr p hp) hl, .inl⟩
    · have htf : labelPfx.toList <+: t.toList := hfr _ ht
      refine ⟨fun h' => h'.elim (fun hc => absurd htf (hfree.2 h hh t hc))
        fun ⟨p, ⟨hp, hc⟩, he⟩ => ?_,
        fun hc => .inr ⟨(l, t), ⟨ht, by simpa using hc⟩, rfl⟩⟩
      obtain ⟨o, t'⟩ := p
      simp only at he
      subst he
      obtain rfl := fst_eq_of_nodup hnd hp ht
      simpa using hc

/-- A lookup in a list headed by the entry block, of a label that is not the entry label. -/
private theorem lookup_entry {R : List (Label × LBlock)} {blk₀ : LBlock} {t : Label}
    (h : t ≠ entryLabel) : ((entryLabel, blk₀) :: R).lookup t = R.lookup t := by
  simp only [List.lookup]
  rw [show (t == entryLabel) = false by simpa using h]

/-- A label with the prefix `$dispatch` is not a label without it. -/
private theorem ne_of_pfx {l t : Label} (hl : ¬ labelPfx.toList <+: l.toList)
    (ht : labelPfx.toList <+: t.toList) : l ≠ t := fun he => hl (he ▸ ht)

/-- **The blocks of a lowered body.** In a body with a virtual call whose labels have no prefix
`$dispatch`, the lowered body has, at the label of each block of the input, a block that runs it
(`Seg`), through blocks at labels that route exceptions as the input's block does (`CovEq`). -/
theorem lowerBody_blocks (prog Γc : UnorderedProgram) {b : Body} (hv : b.hasVirtualCall = true)
    (hfree : LabelsFree b) :
    ∀ l blk, b.cfg.blocks.lookup l = some blk → ∃ blk',
      (lowerBody prog b).cfg.blocks.lookup l = some blk' ∧
      Seg (LookIn (lowerBody prog b).cfg.blocks) (CovEq Γc b (lowerBody prog b) l) prog true
        blk.transfer blk.cmds l blk'.cmds blk'.transfer := by
  intro l blk hlk
  obtain ⟨xs, hA, hxs, -, hlk', -, -⟩ := loop_facts _ kills_nil prog b hfree.1
  have hl : ¬ labelPfx.toList <+: l.toList := hfree.1 _ (mem_of_lookup hlk)
  rw [lowerBody_eq prog hv]
  obtain ⟨blk', hlR, hseg⟩ := hlk' l blk hlk
  have hne : ∀ t, t = l ∨ (l, t) ∈ (loop prog b.cfg.blocks {}).added.toList → t ≠ entryLabel := by
    rintro t (rfl | ht) he
    · exact ne_of_pfx hl entryLabel_pfx he
    · have hm : t ∈ freshLabels 0 xs := hA ▸ List.mem_map_of_mem (f := Prod.snd) ht
      obtain ⟨b', hb, k, -, -, rfl⟩ := mem_freshLabels hm
      exact entryLabel_ne (hxs b' hb) k he.symm
  refine ⟨blk', (lookup_entry (hne l (.inl rfl))).trans hlR, hseg.mono
    (fun t cs tr ht ⟨b₀, hm, h1, h2⟩ => ⟨b₀, (lookup_entry (hne t ht)).trans hm, h1, h2⟩)
    fun t ht => lowerWith_covEq Γc hfree hxs hA hl ht⟩

/-- The entry of a lowered body is the entry block. -/
theorem lowerBody_entry (prog : UnorderedProgram) {b : Body} (hv : b.hasVirtualCall = true) :
    (lowerBody prog b).cfg.entry = entryLabel ∧
      (lowerBody prog b).cfg.blocks.lookup entryLabel = some (initBlock b.cfg.entry) := by
  rw [lowerBody_eq prog hv]
  exact ⟨rfl, by simp [lowerWith]⟩

/-- A killing function gives on the blocks of a lowered body what it gives on the entry block and
on the input's blocks. -/
theorem lowerBody_flatMap {β : Type} (g : IRCmd → List β) (hg : Kills g) (prog : UnorderedProgram)
    {b : Body} (hv : b.hasVirtualCall = true) (hfree : LabelsFree b) :
    (lowerBody prog b).cfg.blocks.flatMap (fun lb => lb.2.cmds.flatMap g) =
      (initBlock b.cfg.entry).cmds.flatMap g ++
        b.cfg.blocks.flatMap (fun lb => lb.2.cmds.flatMap g) := by
  obtain ⟨-, -, -, -, -, -, hf⟩ := loop_facts g hg prog b hfree.1
  rw [lowerBody_eq prog hv]
  simp only [lowerWith, List.flatMap_cons, hf]

/-- The labels of a lowered body: the entry label, the input's and those the pass made. -/
theorem lowerBody_labels (prog : UnorderedProgram) {b : Body} (hv : b.hasVirtualCall = true)
    (hfree : LabelsFree b) :
    (∀ l ∈ b.cfg.labels, l ∈ (lowerBody prog b).cfg.labels) ∧
    ∀ h ∈ (lowerBody prog b).handlers, ∃ h₀ ∈ b.handlers,
      h.target = h₀.target ∧ h.catchType = h₀.catchType ∧
      ∀ l ∈ h.covered, l ∈ h₀.covered ∨ l ∈ (lowerBody prog b).cfg.labels := by
  obtain ⟨xs, hA, -, hp, -, -, -⟩ := loop_facts _ kills_nil prog b hfree.1
  rw [lowerBody_eq prog hv]
  refine ⟨fun l hl => ?_, fun h hh => ?_⟩
  · simp only [lowerWith, Imperative.CFG.labels, List.map_cons, List.mem_cons]
    exact .inr (hp.mem_iff.2 (List.mem_append_left _ hl))
  · simp only [lowerWith, List.mem_map] at hh
    obtain ⟨h₀, hh₀, rfl⟩ := hh
    refine ⟨h₀, hh₀, rfl, rfl, fun l hlc => ?_⟩
    simp only [List.mem_append, List.mem_map, List.mem_filter] at hlc
    rcases hlc with hlc | ⟨p, ⟨hp', -⟩, rfl⟩
    · exact .inl hlc
    · refine .inr ?_
      simp only [lowerWith, Imperative.CFG.labels, List.map_cons, List.mem_cons]
      exact .inr (hp.mem_iff.2 (List.mem_append_right _ (hA ▸ List.mem_map_of_mem hp')))

/-- Every virtual call of a body has a receiver. -/
@[expose] def Receivers (b : Body) : Prop :=
  ∀ lb ∈ b.cfg.blocks, ∀ lhs owner meth args md,
    IRCmd.virtualCall lhs owner meth args md ∈ lb.2.cmds → args ≠ []

/-- The variables of a transfer. -/
private theorem transfer_vars {tr t : DetTransferCmd Label Core.Expression} (h : TransferOK tr t)
    {x : Core.Expression.Ident} (hx : x ∈ (match t with
      | .condGoto e _ _ _ => HasFvars.getFvars (P := Core.Expression) e
      | .finish _ => [])) :
    x ∈ (match tr with
      | .condGoto e _ _ _ => HasFvars.getFvars (P := Core.Expression) e
      | .finish _ => []) ∨ x = testId := by
  rcases h with rfl | ⟨j, rfl⟩ | ⟨y, n, md, rfl⟩
  · exact .inl hx
  · simp [DetTransferCmd.goto, HasFvars.getFvars, LExpr.LExpr.getVars, HasBool.tt] at hx
  · simp only [HasFvars.getFvars, mkFvar, LExpr.LExpr.getVars, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    exact .inr (by rw [hx]; rfl)

/-- **The variables a lowered body uses** are those the body uses, and the test variable. -/
theorem lowerBody_used (prog : UnorderedProgram) {b : Body} (hfree : LabelsFree b)
    (hrec : Receivers b) :
    ∀ x ∈ (lowerBody prog b).used, x ∈ b.used ∨ x = testId := by
  intro x hx
  cases hv : b.hasVirtualCall with
  | false => rw [lowerBody_of_not prog hv] at hx; exact .inl hx
  | true =>
    obtain ⟨-, -, -, -, -, hb, -⟩ := loop_facts _ kills_nil prog b hfree.1
    rw [lowerBody_eq prog hv] at hx
    simp only [Body.used, lowerWith, List.flatMap_cons, List.mem_append, List.mem_flatMap] at hx ⊢
    rcases hx with (⟨c, hc, hx⟩ | hx) | ⟨lb', hlb', hx⟩
    · simp only [initBlock, List.mem_singleton] at hc
      subst hc
      simp [IRCmd.exprs, IRCmd.updated] at hx
    · simp [initBlock, DetTransferCmd.goto, HasFvars.getFvars,
      LExpr.LExpr.getVars, HasBool.tt] at hx
    · obtain ⟨lb, hlb, hcs, htr⟩ := hb lb' hlb'
      rcases hx with ⟨c, hc, hx⟩ | hx
      · rcases hcs c hc with ⟨hc', -⟩ | ⟨lhs, owner, meth, args, md, hvc, hch⟩
        · exact .inl ⟨lb, hlb, .inl ⟨c, hc', hx⟩⟩
        · have hargs := hrec lb hlb lhs owner meth args md hvc
          rcases hch with ⟨d, rfl⟩ | ⟨q, rfl⟩
          · simp only [testCmd, IRCmd.exprs, IRCmd.updated, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil hargs
              exact .inl ⟨lb, hlb, .inl ⟨_, hvc, .inl ⟨a, .head _, by simpa using hx⟩⟩⟩
            · exact .inr rfl
          · exact .inl ⟨lb, hlb, .inl ⟨_, hvc, by simpa [IRCmd.exprs, IRCmd.updated] using hx⟩⟩
      · rcases transfer_vars htr hx with h | h
        · exact .inl ⟨lb, hlb, .inr h⟩
        · exact .inr h

end -- public section

end Cortex.LowerDispatch
