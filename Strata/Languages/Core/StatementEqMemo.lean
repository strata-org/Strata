/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Statement
public import Strata.Util.PtrPairCache

/-! # Structural equality of Core statements, memoized on pointer pairs

The derived `DecidableEq` of Core statements walks every expression as a tree, which is
exponential in the depth of the sharing of an expression DAG (`y := int.add(y, y)` repeated).
`Statements.decEqMemo` decides the equality of two statement lists structurally, with every node
checked by pointer equality first (`ptrOr`) and every pair of expression nodes memoized on the
pair of their addresses (`Strata.PtrPairCache.memoEq`), so a shared expression DAG is compared
once per pair of nodes. It goes a statement at a time (`stmtsEqTree`) and chooses, for each
command, between that comparison and the derived `DecidableEq`, which costs less per node but
walks a DAG as a tree (`commandEqTree`). A command with fewer expression nodes as a tree than
`Statements.treeEqBudget` it compares by `DecidableEq`. A larger one it first probes for shared
subexpressions: a walk of at most `Statements.shareProbeBudget` nodes that records the addresses
of the inner nodes it visits and looks into every subexpression near the root
(`sharedProbe`). A command the probe finds shared it compares by `commandEqM`. One it finds
unshared it compares by `commandFuelEqM`, each expression as a tree with pointer equality at
every node first and at most `Statements.treeEqBudgetLarge` nodes compared by their fields
(`exprEqFuel`), and by `exprEqM` when that runs out. The budget bounds the cost of a DAG the
probe misses whatever the probe answers. The counts stop at their budgets
(`commandBudgetLeft`).
As a decision of `xs = ys` it agrees with every other one (`Statements.decide_decEqMemo` in
`StatementEqMemoProps`). -/

namespace Core

open Imperative Lambda
open Strata.PtrPairCache

public section

/-- The equality decisions of Core expressions memoized on pointer pairs. -/
abbrev ExprEqM : Type → Type := EqM Expression.Expr

/-- `x = y` decided `true` at once when `x` and `y` are the same object, else by `k`. -/
@[inline] def ptrOr {α : Type} (x y : α) (k : ExprEqM (Decidable (x = y))) :
    ExprEqM (Decidable (x = y)) :=
  Strata.PtrCache.withPtrEqResult x y fun
  | .yesEqual h => pure (isTrue h)
  | .unknown => k

/-- The structural equality decision of two Core expressions: pointer equality at every node
    first, then the decision stored for the same pair of nodes (`memoEq`), else the comparison
    of their constructors and fields, the subexpressions by `exprEqM` and the other fields by
    `DecidableEq`. Shared subexpressions are compared once per pair of nodes. -/
def exprEqM (a b : Expression.Expr) : ExprEqM (Decidable (a = b)) :=
  ptrOr a b <| memoEq a b <|
  match a, b with
  | .const m c, .const m' c' =>
    castDec (LExpr.const.injEq ..) (andM (ptrDecEq m m') (ptrDecEq c c'))
  | .op m o ty, .op m' o' ty' =>
    castDec (LExpr.op.injEq ..) (andM (ptrDecEq m m') (andM (ptrDecEq o o') (ptrDecEq ty ty')))
  | .bvar m i, .bvar m' i' =>
    castDec (LExpr.bvar.injEq ..) (andM (ptrDecEq m m') (ptrDecEq i i'))
  | .read m x ty, .read m' x' ty' =>
    castDec (LExpr.read.injEq ..) (andM (ptrDecEq m m') (andM (ptrDecEq x x') (ptrDecEq ty ty')))
  | .abs m n ty e, .abs m' n' ty' e' =>
    castDec (LExpr.abs.injEq ..) <| andM (ptrDecEq m m') <| andM (ptrDecEq n n') <|
      andM (ptrDecEq ty ty') (exprEqM e e')
  | .quant m k n ty tr e, .quant m' k' n' ty' tr' e' =>
    castDec (LExpr.quant.injEq ..) <| andM (ptrDecEq m m') <| andM (ptrDecEq k k') <|
      andM (ptrDecEq n n') <| andM (ptrDecEq ty ty') <| andM (exprEqM tr tr') (exprEqM e e')
  | .app m f e, .app m' f' e' =>
    castDec (LExpr.app.injEq ..) <| andM (ptrDecEq m m') <| andM (exprEqM f f') (exprEqM e e')
  | .ite m c t e, .ite m' c' t' e' =>
    castDec (LExpr.ite.injEq ..) <| andM (ptrDecEq m m') <| andM (exprEqM c c') <|
      andM (exprEqM t t') (exprEqM e e')
  | .eq m e₁ e₂, .eq m' e₁' e₂' =>
    castDec (LExpr.eq.injEq ..) <| andM (ptrDecEq m m') <| andM (exprEqM e₁ e₁') (exprEqM e₂ e₂')
  | _, _ => ptrDecEq _ _

/-- The equality decision of two lists, element by element by `f`, pointer equality at every
    cell first. -/
def listEqM {α : Type} (f : (x y : α) → ExprEqM (Decidable (x = y))) (xs ys : List α) :
    ExprEqM (Decidable (xs = ys)) :=
  ptrOr xs ys <|
  match xs, ys with
  | [], [] => pure (isTrue rfl)
  | x :: xs, y :: ys => castDec (List.cons.injEq ..) (andM (f x y) (listEqM f xs ys))
  | [], _ :: _ => pure (isFalse nofun)
  | _ :: _, [] => pure (isFalse nofun)

/-- The equality decision of two optional expressions, the expressions by `exprEqM`. -/
def optExprEqM (a b : Option Expression.Expr) : ExprEqM (Decidable (a = b)) :=
  match a, b with
  | some e, some e' => castDec (Option.some.injEq ..) (exprEqM e e')
  | _, _ => ptrDecEq _ _

/-- The equality decision of two guards or assigned values, the expressions by `exprEqM`. -/
def exprOrNondetEqM (a b : ExprOrNondet Expression) : ExprEqM (Decidable (a = b)) :=
  match a, b with
  | .det e, .det e' => castDec (ExprOrNondet.det.injEq ..) (exprEqM e e')
  | _, _ => ptrDecEq _ _

/-- The equality decision of two metadata lists, pointer first, the expression values by
    `exprEqM` and the other fields by `DecidableEq`. -/
def metaDataEqM (a b : MetaData Expression) : ExprEqM (Decidable (a = b)) :=
  ptrOr a b <|
  match a, b with
  | ⟨l⟩, ⟨l'⟩ => castDec (Array.mk.injEq ..) <| listEqM (xs := l) (ys := l') (fun
    | ⟨f, .expr e⟩, ⟨f', .expr e'⟩ =>
      castDec (MetaDataElem.mk.injEq ..) <| andM (ptrDecEq f f') <|
        castDec (MetaDataElem.Value.expr.injEq ..) (exprEqM e e')
    | x, y => ptrDecEq x y)

/-- The equality decision of two labelled loop invariants, the expressions by `exprEqM`. -/
def invariantEqM (a b : String × Expression.Expr) : ExprEqM (Decidable (a = b)) :=
  match a, b with
  | (n, e), (n', e') => castDec (Prod.mk.injEq ..) (andM (ptrDecEq n n') (exprEqM e e'))

/-- The equality decision of two call arguments, the expressions by `exprEqM`. -/
def callArgEqM (a b : CallArg Expression) : ExprEqM (Decidable (a = b)) :=
  match a, b with
  | .inArg e, .inArg e' => castDec (CallArg.inArg.injEq ..) (exprEqM e e')
  | _, _ => ptrDecEq _ _

/-- The equality decision of two Core commands, pointer first, the expressions by `exprEqM`,
    the metadata by `metaDataEqM` and the other fields by `DecidableEq`. -/
def commandEqM (a b : Command) : ExprEqM (Decidable (a = b)) :=
  ptrOr a b <|
  match a, b with
  | .cmd (.init x ty e md), .cmd (.init x' ty' e' md') =>
    castDec ((CmdExt.cmd.injEq ..).trans (Cmd.init.injEq ..)) <| andM (ptrDecEq x x') <|
      andM (ptrDecEq ty ty') <| andM (exprOrNondetEqM e e') (metaDataEqM md md')
  | .cmd (.set x e md), .cmd (.set x' e' md') =>
    castDec ((CmdExt.cmd.injEq ..).trans (Cmd.set.injEq ..)) <| andM (ptrDecEq x x') <|
      andM (exprOrNondetEqM e e') (metaDataEqM md md')
  | .cmd (.assert l e md), .cmd (.assert l' e' md') =>
    castDec ((CmdExt.cmd.injEq ..).trans (Cmd.assert.injEq ..)) <| andM (ptrDecEq l l') <|
      andM (exprEqM e e') (metaDataEqM md md')
  | .cmd (.check l e md), .cmd (.check l' e' md') =>
    castDec ((CmdExt.cmd.injEq ..).trans (Cmd.check.injEq ..)) <| andM (ptrDecEq l l') <|
      andM (exprEqM e e') (metaDataEqM md md')
  | .cmd (.assume l e md), .cmd (.assume l' e' md') =>
    castDec ((CmdExt.cmd.injEq ..).trans (Cmd.assume.injEq ..)) <| andM (ptrDecEq l l') <|
      andM (exprEqM e e') (metaDataEqM md md')
  | .cmd (.cover l e md), .cmd (.cover l' e' md') =>
    castDec ((CmdExt.cmd.injEq ..).trans (Cmd.cover.injEq ..)) <| andM (ptrDecEq l l') <|
      andM (exprEqM e e') (metaDataEqM md md')
  | .call p tys args md, .call p' tys' args' md' =>
    castDec (CmdExt.call.injEq ..) <| andM (ptrDecEq p p') <| andM (ptrDecEq tys tys') <|
      andM (listEqM callArgEqM args args') (metaDataEqM md md')
  | _, _ => ptrDecEq _ _

mutual
/-- The structural equality decision of two Core statements: pointer equality at every node
    first, then the comparison of their constructors and fields, the commands by `commandEqM`,
    the expressions by `exprEqM`, the metadata by `metaDataEqM`, the nested statement lists by
    `stmtsEqM` and the other fields by `DecidableEq`. -/
def stmtEqM (s t : Statement) : ExprEqM (Decidable (s = t)) :=
  ptrOr s t <|
  match s, t with
  | .cmd c, .cmd c' => castDec (Stmt.cmd.injEq ..) (commandEqM c c')
  | .block l b md, .block l' b' md' =>
    castDec (Stmt.block.injEq ..) <| andM (ptrDecEq l l') <|
      andM (stmtsEqM b b') (metaDataEqM md md')
  | .ite c tb eb md, .ite c' tb' eb' md' =>
    castDec (Stmt.ite.injEq ..) <| andM (exprOrNondetEqM c c') <| andM (stmtsEqM tb tb') <|
      andM (stmtsEqM eb eb') (metaDataEqM md md')
  | .loop g m inv body md, .loop g' m' inv' body' md' =>
    castDec (Stmt.loop.injEq ..) <| andM (exprOrNondetEqM g g') <| andM (optExprEqM m m') <|
      andM (listEqM invariantEqM inv inv') <|
      andM (stmtsEqM body body') (metaDataEqM md md')
  | .exit l md, .exit l' md' =>
    castDec (Stmt.exit.injEq ..) <| andM (ptrDecEq l l') (metaDataEqM md md')
  | _, _ => ptrDecEq _ _

/-- The structural equality decision of two lists of Core statements, statement by statement
    by `stmtEqM`, pointer equality at every cell first. -/
def stmtsEqM (xs ys : List Statement) : ExprEqM (Decidable (xs = ys)) :=
  ptrOr xs ys <|
  match xs, ys with
  | [], [] => pure (isTrue rfl)
  | x :: xs, y :: ys => castDec (List.cons.injEq ..) (andM (stmtEqM x y) (stmtsEqM xs ys))
  | [], _ :: _ => pure (isFalse nofun)
  | _ :: _, [] => pure (isFalse nofun)
end

/-! ## Tree size under a node budget -/

/-- The node budget under which `Statements.decEqMemo` compares two commands by the derived
    `DecidableEq` without probing them for sharing: commands whose first argument has fewer
    expression nodes than this as a tree. Measured, compiled, on 100,000 commands of 33 nodes
    (chains of depth 8) and 200 of 3,070 (unshared binary trees of depth 10): the derived
    comparison takes 436 and 122 ms, `stmtsEqM` 3,328 and 659 ms; on 20 commands of 12,286
    nodes (trees of depth 12), above the budget, the derived one takes 48 ms and
    `Statements.decEqMemo` 30 ms. -/
def Statements.treeEqBudget : Nat := 2 ^ 12

/-- `n` less the number of nodes of `e` as a tree, `0` when that is not positive. -/
def exprBudgetLeft (n : Nat) (e : Expression.Expr) : Nat :=
  match n with
  | 0 => 0
  | n + 1 =>
    match e with
    | .abs _ _ _ e => exprBudgetLeft n e
    | .quant _ _ _ _ tr e => exprBudgetLeft (exprBudgetLeft n tr) e
    | .app _ f e => exprBudgetLeft (exprBudgetLeft n f) e
    | .ite _ c t e => exprBudgetLeft (exprBudgetLeft (exprBudgetLeft n c) t) e
    | .eq _ e₁ e₂ => exprBudgetLeft (exprBudgetLeft n e₁) e₂
    | _ => n

/-- `n` less the number of expression nodes of the expression values of `md`. -/
def metaDataBudgetLeft (n : Nat) (md : MetaData Expression) : Nat :=
  md.foldl (fun n d => match d with
    | ⟨_, .expr e⟩ => exprBudgetLeft n e
    | _ => n) n

/-- `n` less the number of expression nodes of `e` when it is an expression. -/
def exprOrNondetBudgetLeft (n : Nat) : ExprOrNondet Expression → Nat
  | .det e => exprBudgetLeft n e
  | _ => n

/-- `n` less the number of expression nodes of the command `c`. -/
def commandBudgetLeft (n : Nat) (c : Command) : Nat :=
  match c with
  | .cmd (.init _ _ e md) | .cmd (.set _ e md) =>
    metaDataBudgetLeft (exprOrNondetBudgetLeft n e) md
  | .cmd (.assert _ e md) | .cmd (.check _ e md) | .cmd (.assume _ e md)
  | .cmd (.cover _ e md) =>
    metaDataBudgetLeft (exprBudgetLeft n e) md
  | .call _ _ args md =>
    metaDataBudgetLeft (args.foldl (fun n a => match a with
      | .inArg e => exprBudgetLeft n e
      | _ => n) n) md

/-! ## Sharing probe -/

/-- The answers of a computation of one equality decision are all equal: the decision and the
    cache are both subsingletons. -/
instance {p : Prop} : Subsingleton (ExprEqM (Decidable p)) :=
  ⟨fun _ _ => funext fun _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

/-- The number of nodes of the walk of `sharedProbe` before it reports no sharing. Measured,
    compiled, on 3 commands each of a DAG of depth 30 under a spine of 20, 300 or 1,000
    applications: the probe finds the sharing under 20 and 300 (0.3 and 3.0 ms for the 3) and
    misses it under 1,000, whose spine uses up its nodes, and the tree walk then bounds the cost
    (958 ms, `Statements.treeEqBudgetLarge`). On a command it finds unshared it costs under
    1 ms. -/
def Statements.shareProbeBudget : Nat := 2 ^ 10

/-- The number of pairs of nodes the tree comparison of an expression (`exprEqFuel`) of a
    command in which `sharedProbe` finds no sharing compares by their fields, pairs of the same
    object not counted; `Statements.decEqMemo` compares the expression by `exprEqM` when it runs
    out. Measured, compiled, against the derived `DecidableEq` on two unshared left-nested
    `int.add` chains, which cost 2 pairs per level: at depth 1,048,000 (2^21 − 1,152 pairs,
    4.19 · 10^6 nodes) the walk takes 264 ms and the derived comparison 462 ms; at depth
    1,049,000, past the budget, the walk's work is lost and `exprEqM` makes it 2,484 ms against
    444 ms, about 5.6 times slower, as on two binary trees of depth 21 (9,715 against 1,748 ms).
    It bounds the cost of a DAG `sharedProbe` misses at about 320 ms per command (3 DAGs of
    depth 30 under spines of 1,000 applications: 958 ms). The front end does not reach that size:
    its parser overflows the stack on a chain of depth 1,000,000, and its type check of a chain of
    depth 100,000 takes 238 s. -/
def Statements.treeEqBudgetLarge : Nat := 2 ^ 21

/-- `k` with the addresses `seen` and `n` when the address of `e` is not in `seen` and `e` is
    added to them, else `k'`. -/
@[inline] def probeVisit {β : Type} [Subsingleton β] (e : Expression.Expr)
    (seen : Std.HashSet USize) (n : Nat) (k' : β) (k : Std.HashSet USize → Nat → β) : β :=
  withPtrAddr e (fun u => if seen.contains u then k' else k (seen.insert u) n)
    (fun _ _ => Subsingleton.elim _ _)

/-- Whether `e` is an inner node: an application, equality, conditional, abstraction or
    quantifier. -/
@[inline] def exprIsInner : Expression.Expr → Bool
  | .app .. | .eq .. | .ite .. | .abs .. | .quant .. => true
  | _ => false

/-- A walk of `e` as a tree, at most `n` nodes, that records the addresses of its inner nodes
    (applications, equalities, conditionals, abstractions and quantifiers) in `seen`: `k none`
    when it reaches an inner node whose address it has recorded, a shared subexpression, else
    `k` of the addresses recorded and the nodes left. Of an application or equality whose second
    subexpression is an inner node the walk gives the first `7 / 8` of the nodes left, else all
    of them, and the second one the rest (a third each to the condition and the first branch of
    a conditional), so it follows a spine of applications to leaves at no loss and looks into
    every subexpression near the root. The answer is a subsingleton, so it does not depend on
    the addresses. -/
def sharedProbe {β : Type} [Subsingleton β] (e : Expression.Expr) (seen : Std.HashSet USize)
    (n : Nat) (k : Option (Std.HashSet USize × Nat) → β) : β :=
  match n with
  | 0 => k (some (seen, 0))
  | n + 1 =>
    match e with
    | .abs _ _ _ b | .quant _ _ _ _ _ b =>
      probeVisit e seen n (k none) fun seen n => sharedProbe b seen n k
    | .app _ f a | .eq _ f a =>
      probeVisit e seen n (k none) fun seen n =>
        let nf := if exprIsInner a then n - n / 8 else n
        sharedProbe f seen nf fun
        | none => k none
        | some (seen, l) => sharedProbe a seen (n - nf + l) k
    | .ite _ c t f =>
      probeVisit e seen n (k none) fun seen n => sharedProbe c seen (n / 3) fun
        | none => k none
        | some (seen, l) => sharedProbe t seen (n / 3 + l) fun
          | none => k none
          | some (seen, l) => sharedProbe f seen (n - 2 * (n / 3) + l) k
    | _ => k (some (seen, n))

/-- `sharedProbe` on the expressions of the command `c` in order, from no address and
    `Statements.shareProbeBudget` nodes: `k false` when it finds a shared subexpression. -/
def commandSharedProbe {β : Type} [Subsingleton β] (c : Command) (k : Bool → β) : β :=
  let n := Statements.shareProbeBudget
  let done : Option (Std.HashSet USize × Nat) → β := fun r => k r.isSome
  match c with
  | .cmd (.init _ _ (.det e) _) | .cmd (.set _ (.det e) _) | .cmd (.assert _ e _)
  | .cmd (.check _ e _) | .cmd (.assume _ e _) | .cmd (.cover _ e _) => sharedProbe e {} n done
  | .call _ _ args _ =>
    let rec go : List (CallArg Expression) → Std.HashSet USize → Nat → β
      | [], _, _ => k true
      | .inArg e :: rest, seen, n => sharedProbe e seen n fun
        | none => k false
        | some (seen, n) => go rest seen n
      | _ :: rest, seen, n => go rest seen n
    go args {} n
  | _ => k true

/-! ## Tree comparison under a node budget -/

/-- The comparison of two Core expressions as trees, field by field as the derived
    `DecidableEq`, with at most `n` nodes and pointer equality at every node first: `yes` of
    the nodes left when they are equal, `no` when they differ, `out` when it runs out of nodes
    first. `hy` and `hn` carry the proofs to what `yes` and `no` expect, so the walk passes
    `yes`, `no` and `out` down unchanged. The answer is a subsingleton, so it does not depend on
    the pointer tests. -/
def exprEqFuel {β : Type} [Subsingleton β] {P Q : Prop} (a b : Expression.Expr) (n : Nat)
    (yes : Q → Nat → β) (hy : a = b → Q) (no : ¬P → β) (hn : ¬a = b → ¬P) (out : β) : β :=
  Strata.PtrCache.withPtrEqResult a b fun
  | .yesEqual h => yes (hy h) n
  | .unknown =>
    match a, b, n with
    | .const m c, .const m' c', n + 1 =>
      if h : m = m' ∧ c = c' then yes (hy (by rw [h.1, h.2])) n else no (hn (by simp_all))
    | .op m o ty, .op m' o' ty', n + 1 =>
      if h : m = m' ∧ o = o' ∧ ty = ty' then yes (hy (by rw [h.1, h.2.1, h.2.2])) n
      else no (hn (by simp_all))
    | .bvar m i, .bvar m' i', n + 1 =>
      if h : m = m' ∧ i = i' then yes (hy (by rw [h.1, h.2])) n else no (hn (by simp_all))
    | .read m x ty, .read m' x' ty', n + 1 =>
      if h : m = m' ∧ x = x' ∧ ty = ty' then yes (hy (by rw [h.1, h.2.1, h.2.2])) n
      else no (hn (by simp_all))
    | .abs m s ty e, .abs m' s' ty' e', n + 1 =>
      if h : m = m' ∧ s = s' ∧ ty = ty' then
        exprEqFuel e e' n yes (fun he => hy (by rw [h.1, h.2.1, h.2.2, he])) no
          (fun he => hn (by simp_all)) out
      else no (hn (by simp_all))
    | .quant m q s ty tr e, .quant m' q' s' ty' tr' e', n + 1 =>
      if h : m = m' ∧ q = q' ∧ s = s' ∧ ty = ty' then
        exprEqFuel tr tr' n (fun htr k => exprEqFuel e e' k yes
            (fun he => hy (by rw [h.1, h.2.1, h.2.2.1, h.2.2.2, htr, he])) no
            (fun he => hn (by simp_all)) out) id no (fun htr => hn (by simp_all)) out
      else no (hn (by simp_all))
    | .app m f e, .app m' f' e', n + 1 =>
      if hm : m = m' then
        exprEqFuel f f' n (fun hf k => exprEqFuel e e' k yes (fun he => hy (by rw [hm, hf, he]))
            no (fun he => hn (by simp_all)) out) id no (fun hf => hn (by simp_all)) out
      else no (hn (by simp_all))
    | .ite m c t e, .ite m' c' t' e', n + 1 =>
      if hm : m = m' then
        exprEqFuel c c' n (fun hc k => exprEqFuel t t' k (fun ht k => exprEqFuel e e' k yes
              (fun he => hy (by rw [hm, hc, ht, he])) no (fun he => hn (by simp_all)) out) id
            no (fun ht => hn (by simp_all)) out) id no (fun hc => hn (by simp_all)) out
      else no (hn (by simp_all))
    | .eq m e₁ e₂, .eq m' e₁' e₂', n + 1 =>
      if hm : m = m' then
        exprEqFuel e₁ e₁' n (fun h₁ k => exprEqFuel e₂ e₂' k yes
            (fun h₂ => hy (by rw [hm, h₁, h₂])) no (fun h₂ => hn (by simp_all)) out) id no
          (fun h₁ => hn (by simp_all)) out
      else no (hn (by simp_all))
    | _, _, 0 => out
    -- different constructors, which the derived `DecidableEq` tells apart at the root
    | a, b, n + 1 => if h : a = b then yes (hy h) n else no (hn h)

/-- The equality decision of two Core expressions: `exprEqFuel` under
    `Statements.treeEqBudgetLarge` nodes, and `exprEqM` when it runs out of them. -/
def exprFuelEqM (a b : Expression.Expr) : ExprEqM (Decidable (a = b)) :=
  exprEqFuel a b Statements.treeEqBudgetLarge (fun h _ => pure (isTrue h)) id
    (fun h => pure (isFalse h)) id (exprEqM a b)

/-- The equality decision of two Core commands as `commandEqM` makes it, the expressions of the
    commands by `exprFuelEqM`. -/
def commandFuelEqM (a b : Command) : ExprEqM (Decidable (a = b)) :=
  ptrOr a b <|
  let detEq (e e' : ExprOrNondet Expression) : ExprEqM (Decidable (e = e')) :=
    match e, e' with
    | .det e, .det e' => castDec (ExprOrNondet.det.injEq ..) (exprFuelEqM e e')
    | _, _ => ptrDecEq _ _
  match a, b with
  | .cmd (.init x ty e md), .cmd (.init x' ty' e' md') =>
    castDec ((CmdExt.cmd.injEq ..).trans (Cmd.init.injEq ..)) <| andM (ptrDecEq x x') <|
      andM (ptrDecEq ty ty') <| andM (detEq e e') (metaDataEqM md md')
  | .cmd (.set x e md), .cmd (.set x' e' md') =>
    castDec ((CmdExt.cmd.injEq ..).trans (Cmd.set.injEq ..)) <| andM (ptrDecEq x x') <|
      andM (detEq e e') (metaDataEqM md md')
  | .cmd (.assert l e md), .cmd (.assert l' e' md') =>
    castDec ((CmdExt.cmd.injEq ..).trans (Cmd.assert.injEq ..)) <| andM (ptrDecEq l l') <|
      andM (exprFuelEqM e e') (metaDataEqM md md')
  | .cmd (.check l e md), .cmd (.check l' e' md') =>
    castDec ((CmdExt.cmd.injEq ..).trans (Cmd.check.injEq ..)) <| andM (ptrDecEq l l') <|
      andM (exprFuelEqM e e') (metaDataEqM md md')
  | .cmd (.assume l e md), .cmd (.assume l' e' md') =>
    castDec ((CmdExt.cmd.injEq ..).trans (Cmd.assume.injEq ..)) <| andM (ptrDecEq l l') <|
      andM (exprFuelEqM e e') (metaDataEqM md md')
  | .cmd (.cover l e md), .cmd (.cover l' e' md') =>
    castDec ((CmdExt.cmd.injEq ..).trans (Cmd.cover.injEq ..)) <| andM (ptrDecEq l l') <|
      andM (exprFuelEqM e e') (metaDataEqM md md')
  | a, b => commandEqM a b

/-- The equality decision of two Core commands: by the derived `DecidableEq` when `c` has fewer
    expression nodes as a tree than `Statements.treeEqBudget`; else by `commandEqM` when
    `commandSharedProbe` finds a shared subexpression of `c`; else by `commandFuelEqM`, which
    compares the expressions as trees under `Statements.treeEqBudgetLarge` nodes and by
    `exprEqM` beyond. -/
def commandEqTree (c c' : Command) : ExprEqM (Decidable (c = c')) :=
  if commandBudgetLeft Statements.treeEqBudget c ≠ 0 then pure (decEq c c')
  else commandSharedProbe c fun
    | true => commandFuelEqM c c'
    | false => commandEqM c c'

mutual
/-- The equality decision of two Core statements, a command at a time: `true` when they are the
    same object; two commands by `commandEqTree`; the nested statement lists by `stmtsEqTree`,
    the other expressions by `exprEqM`, the metadata by `metaDataEqM` and the other fields by
    `DecidableEq`. -/
def stmtEqTree (s t : Statement) : ExprEqM (Decidable (s = t)) :=
  ptrOr s t <|
  match s, t with
  | .cmd c, .cmd c' =>
    castDec (Stmt.cmd.injEq ..) (commandEqTree c c')
  | .block l b md, .block l' b' md' =>
    castDec (Stmt.block.injEq ..) <| andM (ptrDecEq l l') <|
      andM (stmtsEqTree b b') (metaDataEqM md md')
  | .ite c tb eb md, .ite c' tb' eb' md' =>
    castDec (Stmt.ite.injEq ..) <| andM (exprOrNondetEqM c c') <| andM (stmtsEqTree tb tb') <|
      andM (stmtsEqTree eb eb') (metaDataEqM md md')
  | .loop g m inv body md, .loop g' m' inv' body' md' =>
    castDec (Stmt.loop.injEq ..) <| andM (exprOrNondetEqM g g') <| andM (optExprEqM m m') <|
      andM (listEqM invariantEqM inv inv') <|
      andM (stmtsEqTree body body') (metaDataEqM md md')
  | .exit l md, .exit l' md' =>
    castDec (Stmt.exit.injEq ..) <| andM (ptrDecEq l l') (metaDataEqM md md')
  | _, _ => ptrDecEq _ _

/-- The equality decision of two lists of Core statements, statement by statement by
    `stmtEqTree`, pointer equality at every cell first. -/
def stmtsEqTree (xs ys : List Statement) : ExprEqM (Decidable (xs = ys)) :=
  ptrOr xs ys <|
  match xs, ys with
  | [], [] => pure (isTrue rfl)
  | x :: xs, y :: ys => castDec (List.cons.injEq ..) (andM (stmtEqTree x y) (stmtsEqTree xs ys))
  | [], _ :: _ => pure (isFalse nofun)
  | _ :: _, [] => pure (isFalse nofun)
end

/-- The equality decision of two lists of Core statements: `stmtsEqTree` from an empty cache of
    expression comparisons. It has two limits, both past the reach of the front end, whose parser
    overflows the stack at nesting depth 1,000,000:
    - an unshared expression of over 2^21 pairs of distinct nodes (about 2^22 nodes) is compared
      about 5.6 times slower than by the derived `DecidableEq` (`Statements.treeEqBudgetLarge`);
    - compiled, with the default stack, the recursion of `exprEqM` overflows at about 2,500,000
      levels of nesting (2,000,000 take 5.1 s), where the derived comparison handles 3,000,000. -/
def Statements.decEqMemo (xs ys : List Statement) : Decidable (xs = ys) :=
  (stmtsEqTree xs ys).run' PtrPairCache.empty

end -- public section

end Core
