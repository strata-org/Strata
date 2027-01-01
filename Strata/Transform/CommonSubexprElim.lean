/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PipelinePhase
import Strata.DL.Lambda.LExprType
import all Strata.DL.Lambda.LExprProps
import Strata.Util.ListUtils
public import Strata.Util.PtrCache

/-! # Common Subexpression Elimination

Core-to-Core transformation that extracts common subexpressions into fresh
`var` declarations, reducing duplicated subexpressions from partially evaluated
result.

For example:
```
assume F(2+z) >= 5
assert F(2+z)+F(2+z) == 2*F(2+z)
```
becomes:
```
// Note that 2+z is not deduplicated even if it appeared four times in the
// original code.

var $__cse.0 := F(2+z)
assume $__cse.0 >= 5
assert $__cse.0+$__cse.0 == 2*$__cse.0
```

The pass walks procedure bodies via `runCSE`, hoisting duplicated
subexpressions into `var` declarations prepended to the body.
-/

public section

namespace Core.CSE

open Lambda Imperative

/-- Prefix used for CSE-generated variable names. -/
def cseVarPrefix : String := "$__cse."

/-- Whether `name` starts with the prefix of the variables this pass invents. A program may
    declare such a name too (the pass then numbers its own past it); counterexamples leave every
    such name out. -/
def isCSEGeneratedName (name : String) : Bool :=
  name.startsWith cseVarPrefix

open Strata.PtrCache

abbrev hx : Expression.Expr → UInt64 := LExpr.hashExpr

---------------------------------------------------------------------
-- Subexpression hashes calculator
---------------------------------------------------------------------

/-- Monadic structural hash: threads the shared `PtrCache` (the state monad's
    state) and returns the memoized structural hash of `e`. O(1) for a node that
    was already hashed. -/
private def hashM (e : Expression.Expr) : StateM (PtrCache hx) UInt64 := do
  return (← evalPtrCache e (LExpr.hashExprPtrCache e)).output

/-- Collect the hashes of every proper subexpression of `e` into `acc`.
    `top := true` marks a top-level candidate, whose own hash is not
    recorded. -/
private def collectSubexprHashes (acc : Std.HashSet UInt64) (top : Bool)
    (e : Expression.Expr) : StateM (PtrCache hx) (Std.HashSet UInt64) := do
  let he ← hashM e
  if !top && acc.contains he then return acc
  else
    let acc := if top then acc else acc.insert he
    match e with
    | .const _ _ | .bvar _ _ | .read _ _ _ | .op _ _ _ => return acc
    | .app _ fn arg =>
      let acc ← collectSubexprHashes acc false fn
      collectSubexprHashes acc false arg
    | .ite _ c t f =>
      let acc ← collectSubexprHashes acc false c
      let acc ← collectSubexprHashes acc false t
      collectSubexprHashes acc false f
    | .eq _ e1 e2 =>
      let acc ← collectSubexprHashes acc false e1
      collectSubexprHashes acc false e2
    | .abs _ _ _ body => collectSubexprHashes acc false body
    | .quant _ _ _ _ tr body =>
      let acc ← collectSubexprHashes acc false tr
      collectSubexprHashes acc false body
  termination_by e

/-- Remove entries that are subexpressions of larger entries in the list,
    keeping only the maximal ones. Each entry is paired with its structural hash
    (the `dups` bucket key), so no expression is re-hashed here. -/
private def removeSubsumed (memo : PtrCache hx)
    (exprs : List (UInt64 × Expression.Expr)) : List (UInt64 × Expression.Expr) :=
  let (subHashes, _) :=
    (exprs.foldlM (fun acc (p : UInt64 × Expression.Expr) => collectSubexprHashes acc true p.2)
      ({} : Std.HashSet UInt64)).run memo
  exprs.filter (fun (h, _) => !subHashes.contains h)


---------------------------------------------------------------------
-- Common subexpressions finder
---------------------------------------------------------------------

/-- Traversal state.
    * `memoHash` caches each visited node's structural hash by pointer identity.
    * `seen` records visited LExprs. Maps hash to the distinct subexpressions carrying it;
    * `dups` is the subset of `seen` encountered at least twice. -/
private structure CollectedExprs where
  memoHash : PtrCache hx := PtrCache.empty
  seen : Std.HashMap UInt64 (Array Expression.Expr) := {}
  dups : Std.HashMap UInt64 (Array Expression.Expr) := {}

/-- Record the first occurrence of a bvar-free `e` in `seen` under hash `h`. -/
private def CollectedExprs.recordSeen (st : CollectedExprs) (h : UInt64)
    (e : Expression.Expr) : CollectedExprs :=
  { st with seen := st.seen.insert h ((st.seen.getD h #[]).push e) }

/-- Structural equality ignoring metadata, with a safe pointer-equality fast
    path. Two occurrences of the same term at different source locations are
    duplicates; `hashExpr` already ignores metadata, so the hash buckets agree
    with this equality. -/
private def exprEq (a b : Expression.Expr) : Bool :=
  LExpr.beqIgnoringMetadataFast a b

/-- Note a repeated occurrence: add `e` to the `dups` bucket for `h` (once). -/
private def CollectedExprs.recordDup (st : CollectedExprs) (h : UInt64)
    (e : Expression.Expr) : CollectedExprs :=
  let bucket := st.dups.getD h #[]
  -- The performance of the code below relies on an assumption that there is
  -- almost no hash collision; hence bucket.size is either 0 or 1.
  if bucket.any (exprEq e) then st
  else { st with dups := st.dups.insert h (bucket.push e) }

/-- Structural hash of `e` (O(1) once cached), threading the shared `PtrCache`
    held in the `memoHash` field. -/
private def CollectedExprs.withHash (st : CollectedExprs) (e : Expression.Expr) :
    UInt64 × CollectedExprs :=
  let (r, memoHash) := (evalPtrCache e (LExpr.hashExprPtrCache e)).run st.memoHash
  (r.output, { st with memoHash })

/-- Walk `e` and record every eligible subexpression into `st`.
    A subexpression is eligible when it is a non-leaf.
    For function applications, records the full (curried) application and
    recurses into each argument, but does not record intermediate partial
    applications from the spine. `abs` bodies contribute nothing but
    still propagate their bvar-free flag to the parent.

    The returned `Bool` is `true` when `e` is bvar-free. The node's hash is
    computed once at the top via the pointer-memoized `hashCached`, so the
    `seen` early-return costs O(1) rather than an O(tree) rehash. -/
private def collectSubexprs (st : CollectedExprs) (e : Expression.Expr) :
    Bool/- is `e` bvar-free? -/ × CollectedExprs :=
  let (h, st) := st.withHash e
  -- Early exit on a subexpression we have already fully traversed. Everything
  -- recorded in `seen` was inserted on the bvar-free branch, so a hit means
  -- `e` is bvar-free and its subexpressions were already recorded on the first
  -- encounter; we only bump its duplicate count.
  if (st.seen.getD h #[]).any (exprEq e) then
    (true, st.recordDup h e)
  else
  match e with
  | .const _ _ | .read _ _ _ | .op _ _ _ => (true, st)
  | .bvar _ _ => (false, st)
  | .app _ fn arg =>
    let (fnOk, st) := walkSpine st fn
    let (argOk, st) := collectSubexprs st arg
    let ok := fnOk && argOk
    (ok, if ok then st.recordSeen h e else st)
  | .ite _ c t f =>
    let (cOk, st) := collectSubexprs st c
    let (tOk, st) := collectSubexprs st t
    let (fOk, st) := collectSubexprs st f
    let ok := cOk && tOk && fOk
    (ok, if ok then st.recordSeen h e else st)
  | .eq _ e1 e2 =>
    let (ok1, st) := collectSubexprs st e1
    let (ok2, st) := collectSubexprs st e2
    let ok := ok1 && ok2
    (ok, if ok then st.recordSeen h e else st)
  | .abs _ _ _ body =>
    -- Report bvar-freeness (may spuriously return true because it doesn't
    -- compare de bruijn index with the depth) through the body so a parent
    -- sees the flag, but do not record subexpressions under the binder.
    -- `hasBVarCached` memoizes by pointer identity, so this stays proportional
    -- to the number of distinct DAG nodes rather than a full tree walk.
    (!LExpr.hasBVarCached body, st)
  | .quant _ _ _ _ tr body =>
    let (ok1, st1) := collectSubexprs st tr
    let (ok2, st2) := collectSubexprs { st with memoHash := st1.memoHash } body
    (ok1 && ok2, { st with memoHash := st2.memoHash })
where
  /-- Walk an application spine: recurse into each argument via
      `collectSubexprs`, but do not record the intermediate partial
      applications (matches the original behavior). Threads the bvar-free flag
      through the spine head so the enclosing `.app` sees it. In practice
      spine heads in Core IR are always `.app`/`.op`/`.read`/`.const`; the
      catch-all fallback preserves correctness for the rare exotic case
      (e.g. `(if ... then f else g) x`). -/
  walkSpine (st : CollectedExprs) (e : Expression.Expr) : Bool × CollectedExprs :=
    match e with
    | .app _ fn arg =>
      let (fnOk, st) := walkSpine st fn
      let (argOk, st) := collectSubexprs st arg
      (fnOk && argOk, st)
    | .bvar _ _ => (false, st)
    | .const _ _ | .read _ _ _ | .op _ _ _ => (true, st)
    | e => (!LExpr.hasBVarCached e, st)

/-- Shared pipeline: walk the input expressions once to collect duplicate
    eligible subexpressions, remove subsumed entries. Returns each surviving
    duplicate paired with its structural hash (the `dups` bucket key), so the
    caller need not re-hash it. -/
private def collectExprsToAbbreviate (exprs : List Expression.Expr) :
    List (UInt64 × Expression.Expr) :=
  let (duplicates, memoHash) := collectDups exprs
  removeSubsumed memoHash duplicates
where
  /-- Walk the input expressions once and list every duplicate eligible
      subexpression with its structural hash, in hash order (and, within a
      hash, in the order the walk found them), together with the hash cache. -/
  collectDups (exprs : List Expression.Expr) :
      List (UInt64 × Expression.Expr) × PtrCache hx :=
    let final := exprs.foldl (fun st e => (collectSubexprs st e).2) ({} : CollectedExprs)
    ((final.dups.toList.mergeSort (fun a b => a.1 < b.1)).flatMap
      (fun (h, bucket) => bucket.toList.map (h, ·)), final.memoHash)

---------------------------------------------------------------------
-- Fast replacement of subexpressions
---------------------------------------------------------------------

/-- A memoized rewrite of one node. Bucketed by the original node's structural
    hash (the memo map key), kept collision-safe by an `exprEq` guard on
    `original`. `changed` records whether the rewrite differs from `original`;
    when it does not, the node is returned as `original` on a hit, so an unchanged
    node is never rebuilt into a physically distinct copy (which would defeat the
    next round's pointer-equality sharing and force whole-tree comparisons). -/
private structure Rewrite where
  original        : Expression.Expr
  /-- The rewritten form with locations erased once at insertion, consulted only
      when `changed`, so a memo hit re-tags just the root via `replaceMetadata1`
      (O(1)) instead of calling `eraseLocs` on every lookup. -/
  rewrittenErased : Expression.Expr
  changed         : Bool

/-- Safe, pointer-address-memoized location erase: each physically distinct
    subterm is erased exactly once, keyed by its memory address via the safe
    `PtrCache`, mirroring `LExpr.hashExprPtrCache`. The returned
    `Result Core.eraseLocs e` carries a proof that the value equals
    `Core.eraseLocs e`, so the pass's output is byte-identical to a plain
    `Core.eraseLocs`. Unlike a bare `eraseLocs` walk, this is proportional to the
    number of distinct DAG nodes rather than the (possibly quadratic) tree. -/
private def eraseLocsPtrCache :
    (e : Expression.Expr) → PtrCacheM Core.eraseLocs e
  | .const _ c => pure ⟨.const Core.valueLoc c, by simp only [Core.eraseLocs, LExpr.replaceMetadata]⟩
  | .bvar _ i => pure ⟨.bvar Core.valueLoc i, by simp only [Core.eraseLocs, LExpr.replaceMetadata]⟩
  | .read _ n ty => pure ⟨.read Core.valueLoc n ty, by simp only [Core.eraseLocs, LExpr.replaceMetadata]⟩
  | .op _ o ty => pure ⟨.op Core.valueLoc o ty, by simp only [Core.eraseLocs, LExpr.replaceMetadata]⟩
  | .app _ fn arg => do
    let rfn ← evalPtrCache fn (eraseLocsPtrCache fn)
    let rarg ← evalPtrCache arg (eraseLocsPtrCache arg)
    pure ⟨.app Core.valueLoc rfn.output rarg.output,
          by simp only [Core.eraseLocs, LExpr.replaceMetadata, rfn.h, rarg.h]⟩
  | .ite _ c t f => do
    let rc ← evalPtrCache c (eraseLocsPtrCache c)
    let rt ← evalPtrCache t (eraseLocsPtrCache t)
    let rf ← evalPtrCache f (eraseLocsPtrCache f)
    pure ⟨.ite Core.valueLoc rc.output rt.output rf.output,
          by simp only [Core.eraseLocs, LExpr.replaceMetadata, rc.h, rt.h, rf.h]⟩
  | .eq _ e1 e2 => do
    let r1 ← evalPtrCache e1 (eraseLocsPtrCache e1)
    let r2 ← evalPtrCache e2 (eraseLocsPtrCache e2)
    pure ⟨.eq Core.valueLoc r1.output r2.output,
          by simp only [Core.eraseLocs, LExpr.replaceMetadata, r1.h, r2.h]⟩
  | .abs _ name ty body => do
    let rb ← evalPtrCache body (eraseLocsPtrCache body)
    pure ⟨.abs Core.valueLoc name ty rb.output,
          by simp only [Core.eraseLocs, LExpr.replaceMetadata, rb.h]⟩
  | .quant _ k name ty tr body => do
    let rtr ← evalPtrCache tr (eraseLocsPtrCache tr)
    let rb ← evalPtrCache body (eraseLocsPtrCache body)
    pure ⟨.quant Core.valueLoc k name ty rtr.output rb.output,
          by simp only [Core.eraseLocs, LExpr.replaceMetadata, rtr.h, rb.h]⟩

/-- Traversal state for `replaceSubexprs`: the shared structural-hash `PtrCache`,
    a pointer-memoized erase cache (threaded through the whole pass, so each
    distinct subterm is erased at most once), plus the rewrite memo (bucketed by
    original-node hash). -/
private structure RwState where
  cache      : PtrCache hx := PtrCache.empty
  eraseCache : PtrCache Core.eraseLocs := PtrCache.empty
  memo       : Std.HashMap UInt64 (List Rewrite) := {}

/-- Structural hash of `e` (O(1) once cached) against the shared `PtrCache`,
    returning the updated cache. -/
private def hashCached (cache : PtrCache hx) (e : Expression.Expr) : UInt64 × PtrCache hx :=
  let (r, cache) := (evalPtrCache e (LExpr.hashExprPtrCache e)).run cache
  (r.output, cache)

/-- Structural hash of `e` (O(1) once cached), threading the shared cache held
    in the `RwState`. -/
private def RwState.hashM (e : Expression.Expr) : StateM RwState UInt64 := do
  let s ← get
  let (h, cache) := hashCached s.cache e
  set { s with cache }
  return h

/-- Pointer-memoized `Core.eraseLocs` against the shared erase cache, threading
    the updated cache. Each distinct subterm is erased at most once across the
    whole pass; an erased output reached as a child on a later memo hit is itself
    recorded in the same cache (erase is idempotent), so re-erasing it is a cache
    hit on its shared interior, with only its re-tagged root costing O(1). -/
private def eraseCached (cache : PtrCache Core.eraseLocs) (e : Expression.Expr) :
    Expression.Expr × PtrCache Core.eraseLocs :=
  let (r, cache) := (evalPtrCache e (eraseLocsPtrCache e)).run cache
  (r.output, cache)

/-- `Core.eraseLocs e` (O(distinct nodes) once cached), threading the erase cache
    held in the `RwState`. -/
private def RwState.eraseM (e : Expression.Expr) : StateM RwState Expression.Expr := do
  let s ← get
  let (er, eraseCache) := eraseCached s.eraseCache e
  set { s with eraseCache }
  return er

/-- If the original node `e` (identified by its structural hash `h`) matches a
    replacement target, ignoring metadata, return the replacement variable
    carrying `e`'s own metadata, so each abbreviated occurrence keeps its source
    location. Otherwise return `none`. -/
private def tryReplace
    (replacements : Std.HashMap UInt64 (List (Expression.Expr × Expression.Expr)))
    (h : UInt64) (e : Expression.Expr) : Option Expression.Expr :=
  match replacements[h]? with
  | some pairs =>
    (pairs.find? (fun (t, _) => exprEq e t)).map
      (fun (_, replacement) => replacement.replaceMetadata1 e.metadata)
  | none => none

/-- Bottom-up rewrite of `e` into its rewritten form. Each node's result is
    memoized in `RwState.memo`, keyed by the original node's structural hash
    `ho` (O(1) from the shared `PtrCache`) and made collision-safe by an `exprEq`
    guard on the stored original. Note we reuse `ho` for the `tryReplace`
    lookup: the replacement targets are keyed by their own structural hash, so
    there is no need to recombine a hash from the children (which would
    duplicate `hashExpr`'s definition and risk drifting out of sync). -/
private def replaceSubexprs
    (replacements : Std.HashMap UInt64 (List (Expression.Expr × Expression.Expr)))
    (e : Expression.Expr) : StateM RwState (Expression.Expr × Bool) := do
  let ho ← RwState.hashM e
  let s ← get
  match (s.memo.getD ho []).find? (fun r => exprEq r.original e) with
  | some r =>
    -- An unchanged node is returned as `e` itself, so it keeps this occurrence's
    -- location and stays physically shared; a changed rewrite re-tags its root
    -- with this occurrence's metadata.
    if r.changed then return (r.rewrittenErased.replaceMetadata1 e.metadata, true)
    else return (e, false)
  | none =>
    -- Rebuild the node with its children rewritten (relevant when `e` itself is
    -- not a target but contains targets in its subterms); a node none of whose
    -- children changed is returned as is rather than rebuilt (see `Rewrite`).
    let (e', childChanged) ← match e with
      | .const _ _ | .bvar _ _ | .read _ _ _ | .op _ _ _ => pure (e, false)
      | .app m fn arg =>
        let (fn', c1) ← replaceSubexprs replacements fn
        let (arg', c2) ← replaceSubexprs replacements arg
        pure (if c1 || c2 then (.app m fn' arg', true) else (e, false))
      | .ite m c t f =>
        let (c', c1) ← replaceSubexprs replacements c
        let (t', c2) ← replaceSubexprs replacements t
        let (f', c3) ← replaceSubexprs replacements f
        pure (if c1 || c2 || c3 then (.ite m c' t' f', true) else (e, false))
      | .eq m e1 e2 =>
        let (e1', c1) ← replaceSubexprs replacements e1
        let (e2', c2) ← replaceSubexprs replacements e2
        pure (if c1 || c2 then (.eq m e1' e2', true) else (e, false))
      | .abs m name ty body =>
        let (body', c1) ← replaceSubexprs replacements body
        pure (if c1 then (.abs m name ty body', true) else (e, false))
      | .quant m k name ty tr body =>
        let (tr', c1) ← replaceSubexprs replacements tr
        let (body', c2) ← replaceSubexprs replacements body
        pure (if c1 || c2 then (.quant m k name ty tr' body', true) else (e, false))
    -- `e` itself may be a replacement target; a replacement is always a change.
    let (result, changed) := match tryReplace replacements ho e with
      | some replacement => (replacement, true)
      | none => (e', childChanged)
    let erased ← if changed then RwState.eraseM result else pure e
    modify fun s => { s with memo := s.memo.insert ho (⟨e, erased, changed⟩ :: s.memo.getD ho []) }
    return (result, changed)
  termination_by e

---------------------------------------------------------------------
-- Program level common subexpression elimination
---------------------------------------------------------------------

/-- Memo state for `typeCheckClosed`: the structural-hash `PtrCache` and the
    types already computed, bucketed by structural hash and made collision-safe
    by an `exprEq` guard. -/
private structure TcState where
  cache : PtrCache hx := PtrCache.empty
  memo  : Std.HashMap UInt64 (List (Expression.Expr × Option LMonoTy)) := {}

/-- The type memoized for `e` in `TcState`, computing it with `k` on a miss. -/
private def tcMemo (e : Expression.Expr) (k : Unit → StateM TcState (Option LMonoTy)) :
    StateM TcState (Option LMonoTy) := do
  let s ← get
  let (h, cache) := hashCached s.cache e
  set { s with cache }
  match ((← get).memo.getD h []).find? (fun p => exprEq p.1 e) with
  | some p => return p.2
  | none =>
    let ty ← k ()
    modify fun s => { s with memo := s.memo.insert h ((e, ty) :: s.memo.getD h []) }
    return ty

/-- `LExpr.typeCheck [] e`, memoized on the closed `app`/`ite`/`eq` nodes of
    `e`. `LExpr.typeCheck` walks its argument as a tree, so on a duplicate
    whose subterms are shared it costs the tree size, which grows exponentially
    with the nesting of shared subterms; with the memo every distinct closed node
    is checked once across all the targets of a round. Each node applies the same
    rule as `LExpr.typeCheck` (`LMonoTy.appTy?`, `LMonoTy.iteTy?`,
    `LMonoTy.eqTy?`; see `LExpr.typeCheck_app` and its siblings). Nodes under a
    binder are checked by `LExpr.typeCheck` itself (their context is not empty). -/
private def typeCheckClosed (e : Expression.Expr) : StateM TcState (Option LMonoTy) :=
  match e with
  | .app _ fn arg => tcMemo e fun _ => do
    let fty ← typeCheckClosed fn
    let aty ← typeCheckClosed arg
    pure (do LMonoTy.appTy? (← fty) (← aty))
  | .ite _ c t f => tcMemo e fun _ => do
    let cty ← typeCheckClosed c
    let tty ← typeCheckClosed t
    let ety ← typeCheckClosed f
    pure (do LMonoTy.iteTy? (← cty) (← tty) (← ety))
  | .eq _ e1 e2 => tcMemo e fun _ => do
    let ty1 ← typeCheckClosed e1
    let ty2 ← typeCheckClosed e2
    pure (do LMonoTy.eqTy? (← ty1) (← ty2))
  | e => pure (LExpr.typeCheck [] e)

/-- Fuel bounding `stmtRunCSE`'s fixpoint loop: the total number of distinct DAG
    nodes across the body's expressions. Each iteration lifts at least one
    maximal duplicate and introduces no new non-leaf subexpression, so this many
    rounds always suffices to reach the fixpoint. Reuses `collectSubexprHashes`
    (with `top := false` it records every node's hash), so the distinct-node
    count is O(#distinct nodes) and shares the same traversal machinery. -/
def fuel (exprs : List Expression.Expr) : Nat :=
  ((exprs.foldlM (fun acc e => collectSubexprHashes acc false e)
    ({} : Std.HashSet UInt64)).run' PtrCache.empty).size

/-- A single common-subexpression-elimination iteration. Extracts the maximal
    duplicated subexpressions of `body` into fresh `var` declarations (fresh
    indices starting at `startIdx`), rewrites the body to reference them, and
    prepends the declarations. Returns `none` when there is nothing to extract. -/
def stmtRunCSEIter (body : Statements) (startIdx : Nat) : Option (Statements × Nat) :=
  -- A duplicate whose type is unknown is left alone: abbreviating it would name
  -- it with an unannotated variable, which the SMT encoder cannot read. Keep
  -- each checked type with its target so declaration generation does not
  -- recursively type-check the expression again.
  let targets : List (UInt64 × Expression.Expr × LMonoTy) :=
    ((collectExprsToAbbreviate (Statements.collectExprs body)).filterMapM (m := StateM TcState)
      (fun (h, dup) => do return (← typeCheckClosed dup).map (fun ty => (h, dup, ty)))).run' {}
  if targets.isEmpty then
    none
  else
    -- Build all var declarations and the replacement map. The map value is a
    -- list of (target, replacement) pairs to be collision-safe under the
    -- structural hash; see `replaceSubexprs` above.
    let (revDecls, replacements, nextIdx) := targets.foldl
        (fun (decls, repMap, idx) (h, dup, freshTy) =>
      let freshName : CoreIdent := ⟨s!"{cseVarPrefix}{idx}", ()⟩
      let freshVar : Expression.Expr := .read valueLoc freshName (some freshTy)
      let ty : Expression.Ty := LTy.forAll [] freshTy
      let varDecl := Statement.init freshName ty (.det dup) .empty
      -- `h` is `dup`'s structural hash, already computed by
      -- `collectExprsToAbbreviate` (the `dups` bucket key); no need to re-hash.
      let pairs := repMap.getD h []
      (varDecl :: decls, repMap.insert h ((dup, freshVar) :: pairs), idx + 1)
    ) ([], ({} : Std.HashMap UInt64 (List (Expression.Expr × Expression.Expr))), startIdx)
    -- One memo for the whole body: the statements of a symbolically evaluated
    -- body share most of their subterms, so a memo per expression would
    -- rewrite those shared subterms once per statement.
    let body' := (Statements.mapExprsM
      (fun e => Prod.fst <$> replaceSubexprs replacements e) body).run' {}
    -- `reverseAux` reverses `revDecls` onto `body'` in a single pass, avoiding
    -- the intermediate list that `revDecls.reverse ++ body'` would allocate.
    some (revDecls.reverseAux body', nextIdx)

/-- Deduplicate a procedure's body by extracting common subexpressions into
    `var` declarations prepended to the body. Returns the modified body and
    the next available uniq index. `runCSE` uses `stmtRunCSESinglePass`, which
    is proved to return the same result up to source locations
    (`stmtRunCSESinglePass_equiv`); this definition is its specification. -/
def stmtRunCSE (body : Statements) (startIdx : Nat) : Statements × Nat :=
  -- For performance, maximize structural sharing of subexpressions up front, so
  -- the pointer-address hash cache hashes each distinct subterm exactly once
  -- (and `exprEq`'s pointer fast path hits more often). `shareCommon'` is the
  -- runtime's direct implementation; `Lean.ShareCommon.shareCommon` goes through
  -- a Lean-level object factory and cost more than ten times as much here.
  let body := ShareCommon.shareCommon' body
  go (fuel (Statements.collectExprs body)) body startIdx
where
  go (steps : Nat) (body : Statements) (startIdx : Nat) : Statements × Nat :=
    match steps with
    | 0 => (body, startIdx)
    | steps' + 1 =>
      match stmtRunCSEIter body startIdx with
      | none => (body, startIdx)
      | some (newBody, nextIdx) => go steps' newBody nextIdx

---------------------------------------------------------------------
-- Single-pass common subexpression elimination
---------------------------------------------------------------------

/-! ## Single pass

A *duplicate* is a closed (bvar-free) application, `ite` or `eq` that occurs at
least twice in the body. Occurrences are counted on the DAG of distinct
subterms: a node's children are counted once, however often the node occurs,
and occurrences under binders are not counted.

The pass names every duplicate that has a type and is not inside a duplicate
without one. The *level* of a named node is the number of named nodes above it
on the longest path from a root, so inner nodes have higher levels. Names are
numbered by level, then by hash. Declarations are emitted from the highest level
down, so every variable is declared before the declarations that use it. A
declaration's right-hand side is its node with its children rewritten; in the
body, every outermost occurrence of a named node becomes its variable.

If a named node is the function of an application (a shared partial
application), naming it changes how often that application's arguments are
counted, and the pass uses `stmtRunCSE` instead. -/

/-- The DAG of the distinct (up to `exprEq`) subterms of a list of
    expressions. Every child is an edge, including binder bodies, triggers and
    the functions of applications. Nodes are numbered in post-order, so every
    child has a smaller index than its parent. -/
private structure Dag where
  cache : PtrCache hx := PtrCache.empty
  ids   : Std.HashMap UInt64 (List (Expression.Expr × Nat)) := {}
  nodes : Array Expression.Expr := #[]
  kids  : Array (List Nat) := #[]

/-- The index of the node of `g` equal to `e` (whose structural hash is `h`),
    if any. -/
private def Dag.find? (g : Dag) (h : UInt64) (e : Expression.Expr) : Option Nat :=
  ((g.ids.getD h []).find? (fun p => exprEq p.1 e)).map (·.2)

/-- Add `e` and its subterms to the DAG and return the index of `e`'s node. -/
private def dagNode (e : Expression.Expr) : StateM Dag Nat := do
  let g ← get
  let (h, cache) := hashCached g.cache e
  set { g with cache }
  match (← get).find? h e with
  | some i => return i
  | none =>
    let ks ← match e with
      | .const _ _ | .bvar _ _ | .read _ _ _ | .op _ _ _ => pure []
      | .app _ fn arg => do
        let i₁ ← dagNode fn
        let i₂ ← dagNode arg
        pure [i₁, i₂]
      | .ite _ c t f => do
        let i₁ ← dagNode c
        let i₂ ← dagNode t
        let i₃ ← dagNode f
        pure [i₁, i₂, i₃]
      | .eq _ e1 e2 => do
        let i₁ ← dagNode e1
        let i₂ ← dagNode e2
        pure [i₁, i₂]
      | .abs _ _ _ body => do
        let i₁ ← dagNode body
        pure [i₁]
      | .quant _ _ _ _ tr body => do
        let i₁ ← dagNode tr
        let i₂ ← dagNode body
        pure [i₁, i₂]
    let g ← get
    let i := g.nodes.size
    set { g with ids := g.ids.insert h ((e, i) :: g.ids.getD h []),
                 nodes := g.nodes.push e, kids := g.kids.push ks }
    return i
  termination_by e

/-- `up[i]` is the largest number of marked nodes (`marked[i]`) strictly above
    node `i` on a path from a root of the DAG with children `kids`. Nodes are
    visited from the largest index down, so a node's value is final (its parents
    all have larger indices) when it is pushed to its children. -/
private def propagateUp (kids : Array (List Nat)) (marked : Array Bool) : Array Nat :=
  go kids.size (Array.replicate kids.size 0)
where
  /-- Push the values of nodes `i - 1, …, 0` to their children. -/
  go : Nat → Array Nat → Array Nat
  | 0, up => up
  | i + 1, up =>
    let u := up[i]! + (if marked[i]! then 1 else 0)
    go i ((kids[i]!).foldl (fun up k => up.modify k (max · u)) up)

/-- Whether some application node of `g` has a marked node as its function. -/
private def markedFunction (g : Dag) (marked : Array Bool) : Bool :=
  (List.range g.nodes.size).any fun i =>
    match g.nodes[i]!, g.kids[i]! with
    | .app _ _ _, k :: _ => marked[k]!
    | _, _ => false

/-- `e` with its children rewritten by `replaceSubexprs` (and `e` itself kept):
    the right-hand side of the declaration that names `e`. -/
private def replaceKids
    (replacements : Std.HashMap UInt64 (List (Expression.Expr × Expression.Expr)))
    (e : Expression.Expr) : StateM RwState Expression.Expr :=
  match e with
  | .app m fn arg => do
    let (fn', _) ← replaceSubexprs replacements fn
    let (arg', _) ← replaceSubexprs replacements arg
    pure (.app m fn' arg')
  | .ite m c t f => do
    let (c', _) ← replaceSubexprs replacements c
    let (t', _) ← replaceSubexprs replacements t
    let (f', _) ← replaceSubexprs replacements f
    pure (.ite m c' t' f')
  | .eq m e1 e2 => do
    let (e1', _) ← replaceSubexprs replacements e1
    let (e2', _) ← replaceSubexprs replacements e2
    pure (.eq m e1' e2')
  | e => pure e

/-- A node the single pass names: its structural hash, the node, its type and its
    level plus one. -/
private abbrev Target := UInt64 × Expression.Expr × LMonoTy × Nat

/-- Deduplicate a procedure's body in one pass: declare the named nodes in
    `init`s prepended to the body, and replace their occurrences with the
    declared variables. Returns the new body and the next free index. -/
def stmtRunCSESinglePass (body : Statements) (startIdx : Nat) : Statements × Nat :=
  -- Maximize physical sharing, so each distinct subterm is hashed once.
  let body := ShareCommon.shareCommon' body
  let exprs := Statements.collectExprs body
  -- Every duplicate, in hash order.
  let (dups, memoHash) := collectExprsToAbbreviate.collectDups exprs
  let typed : List (UInt64 × Expression.Expr × Option LMonoTy) :=
    (dups.mapM (m := StateM TcState)
      (fun (h, d) => do return (h, d, ← typeCheckClosed d))).run' {}
  -- The proper subterms of the untyped duplicates are not named.
  let blocked : Std.HashSet UInt64 :=
    (typed.foldlM (fun acc (p : UInt64 × Expression.Expr × Option LMonoTy) =>
        let (_, d, ty) := p
        if ty.isNone then collectSubexprHashes acc true d else pure acc)
      ({} : Std.HashSet UInt64)).run' memoHash
  let named : List (UInt64 × Expression.Expr × LMonoTy) := typed.filterMap
    fun (h, d, ty) => if blocked.contains h then none else ty.map ((h, d, ·))
  if named.isEmpty then (body, startIdx) else
  let g := ((exprs.mapM dagNode).run { cache := memoHash }).2
  let index (h : UInt64) (d : Expression.Expr) : Nat := (g.find? h d).getD 0
  let marked := named.foldl (fun a (h, d, _) => a.set! (index h d) true)
    (Array.replicate g.nodes.size false)
  if markedFunction g marked then stmtRunCSE body startIdx else
  let up := propagateUp g.kids marked
  let targets : List Target := named.map fun (h, d, ty) => (h, d, ty, up[index h d]! + 1)
  -- Indices by level, then in hash order; declarations by level from the
  -- deepest, then in hash order. `mergeSort` is stable.
  let byRound := targets.mergeSort (fun a b => a.2.2.2 ≤ b.2.2.2)
  let (replacements, nextIdx) := byRound.foldl
      (fun (repMap, idx) (h, dup, ty, _) =>
        let freshVar : Expression.Expr :=
          .read valueLoc ⟨s!"{cseVarPrefix}{idx}", ()⟩ (some ty)
        (repMap.insert h ((dup, freshVar) :: repMap.getD h []), idx + 1))
      (({} : Std.HashMap UInt64 (List (Expression.Expr × Expression.Expr))), startIdx)
  let indexed : List (Nat × Target) := (List.range' startIdx byRound.length).zip byRound
  let declOrder := indexed.mergeSort (fun a b => a.2.2.2.2 ≥ b.2.2.2.2)
  let (decls, body') := (do
      let decls ← declOrder.mapM fun (p : Nat × Target) => do
        let (idx, _, dup, ty, _) := p
        let rhs ← replaceKids replacements dup
        pure (Statement.init ⟨s!"{cseVarPrefix}{idx}", ()⟩ (LTy.forAll [] ty) (.det rhs)
          .empty)
      let body' ← Statements.mapExprsM
        (fun e => Prod.fst <$> replaceSubexprs replacements e) body
      pure (decls, body')).run' ({} : RwState)
  (decls ++ body', nextIdx)

/-- Whether `stmtRunCSESinglePass` uses `stmtRunCSE` on `body`: it does when a node it
    would name is the function of an application. On any other body it does the work
    in one pass. -/
def singlePassFallsBack (body : Statements) : Bool :=
  let body := ShareCommon.shareCommon' body
  let exprs := Statements.collectExprs body
  let (dups, memoHash) := collectExprsToAbbreviate.collectDups exprs
  let typed : List (UInt64 × Expression.Expr × Option LMonoTy) :=
    (dups.mapM (m := StateM TcState)
      (fun (h, d) => do return (h, d, ← typeCheckClosed d))).run' {}
  let blocked : Std.HashSet UInt64 :=
    (typed.foldlM (fun acc (p : UInt64 × Expression.Expr × Option LMonoTy) =>
        let (_, d, ty) := p
        if ty.isNone then collectSubexprHashes acc true d else pure acc)
      ({} : Std.HashSet UInt64)).run' memoHash
  let named : List (UInt64 × Expression.Expr × LMonoTy) := typed.filterMap
    fun (h, d, ty) => if blocked.contains h then none else ty.map ((h, d, ·))
  if named.isEmpty then false else
  let g := ((exprs.mapM dagNode).run { cache := memoHash }).2
  let index (h : UInt64) (d : Expression.Expr) : Nat := (g.find? h d).getD 0
  let marked := named.foldl (fun a (h, d, _) => a.set! (index h d) true)
    (Array.replicate g.nodes.size false)
  markedFunction g marked

/-- Deduplicate all procedures in a program, numbering the variables from `startIdx`. Returns
    the modified program and whether any changes were made. -/
def runCSE (p : Program) (startIdx : Nat := 0) : Transform.CoreTransformM (Bool × Program) := do
  let (revDecls, _, changed) ← p.decls.foldlM (fun (acc, idx, changed) decl =>
    match decl with
    | .proc proc md =>
      match proc.body with
      | .structured ss o =>
        let (body', idx') := stmtRunCSESinglePass ss idx
        pure (.proc { proc with body := .structured body' o } md :: acc, idx', changed || idx' > idx)
      | .cfg _ _ =>
        -- A CFG body cannot be walked here; reject it rather than silently
        -- skipping.
        throw (Strata.Message.fromFormat
          f!"❌ CommonSubexprElim: procedure {proc.header.name.name} has a CFG body; \
             common subexpressions can only be eliminated from structured bodies.")
      | .abstract => pure (decl :: acc, idx, changed)
    | other => pure (other :: acc, idx, changed)
  ) ([], startIdx, false)
  return (changed, { decls := revDecls.reverse })

/-- `runCSE` on `p` if some expression of `p` has a tree of more than `minTreeSize` nodes
    (`LExpr.sizeCached`, which visits each shared subterm once); otherwise `p` unchanged. -/
def runCSEAbove (minTreeSize : Nat) (p : Program) (startIdx : Nat := 0) :
    Transform.CoreTransformM (Bool × Program) :=
  if p.allExprs (fun e => LExpr.sizeCached e ≤ minTreeSize) then pure (false, p)
  else runCSE p startIdx

end Core.CSE

/-- CSE pipeline phase: extracts common subexpressions into fresh
    variable declarations. Model-preserving because it only introduces
    definitional equalities without changing program semantics.
    A pipeline that omits it is therefore sound, though the SMT encoding then
    has a different shape, which can affect whether the solver reaches a
    conclusive result. With `minTreeSize := some n`, the phase runs only on a program with
    an expression whose tree has more than `n` nodes (`Core.CSE.runCSEAbove`), and leaves
    any other program unchanged. A phase list spells the bounded phase
    `commonSubexprElim:minTreeSize=n`. -/
def Core.commonSubexprElimPhase (minTreeSize : Option Nat := none) : Core.PipelinePhase :=
  -- Naming a shared subexpression replaces it with a variable, which puts no
  -- abstraction in a function position, so `noBetaRedexes` survives the last
  -- phase before the encoder.
  -- The variables are numbered from 0 when no name of the program may start with
  -- `cseVarPrefix`, and otherwise past the program's own (`numberAfter`), so a
  -- variable never captures a name of the program. The prefix is recorded when the run named a
  -- subexpression.
  let phase := Core.modelPreservingPipelinePhase "commonSubexprElim"
    (maintainsIdentPrefixes := true)
    (fun p => Core.Transform.withClaimedPrefixes "commonSubexprElim" [Core.CSE.cseVarPrefix] p
      (fun free =>
        let startIdx := if free then 0 else numberAfter p.internalNames [Core.CSE.cseVarPrefix]
        match minTreeSize with
        | none => Core.CSE.runCSE p startIdx
        | some n => Core.CSE.runCSEAbove n p startIdx)
      (recorded := fun changed _ => if changed then [Core.CSE.cseVarPrefix] else []))
    -- Abbreviating an expression is only sound if its value cannot change
    -- between the definition and the uses, which is what
    -- `staticSingleAssignment` gives. The abbreviations are prepended to the
    -- body, so the body must declare no variable they could read: `noInits`.
    -- A call writes its outputs without a `set`, and a loop runs its body
    -- repeatedly, so neither may stand between a definition and its uses:
    -- `noCalls` and `noLoops`. A named subexpression is evaluated at the top of
    -- the body, outside any guard, so the preconditions of the functions it calls
    -- must already have been checked where they were: `noPrecondsFromFuncs`.
    (requires := factSet![.noCFGBodies, .noCalls, .noLoops, .staticSingleAssignment,
                        .noPrecondsFromFuncs, .typeAnnotated, .noInits])
    -- `closedFunctionBodies`, `groundFunctionBodies`, `typesWellKindedAtDeclared`, `opsCoreOrMonotyped`,
    -- `triggerOpsInTriggers`, which `stringsToSmt` requires after it, are declared, not proved,
    -- like every fact of this phase (`unproved` is all of them). Believed true: it rewrites
    -- structured procedure bodies only, leaving functions as they are, and the variables it
    -- introduces take the annotated types of the subexpressions they name, which keep their
    -- operators; it builds no trigger.
    -- `noAssertOnlyCheckAssume` is declared, not proved: the phase prepends `init`s and rewrites
    -- expressions.
    (preserves := factSet![.noCFGBodies, .noCalls, .noLoops, .noLoopInvariants,
                         .noLoopMeasures, .staticSingleAssignment,
                         .noBetaRedexes, .noPrecondsFromFuncs, .noNondetGuards,
                         .hasObligationForm, .noProcedureContracts,
                         .noPolymorphicProcedures, .noPolymorphicLemmas,
                         .noPolymorphicFunctions, .typeAnnotated, .exitsCovered, .onlySmtStrings,
                         .closedFunctionBodies, .groundFunctionBodies, .typesWellKindedAtDeclared,
                         .opsCoreOrMonotyped, .triggerOpsInTriggers, .noAssertOnlyCheckAssume])
  { phase with spelling := match minTreeSize with
      | none => "commonSubexprElim"
      | some n => s!"commonSubexprElim:minTreeSize={n}" }

end -- public section
