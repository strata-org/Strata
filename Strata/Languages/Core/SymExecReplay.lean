/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer
public import Strata.Languages.Core.InterpreterReplay
public import Strata.Languages.Core.InterpreterEval
public import Strata.Languages.Core.InterpreterCFG

/-! # The start of a replay of a per-path counterexample

A solver model for a per-path obligation gives values to the path's symbols. Binding each
formal to its symbol's value, and feeding the values of the symbols `x := *` created on the path
as the oracle, gives a concrete start configuration and oracle for a replay of the procedure as
the symbolic run executed it.

A symbol the model leaves out gets its type's default value (`defaultValueIn`): any value is
consistent with a model that does not constrain it.

A merged path stands for several runs, and a model picks one of them: the one that takes, at
each merge, the branch the merge's guard gives under the model. The path's record of choices
(`Obl.choices`) keeps each merge's guard and both branches' symbols, so the oracle of that run
is rebuilt from it (`oracleForW`): a merge contributes the symbols of the branch its guard picks,
the guard evaluated by the concrete evaluator (`evalBoundedW`) over the model's values. A path
with no merges, or whose merged branches made no choices, keeps a plain list of symbols.

A symbol of the path's definitions (`Obl.defs`, an assigned or merged value) is not one the
solver is asked for, so the values a model leaves out are computed from the definitions
(`withDefValuesW`). The path explorer's counterexample back-link (`Core.symExecCexLink`) finds
the path a model describes (`checkIndex`, `PcTrie.pickW`, `CompletedModel.pathHoldsW`) and its
start (`CompletedModel.seedW`).

Every evaluation is metered from the steps left in the state (`evalBoundedW`), so the
evaluations of one back-link share its work budget. An evaluation that runs out gives no value,
as one that does not evaluate.
-/

namespace Core.SymExec

open Imperative Lambda

@[expose] public section

/-- The model's value for a symbol, else its type's default; `none` if `sym` is not a
    type-annotated free variable or the type has no default. A symbol in `defined`, which names
    an assigned or merged value (`Def`), gets no default: its value is fixed by its definition,
    which `withDefValuesW` evaluates; one whose definition does not evaluate gets none, so a guard
    that mentions it does not decide, and replay then cannot validate the model. -/
def modelValue (F : Lambda.Factory CoreLParams) (model : CoreIdent → Option Expression.Expr)
    (sym : Expression.Expr) (defined : Std.HashSet String := {}) : Option Expression.Expr :=
  match sym with
  | .read _ x (some ty) =>
    (model x).orElse fun _ =>
      if defined.contains x.name then none else defaultValueIn F ty
  | _ => none

/-- The names of the symbols the definitions `defs` define. -/
def definedNames (defs : List Def) : Std.HashSet String :=
  .ofList <| defs.filterMap fun d =>
    match d.sym with
    | .read _ x _ => some x.name
    | _ => none

/-- A model of obligation `o`, completed by `o`'s definitions (`withDefValuesW`), with the names
    they define (`definedNames`). -/
structure CompletedModel where
  /-- The model, with the values of the defined symbols it leaves out. -/
  model : CoreIdent → Option Expression.Expr
  /-- The names of `o`'s defined symbols. -/
  defined : Std.HashSet String

/-- The obligations of a run by path condition, oldest entry first: `here` holds those whose path
    condition ends at this node, `kids` the others, by their next entry. -/
inductive PcTrie where
  | mk (here : Array Obl) (kids : Array (PCEntry × PcTrie))

instance : Inhabited PcTrie := ⟨.mk #[] #[]⟩

/-- A subtree of a node is smaller than the node, which is what recursion over a trie's subtrees
    terminates by. -/
private theorem PcTrie.sizeOf_lt_of_mem {here : Array Obl} {kids : Array (PCEntry × PcTrie)}
    {e : PCEntry} {c : PcTrie} (h : (e, c) ∈ kids) : sizeOf c < sizeOf (PcTrie.mk here kids) := by
  have := Array.sizeOf_lt_of_mem h
  simp only [PcTrie.mk.sizeOf_spec, Prod.mk.sizeOf_spec] at *
  omega

/-- `t` with `o` added under the path-condition entries `es` (oldest first). Entries are compared
    by label and condition, up to source locations. -/
def PcTrie.insert (t : PcTrie) (es : List PCEntry) (o : Obl) :
    PcTrie :=
  match t, es with
  | .mk here kids, [] => .mk (here.push o) kids
  | .mk here kids, e :: es =>
    match kids.findIdx? (fun k => k.1.1 == e.1 && k.1.2.1.beqIgnoringMetadata e.2.1) with
    | some i => .mk here (kids.modify i fun (k, c) => (k, c.insert es o))
    | none => .mk here (kids.push (e, (default : PcTrie).insert es o))
termination_by structural es

/-- The first obligation of `t`. -/
def PcTrie.first? : PcTrie → Option Obl
  | .mk here kids => here[0]?.orElse fun _ => kids.attach.findSome? fun ⟨(_, c), _h⟩ => c.first?
decreasing_by exact PcTrie.sizeOf_lt_of_mem _h

/-- The obligations of run `r` by check: by label, then by `key` of the obligation, each group
    as a `PcTrie`. -/
def checkIndex (key : Obl → Imperative.MetaData Expression) (r : Result) :
    Std.HashMap String (Array (Imperative.MetaData Expression × PcTrie)) :=
  r.obligations.foldl (init := {}) fun m o =>
    let k := key o
    let groups := m.getD o.label #[]
    match groups.findIdx? (fun g => decide (g.1 = k)) with
    | some i => m.insert o.label (groups.modify i fun (k, t) => (k, t.insert o.pc.reverse o))
    | none => m.insert o.label (groups.push (k, (default : PcTrie).insert o.pc.reverse o))

/-- The value of a merge guard `g` under a model: `g`'s symbols get their model values
    (`modelValue`, with `defined` the symbols that name assigned values) and the concrete
    evaluator (`evalBoundedW`, at `fuel`, from the steps left in the state) evaluates it; `none`
    unless the result is a Boolean literal. -/
def guardUnderW (F : Lambda.Factory CoreLParams) (model : CoreIdent → Option Expression.Expr)
    (fuel : Nat) (g : Expression.Expr) (defined : Std.HashSet String := {}) :
    StateM Nat (Option Bool) := do
  let vars := LExpr.freeVars g
  let σ : RStore Expression := fun y =>
    (vars.find? (·.1 == y)).bind fun (y, ty) =>
      modelValue F model (.read symExecLoc y ty) defined
  match ← evalBoundedW fuel F σ g with
  | some (.boolConst _ b) => return some b
  | _ => return none

/-- `model`, plus a value for each symbol of the definitions `defs` (newest first, `Obl.defs`)
    that `model` leaves out: oldest first, the value its definition evaluates to (`evalBoundedW`,
    at `fuel`, from the steps left in the state) under `model` and the definitions before it. A
    defined symbol names an assigned or merged value, a function of the symbols its definition
    reads, so its value follows from theirs; one whose definition does not evaluate stays out.
    The computed values are kept in a map consulted before `model`. -/
def withDefValuesW (F : Lambda.Factory CoreLParams) (fuel : Nat)
    (model : CoreIdent → Option Expression.Expr) (defs : List Def) :
    StateM Nat (CoreIdent → Option Expression.Expr) := do
  let lookup (ov : Std.HashMap CoreIdent Expression.Expr) : CoreIdent → Option Expression.Expr :=
    fun x => ov[x]?.orElse fun _ => model x
  let defined := definedNames defs
  let ov ← defs.reverse.foldlM (init := ({} : Std.HashMap CoreIdent Expression.Expr)) fun ov d =>
    match d.sym with
    | .read _ s _ =>
      if (lookup ov s).isSome then pure ov else do
      let vars := LExpr.freeVars d.value
      let σ : RStore Expression := fun y =>
        (vars.find? (·.1 == y)).bind fun (y, ty) =>
          modelValue F (lookup ov) (.read symExecLoc y ty) defined
      match ← evalBoundedW fuel F σ d.value with
      | some r => pure (ov.insert s r)
      | none => pure ov
    | _ => pure ov
  return lookup ov

/-- `model` completed by the definitions of `o` (`withDefValuesW`), at `fuel`. -/
def completedModelW (F : Lambda.Factory CoreLParams) (o : Obl)
    (model : CoreIdent → Option Expression.Expr) (fuel : Nat := 10000) :
    StateM Nat CompletedModel := do
  return { model := ← withDefValuesW F fuel model o.defs, defined := definedNames o.defs }

/-- Whether every entry of the path condition of `o` evaluates to `true` under the completed
    model `cm` of `o` (`guardUnderW`): the model describes a run along `o`'s path. -/
def CompletedModel.pathHoldsW (F : Lambda.Factory CoreLParams) (o : Obl) (cm : CompletedModel)
    (fuel : Nat := 10000) : StateM Nat Bool :=
  (pcExprs o.pc).allM fun e => return (← guardUnderW F cm.model fuel e cm.defined) == some true

/-- The oracle of the run that a record of choices (`ms`, oldest first) stands for: each
    symbol's value (`val`), and at each merge the values of the branch its guard picks
    (`pick`, metered). `none` if a value is missing or a guard does not decide. -/
def oracleForW (pick : Expression.Expr → StateM Nat (Option Bool))
    (val : Expression.Expr → Option Expression.Expr) :
    List Choice → StateM Nat (Option (List Expression.Expr))
  | [] => return some []
  | .sym x :: rest =>
    match val x with
    | none => return none
    | some v => return (← oracleForW pick val rest).map (v :: ·)
  | .merge g t e :: rest => do
    match ← pick g with
    | none => return none
    | some b =>
      match ← (if b then oracleForW pick val t else oracleForW pick val e) with
      | none => return none
      | some vs => return (← oracleForW pick val rest).map (vs ++ ·)

/-- The start of a replay of obligation `o` of run `r` under the completed model `cm` of `o`:
    the value of each formal (and `old` name) of the run's start (`Result.entry`), and the
    oracle of the run the model picks (`oracleForW`, its guards decided by `guardUnderW`). A
    formal whose symbol has neither a model value nor a default (`modelValue`) is paired with
    `none`; the oracle is `none` if a value is missing or a merge guard does not decide. -/
def CompletedModel.seedW (F : Lambda.Factory CoreLParams) (r : Result) (o : Obl)
    (cm : CompletedModel) (fuel : Nat := 10000) :
    StateM Nat (List (CoreIdent × Option Expression.Expr) × Option (List Expression.Expr)) := do
  let oracle ← oracleForW (guardUnderW F cm.model fuel · cm.defined)
    (modelValue F cm.model · cm.defined) o.choices.reverse
  return (r.entry.map fun (x, sym) => (x, modelValue F cm.model sym cm.defined), oracle)

/-- An obligation of `t` whose path condition holds under `model` completed by its own
    definitions (`completedModelW`, `CompletedModel.pathHoldsW`), with that completion. The
    search enters a subtree only when its entry evaluates to `true` (`guardUnderW`) under the
    model completed by the node's first obligation (`PcTrie.first?`): every obligation below the
    node shares the path to it, and with it the definitions the entry reads. Each completion is
    computed once per search: a node that holds no obligation has its first subtree's first
    obligation, so that subtree reuses the node's completion. Every subtree `PcTrie.insert` builds
    holds an obligation. On a subtree without one, the search finds the same result, in more
    steps. -/
def PcTrie.pickW (F : Lambda.Factory CoreLParams)
    (model : CoreIdent → Option Expression.Expr) (fuel : Nat := 10000) (t : PcTrie) :
    StateM Nat (Option (Obl × CompletedModel)) :=
  go none t
where
  /-- `pickW` on `t`, with `known` the completion of `t`'s first obligation when the caller
      has it. -/
  go (known : Option CompletedModel) : PcTrie → StateM Nat (Option (Obl × CompletedModel))
  | t@(.mk here kids) => do
    let cm? ← match known with
      | some cm => pure (some cm)
      | none => match t.first? with
        | some rep => some <$> completedModelW F rep model fuel
        | none => pure none
    let some cm := cm? | return none
    let mut first := true
    for o in here do
      let cmo ← if first then pure cm else completedModelW F o model fuel
      first := false
      if ← cmo.pathHoldsW F o fuel then return some (o, cmo)
    let mut reuse := here.isEmpty
    for ⟨((_, e, _), c), _hk⟩ in kids.attach do
      if (← guardUnderW F cm.model fuel e cm.defined) == some true then
        if let some r ← go (if reuse then some cm else none) c then return some r
      reuse := false
    return none
  termination_by t => t
  decreasing_by exact PcTrie.sizeOf_lt_of_mem _hk

end -- public section

end Core.SymExec
