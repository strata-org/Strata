/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer
public import Strata.Languages.Core.InterpreterReplay
public import Strata.Languages.Core.InterpreterEval
public import Strata.Languages.Core.InterpreterCFG

/-! # Checking a per-path counterexample by replay

A solver model for a per-path obligation gives values to the path's symbols. Binding each
formal to its symbol's value, and feeding the values of the symbols `x := *` created on the path
as the oracle, gives a concrete start configuration and oracle for `ReplayM`, the replay
monad. Replay runs with assumptions enforced and targets the obligation's check, identified by
label and metadata; it stops where the check's condition does not evaluate (`replayInterrupt`).
The verdict is

* `genuine` if the run reaches the check and the check fails;
* `spurious` if the run reaches the check and the check passes;
* `cantValidate` if replay cannot decide (for example, the model violates an assumption, or the
  check's condition does not evaluate).

The replayed run is a run of the procedure as the symbolic run executed it: for a structured
body, `r.stmts` (`runCoreInterp`); for a CFG body, the CFG `r.graph` from its entry block
(`runCoreInterpCFG`).

A symbol the model leaves out gets its type's default value (`defaultValueIn`): any value is
consistent with a model that does not constrain it.

A merged path stands for several runs, and a model picks one of them: the one that takes, at
each merge, the branch the merge's guard gives under the model. The path's record of choices
(`Obl.choices`) keeps each merge's guard and both branches' symbols, so the oracle of that run
is rebuilt from it (`oracleFor`): a merge contributes the symbols of the branch its guard picks,
the guard evaluated by the concrete evaluator (`evalBounded`) over the model's values. A path
with no merges, or whose merged branches made no choices, keeps a plain list of symbols.

A symbol of the path's definitions (`Obl.defs`, an assigned or merged value) is not one the
solver is asked for, so the values a model leaves out are computed from the definitions
(`withDefValues`). The path explorer's counterexample back-link (`Core.symExecCexLink`) finds the
path a model describes (`checkIndex`, `PcTrie.pick?`, `CompletedModel.pathHolds`) and its start
(`CompletedModel.seed`); `seedOf` and `replayObl` replay one obligation, for the tests.
-/

namespace Core.SymExec

open Imperative Lambda

@[expose] public section

/-- The model's value for a symbol, else its type's default; `none` if `sym` is not a
    type-annotated free variable or the type has no default. A symbol in `defined`, which names
    an assigned or merged value (`Def`), gets no default: its value is fixed by its definition,
    which `withDefValues` evaluates; one whose definition does not evaluate gets none, so a guard
    that mentions it does not decide, and replay then cannot validate the model. -/
def modelValue (F : Lambda.Factory CoreLParams) (model : CoreIdent → Option Expression.Expr)
    (sym : Expression.Expr) (defined : Std.HashSet String := {}) : Option Expression.Expr :=
  match sym with
  | .fvar _ x (some ty) =>
    (model x).orElse fun _ =>
      if defined.contains x.name then none else defaultValueIn F ty
  | _ => none

/-- The oracle of the run that a record of choices (`ms`, oldest first) stands for: each
    symbol's value (`val`), and at each merge the values of the branch its guard picks
    (`pick`). `none` if a value is missing or a guard does not decide. -/
def oracleFor (pick : Expression.Expr → Option Bool)
    (val : Expression.Expr → Option Expression.Expr) : List Choice → Option (List Expression.Expr)
  | [] => some []
  | .sym x :: rest => do
    let v ← val x
    return v :: (← oracleFor pick val rest)
  | .merge g t e :: rest => do
    let vs ← if (← pick g) then oracleFor pick val t else oracleFor pick val e
    return vs ++ (← oracleFor pick val rest)

/-- The value of a merge guard `g` under a model: `g`'s symbols get their model values
    (`modelValue`, with `defined` the symbols that name assigned values) and the concrete
    evaluator (`evalBounded`, at `fuel`) evaluates it; `none` unless the result is a Boolean
    literal. -/
def guardUnder (F : Lambda.Factory CoreLParams) (model : CoreIdent → Option Expression.Expr)
    (fuel : Nat) (g : Expression.Expr) (defined : Std.HashSet String := {}) : Option Bool :=
  let vars := LExpr.freeVars g
  let σ : RStore Expression := fun y =>
    (vars.find? (·.1 == y)).bind fun (y, ty) =>
      modelValue F model (.fvar symExecLoc y ty) defined
  match evalBounded fuel F σ g with
  | some (.boolConst _ b) => some b
  | _ => none

/-- The names of the symbols the definitions `defs` define. -/
def definedNames (defs : List Def) : Std.HashSet String :=
  .ofList <| defs.filterMap fun d =>
    match d.sym with
    | .fvar _ x _ => some x.name
    | _ => none

/-- `model`, plus a value for each symbol of the definitions `defs` (newest first, `Obl.defs`)
    that `model` leaves out: oldest first, the value its definition evaluates to (`evalBounded`,
    at `fuel`) under `model` and the definitions before it. A defined symbol names an assigned
    or merged value, a function of the symbols its definition reads, so its value follows from
    theirs; one whose definition does not evaluate stays out. The computed values are kept in a
    map consulted before `model`. -/
def withDefValues (F : Lambda.Factory CoreLParams) (fuel : Nat)
    (model : CoreIdent → Option Expression.Expr) (defs : List Def) :
    CoreIdent → Option Expression.Expr :=
  let lookup (ov : Std.HashMap CoreIdent Expression.Expr) : CoreIdent → Option Expression.Expr :=
    fun x => ov[x]?.orElse fun _ => model x
  let defined := definedNames defs
  let ov := defs.reverse.foldl (init := ({} : Std.HashMap CoreIdent Expression.Expr)) fun ov d =>
    match d.sym with
    | .fvar _ s _ =>
      if (lookup ov s).isSome then ov else
      let vars := LExpr.freeVars d.value
      let σ : RStore Expression := fun y =>
        (vars.find? (·.1 == y)).bind fun (y, ty) =>
          modelValue F (lookup ov) (.fvar symExecLoc y ty) defined
      match evalBounded fuel F σ d.value with
      | some r => ov.insert s r
      | none => ov
    | _ => ov
  lookup ov

/-- A model of obligation `o`, completed by `o`'s definitions (`withDefValues`), with the names
    they define (`definedNames`). -/
structure CompletedModel where
  /-- The model, with the values of the defined symbols it leaves out. -/
  model : CoreIdent → Option Expression.Expr
  /-- The names of `o`'s defined symbols. -/
  defined : Std.HashSet String

/-- `model` completed by the definitions of `o`, at `fuel`. -/
def completedModel (F : Lambda.Factory CoreLParams) (o : Obl)
    (model : CoreIdent → Option Expression.Expr) (fuel : Nat := 10000) : CompletedModel :=
  { model := withDefValues F fuel model o.defs, defined := definedNames o.defs }

/-- Whether every entry of the path condition of `o` evaluates to `true` under the completed
    model `cm` of `o`: the model describes a run along `o`'s path. -/
def CompletedModel.pathHolds (F : Lambda.Factory CoreLParams) (o : Obl) (cm : CompletedModel)
    (fuel : Nat := 10000) : Bool :=
  (pcExprs o.pc).all fun e => guardUnder F cm.model fuel e cm.defined == some true

/-- The start of a replay of obligation `o` of run `r` under the completed model `cm` of `o`:
    the value of each formal (and `old` name) of the run's start (`Result.entry`), and the
    oracle of the run the model picks (`oracleFor`). A formal whose symbol has neither a model
    value nor a default (`modelValue`) is paired with `none`; the oracle is `none` if a value is
    missing or a merge guard does not decide. -/
def CompletedModel.seed (F : Lambda.Factory CoreLParams) (r : Result) (o : Obl)
    (cm : CompletedModel) (fuel : Nat := 10000) :
    List (CoreIdent × Option Expression.Expr) × Option (List Expression.Expr) :=
  (r.entry.map fun (x, sym) => (x, modelValue F cm.model sym cm.defined),
    oracleFor (guardUnder F cm.model fuel · cm.defined) (modelValue F cm.model · cm.defined)
      o.choices.reverse)

/-- The obligations of a run by path condition, oldest entry first: `here` holds those whose path
    condition ends at this node, `kids` the others, by their next entry. -/
inductive PcTrie where
  | mk (here : Array Obl) (kids : Array (PCEntry × PcTrie))

instance : Inhabited PcTrie := ⟨.mk #[] #[]⟩

/-- `t` with `o` added under the path-condition entries `es` (oldest first). Entries are compared
    by label and condition, up to source locations. -/
partial def PcTrie.insert (t : PcTrie) (es : List PCEntry) (o : Obl) :
    PcTrie :=
  match t, es with
  | .mk here kids, [] => .mk (here.push o) kids
  | .mk here kids, e :: es =>
    match kids.findIdx? (fun k => k.1.1 == e.1 && k.1.2.1.beqIgnoringMetadata e.2.1) with
    | some i => .mk here (kids.modify i fun (k, c) => (k, c.insert es o))
    | none => .mk here (kids.push (e, (default : PcTrie).insert es o))

/-- The first obligation of `t`. -/
partial def PcTrie.first? : PcTrie → Option Obl
  | .mk here kids => here[0]?.orElse fun _ => kids.findSome? (·.2.first?)

/-- An obligation of `t` whose path condition holds under `model` completed by its own
    definitions (`CompletedModel.pathHolds`), with that completion. The search enters a subtree
    only when its entry evaluates to `true` under the model completed by the subtree's first
    obligation: every obligation of the subtree shares the path before that entry, and with it
    the definitions the entry reads. -/
partial def PcTrie.pick? (F : Lambda.Factory CoreLParams)
    (model : CoreIdent → Option Expression.Expr) (fuel : Nat := 10000) :
    PcTrie → Option (Obl × CompletedModel)
  | t@(.mk here kids) =>
    let atHere := here.findSome? fun o =>
      let cm := completedModel F o model fuel
      if cm.pathHolds F o fuel then some (o, cm) else none
    atHere.orElse fun _ =>
      match t.first? with
      | none => none
      | some rep =>
        let cm := completedModel F rep model fuel
        kids.findSome? fun ((_, e, _), c) =>
          if guardUnder F cm.model fuel e cm.defined == some true then c.pick? F model fuel
          else none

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

/-- The start of a replay of obligation `o` of run `r` under a model (`CompletedModel.seed` of
    the model completed by `o`'s definitions, `completedModel`). -/
def seedOf (F : Lambda.Factory CoreLParams) (r : Result) (o : Obl)
    (model : CoreIdent → Option Expression.Expr) (fuel : Nat := 10000) :
    List (CoreIdent × Option Expression.Expr) × Option (List Expression.Expr) :=
  (completedModel F o model fuel).seed F r o fuel


/-- The stop hook replay runs under: `enforceInterrupt`, plus a stop at an occurrence of the
    target check (by label and metadata) whose condition does not evaluate to a Boolean literal,
    so replay cannot tell whether the check fails there (for example, it reads a function with no
    body). -/
def replayInterrupt (target : AssertId Expression) (fuel : Nat) :
    IEvent Expression → Option StopReason := fun ev =>
  match ev with
  | .assert arg | .cover arg =>
    if target.label == arg.label && decide (target.md = arg.metadata) then
      match InterpLang.boundedEval (P := Expression) fuel arg.factory arg.store arg.expr with
      | some v => if (InterpLang.boolLit? v).isSome then enforceInterrupt target fuel ev
                  else some .expressionWasNotBoolean
      | none => some .expressionDidNotEvaluate
    else enforceInterrupt target fuel ev
  | _ => enforceInterrupt target fuel ev

/-- Replay a model of obligation `o` of run `r` (of a procedure, under the run-time factory
    `F`), through the statements or the CFG the run executed, from the start the model gives
    (`seedOf`), and give its verdict:

    * `genuine` if the run reaches the check and the check fails;
    * `spurious` if the run reaches the check and the check passes;
    * `cantValidate` if replay cannot decide (for example, the model violates an assumption, or
      the check's condition does not evaluate: `replayInterrupt`).

    `none` if a formal's symbol has neither a model value nor a default, or a merge guard on the
    path does not evaluate to a Boolean under the model (`guardUnder`). The check is identified
    by its label and metadata. -/
def replayObl (F : Lambda.Factory CoreLParams) (r : Result) (o : Obl)
    (model : CoreIdent → Option Expression.Expr) (fuel : Nat := 10000) :
    Option (CEValidationVerdict StopReason) := do
  let (pv, oracle?) := seedOf F r o model fuel
  let vals ← pv.mapM fun (x, v) => v.map (x, ·)
  let oracle ← oracle?
  let σ : RStore Expression := fun y => (vals.find? (·.1 == y)).map (·.2)
  let env : IEnv Expression := { store := .ofStore σ, factory := F }
  let target : AssertId Expression := { label := o.label, md := o.md }
  let config : ReplayCfg Expression :=
    { oracleConfig := .strict, interruptOn := replayInterrupt target fuel }
  let run : ReplayM Expression (IConfig Expression Command) := match r.graph with
    | none => runCoreInterp (m := ReplayM Expression) (fun _ => none) fuel (.stmts r.stmts env)
    | some g =>
      -- `runReplay` reads whether the run failed the target check or stopped, not the
      -- configuration it ended in, so the CFG run's final environment stands in for it.
      (fun c => .terminal c.env) <$>
        runCoreInterpCFG (m := ReplayM Expression) (fun _ => none) fuel (.atBlock g g.entry env)
  return (runReplay run config (assertFailureHalt target fuel) oracle).1

end -- public section

end Core.SymExec
