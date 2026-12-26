/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.PassiveVCGenCoreProgram
public import Strata.Languages.Core.Interpreter
public import Strata.Languages.Core.InterpreterEval
public import Strata.Languages.Core.ObligationIds

/-! # Seeding a run of a procedure from a model of its passive VC

The passive VC phase (`--vcgen usp/uwp`) turns each procedure into an obligation procedure
whose variables are the incarnations `x@n` of the procedure's variables
(`PassiveVCGen.passify`). A model of an obligation values those incarnations. To check it on
the procedure, the phase's back-link runs the procedure from a seed read off the model: the
parameters' values on entry and, in order, the values its nondeterministic steps choose
(`passiveSeedW`). The run decides whether the counterexample is one; the seed only decides
which run is tried, so nothing here needs a proof beyond the seed's values being closed,
which the link checks.

The seed is read through the phase itself, recomputed on the procedure (`seedPlan`):
- the passive CFG, with the incarnation each nondeterministic write allocates
  (`PassiveVCGen.Passified.choices`), since a havoc leaves no passive command;
- the path the model takes to the obligation's check (`pathToW`): from the entry, the first
  successor that can reach the check and none of whose assumptions the model makes false
  (in the check's block, those before the check);
- along the path, each choice's incarnation valued by the model (else its type's default).
  The first write of a parameter on the path is its declaration at the entry
  (`headerTypeDecls`): its value is the parameter's value on entry, and the procedure's
  unit, which has no such declaration, does not choose it;
- after a block's choices, the Boolean its nondeterministic jump (`nondetGoto lt lf`) takes on
  the path: `true` when the path goes on to `lt`, `false` when to `lf`, as the run of the
  CFG reads it from the oracle (`stepInterpCFG`).

A structured body is lowered (`lowerStructured`) with the nondeterministic guard of an
`ite *` as a fresh Boolean chosen just before the branch, so the run of the unit and the
path through the passive CFG make their choices in the same order. A CFG body is bracketed as
`CFGLoopElim.bracketed` brackets it, so the same holds for a run of the bracketed CFG; the
passive VC phase's cross carrier (`PassiveVC.crossLink`) reads such a run. -/

namespace Core
namespace PassiveVC

open Imperative Lambda

@[expose] public section

/-- What the passive VC phase computed for one procedure, recomputed for the back-link: the
    procedure's passification CFG (`pcfg`, before passification, with the variables' types,
    `tys`), its passive CFG with the incarnation of each nondeterministic write
    (`passified`), and the naming of its incarnations (`naming`). -/
structure SeedPlan where
  pcfg : PassiveVCGen.PCFG Expression
  passified : PassiveVCGen.Passified Expression
  naming : PassiveVCGen.Naming
  tys : PassiveVCGen.TyMap Expression

/-- The `SeedPlan` of procedure `proc` as the passive VC phase computes it with the names
    `avoid` to avoid (`passiveVCProgram`: `programNames` of its input and the names of the
    functions given outside it); none for an abstract procedure or when the phase fails on
    it. -/
def seedPlan (avoid : List String) (proc : Procedure) : Option SeedPlan :=
  match procPassiveCFG proc avoid with
  | .ok (some (pcfg, naming)) =>
    match PassiveVCGen.passifyWith (P := Expression) pcfg isFunctionTy sameInlinedDef
        (declaredBeforeUse := true) naming with
    | .ok passified =>
      some { pcfg, passified, naming, tys := PassiveVCGen.collectTypes pcfg }
    | .error _ => none
  | _ => none

/-- Does the command check the obligation `a` (`ObligationIds.sameId`)? -/
def checksTarget (a : AssertId Expression) : Cmd Expression → Bool
  | .assert l _ md | .check l _ md | .cover l _ md =>
    ObligationIds.sameId a { label := l, md := md }
  | .assume .. | .init .. | .set .. => false

/-- The label of the first block of `p` with a command that checks `a` (`checksTarget`). -/
def targetBlock? (p : PassiveVCGen.PCFG Expression) (a : AssertId Expression) : Option String :=
  (p.blocks.find? fun (_, b) => b.cmds.any (checksTarget a)).map (·.1)

/-- The labels of the blocks of `p` from which the block `target` is reachable, `target`
    included: a backward search over the predecessors, each block expanded once. Each pop of
    the work list spends one unit of fuel, a label already seen included, so the search has
    one unit per edge and per block. -/
def reachesTarget (p : PassiveVCGen.PCFG Expression) (target : String) : Std.HashSet String :=
  let preds := p.predMap
  let edges := p.blocks.foldl (fun n lb => n + lb.2.succs.length) 0
  go preds (p.blocks.length + edges + 1) [target] {}
where
  go (preds : Std.HashMap String (List String)) :
      Nat → List String → Std.HashSet String → Std.HashSet String
    | 0, _, seen => seen
    | _, [], seen => seen
    | fuel + 1, l :: rest, seen =>
      if seen.contains l then go preds fuel rest seen
      else go preds fuel ((preds.getD l []) ++ rest) (seen.insert l)

/-- Does the model, as the store `σ` under the factory `F`, leave every assumption of the
    passive block `b` before its first command `stop` holds of possibly true: none evaluates
    to `false`? An assumption that does not evaluate (an incarnation the model does not value)
    is not held against the block. The check's block is read up to the check: the obligation
    does not constrain the incarnations of the assumptions after it, which the model may value
    arbitrarily. The evaluations are metered from the steps left in the state
    (`evalBoundedW`); one that runs out does not evaluate. -/
def assumesPossibleW (fuel : Nat) (F : @Lambda.Factory CoreLParams) (σ : RStore Expression)
    (b : PassiveVCGen.PBlock Expression) (stop : Cmd Expression → Bool := fun _ => false) :
    StateM Nat Bool :=
  (b.cmds.takeWhile (!stop ·)).allM fun c => match c with
    | .assume _ e _ => do
      match ← evalBoundedW fuel F σ e with
      | some v => pure (InterpLang.boolLit? (P := Expression) v != some false)
      | none => pure true
    | .assert .. | .check .. | .cover .. | .init .. | .set .. => pure true

/-- The path through the passive CFG `q` from its entry to the block `target`, as the model
    (the store `σ` under the factory `F`) takes it: a path that can reach `target` (`reach`)
    every block of which has assumptions the model leaves possible (`assumesPossibleW`; in
    `target`, those before the check, the first command `check` holds of), found
    by a depth-first search over the successors in order that remembers the labels from which
    no such path goes on (`consistent`); when there is none, the walk that takes at each block
    the first such successor, else the first that can reach `target` (`greedy`). None when the
    entry cannot reach `target`. The CFG being acyclic, a path visits each block at most once.
    Assumptions are evaluated at fuel `fuel`, metered from the steps left in the state. -/
def pathToW (fuel : Nat) (F : @Lambda.Factory CoreLParams) (σ : RStore Expression)
    (q : PassiveVCGen.PCFG Expression) (reach : Std.HashSet String) (target : String)
    (check : Cmd Expression → Bool) :
    StateM Nat (Option (List String)) := do
  if !reach.contains q.entry then return none
  let blocks := q.blockMap
  match (← consistent blocks (q.blocks.length + 1) q.entry {}).1 with
  | some p => return some p
  | none => greedy blocks (q.blocks.length + 1) q.entry
where
  /-- Are the assumptions of the block `b` labelled `l` possible, those of `target` read up to
      the check? -/
  possible (l : String) (b : PassiveVCGen.PBlock Expression) : StateM Nat Bool :=
    assumesPossibleW fuel F σ b (if l == target then check else fun _ => false)
  /-- A path from `l` to `target` whose blocks after `l` all have possible assumptions, avoiding
      the labels of `dead`, from which none goes on; with `dead` extended by the labels found
      to have none. -/
  consistent (blocks : Std.HashMap String (PassiveVCGen.PBlock Expression)) :
      Nat → String → Std.HashSet String →
        StateM Nat (Option (List String) × Std.HashSet String)
    | 0, _, dead => pure (none, dead)
    | steps + 1, l, dead => do
      if l == target then return (some [l], dead)
      match blocks.get? l with
      | none => return (none, dead.insert l)
      | some b =>
        let cands ← b.succs.filterM fun s => do
          if reach.contains s && !dead.contains s then
            match blocks.get? s with
            | some sb => possible s sb
            | none => pure false
          else pure false
        let r ← cands.foldlM (init := ((none : Option (List String)), dead)) fun (acc, dead) s =>
          match acc with
          | some p => pure (some p, dead)
          | none => do
            match ← consistent blocks steps s dead with
            | (some p, d) => pure (some (l :: p), d)
            | (none, d) => pure (none, d)
        match r with
        | (some p, d) => return (some p, d)
        | (none, d) => return (none, d.insert l)
  /-- The walk that takes at each block the first successor that can reach `target` and whose
      assumptions are possible, else the first that can reach it. -/
  greedy (blocks : Std.HashMap String (PassiveVCGen.PBlock Expression)) :
      Nat → String → StateM Nat (Option (List String))
    | 0, _ => pure none
    | steps + 1, l => do
      if l == target then return some [l]
      match blocks.get? l with
      | none => return none
      | some b =>
        let cands := b.succs.filter reach.contains
        let found ← cands.findM? fun s => match blocks.get? s with
          | some sb => possible s sb
          | none => pure false
        match found.orElse fun _ => cands.head? with
        | some s => return (l :: ·) <$> (← greedy blocks steps s)
        | none => return none

/-- The two labels of each nondeterministic jump of `proc`'s CFG body (`nondetGoto lt lf`), by
    the label of its block; none for a structured or abstract body. A jump to one label
    (`lt = lf`) is included: the run draws its Boolean all the same (`stepInterpCFG`). -/
def nondetJumps (proc : Procedure) : Std.HashMap String (String × String) :=
  match proc.body with
  | .cfg g _ => g.blocks.foldl (init := {}) fun m (l, b) => match b.transfer with
    | .nondetGoto lt lf _ => m.insert l (lt, lf)
    | _ => m
  | _ => {}

/-- A step of a seed's path that reads the oracle: a nondeterministic write, by its variable and
    incarnation, or the Boolean a nondeterministic jump takes. -/
inductive SeedStep where
  | write (x : CoreIdent) (n : Nat)
  | jump (b : Bool)

/-- The steps of the path `path` that read the oracle, in the order the run takes them: in each
    block, its nondeterministic writes (`PassiveVCGen.Passified.choices`), then, at a
    nondeterministic jump of `proc` (`nondetJumps`), whether the path goes on to its first
    label rather than its second: the next label of the path that is a block of `proc`'s CFG,
    past the blocks the passive CFG inserts on the edge. The path is walked once, and each
    search for a jump's successor passes only the blocks of one edge. -/
def seedSteps (plan : SeedPlan) (proc : Procedure) (path : List String) : List SeedStep :=
  let jumps := nondetJumps proc
  let labels : Std.HashSet String := match proc.body with
    | .cfg g _ => g.blocks.foldl (init := {}) fun m (l, _) => m.insert l
    | _ => {}
  go jumps labels path
where
  /-- The steps of the blocks of `path`. -/
  go (jumps : Std.HashMap String (String × String)) (labels : Std.HashSet String) :
      List String → List SeedStep
    | [] => []
    | l :: rest =>
      (plan.passified.choices.getD l #[]).toList.map (fun (x, n) => SeedStep.write x n) ++
        (match jumps.get? l with
         | some (lt, lf) => match rest.find? labels.contains with
           | some s => if s == lt || s == lf then [SeedStep.jump (s == lt)] else []
           | none => []
         | none => []) ++
        go jumps labels rest

/-- The seed of a run of `proc` for a model of its obligation `a`, the model being `val` (the
    value of each incarnation) under the factory `F`: the parameters' values on entry
    (the model's value of the incarnation each parameter's declaration at the entry
    allocates, else the default value of its type, else none), and the oracle, along the
    model's path to the check (`pathToW`, under the model with those values for the choices it
    does not value, `seedSteps`): the value of each other
    nondeterministic write, its incarnation's in the model, else the default value of its
    variable's type, and the Boolean each nondeterministic jump takes; the oracle ends at the
    first write with neither value. None when the check is not found in the procedure's
    passification CFG or the model's path to it is not found. The evaluations of the path's
    search are metered from the steps left in the state. -/
def passiveSeedW (fuel : Nat) (plan : SeedPlan) (F : @Lambda.Factory CoreLParams)
    (proc : Procedure)
    (a : AssertId Expression) (val : CoreIdent → Option Expression.Expr) :
    StateM Nat (Option (List (CoreIdent × Option Expression.Expr) × List Expression.Expr)) := do
  let some target := targetBlock? plan.pcfg a | return none
  let q := plan.passified.cfg
  let params := proc.header.inputs ++ proc.header.outputs
  let tyOf (x : CoreIdent) : Option LMonoTy :=
    ((plan.tys.get? (toString x)).bind LTy.toMonoType?).orElse fun _ => params.lookup x
  let valueOf (x : CoreIdent) (n : Nat) : Option Expression.Expr :=
    (val (PassiveVCGen.incarnate (P := Expression) plan.naming x n)).orElse fun _ =>
      (tyOf x).bind (defaultValueIn F)
  -- The path is searched under the values the seed gives the choices: an incarnation of a
  -- choice the model does not value has its type's default in the oracle, so it has that
  -- value at the path's assumptions too (the guard of a lowered `ite *`, `false`, takes the
  -- path through the else branch, the branch the run takes).
  let chosen : Std.HashMap String Expression.Expr :=
    plan.passified.choices.fold (init := {}) fun m _ cs => cs.foldl (init := m) fun m (x, n) =>
      match valueOf x n with
      | some v => m.insert (toString (PassiveVCGen.incarnate (P := Expression) plan.naming x n)) v
      | none => m
  let σ : CoreIdent → Option Expression.Expr := fun y =>
    (val y).orElse fun _ => chosen.get? (toString y)
  -- The check's block is read up to the check (`checksTarget`), on the metadata of the
  -- passive check without the entries the phase adds for counterexamples (`inputMd`), as the
  -- phase's `origin` erases them.
  let check : Cmd Expression → Bool := fun c => match c with
    | .assert l e md => checksTarget a (.assert l e (inputMd md))
    | .check l e md => checksTarget a (.check l e (inputMd md))
    | .cover l e md => checksTarget a (.cover l e (inputMd md))
    | .assume .. | .init .. | .set .. => false
  let some path ← pathToW fuel F σ q (reachesTarget q target) target check | return none
  -- Each parameter's first write on the path is its declaration at the entry.
  let (entry, oracle, _) := (seedSteps plan proc path).foldl
    (init := ([], (#[] : Array (Option Expression.Expr)), ([] : List CoreIdent)))
    fun (entry, oracle, seen) step => match step with
      | .jump b =>
        (entry, oracle.push (some (if b then HasBool.tt (P := Expression)
          else HasBool.ff (P := Expression))), seen)
      | .write x n =>
        if params.any (·.1 == x) && !seen.contains x then
          ((x, valueOf x n) :: entry, oracle, x :: seen)
        else (entry, oracle.push (valueOf x n), seen)
  let pv := params.map fun (x, ty) =>
    (x, (entry.lookup x).join.orElse fun _ => defaultValueIn F ty)
  -- The oracle ends at the first choice without a value.
  return some (pv, (oracle.toList.takeWhile Option.isSome).filterMap id)

end -- public section

end PassiveVC
end Core
