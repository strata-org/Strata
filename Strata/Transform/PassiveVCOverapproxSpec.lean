/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Verifier
public import Strata.Languages.Core.ObligationExtractionTyping
public import Strata.Transform.PassiveVCGenCoreProgram
public import Strata.Transform.WP.WPCoreDefs
public import Strata.Transform.Passive.CoreTyped
public import Strata.Transform.PassiveVC.BoolConnectives
public import Strata.Transform.PassiveVC.DeclsDominateReads
public import Strata.Util.Relations
public import Strata.Transform.PassiveVCBracketContractCorrect
import all Strata.Languages.Core.Verifier
import all Strata.Languages.Core.PipelinePhase
import all Strata.Transform.CoreTransform

/-! # Definitions for the over-approximation theorems of the passive VC phase

`passiveVCPipelinePhase` (`--vcgen usp` and `--vcgen uwp`) replaces each procedure `p` that is
not an obligation unit by its obligation procedure (`PassiveVC.obligationProc`), whose body is a
structured statement list. `Strata/Transform/PassiveVCOverapproxCorrect.lean` proves that this
body over-approximates the failing prefixes of the procedure checked against its contract. This
file defines the notions in those statements:

* the source of a structured body `body`, the statement list `verifyStmts p body` (the
  declarations of the parameters and of the `old` snapshots, then `p.contractWrapped body`), and
  the source of a CFG body `cfg`, the CFG `verifyCFG p cfg` (the same declarations and the
  `requires` at the entry, the checked `ensures` at every return, `PassiveVC.bracketCfgSpec`);
* the trace relation of prefixes, `ClaimReflectedMdExt`: a source prefix ending in a failing
  assertion (an assertion whose condition is false, or a cover whose condition is true, every
  assumption before it true) is matched by a target prefix ending in a failing check of the same
  kind and label, whose metadata extends the source check's (the phase appends the incarnation
  of each variable and the source procedure to it);
* the entry relation `EmptyStoreEntry` (the target runs from the source's factory and an empty
  store), the preconditions on the sources (`StructuredPre`, `CFGPre`), and the target's
  initial-environment parameters (`cfgTgtParams`) and event language for a CFG source
  (`coreBlockTerminalExits`).

Key definitions: `ClaimReflectedMdExt`, `verifyStmts`, `verifyCFG`, `EmptyStoreEntry`,
`Block.NoShadow`, `StructuredPre`, `CFGWellTyped`, `CFGPre`, `cfgTgtParams`,
`coreBlockTerminalExits`.

Key theorems: `ClaimReflectedMdExt.trans`, `ClaimReflectedMdExt.of_lastFailureReflected`,
`verifyCFG_tripleUnstructured`. -/


namespace Core
namespace PassiveVC

open Imperative Imperative.Specification Imperative.Specification.Transform Core.Logic
  Strata.Logic

public section

/-- **The last failure is reflected, with its kind and label, up to an extension of its
    metadata**: when the trace `t` ends in a failing occurrence of a check of kind `k` (an
    assertion when `k` is `false`, a cover when it is `true`) with the id `a` and condition `e`,
    every assumption before it evaluating to `true` (`Imperative.WP.ClaimK`), then `t'` ends in
    a failing occurrence of a check of the same kind, with the label of `a` and the metadata of
    `a` followed by some entries `ext`, with some condition `e'`, every assumption before it
    evaluating to `true`.

    In the passive VC phase, `ext` is the entries the phase appends: the incarnations of the
    variables (labels starting with `PassiveVCGen.varAtPrefix`) and `sourceProcKey`. Reporting
    recovers the source check from a target check by erasing those entries (the phase's `origin`
    in `Strata/Languages/Core/Verifier.lean`), not by matching metadata prefixes. -/
@[expose] def ClaimReflectedMdExt (t t' : List (Imperative.Event Expression)) : Prop :=
  ∀ (k : Bool) (a : AssertId Expression) (e : Expression.Expr), Imperative.WP.ClaimK k a e t →
    ∃ (ext : MetaData Expression) (e' : Expression.Expr),
      Imperative.WP.ClaimK k { a with md := a.md ++ ext } e' t'

/-- `ClaimReflectedMdExt` is reflexive (with no appended metadata). -/
theorem ClaimReflectedMdExt.refl (t : List (Imperative.Event Expression)) :
    ClaimReflectedMdExt t t :=
  fun _ a e h => ⟨#[], e, by simpa using h⟩

/-- `ClaimReflectedMdExt` is transitive: the appended metadata of the two steps concatenate. -/
theorem ClaimReflectedMdExt.trans {t t' t'' : List (Imperative.Event Expression)}
    (h₁ : ClaimReflectedMdExt t t') (h₂ : ClaimReflectedMdExt t' t'') :
    ClaimReflectedMdExt t t'' := fun k a e h =>
  (h₁ k a e h).elim fun ext ⟨e', h'⟩ => (h₂ k _ e' h').elim fun ext' ⟨e'', h''⟩ =>
    ⟨ext ++ ext', e'', by simpa [Array.append_assoc] using h''⟩

/-- The relation of the WP and obligation phases (`WP.LastFailureReflected`, exact metadata)
    implies `ClaimReflectedMdExt` (no appended metadata), so the two compose by
    `ClaimReflectedMdExt.trans`. -/
theorem ClaimReflectedMdExt.of_lastFailureReflected {t t' : List (Imperative.Event Expression)}
    (h : WP.LastFailureReflected t t') : ClaimReflectedMdExt t t' := fun k a e hc =>
  (h k a e hc).elim fun e' h' => ⟨#[], e', by simpa using h'⟩

/-- The statement list that checks the structured body `body` of `p` against its contract: an
    unconstrained declaration of each parameter, the snapshot `old g` of each in-out parameter,
    an `assume` of each precondition, `body`, and an `assert` of each checked postcondition (an
    `assume true` for a free one). -/
@[expose] def verifyStmts (p : Procedure) (body : Statements) : Statements :=
  ProcBodyVerify.paramInits p.header ++ ProcBodyVerify.oldInits p.header ++
    p.contractWrapped body

/-- The CFG that checks the CFG body `cfg` of `p` against its contract: the declarations of
    `verifyStmts` and the `assume`s of the preconditions before the entry block's commands, and
    an `assert` of each checked postcondition at every return not preceded in its block by
    `assume false` (`bracketCfgSpec`).

    This is the phase's own bracketing, taken here as the trace-level source of a CFG body
    checked against its contract. Strata's contract semantics of a CFG body
    (`Core.Logic.Hoare.Procedure.contractTriple`) is a Hoare triple over the raw body from an
    entry store that already holds the parameters; valid assertions of `verifyCFG p cfg` give
    that triple (`verifyCFG_tripleUnstructured`). -/
@[expose] def verifyCFG (p : Procedure) (cfg : DetCFG) : DetCFG :=
  bracketCfgSpec cfg (headerTypeDecls p.header ++ oldSnapshotDecls p.header ++
    requiresAssumes p.spec) (ensuresCmds p.spec)

/-- **Valid assertions of `verifyCFG p cfg` give the contract triple of the CFG body `cfg`**
    (`bracketCfgSpec_tripleUnstructured`): if every assertion of every finite run of
    `verifyCFG p cfg` is valid from every environment over `F` satisfying `A` and its gate, then
    from every entry satisfying the contract precondition and `A`, `cfg` meets the triple that
    `Procedure.contractTriple` states for a CFG body. This holds when the parameter and snapshot
    names are distinct (`BracketDeclsNodup`), no run of `cfg` comes back to its entry block
    (`EntryNotReentered`), the contract reads only parameters and snapshots
    (`ContractReadsDeclared`), and `A` holds after removing the parameters and snapshots. -/
theorem verifyCFG_tripleUnstructured (π : String → Option Procedure)
    (params : InitEnvWFParams) (F : Lambda.Factory CoreLParams)
    (A : Imperative.Env Expression → Prop) {p : Procedure} {cfg : DetCFG}
    (hnodup : BracketDeclsNodup p.header) (hentry : EntryNotReentered cfg)
    (hclosed : ContractReadsDeclared p)
    (hA : ∀ ρ : Imperative.Env Expression, A ρ →
      A { ρ with store := dropVars (bracketDeclNames p.header) ρ.store })
    (hvalid : AllAssertsValidOnTracesWhen (EventLang.coreCFG π) (DenoteBasedInterp F)
      (fun ρ => ρ.factory.factory = F ∧ A ρ ∧ CFGInitEnvWF params (verifyCFG p cfg) ρ)
      (verifyCFG p cfg))
    (ρEntry : Imperative.Env Expression) :
    Hoare.TripleUnstructured π params
      (fun ρ => (Hoare.Procedure.contractPre F p ρ ∧ A ρ) ∧ ρ = ρEntry) cfg
      (fun ρ' => Hoare.Procedure.contractPost F p
        { ρ' with store := Imperative.projectStore ρEntry.store ρ'.store })
      (factory := F) :=
  bracketCfgSpec_tripleUnstructured π params F A hnodup hentry hclosed hA hvalid ρEntry

/-- The target starts from the source's factory with an empty store: the obligation procedure
    declares every variable it reads. The factory resolves the Boolean connectives the
    obligations build to Core's built-ins (`BoolConnectivesResolved`), as every factory the
    verifier builds does (`addFactory_boolConnectives`). -/
@[expose] def EmptyStoreEntry (ρ ρ' : Imperative.Env Expression) : Prop :=
  ρ' = { ρ with store := fun _ => none } ∧ BoolConnectivesResolved ρ.factory

/-- The command `c`, with a snapshot declaration `init (old x) : T := x` (the form
    `ProcBodyVerify.oldInits` gives the snapshot of an in-out parameter `x`) reading `x` at the
    snapshot's type `T`: the unannotated read of `x` annotated with `T`. Every other command is
    unchanged. The typing preconditions read snapshots this way because `oldInits` leaves the
    read unannotated, and an unannotated variable is not a typed expression (`Expression.Typed`);
    the annotation does not change the value the read evaluates to. -/
@[expose] def Command.typeOldSnapshot : Command → Command
  | .cmd (.init y (.forAll [] τ) (.det (.read m x none)) md) =>
    if y = CoreIdent.mkOld x.name then .cmd (.init y (.forAll [] τ) (.det (.read m x (some τ))) md)
    else .cmd (.init y (.forAll [] τ) (.det (.read m x none)) md)
  | c => c

/-- The statements `ss` with each top-level command's snapshot read typed
    (`Command.typeOldSnapshot`). -/
@[expose] def typeOldSnapshots (ss : Statements) : Statements :=
  ss.map fun s => match s with
    | .cmd c => .cmd (Command.typeOldSnapshot c)
    | s => s

/-- The names the statement `s` declares in the scope it is in: those of a command
    (`Command.definedVars`); a block, branch or loop body declares none there, since its
    declarations end with it. -/
@[expose] def Stmt.scopeDefs : Statement → List Expression.Ident
  | .cmd c => Command.definedVars c
  | _ => []

mutual
/-- **The statement `s` redeclares no name in scope**, the names `D` being in scope at its
    start: a command declares no name of `D`, and each list nested in `s` (a block's body, a
    branch, a loop body) meets `Block.NoShadow D`. -/
@[expose] def Stmt.NoShadow (D : List Expression.Ident) : Statement → Prop
  | .cmd c => ∀ x ∈ Command.definedVars c, x ∉ D
  | .block _ ss _ => Block.NoShadow D ss
  | .ite _ tss ess _ => Block.NoShadow D tss ∧ Block.NoShadow D ess
  | .loop _ _ _ body _ => Block.NoShadow D body
  | .exit _ _ => True

/-- **The statement list `ss` redeclares no name in scope**, the names `D` being in scope at
    its start: each statement meets `Stmt.NoShadow` for the names in scope at it, which are `D`
    and the names the statements before it in the list declare (`Stmt.scopeDefs`). Sibling
    lists (two branches, two blocks) may declare one name. -/
@[expose] def Block.NoShadow (D : List Expression.Ident) : Statements → Prop
  | [] => True
  | s :: rest => Stmt.NoShadow D s ∧ Block.NoShadow (Stmt.scopeDefs s ++ D) rest
end

mutual
/-- `Stmt.NoShadow` holds with fewer names in scope. -/
theorem Stmt.NoShadow.mono : ∀ {D D' : List Expression.Ident}, (∀ x ∈ D', x ∈ D) →
    ∀ s : Statement, Stmt.NoShadow D s → Stmt.NoShadow D' s
  | _, _, hD, .cmd _, h => fun x hx hx' => h x hx (hD x hx')
  | _, _, hD, .block _ ss _, h => Block.NoShadow.mono hD ss h
  | _, _, hD, .ite _ tss ess _, h =>
    ⟨Block.NoShadow.mono hD tss h.1, Block.NoShadow.mono hD ess h.2⟩
  | _, _, hD, .loop _ _ _ body _, h => Block.NoShadow.mono hD body h
  | _, _, _, .exit _ _, h => h

/-- `Block.NoShadow` holds with fewer names in scope. -/
theorem Block.NoShadow.mono : ∀ {D D' : List Expression.Ident}, (∀ x ∈ D', x ∈ D) →
    ∀ ss : Statements, Block.NoShadow D ss → Block.NoShadow D' ss
  | _, _, _, [], h => h
  | _, _, hD, s :: rest, h => ⟨Stmt.NoShadow.mono hD s h.1, Block.NoShadow.mono
      (fun x hx => List.mem_append.2 ((List.mem_append.1 hx).imp_right (hD x))) rest h.2⟩
end

/-- A list redeclaring no name in scope, followed by a list that redeclares no name in scope
    whatever names are in scope, redeclares none. -/
theorem Block.NoShadow.append_of_forall {D : List Expression.Ident} {a b : Statements}
    (ha : Block.NoShadow D a) (hb : ∀ D', Block.NoShadow D' b) : Block.NoShadow D (a ++ b) := by
  induction a generalizing D with
  | nil => exact hb D
  | cons s a ih => exact ⟨ha.1, ih ha.2⟩

/-- A list of commands that declare distinct names outside `D`, followed by a list `X` that
    redeclares no name in scope when those names and `D` are, redeclares no name in scope when
    `D` is. -/
theorem Block.NoShadow.cmds_append {L X : Statements} (hL : ∀ s ∈ L, ∃ c, s = Stmt.cmd c) :
    ∀ {D : List Expression.Ident}, (L.flatMap Stmt.scopeDefs).Nodup →
      (∀ x ∈ L.flatMap Stmt.scopeDefs, x ∉ D) →
      Block.NoShadow (L.flatMap Stmt.scopeDefs ++ D) X → Block.NoShadow D (L ++ X) := by
  induction L with
  | nil => exact fun _ _ hX => hX
  | cons s L ih =>
    intro D hnd hdis hX
    obtain ⟨c, rfl⟩ := hL s List.mem_cons_self
    rw [List.flatMap_cons, List.nodup_append] at hnd
    refine ⟨fun x hx => hdis x (List.mem_append_left _ hx), ih (fun s h => hL s
      (List.mem_cons_of_mem _ h)) hnd.2.1 (fun x hx hm => ?_) (Block.NoShadow.mono ?_ X hX)⟩
    · rcases List.mem_append.1 hm with h | h
      · exact hnd.2.2 x h x hx rfl
      · exact hdis x (List.mem_append_right _ hx) h
    · intro x hx
      simp only [List.flatMap_cons, List.mem_append] at hx ⊢
      rcases hx with h | h | h
      · exact .inl (.inr h)
      · exact .inl (.inl h)
      · exact .inr h

/-- The conditions on a structured source list `ss` (`verifyStmts p body`): it reads and writes
    only variables it declares before (`Block.freeVars`), it is well typed with nothing in scope
    at its entry once each snapshot `init (old x) : T := x` reads `x` at `T`
    (`Statements.WellTyped` of `typeOldSnapshots ss`), every `exit` names a block enclosing it
    (`Block.exitsCoveredByBlocks`), and no declaration declares a name in scope
    (`Block.NoShadow`).

    The first two are needed. Passification keeps the lambda a function-typed variable was written
    on one path across a join when another path into the join never wrote it, on the ground that
    such a variable was declared on the first path only, so nothing after the join reads it; a
    source reading a variable it does not declare (one its entry store defines) would read its
    entry value there, where the target reads the lambda. The target evaluates every definition
    of the verification conditions, of other paths too, before the arm of a check, and declares
    each incarnation unconstrained at its type, which typed expressions and typed values make
    possible. `typeCheck_structuredPre` derives the typing from `Core.typeCheck`, assuming
    `CFGAnalysesCorrect`, as `WP.typeCheck_wpWellTyped` does for the WP phase.

    The third is needed because the phase renames block labels apart (`uniquifyLabels`) before
    it checks the exits: an `exit` naming no enclosing block can name a renamed one, and then
    the target leaves that block where the source exits the procedure. Core's type checker
    establishes it (an `exit` whose label matches no enclosing block is a type error).

    The fourth, no declaration of a name in scope (`Block.NoShadow [] ss`), is needed because
    the phase declares the parameters and the snapshots at the entry of the lowered body, which
    flattens the scopes, and passification tracks each variable's declaration along a path: a
    body declaring a parameter's name would declare it twice on every path. Core's type checker
    establishes it (a declaration of a name in scope is a type error). -/
@[expose] def StructuredPre (ss : Statements) : Prop :=
  Block.freeVars ss = [] ∧ Statements.WellTyped (fun _ => none) (typeOldSnapshots ss) ∧
  Block.exitsCoveredByBlocks [] ss ∧ Block.NoShadow [] ss

/-- **A well-typed Core CFG** under the typing `Γ` of all its variables: the commands of each
    block, each snapshot `init (old x) : T := x` reading `x` at `T` (`Command.typeOldSnapshot`),
    are a well-typed statement list under `Γ` (`Statements.WellTyped`), each declaration
    declares its variable at its type under `Γ`, and each branch guard is a Boolean expression
    whose annotations agree with `Γ`. One typing serves the whole CFG because the phase gives
    every incarnation of a variable one type (`checkInitTypes`). -/
@[expose] def CFGWellTyped (Γ : VarTyping Expression) (cfg : DetCFG) : Prop :=
  ∀ lb ∈ cfg.blocks,
    Statements.WellTyped Γ ((lb.2.cmds.map Command.typeOldSnapshot).map Stmt.cmd) ∧
    (∀ c ∈ lb.2.cmds, ∀ x ty e md, c = .cmd (.init x ty e md) → Γ x = some ty) ∧
    ∀ g lt lf md, lb.2.transfer = .condGoto g lt lf md →
      Expression.Typed g HasBool.boolTy ∧
      ∀ x τ, (x, some τ) ∈ Lambda.LExpr.freeVars g → Γ x = some (.forAll [] τ)

/-- The conditions on a CFG source `cfg` (`verifyCFG p body`): every variable it reads or writes
    is declared in it, it is well typed (`CFGWellTyped`), every branch target is the label of a
    block, and every read is dominated by a declaration with no walk from its entry declaring a
    variable twice (`DeclsDominateReads`). The first two are needed for the reasons given at
    `StructuredPre`: the phase checks that every read of a declared variable is dominated by a
    declaration of it, which says nothing of a variable the CFG never declares.

    The third is what the graph facts about the phase's passive CFG rest on: that splitting
    critical edges keeps the CFG acyclic, and that every block a run reaches is processed, are
    proved for a CFG whose every target labels a block. Core's CFG type checker establishes it
    (`checkTargetLabels`), and its typing states it of a CFG it accepts
    (`CFGWellTypedWith.targetsExist`, by `CFG.typeCheck_sound_output`).

    The fourth is what passification's tracking of declarations rests on. The phase's own
    checks establish part of it: the contract reads only parameters and `old` snapshots, which
    are declared once each (`checkEntryScope`). They do not establish the rest: a read before
    its declaration in the same block (`init x := x + 1`) passes the dominance check, since a
    block dominates itself; and the checks accept a body local named as a parameter or an
    `old` snapshot (which `bracketCfgSpec` declares at the entry) and a block declaring one
    variable twice. Core's CFG type checker establishes it (in-order block scoping,
    `ContractReadsDeclared`, `checkBlockInitsNodup`, `checkDomScoped`,
    `checkInitsIncomparable`), and no lemma derives it.

    The typing (`∃ Γ, CFGWellTyped Γ cfg`) is an assumption. Core's CFG type checker is proved
    to type its output (`CFG.typeCheck_sound_output`, giving `CFGWellTypedWith`), but with one
    scope per block rather than one typing `Γ` of the whole CFG; no lemma bridges
    `CFGWellTypedWith` to `∃ Γ, CFGWellTyped Γ cfg`. -/
@[expose] def CFGPre (cfg : DetCFG) : Prop :=
  (∀ x ∈ HasVarsImp.modifiedVars (P := Expression) cfg ++ HasVarsImp.readVars (P := Expression) cfg,
    x ∈ HasVarsImp.definedVars (P := Expression) cfg false) ∧
  (∃ Γ, CFGWellTyped Γ cfg) ∧
  (∀ lb ∈ cfg.blocks, ∀ t ∈ lb.2.transfer.targets, t ∈ cfg.blocks.map (·.1)) ∧
  DeclsDominateReads cfg

/-- The initial-environment parameters of the obligation procedure of a CFG body: those of the
    source without reserved prefixes (`WP.wpTgtParams`), every function declared. The gate of a
    CFG (`CFGInitEnvWF`) does not check which functions a CFG calls, so nothing restricts the
    functions the obligation procedure calls. -/
@[expose] def cfgTgtParams (params : InitEnvWFParams) : InitEnvWFParams :=
  WP.wpTgtParams { params with declaredFuncs := fun _ => true }

/-- The Core event language for statement lists (`EventLang.coreBlock`), with an exiting
    configuration read as the terminal one (`exitingCfg := fun _ => .terminal`), the convention
    of the CFG language `EventLang.cfgE`. It is the target language of a CFG-to-structured phase:
    a CFG run has no exiting outcome (`cfgE` reads every exit as termination), so under
    `EventLang.coreBlock` the exiting clause of `OverapproximatesTraces2UptoWhen` would demand,
    for every terminating CFG run, a structured run exiting at an arbitrary label, which a
    structured list without `exit` has not; here it asks for a terminating run, as the terminal
    clause does. -/
@[expose] def coreBlockTerminalExits (π : String → Option Procedure) :
    Strata.Logic.EventLang Expression (Event Expression) :=
  { EventLang.coreBlock π with
    exitingCfg := fun _ => .terminal
    exiting_no_step := fun _ => (EventLang.coreBlock π).terminal_no_step }


end -- public section

end PassiveVC
end Core
