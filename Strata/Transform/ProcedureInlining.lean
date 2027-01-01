/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.Pipeline.Messages

public import Strata.Languages.Core.PipelinePhase
public import Strata.Languages.Core.StatementType
import Strata.Languages.Core.CallWF

/-! # Procedure Inlining Transformation -/

public section

namespace Core
namespace ProcedureInlining

open Transform
open Strata.Util (HMap)
open Imperative

/-- Statistics keys tracked by the procedure inlining transformation. -/
inductive Stats where
  | visitedCalls
  | inlinedCalls

#derive_prefixed_toString Stats "ProcedureInlining"

-- Gathers all labels including those in assert and assume.
mutual
def Block.labelsOfBlocksAndAssertAssumes (b : Block): List String :=
  List.flatMap (fun s => Statement.labelsOfBlocksAndAssertAssumes s) b

def Statement.labelsOfBlocksAndAssertAssumes (s : Core.Statement) : List String :=
  match s with
  | .block lbl b _ => lbl :: (Block.labelsOfBlocksAndAssertAssumes b)
  | .ite _ thenb elseb _ =>
    (Block.labelsOfBlocksAndAssertAssumes thenb) ++ (Block.labelsOfBlocksAndAssertAssumes elseb)
  | .loop _ _ _ body _ => Block.labelsOfBlocksAndAssertAssumes body
  | .assume lbl _ _ => [lbl]
  | .assert lbl _ _ => [lbl]
  | .check lbl _ _ => [lbl]
  | .cover lbl _ _ => [lbl]
  | .exit _ _ => []
  -- No other labeled commands.
  | .cmd _ => []
end

mutual
def Block.replaceLabelsOfBlocksAndAssertAssumes (b : Block) (map : HMap String String)
    : Block :=
  b.map (fun s => Statement.replaceLabelsOfBlocksAndAssertAssumes s map)

def Statement.replaceLabelsOfBlocksAndAssertAssumes
    (s : Core.Statement) (map : HMap String String) : Core.Statement :=
  let app (s:String) :=
    match map.find? s with
    | .none => s
    | .some s' => s'
  match s with
  | .block lbl b m => .block (app lbl) (Block.replaceLabelsOfBlocksAndAssertAssumes b map) m
  | .exit lbl m => .exit (app lbl) m
  | .ite cond thenb elseb m =>
    .ite cond (Block.replaceLabelsOfBlocksAndAssertAssumes thenb map) (Block.replaceLabelsOfBlocksAndAssertAssumes elseb map) m
  | .loop g measure inv body m =>
    .loop g measure inv (Block.replaceLabelsOfBlocksAndAssertAssumes body map) m
  | .assume lbl e m => .assume (app lbl) e m
  | .assert lbl e m => .assert (app lbl) e m
  | .check lbl e m => .check (app lbl) e m
  | .cover lbl e m => .cover (app lbl) e m
  | .cmd _ => s
end


/-- Common prefix of the variables and labels procedure inlining generates (`inlinePrefix`). -/
@[expose] def inlineNamesPrefix : String := "$__inline"

/-- Fresh-name prefix (`$__inline<N>`) for variables and labels introduced by
    one inlining. The `$__` namespace is reserved for internal use, and each
    inlining site gets a distinct `N` (`inlineSiteNumber`). -/
def inlinePrefix (n : Nat) : String := s!"{inlineNamesPrefix}{n}"

/-- The phase name inlining marks the asserts and covers it copies from a callee with
    (`MetaData.markGenerated`): its origin map traces each back to the callee's (`inlinedOrigin`). -/
@[expose] def generatedMark : String := "inlineProcedures"

def inlineCounterKey : String := "inlineProcedures"

/-- The site numbers whose names a name of `names` starts with: a site `n` names its variables
    and labels `$__inline<n>_…` and `$__inline<n>$…`, so a name rules out the number its digits
    after `inlineNamesPrefix` spell when a `_` or `$` follows them. Each name rules out at most
    one number. -/
def takenSiteNumbers (names : List String) : Std.HashSet Nat :=
  names.foldl (init := {}) fun taken name =>
    if name.startsWith inlineNamesPrefix then
      let rest := name.toList.drop inlineNamesPrefix.length
      let digits := rest.takeWhile Char.isDigit
      match rest.drop digits.length with
      | c :: _ => if !digits.isEmpty && (c == '_' || c == '$') then
          taken.insert (String.ofList digits).toNat! else taken
      | [] => taken
    else taken

/-- The number of the next inlining site: the next value of the counter not in `taken`
    (`takenSiteNumbers`). `taken.size + 1` draws suffice. -/
def inlineSiteNumber (taken : Std.HashSet Nat) : CoreTransformM Nat :=
  go taken.size
where
  /-- Draw a number, and draw again, at most `fuel` more times, while it is in `taken`. -/
  go : Nat → CoreTransformM Nat
    | 0 => bumpCounter inlineCounterKey
    | fuel + 1 => do
      let n ← bumpCounter inlineCounterKey
      if taken.contains n then go fuel else pure n

/-- Prefix of the opaque types procedure inlining uses to instantiate a callee. It is not
    reserved: when the program may use it, the types are named apart from the program's names
    with it, type parameters included. -/
@[expose] def inlineTyPrefix : String := "$__inlty"

/-- Rename every variable and label occurrence in the callee's `inputs`,
    `outputs`, and `bodyStmts` according to the explicit `var_map` (variables) and
    `label_map` (block/assert/assume/cover labels), keeping each variable's type
    annotation. `var_map` also carries the inout `old x` → snapshot rewrites. -/
private def renameAllLocalNames
    (inputs outputs : @Lambda.LMonoTySignature Unit) (bodyStmts : List Statement)
    (var_map : HMap Expression.Ident Expression.Ident)
    (label_map : HMap String String)
    : @Lambda.LMonoTySignature Unit × @Lambda.LMonoTySignature Unit × List Statement :=
  let renameId (id : Expression.Ident) : Expression.Ident :=
    (var_map.find? id).getD id
  let new_body := bodyStmts.map (fun (s0 : Statement) =>
    let s := var_map.toList.foldl (fun (s : Statement) (old_id, new_id) =>
        Statement.renameLhs s old_id new_id)
      (Statement.mapExprs (·.mapFvarNames renameId) s0)
    Statement.replaceLabelsOfBlocksAndAssertAssumes s label_map)
  let new_inputs := inputs.map (fun (id, ty) => (renameId id, ty))
  let new_outputs := outputs.map (fun (id, ty) => (renameId id, ty))
  (new_inputs, new_outputs, new_body)

/-- Build the pre-state snapshots for a callee's inout parameters. Returns the
    snapshot `init` statements together with the `old x → snapshot` variable
    rewrites.

    In each `inoutParams` entry `(origName, renamedId, ty)`, `origName` is what
    `old origName` in the body matches against.

    Snapshot names use a `$` separator (`<pfx>$old_<name>`) so they stay disjoint
    from the `_`-separated renames regardless of the callee's own local names.
    `CoreIdent.mkOld` is deliberately not reused: the `old ` prefix is reserved
    for the *enclosing* procedure's own inout pre-state. -/
def snapshotOldInout (pfx : String)
    (inoutParams : List (Expression.Ident × Expression.Ident × Expression.Ty))
    (md : Imperative.MetaData Expression)
    : List Statement × List (Expression.Ident × Expression.Ident) :=
  let snapshotIds : List Expression.Ident :=
    inoutParams.map (fun (orig, _, _) => ⟨s!"{pfx}$old_{orig.name}", ()⟩)
  let oldInoutInits := createInitVars
    ((snapshotIds.zip (inoutParams.map (fun (_, _, ty) => ty))).zip
      (inoutParams.map (fun (_, rid, _) => rid))) md
  let oldSubst : List (Expression.Ident × Expression.Ident) :=
    (inoutParams.zip snapshotIds).map (fun ((orig, _, _), s) => (CoreIdent.mkOld orig.name, s))
  (oldInoutInits, oldSubst)


/-- Update the call graph after inlining one f(caller) -> g(callee) invocation. -/
def updateCallGraph (cg:CallGraph) (f: String) (g: String):
    Except Err CallGraph := do
  -- For each edge 'g -> x', add f -> x'
  let edges_from_g ← match cg.callees.get? g with
    | .some r => .ok r
    | .none => throw (Strata.Message.fromFormat f!"Invalid CallGraph: can't find {g} from callees domain")
  let edges_from_f ← match cg.callees.get? f with
    | .some r => .ok r
    | .none => throw (Strata.Message.fromFormat f!"Invalid CallGraph: can't find {f} from callees domain")
  let edges_from_f := edges_from_g.fold
    (fun (edges_from_f:Std.HashMap String Nat) fn_x cnt =>
      edges_from_f.alter fn_x (fun v =>
        .some (match v with | .none => cnt | .some v' => cnt + v')))
    edges_from_f
  let callees_new := cg.callees.insert f edges_from_f

  -- Now the callers. For every 'g -> x' edge, add f -> x'.
  let callers_new ← edges_from_g.foldM
    (fun (m:Std.HashMap String (Std.HashMap String Nat)) fn_x cnt => do
      match m.get? fn_x with
      | .none => throw (Strata.Message.fromFormat f!"Invalid CallGraph: can't find {fn_x} from callers domain")
      | .some edges_to_x =>
        .ok (m.insert fn_x (edges_to_x.alter f (fun v =>
          .some (match v with | .none => cnt | .some v' => cnt + v')))))
    cg.callers

  let cg_new : CallGraph := { callees := callees_new, callers := callers_new }

  -- .. and decrement the 'f -> g' edge by 1.
  let cg_final ← (cg_new.decrementEdge f g).mapError Strata.Message.fromString
  return cg_final

/-! ### Update assertion metadata with call site information -/

-- Update assertions and assumes in inlined body to carry the call site metadata
-- as the primary file range, moving the original assertion's file range to
-- relatedFileRange.
mutual
def Block.setCallSiteMetadata (b : Block) (callMd : Imperative.MetaData Expression)
    : Block :=
  b.map (fun s => Statement.setCallSiteMetadata s callMd)

def Statement.setCallSiteMetadata (s : Statement) (callMd : Imperative.MetaData Expression)
    : Statement :=
  match s with
  | .cmd (.cmd (.assert lbl e md)) =>
    .assert lbl e ((md.setCallSiteFileRange callMd).markGenerated generatedMark)
  | .cmd (.cmd (.check lbl e md)) =>
    .check lbl e ((md.setCallSiteFileRange callMd).markGenerated generatedMark)
  | .cmd (.cmd (.assume lbl e md)) =>
    .assume lbl e (md.setCallSiteFileRange callMd)
  | .cmd (.cmd (.cover lbl e md)) =>
    .cover lbl e ((md.setCallSiteFileRange callMd).markGenerated generatedMark)
  | .block lbl b md =>
    .block lbl (Block.setCallSiteMetadata b callMd) md
  | .ite cond thenb elseb md =>
    .ite cond (Block.setCallSiteMetadata thenb callMd)
              (Block.setCallSiteMetadata elseb callMd) md
  | .loop g measure inv body md =>
    .loop g measure inv (Block.setCallSiteMetadata body callMd) md
  | _ => s
end

/-
Procedure Inlining.

If st is a call statement, inline the contents of the callee procedure. An abstract procedure,
which has no body, is inlined as its contract after the call's entry: its non-free
preconditions are asserted (with the call-site metadata), its inout parameters are havocked (its
output-only parameters are already unconstrained by their `nondet` init), and its postconditions
are assumed.
To avoid conflicts between duplicated variable names in caller and callee,
every variables in callee are renamed. The opaque types a call's instance gets avoid the
type names `taken`.
This function does not update the specification because inlineCallStmt will not
use the specification. This will have to change if Strata also wants to support
the reachability query.
-/
def inlineCallCmd (taken : Std.HashSet String)
    (doInline: Option String -> String -> CachedAnalyses -> Bool := λ _caller _callee _analyses => true)
    (takenSites : Std.HashSet Nat := {})
    (vt : TypeSpec.TypeScopes) (s: Statement)
  : CoreTransformM (Option (List Statement)) :=
    open Lambda in do
    match s with
      | .cmd (.call procName tyArgs callArgs md) =>
        let lhs := CallArg.getLhs callArgs
        incrementStat s!"{Stats.visitedCalls}"

        let st ← get
        if ¬ doInline st.currentProcedureName procName st.cachedAnalyses then return .none else
        incrementStat s!"{Stats.inlinedCalls}"

        let some p := (← get).currentProgram
          | throw (Strata.Message.fromString "currentProgram not set")
        let some currProcName := (← get).currentProcedureName
          | throw (Strata.Message.fromString "currentProcedure not set")
        let some proc := Program.Procedure.find? p procName
          | throw (wellFormedCallsBreach "Procedure inlining" md
              (undeclaredProcedureMessage procName))
        if let some msg := callArgsError? procName proc callArgs then
          throw (wellFormedCallsBreach "Procedure inlining" md msg)

        let n ← inlineSiteNumber takenSites
        let pfx := inlinePrefix n
        let freshen (name : String) : Expression.Ident := ⟨s!"{pfx}_{name}", ()⟩

        -- Instantiate the callee at this call's type instance. Keep only the
        -- signature (inputs/outputs), not a full `Procedure.Header`.
        let tySubst ←
          callTypeSubstOrBreach "Procedure inlining" md inlineTyPrefix taken vt proc callArgs tyArgs
        let inputs : @Lambda.LMonoTySignature Unit :=
          proc.header.inputs.map (fun (id, ty) => (id, Lambda.LMonoTy.subst tySubst ty))
        let outputs : @Lambda.LMonoTySignature Unit :=
          proc.header.outputs.map (fun (id, ty) => (id, Lambda.LMonoTy.subst tySubst ty))
        let args := typedInputExprs inputs callArgs

        -- `Block.setCallSiteMetadata` below gives the contract's asserts and assumes the
        -- call-site metadata.
        let inouts := proc.header.outputs.keys.filter proc.header.inputs.keys.contains
        let bodyStmts : List Statement ← if proc.body.isOpaque then
            pure ((proc.contractStmts inouts md).map (Core.Statement.Statement.subst tySubst))
          else match proc.body with
          | .structured ss _ => pure (ss.map (Core.Statement.Statement.subst tySubst))
          | .cfg .. | .abstract => throw (Strata.Message.fromString
              "cannot inline procedure with CFG body into structured code")

        let inoutParams : List (Expression.Ident × Expression.Ident × Expression.Ty) :=
          (LMonoTySignature.toTrivialLTy (getInoutParams inputs outputs)).map
            (fun (orig, ty) => (orig, freshen orig.name, ty))
        let (oldInoutInits, oldSubst) := snapshotOldInout pfx inoutParams md

        let renameIds : List Expression.Ident :=
          bodyStmts.flatMap (fun s => s.definedVars false)
          ++ inputs.unzip.fst ++ outputs.unzip.fst
        let var_map : HMap Expression.Ident Expression.Ident :=
          renameIds.foldl (fun m id => m.insert id (freshen id.name)) {}
        let var_map := oldSubst.foldl (fun m (oldId, snapId) => m.insert oldId snapId) var_map
        let label_map : HMap String String :=
          (bodyStmts.flatMap (fun s => Statement.labelsOfBlocksAndAssertAssumes s)).foldl
            (fun m l => m.insert l s!"{pfx}_{l}") {}

        let (renamedInputs, renamedOutputs, procBodyStmts) :=
          renameAllLocalNames inputs outputs bodyStmts var_map label_map

        let sigOutputs := LMonoTySignature.toTrivialLTy renamedOutputs
        let sigInputs := LMonoTySignature.toTrivialLTy renamedInputs

        --   call x1,x2, .. = f(v1,v2,...)
        --   where 'procedure f(in1,in2,..) outputs(out1,out2,..)'
        -- Insert
        --   init in1 : ty := v1     --- inputInit
        --   init in2 : ty := v2
        --   init s1 : ty := j1  --- oldInoutInit (fresh pre-state snapshot,
        --   init s2 : ty := j2      one per inout param j1,j2,..)
        --   init out1 : ty := nondet --- outputInit
        --   init out2 : ty := nondet
        --   ... (f body, with `old jK` rewritten to sK)
        --   set x1 := out1    --- outputSetStmts
        --   set x2 := out2
        -- `init outN` is not necessary because calls are only allowed to use
        -- already declared variables (per Core.typeCheck)

        let inputInits := createInits (sigInputs.zip args) md
        -- Output-only parameters get a nondet init (already unconstrained, so no
        -- havoc); inout parameters are excluded to avoid a double init.
        let inputNames := sigInputs.unzip.fst.map (·.name)
        let sigOutputOnly := sigOutputs.filter fun (id, _) => !inputNames.contains id.name
        let outputInits := sigOutputOnly.map (fun (id, ty) => Statement.init id ty .nondet md)

        let outputSetStmts :=
          (lhs.zip (createTypedFvars sigOutputs)).map
            (fun (lhs_var, out_var) => Statement.set lhs_var out_var md)

        let stmts:List (Imperative.Stmt Core.Expression Core.Command)
          := inputInits ++ oldInoutInits ++ outputInits
             ++ Block.setCallSiteMetadata procBodyStmts md
             ++ outputSetStmts

        -- Update CallGraph if available
        let σ ← get
        match σ.cachedAnalyses.callGraph with
        | .none => modify id -- do nothing
        | .some callGraph =>
          let callGraph' ← updateCallGraph callGraph currProcName procName
          set ({ σ with
            cachedAnalyses := {
              callGraph := .some callGraph'
            }
          }:CoreTransformState)

        -- Prefix the wrapper block label with the same unique `$__inline<N>` so
        -- that inlining the same callee at several sites yields distinct block
        -- labels rather than duplicates.
        return .some [.block s!"{pfx}_{procName}$inlined" stmts md]

      | _ => return .none

/-- The commands of `s` when it is a command, or a block of commands, so that it can stand
    in a block of a control-flow graph; `none` for any statement with control flow. -/
private partial def statementCmds : Statement → Option (List Command)
  | .cmd c => some [c]
  | .block _ ss _ => (ss.mapM statementCmds).map List.flatten
  | _ => none

private abbrev CfgBlock := Imperative.DetBlock String Command Expression

/-- A command as the declaration to hoist to the entry of a graph and the commands that take its
    place: an `init` becomes a nondeterministic `init` at the entry and an assignment where it
    was, since a block of a loop may not declare a local. -/
private def hoistInitCmd : Command → List Command × List Command
  | .cmd (.init x ty e md) => ([.cmd (.init x ty .nondet md)], [.cmd (.set x e md)])
  | c => ([], [c])

/-- What `inlineCfgCalls` has built so far: the blocks, the declarations hoisted to the entry,
    and whether a call was inlined. -/
private structure CfgInlineAcc where
  done : Array (String × CfgBlock) := #[]
  hoisted : Array Command := #[]
  changed : Bool := false

/-- The commands, in order, of the block `label`, with its transfer `transfer` and metadata `md`,
    after each call that `doInline` selects is inlined: the contract of an opaque callee, as
    commands, and the blocks of a callee with a CFG body, spliced between the commands before the
    call and a new block that holds those after it. A callee's `finish` becomes a jump to that
    block, and every variable and label of the copy is renamed apart (`inlineCallCmd`). The
    declarations of the copy and of the callee's parameters are hoisted (`hoistInitCmd`). A call
    in the blocks of the copy is inlined by the next iteration of the phase. -/
private partial def inlineCfgCalls (taken : Std.HashSet String)
    (doInline : Option String → String → Transform.CachedAnalyses → Bool)
    (takenSites : Std.HashSet Nat) (vt : TypeSpec.TypeScopes)
    (acc : CfgInlineAcc) (label : String) (md : Imperative.MetaData Expression)
    (transfer : Imperative.TransferCmd String Expression) (pre : Array Command)
    : List Command → CoreTransformM CfgInlineAcc
  | [] =>
    pure { acc with done := acc.done.push (label, { cmds := pre.toList, transfer, md }) }
  | c :: rest => open Lambda in do
    let keep : CoreTransformM CfgInlineAcc :=
      inlineCfgCalls taken doInline takenSites vt acc label md transfer (pre.push c) rest
    match c with
    | .call procName tyArgs callArgs callMd =>
      let st ← get
      if ¬ doInline st.currentProcedureName procName st.cachedAnalyses then keep else
      let some p := st.currentProgram
        | throw (Strata.Message.fromString "currentProgram not set")
      let some proc := Program.Procedure.find? p procName
        | throw (wellFormedCallsBreach "Procedure inlining" callMd
            (undeclaredProcedureMessage procName))
      match proc.body.isOpaque, proc.body with
      | false, .cfg cg _ =>
        if let some msg := callArgsError? procName proc callArgs then
          throw (wellFormedCallsBreach "Procedure inlining" callMd msg)
        incrementStat s!"{Stats.visitedCalls}"
        incrementStat s!"{Stats.inlinedCalls}"
        let some currProcName := st.currentProcedureName
          | throw (Strata.Message.fromString "currentProcedure not set")
        let n ← inlineSiteNumber takenSites
        let pfx := inlinePrefix n
        let freshen (name : String) : Expression.Ident := ⟨s!"{pfx}_{name}", ()⟩
        let tySubst ←
          callTypeSubstOrBreach "Procedure inlining" callMd inlineTyPrefix
            taken vt proc callArgs tyArgs
        let inputs : @Lambda.LMonoTySignature Unit :=
          proc.header.inputs.map (fun (id, ty) => (id, Lambda.LMonoTy.subst tySubst ty))
        let outputs : @Lambda.LMonoTySignature Unit :=
          proc.header.outputs.map (fun (id, ty) => (id, Lambda.LMonoTy.subst tySubst ty))
        let args := typedInputExprs inputs callArgs
        let lhs := CallArg.getLhs callArgs
        let cblocks := cg.blocks.map (fun (l, b) => (l, Core.Statement.BasicBlock.subst tySubst b))
        let stmtsOf (b : CfgBlock) : List Statement :=
          b.cmds.map (fun c => (.cmd c : Statement)) ++ (match b.transfer with
            | .condGoto cond _ _ m => [Statement.assume "$cond" cond m]
            | .nondetGoto .. | .finish _ => [])
        let allStmts := cblocks.flatMap (fun (_, b) => stmtsOf b)
        let inoutParams : List (Expression.Ident × Expression.Ident × Expression.Ty) :=
          (LMonoTySignature.toTrivialLTy (getInoutParams inputs outputs)).map
            (fun (orig, ty) => (orig, freshen orig.name, ty))
        let (oldInoutInits, oldSubst) := snapshotOldInout pfx inoutParams callMd
        let renameIds : List Expression.Ident :=
          cblocks.flatMap (fun (_, b) => b.cmds.flatMap Command.definedVars)
          ++ inputs.unzip.fst ++ outputs.unzip.fst
        let var_map : HMap Expression.Ident Expression.Ident :=
          renameIds.foldl (fun m id => m.insert id (freshen id.name)) {}
        let var_map := oldSubst.foldl (fun m (oldId, snapId) => m.insert oldId snapId) var_map
        let label_map : HMap String String :=
          (cblocks.map (·.1) ++ allStmts.flatMap Statement.labelsOfBlocksAndAssertAssumes).foldl
            (fun m l => m.insert l s!"{pfx}_{l}") {}
        let lbl (l : String) : String := (label_map.find? l).getD l
        let renameId (id : Expression.Ident) : Expression.Ident := (var_map.find? id).getD id
        let (renamedInputs, renamedOutputs, _) :=
          renameAllLocalNames inputs outputs [] var_map label_map
        let sigOutputs := LMonoTySignature.toTrivialLTy renamedOutputs
        let sigInputs := LMonoTySignature.toTrivialLTy renamedInputs
        let k := Strata.Name.freshName (Std.HashSet.ofList (cblocks.map fun (l, _) => lbl l)) s!"{pfx}_$return"
        let copied : List (String × CfgBlock) := cblocks.map fun (l, b) =>
          let (_, _, rs) := renameAllLocalNames [] [] (stmtsOf b) var_map label_map
          let rs := rs.map (fun s => Statement.setCallSiteMetadata s callMd)
          let cmds := (rs.take b.cmds.length).filterMap fun s => match s with
            | .cmd c' => some c'
            | _ => none
          let transfer : Imperative.TransferCmd String Expression := match b.transfer with
            | .condGoto cond lt lf m =>
              let cond' := match rs.drop b.cmds.length with
                | [.cmd (.cmd (.assume _ e _))] => e
                | _ => cond.mapFvarNames renameId
              .condGoto cond' (lbl lt) (lbl lf) m
            | .nondetGoto lt lf m => .nondetGoto (lbl lt) (lbl lf) m
            | .finish m => Imperative.TransferCmd.jump k m
          (lbl l, { cmds, transfer, md := b.md.mapExprs (·.mapFvarNames renameId) })
        let inputInits := createInits (sigInputs.zip args) callMd
        let inputNames := sigInputs.unzip.fst.map (·.name)
        let sigOutputOnly := sigOutputs.filter fun (id, _) => !inputNames.contains id.name
        let outputInits := sigOutputOnly.map (fun (id, ty) => Statement.init id ty .nondet callMd)
        let outputSets := (lhs.zip (createTypedFvars sigOutputs)).map
          (fun (lhsVar, outVar) => Statement.set lhsVar outVar callMd)
        let toCmds (ss : List Statement) : List Command :=
          ((ss.mapM statementCmds).map List.flatten).getD []
        let setupParts := (toCmds (inputInits ++ oldInoutInits ++ outputInits)).map hoistInitCmd
        let calleeParts := copied.flatMap fun (_, b) => b.cmds.map hoistInitCmd
        let copied := copied.map fun (l, b) =>
          (l, { b with cmds := b.cmds.flatMap fun c' => (hoistInitCmd c').2 })
        let entry := (copied.find? (·.1 == lbl cg.entry)).map (·.1) |>.getD (lbl cg.entry)
        let σ ← get
        match σ.cachedAnalyses.callGraph with
        | .none => pure ()
        | .some callGraph =>
          let callGraph' ← updateCallGraph callGraph currProcName procName
          set ({ σ with cachedAnalyses := { callGraph := .some callGraph' } } : CoreTransformState)
        let first : String × CfgBlock :=
          (label, { cmds := (pre.toList ++ setupParts.flatMap (·.2)), md,
                    transfer := Imperative.TransferCmd.jump entry callMd })
        let acc := { acc with
          done := (acc.done.push first) ++ copied.toArray
          hoisted := acc.hoisted ++ ((setupParts ++ calleeParts).flatMap (·.1)).toArray
          changed := true }
        inlineCfgCalls taken doInline takenSites vt acc k .empty transfer
          (toCmds outputSets).toArray rest
      | _, _ =>
        match ← inlineCallCmd taken doInline takenSites vt (.cmd c) with
        | none => keep
        | some ss => match (ss.mapM statementCmds).map List.flatten with
          | some cs =>
            let parts := cs.map hoistInitCmd
            inlineCfgCalls taken doInline takenSites vt
              { acc with changed := true,
                         hoisted := acc.hoisted ++ (parts.flatMap (·.1)).toArray }
              label md transfer (pre ++ (parts.flatMap (·.2)).toArray) rest
          | none => throw (Strata.Message.fromString
              "cannot inline a call with control flow into a CFG body")
    | _ => keep

/-- Inline into the graph `g` of `proc` the calls that `doInline` selects (`inlineCfgCalls`),
    block by block. The declarations the inlined copies hoist go at the start of the entry
    (`Transform.declareAtEntry`), in a new entry block when the graph's own entry is a loop
    header. -/
private def inlineCfgBody (taken : Std.HashSet String)
    (doInline : Option String → String → Transform.CachedAnalyses → Bool)
    (takenSites : Std.HashSet Nat) (proc : Procedure) (g : DetCFG)
    : CoreTransformM (Bool × DetCFG) := do
  let vt := (TypeSpec.procBodyScopes [] proc).addCFGInits g
  let mut acc : CfgInlineAcc := {}
  for (l, b) in g.blocks do
    acc ← inlineCfgCalls taken doInline takenSites vt acc l b.md b.transfer #[] b.cmds
  if !acc.changed then return (false, g)
  return (true, Transform.declareAtEntry { g with blocks := acc.done.toList } acc.hoisted.toList
    "$inline_entry")

end ProcedureInlining

/-- A `doInline` predicate that refuses to inline procedures involved in
    recursion (i.e., part of a cycle in the call graph).  Falls back to
    `true` when no call graph is available. -/
def doInlineNonRecursive (callee : String) (analyses : Transform.CachedAnalyses) : Bool :=
  match analyses.callGraph with
  | none => true
  | some cg => !cg.isRecursive callee

/--
Options to control the behavior of inlining procedure calls in a Core program.
-/
structure InlineTransformOptions where
  -- 'doInline caller callee cachedAnalysis' returns true if the call command
  -- from caller to callee should be inlined. The caller can be none if the
  -- command is an orphaned one (rare, but can happen if inlineCallCmd is run
  -- directly on Command).
  doInline : Option String → String → Transform.CachedAnalyses → Bool :=
      fun _ callee analyses => doInlineNonRecursive callee analyses
  maxIters : Option Nat := none

/-- **The callee assertion an inlined copy comes from**: each inlining renames a callee's
    assertion `l` to `$__inline<N>_l` (`inlinePrefix`) and moves its source range behind the
    call site's (`setCallSiteFileRange`); this undoes both, once per inlining the label shows.
    The result names an assertion of the input only when it is one exactly, so a copy whose
    metadata does not come back is reported on a line of its own. The marks inlining writes on
    its copies (`generatedMark`) are erased first. -/
def inlinedOrigin (a : Imperative.AssertId Expression) : Imperative.AssertId Expression :=
  go a.label.length ⟨a.label, a.md.eraseGeneratedBy ProcedureInlining.generatedMark⟩
where
  go : Nat → Imperative.AssertId Expression → Imperative.AssertId Expression
  | 0, a => a
  | fuel + 1, a =>
    match a.label.dropPrefix? ProcedureInlining.inlineNamesPrefix with
    | none => a
    | some rest =>
      let rest := rest.toString
      let digits := (rest.takeWhile Char.isDigit).toString
      match (rest.drop digits.length).toString.dropPrefix? "_" with
      | some l =>
        if digits.isEmpty then a
        else go fuel ⟨l.toString, a.md.unsetCallSiteFileRange⟩
      | none => a

/-- Procedure-inlining pipeline phase: the transform inlines procedure bodies
    at call sites. Inlining is semantics-preserving, so models are always
    sound (model-preserving).
    - `maxIters = none`: repeat until a fixed point (no changes).
    - `maxIters = some n`: run up to `n` iterations, stopping early if no change. -/
def procedureInliningPipelinePhase
    (opts : InlineTransformOptions := {})
    : PipelinePhase :=
  open Transform in
  -- In a CFG body a call is inlined as the commands of an opaque callee's contract, or as a copy
  -- of the blocks of a callee with a CFG body (`inlineCfgBody`); a callee with a structured body
  -- cannot be, and is reported. Which calls are inlined is up to
  -- `doInline`, so the phase cannot claim `noCalls`, and the callee's `init`s
  -- are why it cannot claim `staticSingleAssignment` either. It requires
  -- `wellFormedCalls` because it pairs each argument with the callee's parameter at
  -- its position, and preserves it because the calls it copies in were well-formed
  -- in the callee and its renaming is one-to-one. It preserves `exitsCovered` because
  -- it wraps the callee body in a fresh block and renames block labels and exit
  -- targets with the same map.
  let base := modelPreservingPipelinePhase "inlineProcedures" (maintainsIdentPrefixes := true)
    (requires := factSet![.wellFormedCalls, .typeAnnotated])
    -- `noAssertOnlyCheckAssume` is declared, like every fact of this phase, and not proved
    -- anywhere: it copies a callee's body, which has no `assert` when the program has none, and
    -- checks an opaque callee's preconditions with `check` (`Procedure.preconditionAsserts`).
    (preserves := factSet![.wellFormedCalls, .noCFGBodies, .noCalls, .noLoops, .noLoopInvariants,
                         .noLoopMeasures, .noPrecondsFromFuncs, .noNondetGuards,
                         .noProcedureContracts,
                         .noPolymorphicProcedures, .noPolymorphicLemmas,
                         .noPolymorphicFunctions, .typeAnnotated, .exitsCovered,
                         .closedFunctionBodies,
                         .typesWellKinded, .typesWellKindedAtDeclared,
                         .triggerOpsInTriggers, .noAssertOnlyCheckAssume])
    -- The opaque types avoid the program's names with `inlineTyPrefix`, type parameters and type
    -- variables included, and the variables
    -- and labels the program's names with `inlineNamesPrefix`; neither needs the program's names
    -- collected when the program records no name with that prefix. Otherwise an inlining site
    -- skips the numbers whose names a `$__inline…` name of the program starts with
    -- (`inlineSiteNumber`). Each prefix is recorded only when the run generated a name with it:
    -- the types when the output declares one (`declareGeneratedTypes` declares them at the top
    -- level), the variables and labels when it inlined a call. So inlining again finds
    -- `inlineNamesPrefix` recorded, and avoids the names the first run generated.
    fun prog =>
      withClaimedPrefixes "inlineProcedures" [ProcedureInlining.inlineNamesPrefix] prog
        (fun namesFree =>
          let takenSites := if namesFree then {}
            else ProcedureInlining.takenSiteNumbers prog.internalNames
          withClaimedPrefixes "inlineProcedures" [ProcedureInlining.inlineTyPrefix] prog
            (fun free =>
              let taken := prog.takenWithPrefix (!free) ProcedureInlining.inlineTyPrefix
              declareGeneratedTypes ProcedureInlining.inlineTyPrefix taken
                (runProgramUntilTyped
                  (ProcedureInlining.inlineCallCmd taken (doInline := opts.doInline)
                    (takenSites := takenSites))
                  prog opts.maxIters
                  (cfgBody := some (ProcedureInlining.inlineCfgBody taken opts.doInline takenSites))))
            (recorded := fun _ out =>
              if declaresWithPrefix out ProcedureInlining.inlineTyPrefix then
                [ProcedureInlining.inlineTyPrefix] else []))
        (recorded := fun changed _ =>
          if changed then [ProcedureInlining.inlineNamesPrefix] else [])
  let origin (a : Imperative.AssertId Expression) : AssertOrigin :=
    if a.md.isGeneratedBy ProcedureInlining.generatedMark then .of (inlinedOrigin a) else .same
  { base with phase := { base.phase with origin := some origin } }

end Core

end -- public section
