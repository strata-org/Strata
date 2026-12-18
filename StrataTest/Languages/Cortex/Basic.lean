/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Cortex

meta section

namespace Cortex.Test

open Imperative

def exnTy : Lambda.LTy := .forAll [] (.tcons "Exn" [])

def composites : List CompositeDecl :=
  [ { name := "Exn", extending := [], fields := [] },
    { name := "IOExn", extending := ["Exn"],
      fields := [{ name := "code", ty := .forAll [] .int }] },
    { name := "Other", extending := [], fields := [] } ]

def e : LocExpr := .read Core.coreLoc (.var "e") none

def body : Body :=
  { cfg :=
      { entry := "try",
        blocks :=
          [ ("try",
              { cmds := [.new "e" "IOExn" [] .empty, .throw e .empty],
                transfer := .jump "done" }),
            ("handler",
              { cmds := [.readField "c" e ⟨"IOExn", "code"⟩ .empty],
                transfer := .jump "done" }),
            ("done", { cmds := [], transfer := .finish .empty }) ] },
    handlers :=
      [ { covered := ["try"], catchType := some "Exn", binder := "e",
          target := "handler", md := .empty } ] }

def prog : UnorderedProgram :=
  { composites,
    procedures := [{ name := "main", inputs := [], outputs := [], throws := none, body := some body }] }

#guard prog.isSubtype "IOExn" "Exn"
#guard !prog.isSubtype "Exn" "IOExn"
#guard !prog.isSubtype "Other" "Exn"
#guard (body.handlerFor? prog "try" (.tcons "IOExn" [])).map (·.target) == some "handler"
#guard (body.handlerFor? prog "try" (.tcons "Other" [])).isNone
#guard (body.handlerFor? prog "handler" (.tcons "IOExn" [])).isNone
#guard (body.handlerFor? prog "try" (arrayTy (.tcons "IOExn" []))).isNone
#guard (prog.findField? ⟨"IOExn", "code"⟩).map (·.name) == some "code"
#guard (prog.findField? ⟨"IOExn", "nope"⟩).isNone
#guard (prog.findField? ⟨"Other", "code"⟩).isNone
#guard prog.checkHandlers matches .ok ()

def badBody : Body :=
  { body with handlers := [{ covered := ["nope"], catchType := none, binder := "e",
                             target := "handler", md := .empty }] }

#guard ({ prog with procedures := [{ name := "main", inputs := [], outputs := [],
                                     throws := none, body := some badBody }] } : UnorderedProgram).checkHandlers
  matches .error "exception handler covers unknown block 'nope'"

def cid (n : String) : Core.Expression.Ident := ⟨n, ()⟩

def interpBody : Body :=
  { cfg :=
      { entry := "start",
        blocks :=
          [ ("start",
              { cmds := [.cmd (.init (cid "e") (.forAll [] (.tcons "IOExn" [])) .nondet .empty),
                         .cmd (.init (cid "c") (.forAll [] .int) .nondet .empty)],
                transfer := .jump "try" }),
            ("try",
              { cmds := [.new (cid "e") "IOExn" [] .empty,
                         .writeField e ⟨"IOExn", "code"⟩ (.const Core.valueLoc (.intConst 7)) .empty,
                         .throw e .empty],
                transfer := .jump "done" }),
            ("handler",
              { cmds := [.readField (cid "c") e ⟨"IOExn", "code"⟩ .empty],
                transfer := .jump "done" }),
            ("done", { cmds := [], transfer := .finish .empty }) ] },
    handlers :=
      [ { covered := ["try"], catchType := some "Exn", binder := cid "e",
          target := "handler", md := .empty } ] }

def interpProgram : UnorderedProgram :=
  { composites, procedures :=
      [{ name := "main", inputs := [], outputs := [], throws := none, body := some interpBody }] }

def interpResult : Option LocExpr :=
  match interpProgram.procedures with
  | p :: _ =>
    match Interp.runEntry interpProgram 100 p with
    | .ok { final := .terminal ρ, .. } => ρ.store.get (cid "c")
    | _ => none
  | [] => none

#guard interpResult matches some (.const _ (.intConst 7))

def refTy (n : String) : Lambda.LTy := .forAll [] (.tcons n [])
def intTy : Lambda.LTy := .forAll [] .int
def intC (i : Int) : LocExpr := .const Core.valueLoc (.intConst i)
def fv (n : String) : LocExpr := .read Core.coreLoc (.var (cid n)) none

def getBody (v : Int) : Body :=
  { cfg := { entry := "b", blocks := [("b", { cmds := [.cmd (.set (.var (cid "r")) (.det (intC v)) .empty)],
                                                transfer := .finish .empty })] },
    handlers := [] }

def getProc (owner : String) (v : Int) : Procedure :=
  { name := s!"{owner}$get", inputs := [(cid "this", refTy "Base")], outputs := [(cid "r", intTy)],
    throws := none, body := some (getBody v) }

def vcallBody (ty : String) : Body :=
  { cfg :=
      { entry := "start",
        blocks :=
          [ ("start",
              { cmds := [.cmd (.init (cid "o") (refTy ty) .nondet .empty),
                         .cmd (.init (cid "r") intTy .nondet .empty),
                         .new (cid "o") ty [] .empty,
                         .virtualCall [cid "r"] "Base" "get" [fv "o"] .empty],
                transfer := .finish .empty }) ] },
    handlers := [] }

def vcallProgram (ty : String) : UnorderedProgram :=
  { composites := [ { name := "Base", extending := [], fields := [] },
                    { name := "Sub", extending := ["Base"], fields := [] } ],
    procedures :=
      [ { name := "main", inputs := [], outputs := [], throws := none, body := some (vcallBody ty) },
        getProc "Base" 1, getProc "Sub" 2 ] }

def runMain (m : UnorderedProgram) : Option LocExpr :=
  match m.procedures with
  | p :: _ =>
    match Interp.runEntry m 100 p with
    | .ok { final := .terminal ρ, .. } => ρ.store.get (cid "r")
    | _ => none
  | [] => none

#guard (vcallProgram "Sub").overriders "Base" "get" == ["Sub"]
#guard (vcallProgram "Sub").dispatch "Base" "get" (.tcons "Sub" []) == "Sub$get"
#guard (vcallProgram "Sub").dispatch "Base" "get" (.tcons "Base" []) == "Base$get"
#guard runMain (vcallProgram "Sub") == some (intC 2)
#guard runMain (vcallProgram "Base") == some (intC 1)

def lowered (ty : String) : Option UnorderedProgram :=
  match LowerDispatch.run (vcallProgram ty) with
  | .ok m => some m
  | .error _ => none

def loweredCalls (m : UnorderedProgram) : List IRCmd :=
  m.procedures.flatMap fun p => match p.body with
    | some b => b.cfg.blocks.flatMap fun (_, blk) => blk.cmds.filter fun
      | .call .. | .virtualCall .. => true
      | _ => false
    | none => []

#guard (lowered "Sub").any fun m => !m.hasVirtualCall
#guard (lowered "Sub").any fun m =>
  let qs := (loweredCalls m).map fun
    | .call _ q _ _ => q
    | _ => ""
  qs.length == 2 && qs.contains "Sub$get" && qs.contains "Base$get"
#guard ((lowered "Sub").bind runMain) == some (intC 2)
#guard ((lowered "Base").bind runMain) == some (intC 1)

def diamonds (n : Nat) : UnorderedProgram :=
  { composites := { name := "C0", extending := [], fields := [] } ::
      (List.range n).flatMap fun i =>
        [ { name := s!"A{i+1}", extending := [s!"C{i}"], fields := [] },
          { name := s!"B{i+1}", extending := [s!"C{i}"], fields := [] },
          { name := s!"C{i+1}", extending := [s!"A{i+1}", s!"B{i+1}"], fields := [] } ],
    procedures := [] }

#guard (diamonds 1).ancestors "C1" == ["A1", "B1", "C0"]
#guard (diamonds 40).isSubtype "C40" "C0"
#guard !(diamonds 40).isSubtype "C40" "Other"
#guard ((diamonds 40).ancestors "C40").length == 120

def posDecl : ConstrainedDecl :=
  { name := "pos", base := intTy, binder := cid "$x",
    constraint := .app Core.coreLoc (.app Core.coreLoc (.op Core.coreLoc ⟨"Int.Gt", ()⟩ none) (fv "$x")) (intC 0) }

def castProgram (v : Int) (mode : CastMode) : UnorderedProgram :=
  { composites := [], constrained := [posDecl], procedures :=
      [{ name := "main", inputs := [], outputs := [], throws := none, body := some
          { cfg := { entry := "b", blocks := [("b",
              { cmds := [.cmd (.init (cid "x") intTy .nondet .empty),
                         .cast (cid "x") "pos" (intC v) mode .empty],
                transfer := .finish .empty })] },
            handlers := [] } }] }

def castRun (v : Int) (mode : CastMode) : Option (Option LocExpr × Interp.Trace) :=
  match (castProgram v mode).procedures with
  | p :: _ =>
    match Interp.runEntry (castProgram v mode) 100 p with
    | .ok { final := .terminal ρ, trace := t, .. } => some (ρ.store.get (cid "x"), t)
    | _ => none
  | [] => none

def castFailures (v : Int) (mode : CastMode) : Option Nat :=
  (castRun v mode).map fun (_, t) => (Interp.failures t).length

def castEvents (v : Int) (mode : CastMode) : Option (List String) :=
  (castRun v mode).map fun (_, t) => t.map fun
    | .assert a => s!"assert {a.label}"
    | .check a => s!"check {a.label}"
    | .assume a => s!"assume {a.label}"
    | .cover a => s!"cover {a.label}"

#guard ((castRun 5 .check).map (·.1)) == some (some (intC 5))
#guard castFailures 5 .check == some 0
#guard castFailures 0 .check == some 1
#guard castEvents 0 .check == some ["check constraint_pos_0"]
#guard castFailures 0 .assume == some 0
#guard castEvents 0 .assume == some ["assume constraint_pos_0"]

/-! A read of a field of a constrained type nested in an expression is assumed to hold a value
of that type when its receiver is allocated (`LowerCTE.readAssumes`); the read a cast assigns
is not, as the cast assumes it. -/

def heapRead (o : LocExpr) (f : String) : LocExpr :=
  mkApp (.op Core.coreLoc ⟨"Heap.read", ()⟩ none) [fv "$heap", o, .op Core.coreLoc ⟨f, ()⟩ none]

def readCtx : LowerCTE.Ctx :=
  { cs := [posDecl], vars := ∅, procs := ∅, fields := (∅ : Std.HashMap _ _).insert "C.f" "pos" }

def readAssumed (c : IRCmd) : List String :=
  (LowerCTE.readAssumes readCtx c).map fun
    | .cmd (.assume l e _) => s!"{l}: {Std.format e}"
    | _ => "?"

/--
info: ["constraint_pos: !(|Heap.allocated|($heap, |Heap.read|($heap, x, C.f))) || int.gt(|Heap.read|($heap, |Heap.read|($heap, x, C.f), C.f), 0)",
  "constraint_pos: !(|Heap.allocated|($heap, x)) || int.gt(|Heap.read|($heap, x, C.f), 0)"]
-/
#guard_msgs in
#eval readAssumed (.cmd (.check "a" (heapRead (heapRead (fv "x") "C.f") "C.f") .empty))

/--
info: ["constraint_pos: !(|Heap.allocated|($heap, x)) || int.gt(|Heap.read|($heap, x, C.f), 0)"]
-/
#guard_msgs in
#eval readAssumed (.cast (cid "y") "pos" (heapRead (heapRead (fv "x") "C.f") "C.f") .assume .empty)

end Cortex.Test

end
