/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataCortex.Implementation.Pipeline
meta import StrataCortex.Implementation.Interpret
meta import StrataCortex.Tests.Util.TestCortex

/-!
# Unspecified values

Runs of `opaque` commands on the Cortex interpreter: an unspecified value may be copied, stored and passed; `==`
between two values of one tag is decided when their keys are equal; a check the value would decide is not decided;
another use that the value would decide stops the run, or is an interpreter error where Core's interpreter evaluates
it. Then every route to Core, and the programs that `checkOpaque` refuses.
-/

open Strata Cortex.Wire
open Cortex.TestCortex

namespace Cortex.OpaqueTest

meta def bv (n : Int) : Wire.Expr := .bv 32 n

/-- `x`, an unspecified value of tag `tag` whose one key is `k`, at `at_ n`. -/
meta def hash (x tag : String) (k : Int) (n : Nat) : List Cmd :=
  [.init x bv32 none (at_ n), .opaque x bv32 tag [{ value := bv k, ty := bv32 }] (at_ n)]

meta def program : Wire.Program :=
  { composites := [{ name := "Box", extending := [], fields := [{ name := "h", ty := bv32 }] }],
    constrained := [],
    globals := [{ name := "G", ty := bv32, init := none, source := at_ 0 }],
    procedures := [
      { name := "id", inputs := [{ name := "x", ty := bv32 }], outputs := [{ name := "r", ty := bv32 }],
        throws := none, requires := [], entry := false, source := at_ 1,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.set "r" (some (.var "x")) (at_ 2)] (.finish (at_ 3))] } },
      -- Equal keys: the same value.
      entry "equalKeys" 10 (hash "a" "T" 5 11 ++ hash "b" "T" 5 12 ++ [
        .assert "same" (.eq (.var "a") (.var "b")) none (at_ 13)]),
      -- Stored in a field and an array element, returned by a call, and copied.
      entry "passedOn" 20 (hash "a" "T" 5 21 ++ [
        .init "box" (.named "Box") none (at_ 22), .new "box" "Box" (at_ 22),
        .writeField (.var "box") "Box" "h" (.var "a") (at_ 23),
        .init "c" bv32 none (at_ 24), .readField "c" (.var "box") "Box" "h" (at_ 24),
        .init "arr" (.array bv32) none (at_ 25), .newArray "arr" bv32 (.int 1) (at_ 25),
        .writeElem (.var "arr") (.int 0) (.var "c") bv32 (at_ 26),
        .init "d" bv32 none (at_ 27), .readElem "d" (.var "arr") (.int 0) bv32 (at_ 27),
        .init "e" bv32 none (at_ 28), .call ["e"] "id" [.var "d"] (at_ 28)] ++ hash "b" "T" 5 29 ++ [
        .set "a" (some (.var "b")) (at_ 29),
        .assert "same" (.eq (.var "e") (.var "a")) none (at_ 29)]),
      -- A check it would decide is undecided, and the run goes on, as past a check that fails.
      entry "differentKeys" 30 (hash "a" "T" 5 31 ++ hash "b" "T" 6 32 ++ [
        .assert "same" (.eq (.var "a") (.var "b")) none (at_ 33),
        .assert "after" (.bool false) none (at_ 34)]),
      entry "differentTags" 40 (hash "a" "T" 5 41 ++ hash "b" "U" 5 42 ++ [
        .assert "same" (.eq (.var "a") (.var "b")) none (at_ 43)]),
      -- A comparison with a literal is not decided; the comparison of equal keys beside it is.
      entry "concrete" 50 (hash "a" "T" 5 51 ++ hash "b" "T" 5 51 ++ [
        .assert "five" (.op "Bool.And" [.eq (.var "a") (.var "b"), .op "Bool.Not" [.eq (.var "a") (bv 5)]]) none
          (at_ 52)]),
      -- Arithmetic stops the run, here after a check it left undecided: the entry is one stop.
      entry "arithmetic" 60 (hash "a" "T" 5 61 ++ hash "b" "T" 6 62 ++ [
        .assert "same" (.eq (.var "a") (.var "b")) none (at_ 63),
        .init "c" bv32 (some (.op "Bv32.Add" [.var "a", bv 1])) (at_ 64),
        .assert "six" (.eq (.var "c") (bv 6)) none (at_ 65)]),
      -- So does a division by it, and a check over one is not decided.
      entry "divisor" 350 (hash "a" "T" 5 351 ++ [
        .assert "quotient" (.eq (.op "Bv32.SDiv" [bv 10, .var "a"]) (bv 2)) none (at_ 352),
        .init "q" bv32 (some (.op "Bv32.SDiv" [bv 10, .var "a"])) (at_ 353),
        .assert "two" (.eq (.var "q") (bv 2)) none (at_ 354)]),
      { name := "branch", inputs := [], outputs := [], throws := none, requires := [], entry := true,
        source := at_ 70,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" (hash "a" "T" 5 71) (.condGoto (.op "Bv32.SLt" [.var "a", bv 0]) "b1" "b1" (at_ 72)),
          blk "b1" [] (.finish (at_ 73))] } },
      entry "index" 80 (hash "a" "T" 5 81 ++ [
        .init "arr" (.array bv32) none (at_ 82), .newArray "arr" bv32 (.int 1) (at_ 82),
        .init "d" bv32 none (at_ 83), .readElem "d" (.var "arr") (.op "Bv32.ToInt" [.var "a"]) bv32 (at_ 83)]),
      -- So does its use as it is where a step needs a literal, as an array's length.
      entry "length" 370 [.init "n" .int none (at_ 371), .opaque "n" .int "L" [] (at_ 371),
        .init "arr" (.array bv32) none (at_ 372), .newArray "arr" bv32 (.var "n") (at_ 372)],
      -- A use in a callee stops the run there.
      { name := "helper", inputs := [{ name := "x", ty := bv32 }], outputs := [{ name := "r", ty := bv32 }],
        throws := none, requires := [], entry := false, source := at_ 130,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.set "r" (some (.op "Bv32.Add" [.var "x", bv 1])) (at_ 131)] (.finish (at_ 132))] } },
      entry "inHelper" 140 (hash "a" "T" 5 141 ++ [
        .init "m" bv32 none (at_ 142), .call ["m"] "helper" [.var "a"] (at_ 142)]),
      -- So does a branch in a callee that the value would decide; one it decides goes on.
      { name := "brancher", inputs := [{ name := "x", ty := bv32 }, { name := "y", ty := bv32 }], outputs := [],
        throws := none, requires := [], entry := false, source := at_ 150,
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [] (.condGoto (.eq (.var "x") (.var "y")) "b1" "b1" (at_ 151)),
          blk "b1" [] (.finish (at_ 152))] } },
      entry "calleeBranch" 160 (hash "a" "T" 5 161 ++ hash "b" "T" 6 162 ++ [
        .call [] "brancher" [.var "a", .var "b"] (at_ 163)]),
      entry "calleeBranchDecided" 165 (hash "a" "T" 5 166 ++ hash "b" "T" 5 167 ++ [
        .call [] "brancher" [.var "a", .var "b"] (at_ 168)]),
      -- An `opaque` command assigns its variable, so copy propagation keeps the copy of its old value.
      entry "reassigned" 240 [
        .init "a" bv32 none (at_ 241), .call ["a"] "id" [bv 1] (at_ 241),
        .init "c" bv32 (some (.var "a")) (at_ 242),
        .opaque "a" bv32 "T" [{ value := bv 5, ty := bv32 }] (at_ 243),
        .assert "old" (.eq (.var "c") (bv 1)) none (at_ 244)],
      -- A key is evaluated.
      entry "computedKey" 250 (hash "b" "T" 5 251 ++ [
        .init "x" bv32 (some (.op "Bv32.Add" [bv 2, bv 2])) (at_ 252),
        .init "a" bv32 none (at_ 254),
        .opaque "a" bv32 "T" [{ value := .op "Bv32.Add" [.var "x", bv 1], ty := bv32 }] (at_ 254),
        .assert "same" (.eq (.var "a") (.var "b")) none (at_ 255)]),
      -- A key or the variable may be a global.
      { name := "keyFromG", inputs := [], outputs := [{ name := "r", ty := bv32 }], throws := none, requires := [],
        entry := false, source := at_ 260, body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.opaque "r" bv32 "T" [{ value := .var "G", ty := bv32 }] (at_ 261)] (.finish (at_ 262))] } },
      { name := "writeG", inputs := [], outputs := [], throws := none, requires := [], entry := false,
        source := at_ 263, body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.opaque "G" bv32 "T" [{ value := bv 6, ty := bv32 }] (at_ 264)] (.finish (at_ 265))] } },
      entry "globals" 270 (hash "b" "T" 5 271 ++ hash "c" "T" 6 272 ++ [
        .set "G" (some (bv 5)) (at_ 273),
        .init "a" bv32 none (at_ 274), .call ["a"] "keyFromG" [] (at_ 274),
        .assert "keyed" (.eq (.var "a") (.var "b")) none (at_ 275),
        .call [] "writeG" [] (at_ 276),
        .assert "written" (.eq (.var "G") (.var "c")) none (at_ 277)]),
      -- An expression stuck for another reason stays an interpreter error.
      entry "zeroDivisor" 280 (hash "a" "T" 5 281 ++ [
        .init "q" bv32 (some (.op "Bv32.SDiv" [.var "a", bv 0])) (at_ 282),
        .assert "read" (.eq (.var "q") (.var "q")) none (at_ 283)]),
      -- So does an index stuck for another reason, beside an unspecified value to store.
      entry "zeroIndex" 380 (hash "a" "T" 5 381 ++ [
        .init "arr" (.array bv32) none (at_ 382), .newArray "arr" bv32 (.int 1) (at_ 382),
        .writeElem (.var "arr") (.op "Bv32.ToInt" [.op "Bv32.SDiv" [bv 1, bv 0]]) (.var "a") bv32 (at_ 383)]),
      -- A conditional passes it on from either arm; its condition is decided as any other.
      entry "conditional" 180 (hash "a" "T" 5 181 ++ hash "b" "T" 5 182 ++ hash "c" "T" 6 183 ++ [
        .init "d" bv32 (some (.ite (.bool true) (.var "a") (.var "c"))) (at_ 184),
        .assert "same" (.eq (.var "d") (.var "b")) none (at_ 185),
        .assert "either" (.ite (.eq (.var "a") (.var "c")) (.bool true) (.bool true)) none (at_ 186)]),
      -- An assumption it decides is taken. One it would decide stops the run: here no implementation satisfies it and
      -- the next, and the failure past them is not claimed.
      entry "assumed" 190 (hash "a" "T" 5 191 ++ hash "b" "T" 5 192 ++ [
        .assume "same" (.eq (.var "a") (.var "b")) (at_ 193),
        .assume "five" (.eq (.var "a") (bv 5)) (at_ 194),
        .assume "notFive" (.op "Bool.Not" [.eq (.var "a") (bv 5)]) (at_ 195),
        .assert "unreached" (.bool false) none (at_ 196)]),
      -- So does one that evaluates neither with the defaults nor with ones in place of its unspecified values, as
      -- `10 / (a - b)` does not; no implementation satisfies this one.
      entry "stuckAssumption" 360 (hash "a" "T" 5 361 ++ hash "b" "U" 5 362 ++ [
        .assume "eleven" (.eq (.op "Bv32.SDiv" [bv 10, .op "Bv32.Sub" [.var "a", .var "b"]]) (bv 11)) (at_ 363),
        .assert "unreached" (.bool false) none (at_ 364)]),
      -- A precondition is decided after the run, as an assertion is, and the callee's assumption of it stops the run
      -- at the call. Core's call rule evaluates a call's arguments itself: a use there is an interpreter error.
      { name := "positive", inputs := [{ name := "x", ty := bv32 }], outputs := [], throws := none,
        requires := [{ cond := .op "Bv32.SLt" [bv 0, .var "x"], summary := none }], entry := false, source := at_ 210,
        body := some { entry := "b0", handlers := [], blocks := [blk "b0" [] (.finish (at_ 211))] } },
      entry "required" 220 (hash "a" "T" 5 221 ++ [.call [] "positive" [.var "a"] (at_ 222)]),
      entry "argument" 225 (hash "a" "T" 5 226 ++ [
        .init "r" bv32 none (at_ 227), .call ["r"] "id" [.op "Bv32.Add" [.var "a", bv 1]] (at_ 227)]),
      -- A postcondition is decided after the run too, and the caller's assumption of it stops the run at the call.
      { name := "hashOf", inputs := [{ name := "x", ty := bv32 }], outputs := [{ name := "r", ty := bv32 }],
        throws := none, requires := [], entry := false, source := at_ 230,
        ensures := [{ label := "nonzero", cond := .op "Bool.Not" [.eq (.var "r") (bv 0)], summary := none,
                      source := at_ 231 }],
        body := some { entry := "b0", handlers := [], blocks := [
          blk "b0" [.opaque "r" bv32 "T" [{ value := .var "x", ty := bv32 }] (at_ 232)] (.finish (at_ 233))] } },
      entry "ensured" 235 [.init "h" bv32 none (at_ 236), .call ["h"] "hashOf" [bv 5] (at_ 236)],
      -- A key may be an unspecified value: equal when its tag and keys are.
      entry "nestedKeys" 100 (hash "q" "Q" 1 101 ++ hash "r" "Q" 1 102 ++ hash "s" "Q" 2 103 ++ [
        .init "a" bv32 none (at_ 104), .opaque "a" bv32 "P" [{ value := .var "q", ty := bv32 }] (at_ 104),
        .init "b" bv32 none (at_ 105), .opaque "b" bv32 "P" [{ value := .var "r", ty := bv32 }] (at_ 105),
        .init "c" bv32 none (at_ 106), .opaque "c" bv32 "P" [{ value := .var "s", ty := bv32 }] (at_ 106),
        .assert "same" (.eq (.var "a") (.var "b")) none (at_ 107),
        .assert "other" (.eq (.var "a") (.var "c")) none (at_ 108)]),
      -- A key may be a reference: equal when it is the same object.
      entry "refKeys" 310 [
        .init "o" (.named "Box") none (at_ 311), .new "o" "Box" (at_ 311),
        .init "p" (.named "Box") none (at_ 312), .new "p" "Box" (at_ 312),
        .init "a" bv32 none (at_ 313), .opaque "a" bv32 "R" [{ value := .var "o", ty := .named "Box" }] (at_ 313),
        .init "b" bv32 none (at_ 314), .opaque "b" bv32 "R" [{ value := .var "o", ty := .named "Box" }] (at_ 314),
        .init "c" bv32 none (at_ 315), .opaque "c" bv32 "R" [{ value := .var "p", ty := .named "Box" }] (at_ 315),
        .assert "same" (.eq (.var "a") (.var "b")) none (at_ 316),
        .assert "other" (.eq (.var "a") (.var "c")) none (at_ 317)],
      -- Keys of two types: equal when each is.
      entry "twoKeys" 320 ([("a", 6), ("b", 6), ("c", 7)].flatMap (fun (x, k) => [.init x bv32 none (at_ 321),
          .opaque x bv32 "K" [{ value := bv 5, ty := bv32 }, { value := .int k, ty := .int }] (at_ 321)]) ++ [
        .assert "same" (.eq (.var "a") (.var "b")) none (at_ 322),
        .assert "other" (.eq (.var "a") (.var "c")) none (at_ 323)]),
      -- Values of the other types, of no key.
      entry "otherTypes" 330 [
        .init "i" .int none (at_ 331), .opaque "i" .int "I" [] (at_ 331),
        .init "s" .string none (at_ 332), .opaque "s" .string "S" [] (at_ 332),
        .init "r" .real none (at_ 333), .opaque "r" .real "F" [] (at_ 333),
        .init "q" .real none (at_ 334), .opaque "q" .real "G" [] (at_ 334),
        .init "u" .u16String none (at_ 338), .opaque "u" .u16String "W" [] (at_ 338),
        .assert "int" (.eq (.var "i") (.int 0)) none (at_ 335),
        .assert "string" (.eq (.var "s") (.str "")) none (at_ 336),
        .assert "real" (.eq (.var "r") (.var "q")) none (at_ 337),
        .assert "u16String" (.eq (.var "u") (.u16str [])) none (at_ 339)]] }

/--
info: 33: assertion is not decided: implementation-defined: T of different keys may collide
34: assertion does not hold
43: assertion is not decided: implementation-defined: T and U are unspecified
52: assertion is not decided: implementation-defined: T is unspecified
63: assertion is not decided: implementation-defined: T of different keys may collide
64: the run stops here: implementation-defined: T is unspecified
352: assertion is not decided: implementation-defined: T is unspecified
353: the run stops here: implementation-defined: T is unspecified
72: the run stops here: implementation-defined: T is unspecified
83: the run stops here: implementation-defined: T is unspecified
372: the run stops here: implementation-defined: L is unspecified
131: the run stops here: implementation-defined: T is unspecified
151: the run stops here: implementation-defined: T of different keys may collide
282: the interpreter fails here: an expression did not evaluate
383: the interpreter fails here: an expression did not evaluate
186: assertion is not decided: implementation-defined: T of different keys may collide
194: the run stops here: implementation-defined: T is unspecified
363: the run stops here: implementation-defined: T is unspecified
222: assertion is not decided: implementation-defined: T is unspecified
222: the run stops here: implementation-defined: T is unspecified
227: the interpreter fails here: an expression did not evaluate
231: assertion is not decided: implementation-defined: T is unspecified
236: the run stops here: implementation-defined: T is unspecified
108: assertion is not decided: implementation-defined: P of different keys may collide
317: assertion is not decided: implementation-defined: R of different keys may collide
323: assertion is not decided: implementation-defined: K of different keys may collide
335: assertion is not decided: implementation-defined: I is unspecified
336: assertion is not decided: implementation-defined: S is unspecified
337: assertion is not decided: implementation-defined: F and G are unspecified
339: assertion is not decided: implementation-defined: W is unspecified
stop: 'differentKeys'
stop: 'differentTags'
stop: 'concrete'
stop: 'arithmetic'
stop: 'divisor'
stop: 'branch'
stop: 'index'
stop: 'length'
stop: 'inHelper'
stop: 'calleeBranch'
stop: 'conditional'
stop: 'assumed'
stop: 'stuckAssumption'
stop: 'required'
stop: 'ensured'
stop: 'nestedKeys'
stop: 'refKeys'
stop: 'twoKeys'
stop: 'otherTypes'
error: 'zeroDivisor': an expression did not evaluate
error: 'zeroIndex': an expression did not evaluate
error: 'argument': an expression did not evaluate
-/
#guard_msgs in
#eval interpret program

/-- The outcome of each obligation of the Core program of `p` on each route to Core, the one over the heap API with its
options (`Cortex.heapApiVerifyOptions`), verified by symbolic execution. -/
meta def verify (p : Wire.Program) : IO Unit := do
  let m ← IO.ofExcept ((Cortex.wireToCortex p).mapError (s!"invalid Cortex program: {·}"))
  let opts := { Core.VerifyOptions.quiet with vcgen := .symexec .default }
  for (route, core, opts) in [("default", Cortex.toCoreProgram m, opts),
      ("per field", Cortex.toCoreProgram m (route := .perField), opts),
      ("heap API", Cortex.toCoreProgramHeapApi m, Cortex.heapApiVerifyOptions opts)] do
    let core ← IO.ofExcept (core.mapError (s!"Cortex lowering failed: {·}"))
    let rs ← EIO.toIO (fun e => IO.Error.userError (toString e)) (Core.verifyProgram core opts)
    for r in rs do IO.println s!"{route}: {r.obligation.label}: {r.formatOutcome}"

-- On every route to Core, a tag is an uninterpreted function of the keys. A variable named `Null`,
-- also as the target of an `opaque` command, is no name of the heap API, whose null reference is
-- `Ref.null`, so the route over the heap API, which refuses the heap API's names
-- (`ExposeRef.apiNamesPass`), keeps it. Its failure is on a path through `Heap.new`, which Core's
-- heap API reports unknown.
/--
info: default: equalKeys: ✅ pass
default: differentKeys: ❌ fail
default: sameObject: ✅ pass
per field: equalKeys: ✅ pass
per field: differentKeys: ❌ fail
per field: sameObject: ✅ pass
heap API: Heap.new_freshFor: ✅ pass
heap API: Heap.new_mark: ✅ pass
heap API: equalKeys: ✅ pass
heap API: differentKeys: ❓ unknown
heap API: sameObject: ✅ pass
-/
#guard_msgs in
#eval verify
  { composites := [{ name := "Box", extending := [], fields := [] }], constrained := [], procedures := [
      entry "main" 100 (hash "a" "T" 5 101 ++ hash "b" "T" 5 102 ++ hash "c" "T" 6 103 ++ [
        .init "o" (.named "Box") none (at_ 104), .new "o" "Box" (at_ 104),
        .init "Null" bv32 none (at_ 105),
        .opaque "Null" bv32 "I" [{ value := .var "o", ty := .named "Box" }] (at_ 105),
        .init "d" bv32 none (at_ 106), .opaque "d" bv32 "I" [{ value := .var "o", ty := .named "Box" }] (at_ 106),
        .assert "equalKeys" (.eq (.var "a") (.var "b")) none (at_ 107),
        .assert "differentKeys" (.eq (.var "a") (.var "c")) none (at_ 108),
        .assert "sameObject" (.eq (.var "Null") (.var "d")) none (at_ 109)])] }

/-- `x`, an unspecified value of tag `N` whose one key is a null reference of the Java prelude's `NullableRef`, at
`at_ n`. -/
meta def nullKeyed (x : String) (n : Nat) : List Cmd :=
  [.init x bv32 none (at_ n), .opaque x bv32 "N" [{ value := .op "Null" [], ty := .named "NullableRef" }] (at_ n)]

-- A key may be of a prelude's datatype, which the program then gets, as when it declares something of that type.
#guard_msgs in
#eval interpret
  { composites := [{ name := "java.lang.Object", extending := [], fields := [] }], constrained := [],
    preludes := ["java"], procedures := [entry "nullKey" 340 (nullKeyed "a" 341 ++ nullKeyed "b" 342 ++ [
      .assert "same" (.eq (.var "a") (.var "b")) none (at_ 343)])] }

/-- What `Cortex.checkWire` says of `p`. -/
meta def typeCheck (p : Wire.Program) : IO Unit :=
  IO.println (match Cortex.checkWire p with | .ok () => "Core type checking succeeded." | .error e => e)

/-- A program whose entry `main` runs `cmds`. -/
meta def mainOf (cmds : List Cmd) : Wire.Program :=
  { composites := [{ name := "Box", extending := [], fields := [] }],
    constrained := [
      { name := "I31", base := bv32, binder := "$v", constraint := .op "Bv32.SLe" [bv 0, .var "$v"],
        witness := some (bv 0) }],
    procedures := [entry "main" 110 cmds] }

-- A tag has one signature, and its value type is one `opaqueValueTy` admits: the type of the variable set.
/--
info: invalid Cortex program: 'main': opaque 'T' is used with two signatures
invalid Cortex program: 'main': opaque 'T' is used with two signatures
invalid Cortex program: 'main': opaque 'R' has type Box, not int, real, a string type or a bitvector type
invalid Cortex program: 'main': opaque 'B' has type bool, not int, real, a string type or a bitvector type
invalid Cortex program: 'main': opaque 'T' gives x, of type I31, a value of type bv32
-/
#guard_msgs in
#eval do
  typeCheck (mainOf (hash "a" "T" 5 111 ++ ([
    .init "b" bv32 none (at_ 112), .opaque "b" bv32 "T" [{ value := .bv 64 5, ty := .bv 64 }] (at_ 112)] : List Cmd)))
  typeCheck (mainOf (hash "a" "T" 5 111 ++ ([
    .init "b" (.bv 64) none (at_ 112), .opaque "b" (.bv 64) "T" [{ value := bv 5, ty := bv32 }] (at_ 112)] : List Cmd)))
  typeCheck (mainOf [.init "o" (.named "Box") none (at_ 113), .opaque "o" (.named "Box") "R" [] (at_ 113)])
  typeCheck (mainOf [.init "o" .bool none (at_ 114), .opaque "o" .bool "B" [] (at_ 114)])
  typeCheck (mainOf [.init "x" (.named "I31") none (at_ 115), .opaque "x" bv32 "T" [] (at_ 115)])

-- Each value type has the literal default that `unspecifiedUse?` puts in place of an unspecified value.
#guard ([.int, .real, .string, .cpString, .u16String, .u8String, .u32String, .bitvec 8, .bitvec 32, .bitvec 64] :
    List Lambda.LMonoTy).all fun t =>
  Cortex.opaqueValueTy (.forAll [] t) && (Cortex.Interp.literalDefault (.forAll [] t)).isSome
#guard !Cortex.opaqueValueTy (.forAll [] .bool)

-- The direct interpreter refuses the command.
/-- info: main: `opaque` is not supported -/
#guard_msgs in
#eval match Cortex.wireToCortex (mainOf (hash "a" "T" 5 111)) >>= (Cortex.interpretProgramDirect · 1000) with
  | .ok o => for (name, reason) in o.errors do IO.println s!"{name}: {reason}"
  | .error e => IO.println e

end Cortex.OpaqueTest
