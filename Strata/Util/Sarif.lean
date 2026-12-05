/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.Pipeline.Messages

public import Lean.Data.Json.FromToJson.Basic

public section

/-!
# SARIF Output

This module provides support for outputting results in SARIF
(Static Analysis Results Interchange Format) version 2.1.0.

SARIF specification: https://docs.oasis-open.org/sarif/sarif/v2.1.0/sarif-v2.1.0.html
-/

namespace Strata.Sarif

open Lean (Json ToJson FromJson)

/-! ## SARIF Data Structures -/

/-- SARIF location representing a position in source code -/
structure Location where
  uri : String
  startLine : Nat
  startColumn : Nat
  deriving Repr, ToJson, FromJson, BEq

/-- SARIF artifact location representing a file URI -/
structure ArtifactLocation where
  uri : String
  deriving Repr, ToJson, FromJson, DecidableEq

/-- SARIF region representing a source code region with line and column information -/
structure Region where
  startLine : Nat
  startColumn : Nat
  deriving Repr, ToJson, FromJson, DecidableEq

/-- SARIF physical location with region information -/
structure PhysicalLocation where
  artifactLocation : ArtifactLocation
  region : Region
  deriving Repr, ToJson, FromJson, DecidableEq

/-- SARIF location wrapper -/
structure SarifLocation where
  physicalLocation : PhysicalLocation
  deriving Repr, ToJson, FromJson, DecidableEq

/-- SARIF message -/
structure Message where
  text : String
  deriving Repr, ToJson, FromJson, DecidableEq

/-- SARIF result level -/
inductive Level where
  | none     -- Verification passed
  | note     -- Informational
  | warning  -- Unknown result or potential issue
  | error    -- Verification failed
  deriving Repr, DecidableEq

instance : ToString Level where
  toString
  | .none => "none"
  | .note => "note"
  | .warning => "warning"
  | .error => "error"

instance : ToJson Level where
  toJson level := Json.str (toString level)

instance : FromJson Level where
  fromJson? j := do
    let s ← j.getStr?
    match s with
    | "none" => pure .none
    | "note" => pure .note
    | "warning" => pure .warning
    | "error" => pure .error
    | _ => throw s!"Invalid SARIF level: {s}"

/-- One element of a reconstructed counterexample chain, in execution order. -/
structure CounterexampleSlice where
  /-- Entry quality of the slice's start configuration. -/
  quality : String
  /-- The slice's oracle choices (rendered), in consumption order. -/
  oracle : Array String := #[]
  /-- The replay fuel of the genuineness claim; present only on the claimed slice,
      which is the last element of the chain. -/
  claimFuel : Option Nat := none
  deriving Repr, FromJson, DecidableEq

instance : ToJson CounterexampleSlice where
  toJson s :=
    let fields := [("quality", Json.str s.quality), ("oracle", Lean.toJson s.oracle)]
    let fields := match s.claimFuel with
      | some f => fields ++ [("claimFuel", Lean.toJson f)]
      | none => fields
    Json.mkObj fields

/-- One part of a check whose result did not pass (a loop invariant's entry or maintenance, a
    measure's lower bound or decrease), with its own outcome and counterexample. -/
structure PartResult where
  part : String
  outcome : String
  counterexample : String := ""
  deriving Repr, ToJson, FromJson, DecidableEq

/-- SARIF property bag for tool-specific properties -/
structure PropertyBag where
  /-- Strata-specific classification of the property being checked -/
  propertyType : String := "assert"
  /-- Source-counterexample reconstruction verdict, when attempted. -/
  counterexampleStatus : Option String := none
  /-- Entry quality of a genuine reconstructed counterexample. -/
  counterexampleQuality : Option String := none
  /-- The reconstructed counterexample chain (`BackLinkOutcome.chain`): every
      unconfirmed slice, then the claimed slice (carrying `claimFuel`) if any.
      Present exactly when reconstruction ran; empty for the empty outcome. -/
  counterexampleChain : Option (Array CounterexampleSlice) := none
  /-- For a reported line whose check has parts, the parts that did not pass, the failing ones
      first; absent otherwise. -/
  parts : Option (Array PartResult) := none
  deriving Repr, FromJson, DecidableEq

/-- A property bag's JSON leaves out each optional field that is absent. -/
instance : ToJson PropertyBag where
  toJson properties :=
    let fields := [("propertyType", Json.str properties.propertyType)]
    let fields := match properties.counterexampleStatus with
      | some status => fields ++ [("counterexampleStatus", Json.str status)]
      | none => fields
    let fields := match properties.counterexampleQuality with
      | some quality => fields ++ [("counterexampleQuality", Json.str quality)]
      | none => fields
    let fields := match properties.counterexampleChain with
      | some chain => fields ++ [("counterexampleChain", Lean.toJson chain)]
      | none => fields
    let fields := match properties.parts with
      | some ps => fields ++ [("parts", Lean.toJson ps)]
      | none => fields
    Json.mkObj fields

/-- SARIF related location with message -/
structure RelatedLocation where
  id : Nat
  physicalLocation : PhysicalLocation
  message : Message
  deriving Repr, ToJson, FromJson, DecidableEq

/-- SARIF result representing a single verification result -/
structure Result where
  /-- Stable identifier of the rule that was evaluated to produce the result --/
  ruleId : String
  level : Level
  message : Message
  locations : Array SarifLocation := #[]
  /-- Related locations (e.g., original assertion location when inlined).
      Order follows the call stack: the innermost (most deeply inlined) location
      comes first. Each element's `id` field is 1-indexed and matches its position. -/
  relatedLocations : Array RelatedLocation := #[]
  /-- Tool-specific properties (SARIF property bag) -/
  properties : PropertyBag := {}
  deriving Repr, ToJson, FromJson, DecidableEq

instance : Inhabited Result where
  default := { ruleId := "", level := .none, message := { text := "" } }

/-- SARIF tool driver information -/
structure Driver where
  /-- The exact command-line tool in Strata --/
  name : String
  version : String := "0.1.0"
  informationUri : String := "https://github.com/strata-org/Strata"
  deriving Repr, ToJson, FromJson, Inhabited

/-- SARIF tool information -/
structure Tool where
  driver : Driver
  deriving Repr, ToJson, FromJson, Inhabited

/-- SARIF run representing a single analysis run -/
structure Run where
  tool : Tool
  results : Array Result
  deriving Repr, ToJson, FromJson

instance : Inhabited Run where
  default := { tool := default, results := #[] }

/-- Top-level SARIF document -/
structure SarifDocument where
  version : String := "2.1.0"
  /-- Schema URI as specified by SARIF 2.1.0 -/
  schema : String := "https://raw.githubusercontent.com/oasis-tcs/sarif-spec/master/Schemata/sarif-schema-2.1.0.json"
  runs : Array Run
  deriving Repr, ToJson, FromJson

/-! ## Utility Functions -/

/-- Convert a location to SARIF format -/
def locationToSarif (loc : Location) : SarifLocation :=
  let artifactLocation : ArtifactLocation := { uri := loc.uri }
  let region : Region := { startLine := loc.startLine, startColumn := loc.startColumn }
  { physicalLocation := { artifactLocation, region } }

/-- Convert SARIF document to JSON string -/
def toJsonString (sarif : SarifDocument) : String :=
  Json.compress (ToJson.toJson sarif)

/-- Convert SARIF document to pretty-printed JSON string -/
def toPrettyJsonString (sarif : SarifDocument) : String :=
  Json.pretty (ToJson.toJson sarif)

end Strata.Sarif
