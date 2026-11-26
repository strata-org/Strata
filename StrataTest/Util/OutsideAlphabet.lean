/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core
public import Strata.Languages.Core.DDMTransform.Translate
public import StrataDDM.Elab
public import StrataDDM.BuiltinDialects.Init

/-! # Strings outside SMT-LIB's alphabet in test programs

A Core literal cannot spell a string with a code point at or above `0x30000`: the parser
refuses it, and such a string is a `cpString`. Tests of how the SMT encoder isolates an
obligation it cannot encode write `"ab"` in an unencodable term; `outsideAlphabetParseErrors`
pins that the same program, with a string outside the alphabet written in place of `"ab"`, is
refused by the parser. -/

public section

namespace Core.Tests

/-- The parse errors of the text of `p` with the literal `"a\u{e0001}b"` in place of each
    literal `"ab"`: the program as a user would write it, which Core's parser refuses. Prints
    `parsed` if the parser takes it. -/
def outsideAlphabetParseErrors (p : StrataDDM.Program) : IO String := do
  let lines := (toString p).splitOn "\n"
  let body := "\n".intercalate
    (if (lines.headD "").startsWith "program " then lines.drop 1 else lines)
  let text := body.replace "\"ab\"" "\"a\\u{e0001}b\""
  let dialects := StrataDDM.Elab.LoadedDialects.ofDialects! #[StrataDDM.initDialect, Strata.Core]
  try
    discard <| StrataDDM.Elab.parseStrataProgramFromDialect dialects "Core"
      (StrataDDM.Parser.stringInputContext ⟨"outsideAlphabet"⟩ text)
    pure "parsed"
  catch e => pure (toString e)

end Core.Tests
