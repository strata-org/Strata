/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core
public import Strata.Transform.FunctionInlining
public import Strata.Languages.Core.DDMTransform.Translate
public import StrataDDM.Elab
public import StrataDDM.BuiltinDialects.Init

/-! # Strings outside SMT-LIB's alphabet in test programs

A Core literal cannot spell a string with a code point at or above `0x30000`: the parser
refuses it. Other front ends produce one with `Core.strLitExpr`, as `$Str.OutsideAlphabet` of
its code points. Tests that exercise how such a string is handled write `"ab"` in the program
text and put the string `a`, U+E0001, `b` in its place after translation, and
`outsideAlphabetParseErrors` pins that the same program, with that string written as a literal,
is refused by the parser. -/

public section

namespace Core.Tests

/-- `e` with each literal `"ab"` replaced by `Core.strLitExpr` of `a`, U+E0001, `b`. -/
def widenAb : Lambda.LExpr Core.CoreLParams.mono → Lambda.LExpr Core.CoreLParams.mono
  | .const m (.strConst s) =>
    if s.cps == [0x61, 0x62] then
      Core.strLitExpr m ("a" ++ String.singleton (Char.ofNat 0xE0001) ++ "b")
    else .const m (.strConst s)
  | .abs m n ty e => .abs m n ty (widenAb e)
  | .quant m k n ty tr e => .quant m k n ty (widenAb tr) (widenAb e)
  | .app m f e => .app m (widenAb f) (widenAb e)
  | .ite m c t e => .ite m (widenAb c) (widenAb t) (widenAb e)
  | .eq m a b => .eq m (widenAb a) (widenAb b)
  | e => e

/-- Apply `widenAb` to every expression position of a function. -/
private def widenFunction (f : Core.Function) : Core.Function :=
  { f with
    body := f.body.map widenAb
    axioms := f.axioms.map widenAb
    preconditions := f.preconditions.map (fun pre => { pre with expr := widenAb pre.expr })
    measure := f.measure.map widenAb }

/-- `p` with the string `a`, U+E0001, `b` in place of each literal `"ab"`. -/
def withOutsideAlphabet (p : Core.Program) : Core.Program :=
  let p := Core.FunctionInlining.mapProgramExprs widenAb p
  { p with decls := p.decls.map fun
    | .func f md => .func (widenFunction f) md
    | .recFuncBlock fs md => .recFuncBlock (fs.map widenFunction) md
    | .distinct name es md => .distinct name (es.map widenAb) md
    | d => d }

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
