/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

/-!
Bit extraction (`bvextract{hi}{lo}{n}`) reaches the solver as SMT-LIB's `(_ extract hi lo)`.

The operands are parameters, so the evaluator cannot fold the extraction and the solver must
decide it. `P` and `Q` assert four true facts and two false ones; each false one would hold
for a plausible wrong extraction (bit 6 of 127 is 1; 18 is the high byte of 4660, not the low
one). `R`'s cover asks for a bit that its assumption rules out, so it is unreachable; an
extraction the solver could choose freely would make it reachable. `S` uses user functions
named like built-in operators that Core does not declare (`Bv8.Extract_7_0`; `Bv8.Extract_07_7`,
whose numbers parse as a declared extraction's; `Bv7.Add`, `Bv08.Add` and `Int.ToBv08`): they keep
their own definitions, which differ from the operators they are named like. `W` checks the 64-bit
extraction of the low word, against the high word as the wrong answer.
-/

meta section
open StrataDDM (Program)
namespace Strata

def bvExtractPgm : Program :=
#strata
program Core;

procedure P(x : bv W8, y : bv W16, z : bv W8)
{
  assume [x_val]: x == bv{8}(128);
  assume [y_val]: y == bv{16}(4660);
  assume [z_val]: z == bv{8}(127);
  assert [top_bit_set]: bvextract{7}{7}{8}(x) == bv{1}(1);
  assert [top_bit_clear]: bvextract{7}{7}{8}(z) == bv{1}(0);
  assert [low_byte]: bvextract{7}{0}{16}(y) == bv{8}(52);
  assert [top_bit_of_z]: bvextract{7}{7}{8}(z) == bv{1}(1);
  assert [high_byte]: bvextract{7}{0}{16}(y) == bv{8}(18);
};

procedure Q(x : bv W8)
{
  assume [x_large]: bv8.uLe(bv{8}(128), x);
  assert [top_bit_of_large]: bvextract{7}{7}{8}(x) == bv{1}(1);
};

procedure W(w : bv W64)
{
  assume [w_val]: w == bv{64}(81985529216486895);
  assert [low_word]: bvextract{31}{0}{64}(w) == bv{32}(2309737967);
  assert [high_word]: bvextract{31}{0}{64}(w) == bv{32}(19088743);
};

function Bv8.Extract_7_0 (x : bv W8) : bv W8 { bv8.add(x, x) }
function Bv8.Extract_07_7 (x : bv W8, y : bv W1) : bv W1 { y }
function Bv7.Add (x : bv W8, y : bv W8) : bv W8 { bv{8}(0) }
function Bv08.Add (x : bv W8, y : bv W8) : bv W8 { bv{8}(0) }
function Int.ToBv08 (i : int) : bv W8 { bv{8}(0) }

procedure S(x : bv W8, y : bv W1)
{
  assert [user_function]: Bv8.Extract_7_0(x) == bv8.add(x, x);
  assert [user_function_padded]: Bv8.Extract_07_7(x, y) == y;
  assert [user_add]: Bv7.Add(bv{8}(1), bv{8}(0)) == bv{8}(0);
  assert [user_add_padded]: Bv08.Add(bv{8}(1), bv{8}(0)) == bv{8}(0);
  assert [user_to_bv_padded]: Int.ToBv08(1) == bv{8}(0);
};

procedure R(x : bv W8)
{
  assume [x_small]: bv8.uLt(x, bv{8}(128));
  cover [top_bit_of_small_reachable]: bvextract{7}{7}{8}(x) == bv{1}(1);
};
#end

/--
info:
Obligation: top_bit_set
Property: assert
Result: ✅ pass

Obligation: top_bit_clear
Property: assert
Result: ✅ pass

Obligation: low_byte
Property: assert
Result: ✅ pass

Obligation: top_bit_of_z
Property: assert
Result: ❌ fail

Obligation: high_byte
Property: assert
Result: ❌ fail

Obligation: top_bit_of_large
Property: assert
Result: ✅ pass

Obligation: low_word
Property: assert
Result: ✅ pass

Obligation: high_word
Property: assert
Result: ❌ fail

Obligation: user_function
Property: assert
Result: ✅ pass

Obligation: user_function_padded
Property: assert
Result: ✅ pass

Obligation: user_add
Property: assert
Result: ✅ pass

Obligation: user_add_padded
Property: assert
Result: ✅ pass

Obligation: user_to_bv_padded
Property: assert
Result: ✅ pass

Obligation: top_bit_of_small_reachable
Property: cover
Result: ❌ fail
-/
#guard_msgs in
#eval Core.verify bvExtractPgm (options := .quiet)

end Strata
end
