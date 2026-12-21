/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Init

/-! # Names of the record encoding of sequences

The names of the datatype and constructor by which the model-search encoding of sequences
(`Core.SeqRecordRewrite`) represents a sequence, kept apart so that reading a model needs no more
than them. -/

public section

namespace Core.SeqRecordRewrite

/-- The record datatype's name. -/
@[expose] def recName : String := "$__SeqRec"
/-- The record's constructor. -/
@[expose] def ctorName : String := "$__mkSeq"
/-- The prefix of the names of the functions the encoding declares at each element type. -/
@[expose] def helperPrefix : String := "$__seq"

end Core.SeqRecordRewrite

end -- public section
