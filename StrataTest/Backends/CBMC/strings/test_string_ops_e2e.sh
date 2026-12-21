#!/usr/bin/env bash
#
# Core string and regex operations through GOTO to CBMC.
#
# Translates each tests/<name>.core.st listed in tests/expected.txt to GOTO,
# runs symtab2gb, goto-cc, goto-instrument --dfcc and cbmc --z3 on it, and
# checks every property verdict listed for it. A file is translated by
# EmitCoreGoto.lean (Strata.inlineCoreToGotoFiles) unless its entry says
# "route: coreToGoto", which uses `strataLaurel coreToGoto` instead. CBMC runs
# with no extra options on every route.
#
# Each program has an integer assertion next to its string operations, and the
# runner requires cbmc to report exactly the listed properties, so a run that
# aborts or loses unrelated verdicts fails.
#
# Each tests/reject/<name>.core.st must make `strataLaurel coreToGoto` exit
# with the known-limitation code 4 and the message named in REJECTS below.
#
# Usage: ./test_string_ops_e2e.sh
#
# Environment variables:
#   CBMC, GOTO_CC, GOTO_INSTRUMENT, SYMTAB2GB - tool paths (default: on PATH)
#   STRATA        - strataLaurel binary (default: .lake/build/bin/strataLaurel)
#   STEP_TIMEOUT  - seconds allowed for each tool invocation (default: 120)

set -uo pipefail

if (( BASH_VERSINFO[0] < 4 )); then
  echo "ERROR: the string CBMC suite requires Bash 4 or newer for associative arrays" >&2
  exit 1
fi

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
PROJECT_ROOT="$(cd "$SCRIPT_DIR/../../../.." && pwd)"
TESTS_DIR="$SCRIPT_DIR/tests"
EXPECTED="$TESTS_DIR/expected.txt"
STRATA="${STRATA:-$PROJECT_ROOT/.lake/build/bin/strataLaurel}"
SYMTAB2GB="${SYMTAB2GB:-symtab2gb}"
CBMC="${CBMC:-cbmc}"
GOTO_CC="${GOTO_CC:-goto-cc}"
GOTO_INSTRUMENT="${GOTO_INSTRUMENT:-goto-instrument}"
STEP_TIMEOUT="${STEP_TIMEOUT:-120}"

WORK_DIR=$(mktemp -d)
trap 'rm -rf "$WORK_DIR"' EXIT

run() { timeout --kill-after=5 "$STEP_TIMEOUT" "$@"; }

file_has_line_suffix() {
  local suffix="$1" file="$2" line
  while IFS= read -r line || [ -n "$line" ]; do
    [[ "$line" == *"$suffix" ]] && return 0
  done < "$file"
  return 1
}

reject_message_matches() {
  local message="$1" file="$2"
  if [[ "$message" == @contains:* ]]; then
    # Some route errors append a formatted source statement after the stable diagnostic.
    grep -qF "${message#@contains:}" "$file"
  else
    file_has_line_suffix "$message" "$file"
  fi
}

# Test files, their routes and expected properties, from expected.txt.
files=$(awk '/^[^ #].*\.core\.st/ { print $1 }' "$EXPECTED")
route_of() {
  awk -v t="$1" '/^[^ #].*\.core\.st/ { cur = $1; next }
    cur == t && $1 == "route:" { print $2 }' "$EXPECTED"
}
props_of() {
  awk -v t="$1" '/^[^ #].*\.core\.st/ { cur = $1; next }
    cur == t && /^[[:space:]]+[^ ]+: (SUCCESS|FAILURE)$/ { print $1, $2 }' "$EXPECTED"
}

loop_file="$TESTS_DIR/loop_decreases_string.core.st"
inline_files=()
for f in $files; do
  [ "$(route_of "$f")" = "coreToGoto" ] || inline_files+=("$TESTS_DIR/$f")
done
inline_files+=("$loop_file")

if ! run lake -d "$PROJECT_ROOT" env lean --run "$SCRIPT_DIR/EmitCoreGoto.lean" \
    "$WORK_DIR" "${inline_files[@]}" > "$WORK_DIR/emit.log" 2>&1; then
  echo "ERR: EmitCoreGoto failed"
  tail -5 "$WORK_DIR/emit.log"
  exit 1
fi

passed=0
failed=0
translation_only=0
tracked_upstream=0
for f in $files; do
  name="${f%.core.st}"
  base="$WORK_DIR/$name"
  if [ "$(route_of "$f")" = "coreToGoto" ]; then
    # The GOTO function takes the program name, and goto-cc needs `main`.
    mkdir -p "$base.d"
    if ! run "$STRATA" coreToGoto --output-dir "$base.d" --program-name main \
          "$TESTS_DIR/$f" > "$base.emit.log" 2>&1; then
      echo "ERR:  $f (coreToGoto failed)"; tail -3 "$base.emit.log"
      failed=$((failed + 1)); continue
    fi
    mv "$base.d/main.symtab.json" "$base.symtab.json"
    mv "$base.d/main.goto.json" "$base.goto.json"
  fi
  if [ -f "$base.error" ]; then
    echo "ERR:  $f (translation error: $(head -c 300 "$base.error"))"
    failed=$((failed + 1)); continue
  fi
  if ! run "$SYMTAB2GB" "$base.symtab.json" --goto-functions "$base.goto.json" \
         --out "$base.gb" > "$base.log" 2>&1 \
     || ! run "$GOTO_CC" --function main -o "$base.cc.gb" "$base.gb" >> "$base.log" 2>&1 \
     || ! run "$GOTO_INSTRUMENT" --dfcc main "$base.cc.gb" "$base.dfcc.gb" >> "$base.log" 2>&1
  then
    echo "ERR:  $f (GOTO tools failed)"; tail -3 "$base.log"
    failed=$((failed + 1)); continue
  fi
  run "$CBMC" "$base.dfcc.gb" --function main --z3 > "$base.cbmc.log" 2>&1
  rc=$?
  if [ "$rc" -ne 0 ] && [ "$rc" -ne 10 ]; then
    echo "FAIL: $f (cbmc exit code $rc)"; grep -m3 -E 'Reason|function:|error' "$base.cbmc.log"
    failed=$((failed + 1)); continue
  fi
  ok=true
  expected_count=0
  while read -r label status; do
    [ -z "$label" ] && continue
    label="${label%:}"
    expected_count=$((expected_count + 1))
    actual=$(grep -E "^\[main\.[0-9]+\] line [0-9]+ (cover )?${label}: (SUCCESS|FAILURE)$" "$base.cbmc.log" \
      | grep -oE '(SUCCESS|FAILURE)$')
    if [ "$actual" != "$status" ]; then
      echo "FAIL: $f: $label: got ${actual:-<missing>}, expected $status"
      ok=false
    fi
  done <<< "$(props_of "$f")"
  reported=$(grep -cE '^\[main\.[0-9]+\] ' "$base.cbmc.log")
  if [ "$reported" -ne "$expected_count" ]; then
    echo "FAIL: $f: cbmc reported $reported properties, expected $expected_count"
    ok=false
  fi
  if $ok; then echo "OK:   $f"; passed=$((passed + 1)); else failed=$((failed + 1)); fi
done

# Contract instrumentation reads the operands of `#spec_decreases` as a
# lexicographic tuple. This probe verifies that a scalar integer measure over
# string built-ins is wrapped as one component and produces a real decreases verdict.
loop_base="$WORK_DIR/loop_decreases_string"
if [ -f "$loop_base.error" ]; then
  echo "FAIL: loop_decreases_string.core.st: translation error"
  head -c 300 "$loop_base.error"
  echo
  failed=$((failed + 1))
elif ! run "$SYMTAB2GB" "$loop_base.symtab.json" \
      --goto-functions "$loop_base.goto.json" --out "$loop_base.gb" > "$loop_base.log" 2>&1 \
   || ! run "$GOTO_CC" --function main -o "$loop_base.cc.gb" "$loop_base.gb" >> "$loop_base.log" 2>&1 \
   || ! run "$GOTO_INSTRUMENT" --dfcc main --apply-loop-contracts \
      "$loop_base.cc.gb" "$loop_base.dfcc.gb" >> "$loop_base.log" 2>&1
then
  echo "FAIL: loop_decreases_string.core.st: instrumentation failed"
  tail -5 "$loop_base.log"
  failed=$((failed + 1))
else
  run "$CBMC" "$loop_base.dfcc.gb" --function main --z3 > "$loop_base.cbmc.log" 2>&1
  rc=$?
  if [ "$rc" -ne 10 ]; then
    echo "FAIL: loop_decreases_string.core.st: cbmc exit code $rc, expected 10"
    tail -5 "$loop_base.cbmc.log"
    failed=$((failed + 1))
  elif ! grep -qE '^\[main\.loop_decreases\.[0-9]+\].*: SUCCESS$' "$loop_base.cbmc.log"; then
    echo "FAIL: loop_decreases_string.core.st: missing successful decreases property"
    tail -10 "$loop_base.cbmc.log"
    failed=$((failed + 1))
  elif ! grep -qE '^\[main\.[0-9]+\].*int_bad: FAILURE$' "$loop_base.cbmc.log" \
      || ! grep -qE '^\[main\.[0-9]+\].*after: SUCCESS$' "$loop_base.cbmc.log"; then
    echo "FAIL: loop_decreases_string.core.st: sentinel verdicts are missing"
    tail -10 "$loop_base.cbmc.log"
    failed=$((failed + 1))
  else
    echo "OK:   loop_decreases_string.core.st"
    passed=$((passed + 1))
  fi
fi

# Track the native Contains and IndexOf simplifiers behind diffblue/cbmc#9133
# without weakening production output. The test-only writer bypasses Strata's
# temporary rejections. Stock CBMC 6.11 must hit the known invariant failure;
# once CBMC accepts both applications, this check fails and directs removal of
# both rejections.
contains_probe_dir="$WORK_DIR/cbmc9133"
mkdir -p "$contains_probe_dir"
if ! run lake -d "$PROJECT_ROOT" env lean --run \
      "$SCRIPT_DIR/CBMC9133Probe.lean" "$contains_probe_dir" \
      > "$contains_probe_dir/emit.log" 2>&1; then
  echo "FAIL: cbmc9133 capability probe could not emit GOTO"
  tail -5 "$contains_probe_dir/emit.log"
  failed=$((failed + 1))
elif ! grep -q 'cprover_string_contains_func' "$contains_probe_dir/cbmc9133.goto.json" \
    || ! grep -q 'cprover_string_index_of_func' "$contains_probe_dir/cbmc9133.goto.json"; then
  echo "FAIL: cbmc9133 capability probe is missing native string Contains or IndexOf"
  failed=$((failed + 1))
elif ! run "$SYMTAB2GB" "$contains_probe_dir/cbmc9133.symtab.json" \
      --goto-functions "$contains_probe_dir/cbmc9133.goto.json" \
      --out "$contains_probe_dir/cbmc9133.gb" > "$contains_probe_dir/build.log" 2>&1 \
   || ! run "$GOTO_CC" --function main -o "$contains_probe_dir/cbmc9133.cc.gb" \
      "$contains_probe_dir/cbmc9133.gb" >> "$contains_probe_dir/build.log" 2>&1 \
   || ! run "$GOTO_INSTRUMENT" --dfcc main "$contains_probe_dir/cbmc9133.cc.gb" \
      "$contains_probe_dir/cbmc9133.dfcc.gb" >> "$contains_probe_dir/build.log" 2>&1; then
  echo "FAIL: cbmc9133 capability probe could not build a GOTO binary"
  tail -5 "$contains_probe_dir/build.log"
  failed=$((failed + 1))
else
  run "$CBMC" "$contains_probe_dir/cbmc9133.dfcc.gb" --function main --z3 \
    > "$contains_probe_dir/cbmc.log" 2>&1
  rc=$?
  if [ "$rc" -eq 0 ] || [ "$rc" -eq 10 ]; then
    echo "FAIL: CBMC now accepts native string Contains and IndexOf"
    echo "      diffblue/cbmc#9133 is available: remove the Contains/IndexOf rejections and make this a positive test"
    failed=$((failed + 1))
  elif [ "$rc" -eq 134 ] \
      && grep -q 'Invariant check failed' "$contains_probe_dir/cbmc.log" \
      && grep -qF 'function: to_string_expr' "$contains_probe_dir/cbmc.log" \
      && grep -qF 'Condition: expr.id()==ID_struct' "$contains_probe_dir/cbmc.log"; then
    echo "TRACKED: diffblue/cbmc#9133 is absent; Contains/IndexOf remain rejected"
    passed=$((passed + 1))
    tracked_upstream=$((tracked_upstream + 1))
  else
    echo "FAIL: cbmc9133 capability probe failed in an unexpected way (exit code $rc)"
    tail -8 "$contains_probe_dir/cbmc.log"
    failed=$((failed + 1))
  fi
fi

# Track the upstream capability behind diffblue/cbmc#9138 without weakening
# production output. The test-only writer deliberately bypasses
# `lowerStringAssigns`. Stock CBMC 6.11 must hit the known invariant failure;
# once CBMC accepts the program, this check fails and directs us to remove the
# compatibility pass rather than carrying it indefinitely.
probe_dir="$WORK_DIR/cbmc9138"
mkdir -p "$probe_dir"
if ! run lake -d "$PROJECT_ROOT" env lean --run \
      "$SCRIPT_DIR/CBMC9138Probe.lean" "$probe_dir" \
      > "$probe_dir/emit.log" 2>&1; then
  echo "FAIL: cbmc9138 capability probe could not emit GOTO"
  tail -5 "$probe_dir/emit.log"
  failed=$((failed + 1))
elif grep -q '\$strtmp' "$probe_dir/cbmc9138.symtab.json" \
    || grep -q '\$strtmp' "$probe_dir/cbmc9138.goto.json"; then
  echo "FAIL: cbmc9138 capability probe was unexpectedly lowered or has stale temporary symbols"
  failed=$((failed + 1))
elif ! grep -q 'cprover_string_concat_func' "$probe_dir/cbmc9138.goto.json" \
    || ! grep -q 'cprover_string_substring_func' "$probe_dir/cbmc9138.goto.json" \
    || ! grep -q 'cprover_string_replace_func' "$probe_dir/cbmc9138.goto.json"; then
  echo "FAIL: cbmc9138 capability probe is missing an unlowered string built-in"
  failed=$((failed + 1))
elif ! run "$SYMTAB2GB" "$probe_dir/cbmc9138.symtab.json" \
      --goto-functions "$probe_dir/cbmc9138.goto.json" \
      --out "$probe_dir/cbmc9138.gb" > "$probe_dir/symtab2gb.log" 2>&1; then
  echo "FAIL: cbmc9138 capability probe could not build a GOTO binary"
  tail -5 "$probe_dir/symtab2gb.log"
  failed=$((failed + 1))
else
  run "$CBMC" "$probe_dir/cbmc9138.gb" --function main --program-only \
    > "$probe_dir/cbmc.log" 2>&1
  rc=$?
  if [ "$rc" -eq 0 ]; then
    echo "FAIL: CBMC now accepts unlowered value-returning string assignments"
    echo "      diffblue/cbmc#9138 is available: remove lowerStringAssigns and make this a positive test"
    failed=$((failed + 1))
  elif [ "$rc" -eq 134 ] \
      && grep -q 'Invariant check failed' "$probe_dir/cbmc.log" \
      && grep -qF 'function: to_pointer_type' "$probe_dir/cbmc.log" \
      && grep -qF 'Condition: can_cast_type<pointer_typet>(type)' "$probe_dir/cbmc.log"; then
    echo "TRACKED: diffblue/cbmc#9138 is absent; lowerStringAssigns remains required"
    passed=$((passed + 1))
    tracked_upstream=$((tracked_upstream + 1))
  else
    echo "FAIL: cbmc9138 capability probe failed in an unexpected way (exit code $rc)"
    tail -8 "$probe_dir/cbmc.log"
    failed=$((failed + 1))
  fi
fi

# Programs the translation rejects as known limitations (exit code 4).
# `coreToGoto` reports positions as byte ranges.
REJECTS=(
  "contains_literal.core.st|(99-145): Str.Contains cannot be translated to CBMC 6.11.0: its built-in aborts CBMC's simplifier (https://github.com/diffblue/cbmc/pull/9133)"
  "contains_symbolic.core.st|(200-262): Str.Contains cannot be translated to CBMC 6.11.0: its built-in aborts CBMC's simplifier (https://github.com/diffblue/cbmc/pull/9133)"
  "non_ascii_literal.core.st|(35-70): string constants with non-ASCII code points are not supported by the CBMC 6.11 translation because CBMC changes their SMT-LIB meaning"
  "non_ascii_unused_local.core.st|(50-79): string constants with non-ASCII code points are not supported by the CBMC 6.11 translation because CBMC changes their SMT-LIB meaning"
  "backslash_u_literal.core.st|(35-75): string constants containing a backslash followed by 'u' are not supported by the CBMC 6.11 translation because CBMC reads them as SMT-LIB escapes"
  "lone_surrogate_literal.core.st|(35-66): [toGotoExpr] a string with a lone surrogate (U+D800-U+DFFF) is not supported: CBMC's strings are text"
  "cover_direct.core.st|(53-86): cover c_direct: the procedure applies Str.Lt, which CBMC 6.11 does not interpret, so a witness CBMC reports for this cover may not exist"
  "cover_indirect.core.st|(108-130): cover c_indirect: the procedure applies Str.Lt, which CBMC 6.11 does not interpret, so a witness CBMC reports for this cover may not exist"
  "cover_unrelated.core.st|(117-141): cover c_int: the procedure applies Str.Lt, which CBMC 6.11 does not interpret, so a witness CBMC reports for this cover may not exist"
  "loop_bound_too_large.core.st|(99-170): Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got 0 and 4294967296"
  "loop_bound_symbolic_local.core.st|(50-113): Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got 1 and n"
  "loop_bound_symbolic_formal.core.st|(42-105): Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got 1 and n"
  "loop_bound_symbolic_quoted.core.st|(60-133): Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got 1 and a and b"
  "loop_bound_symbolic_marker.core.st|(154-321): Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got 1 and Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got 1"
  "refusal_before_internal_error.core.st|(99-162): Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got 1 and n"
  "structured_loop.core.st|@contains:[transformToGoto] We can process Strata Core commands only, not statements!"
)
declare -A reject_entries=()
for entry in "${REJECTS[@]}"; do
  reject_name="${entry%%|*}"
  if [ "${reject_entries[$reject_name]+present}" = present ]; then
    echo "FAIL: reject/$reject_name appears more than once in REJECTS"
    failed=$((failed + 1))
  fi
  reject_entries["$reject_name"]=1
  if [ ! -f "$TESTS_DIR/reject/$reject_name" ]; then
    echo "FAIL: REJECTS names missing file reject/$reject_name"
    failed=$((failed + 1))
  fi
done
for reject_file in "$TESTS_DIR"/reject/*.core.st; do
  reject_name=$(basename "$reject_file")
  if [ "${reject_entries[$reject_name]+present}" != present ]; then
    echo "FAIL: reject/$reject_name is missing from REJECTS"
    failed=$((failed + 1))
  fi
done
for entry in "${REJECTS[@]}"; do
  f="${entry%%|*}"; msg="${entry#*|}"
  out="$WORK_DIR/reject_${f%.core.st}"
  mkdir -p "$out"
  run "$STRATA" coreToGoto --output-dir "$out" --program-name main \
    "$TESTS_DIR/reject/$f" > "$out.log" 2>&1
  rc=$?
  if [ "$rc" -ne 4 ]; then
    echo "FAIL: reject/$f: exit code $rc, expected 4"; tail -3 "$out.log"
    failed=$((failed + 1))
  elif ! reject_message_matches "$msg" "$out.log"; then
    echo "FAIL: reject/$f: message not matched: $msg"; tail -3 "$out.log"
    failed=$((failed + 1))
  else
    echo "OK:   reject/$f"; passed=$((passed + 1))
  fi
done

# Malformed source remains a user error rather than a CBMC limitation or an
# internal translation failure.
input_file="$TESTS_DIR/invalid_unresolved_exit.core.st"
input_out="$WORK_DIR/invalid_unresolved_exit"
mkdir -p "$input_out"
run "$STRATA" coreToGoto --output-dir "$input_out" --program-name main \
  "$input_file" > "$input_out.log" 2>&1
rc=$?
if [ "$rc" -ne 1 ]; then
  echo "FAIL: invalid_unresolved_exit.core.st: exit code $rc, expected 1"
  tail -3 "$input_out.log"
  failed=$((failed + 1))
elif ! grep -qF 'exit label "missing" does not match any enclosing block' "$input_out.log"; then
  echo "FAIL: invalid_unresolved_exit.core.st: diagnostic not found"
  tail -3 "$input_out.log"
  failed=$((failed + 1))
else
  echo "OK:   invalid_unresolved_exit.core.st"
  passed=$((passed + 1))
fi

# User data that copies a rejection after a source-position delimiter must not
# relabel an unrelated translation failure as a known limitation. A procedure
# that also contains a rejected operation reports that rejection instead
# (reject/refusal_before_internal_error.core.st).
internal_file="$TESTS_DIR/internal_diagnostic_spoof.core.st"
internal_out="$WORK_DIR/internal_diagnostic_spoof"
mkdir -p "$internal_out"
run "$STRATA" coreToGoto --output-dir "$internal_out" --program-name main \
  "$internal_file" > "$internal_out.log" 2>&1
rc=$?
if [ "$rc" -ne 3 ]; then
  echo "FAIL: internal_diagnostic_spoof.core.st: exit code $rc, expected 3"
  tail -3 "$internal_out.log"
  failed=$((failed + 1))
elif ! grep -qF '[toGotoExprCtx] Not yet implemented' "$internal_out.log"; then
  echo "FAIL: internal_diagnostic_spoof.core.st: internal diagnostic not found"
  tail -3 "$internal_out.log"
  failed=$((failed + 1))
else
  echo "OK:   internal_diagnostic_spoof.core.st"
  passed=$((passed + 1))
fi

# The Laurel all-procedures route reports the same known limitation.
laurel_file="$TESTS_DIR/reject/non_ascii_unused_local.lr.st"
laurel_out="$WORK_DIR/reject_non_ascii_unused_local_laurel"
mkdir -p "$laurel_out"
(
  cd "$laurel_out" || exit 1
  run "$STRATA" laurelAnalyzeToGoto "$laurel_file"
) > "$laurel_out.log" 2>&1
rc=$?
laurel_msg="string constants with non-ASCII code points are not supported by the CBMC 6.11 translation"
if [ "$rc" -ne 4 ]; then
  echo "FAIL: reject/non_ascii_unused_local.lr.st: exit code $rc, expected 4"
  tail -3 "$laurel_out.log"
  failed=$((failed + 1))
elif ! grep -qF "$laurel_msg" "$laurel_out.log"; then
  echo "FAIL: reject/non_ascii_unused_local.lr.st: message not found: $laurel_msg"
  tail -3 "$laurel_out.log"
  failed=$((failed + 1))
else
  echo "OK:   reject/non_ascii_unused_local.lr.st"
  passed=$((passed + 1))
fi

# Generated Laurel frame postconditions quantify over the user-defined `Field`
# type. CBMC cannot encode that binder, so the helper body stays uninterpreted
# with a warning rather than making the all-procedures translation fail.
for f in frame_unused_writer.lr.st frame_used_writer.lr.st; do
  out="$WORK_DIR/${f%.lr.st}"
  mkdir -p "$out"
  (
    cd "$out" || exit 1
    run "$STRATA" laurelAnalyzeToGoto "$TESTS_DIR/$f"
  ) > "$out.log" 2>&1
  rc=$?
  if [ "$rc" -ne 0 ]; then
    echo "FAIL: $f: exit code $rc, expected 0"
    tail -5 "$out.log"
    failed=$((failed + 1))
  elif ! grep -qF "universal quantifier binder type Field cannot be encoded" "$out.log"; then
    echo "FAIL: $f: missing unsupported-Field warning"
    tail -5 "$out.log"
    failed=$((failed + 1))
  elif [ ! -f "$out/${f%.st}.symtab.json" ] || [ ! -f "$out/${f%.st}.goto.json" ]; then
    echo "FAIL: $f: GOTO JSON files were not written"
    failed=$((failed + 1))
  else
    echo "OK (translation policy only): $f"
    passed=$((passed + 1))
    translation_only=$((translation_only + 1))
  fi
done

echo ""
echo "Results: $passed checks passed ($translation_only translation-only Field policy, $tracked_upstream upstream capability), $failed failed"
[ "$failed" -eq 0 ]
