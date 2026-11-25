#!/usr/bin/env bash
# Verifies the repository's Core programs with contextual rewriting off and on, under
# `--vcgen symexec` and `--vcgen wp`, and reports the goals the phase proves and every
# verdict that changes.
#
# The programs are the `.core.st` files under `Examples/` and `StrataTest/`, and the programs
# the Lean files under `StrataTest/` and `StrataTestExtra/` write between a `#strata` line and
# a `#end` line, whose first line is `program Core;`. A test may verify such a program under
# options of its own; here each is verified under the default options, four times: in the
# default order, which runs the phase, and with `--phases` naming that order without
# `contextualRewrite`, under each VC generator. `--display-phases` gives the default order.
#
# A program whose run fails with the phase off and with it on (a parse or type error, a
# program its test expects to be rejected, a body the VC generator does not handle) is
# counted as failed and not compared, and so is one that runs out of time both times. For
# the others, the verdict lines of the two runs (`<file>(<position>) [<label>]: <verdict>`)
# are compared, and so is whether the run failed or ran out of time. The script prints, for
# each VC generator, the programs compared, the checks (asserts and covers) they have, the
# goals the phase proves (`ContextualRewrite.proved`), and the verdicts that change; then
# each change. A change is expected only in a mode that
# trusts its paths to be satisfiable (`--check-mode deductiveAssumingSatisfiablePaths`),
# where a goal on a path the phase finds dead passes instead of failing.
#
# It exits with status 1 if a verdict changes.
#
# Usage: Scripts/contextual_rewrite_before_after.sh [strataLaurel-binary] [-- verify flags]
#   The binary defaults to .lake/build/bin/strataLaurel; build it with `lake build
#   strataLaurel`. Flags after `--` are passed to every run (e.g. `--check-mode ...`).
#   cvc5 must be on PATH.
#   JOBS=N runs N verifications at a time (default: half the number of CPUs).
#   RUN_TIMEOUT=S stops a run after S seconds (default: 120).
#   KEEP=DIR keeps the extracted programs and the output of every run in DIR.
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
bin=$root/.lake/build/bin/strataLaurel
if [[ $# -gt 0 && $1 != -- ]]; then bin=$(realpath "$1"); shift; fi
if [[ $# -gt 0 && $1 == -- ]]; then shift; fi
extra=("$@")
[[ -x $bin ]] || { echo "error: $bin not found; run 'lake build strataLaurel'" >&2; exit 2; }
command -v cvc5 > /dev/null || { echo "error: cvc5 is not on PATH" >&2; exit 2; }
jobs=${JOBS:-$(( ($(nproc) + 1) / 2 ))}
run_timeout=${RUN_TIMEOUT:-120}

if [[ -n ${KEEP:-} ]]; then work=$KEEP; mkdir -p "$work"; else
  work=$(mktemp -d); trap 'rm -rf "$work"' EXIT; fi
mkdir -p "$work/programs" "$work/runs"

# The programs: the files as they are, and the embedded ones written out, each named after
# the file it comes from and its position there.
cd "$root"
find Examples StrataTest -name '*.core.st' -not -path '*/expected/*' | sort |
  while read -r f; do cp "$f" "$work/programs/$(echo "$f" | tr '/' '~')"; done
find StrataTest StrataTestExtra -name '*.lean' | sort | while read -r f; do
  awk -v out="$work/programs/$(echo "$f" | tr '/' '~')" '
    inside && /^#end/ { inside = 0; close(file); next }
    inside { print > file; next }
    pending && /^program Core;/ { inside = 1; n++; file = out "~" n ".core.st"; print > file }
    { pending = ($0 ~ /^#strata[ \t]*$/) }' "$f"
done
count=$(find "$work/programs" -name '*.core.st' | wc -l)
echo "Verifying $count programs, $jobs at a time." >&2

# The default order of `--vcgen $1` under the flags of every run, without `contextualRewrite`,
# comma-separated. Fails if the default order has no such phase.
off_phases() {
  local order
  order=$("$bin" verify --vcgen "$1" ${extra[@]+"${extra[@]}"} --display-phases |
    sed -nE 's/^ *--phases ([^ ]+)$/\1/p')
  [[ ,$order, == *,contextualRewrite,* ]] || {
    echo "error: the default order of --vcgen $1 has no contextualRewrite phase: $order" >&2
    exit 2; }
  tr ',' '\n' <<< "$order" | grep -vx contextualRewrite | paste -sd, -
}
phases_off_symexec=$(off_phases symexec)
phases_off_wp=$(off_phases wp)

# One run, with `--phases phases` if `phases` is not empty and otherwise with `--vcgen vcgen`
# (the two flags are refused together): the status (`ok`, `failed` or `timeout`), the phase's
# count of proved goals, and the verdict lines with the file name dropped.
run_one() {
  local program=$1 vcgen=$2 phases=$3 out=$4
  shift 4
  local status=ok flags=(--vcgen "$vcgen")
  if [[ -n $phases ]]; then flags=(--phases "$phases"); fi
  timeout "$run_timeout" "$bin" verify "${flags[@]}" --profile \
    "$@" "$program" > "$out.log" 2>&1 || {
      if [[ $? -eq 124 ]]; then status=timeout; else status=failed; fi; }
  # A run that reports results and then fails (a goal failed, for instance) still compares.
  local verdicts
  verdicts=$(grep -E '^[^ ].*\([0-9]+, [0-9]+\) \[[^]]*\]: ' "$out.log" |
    sed -E 's/^[^(]*\(/(/' | sort || true)
  if [[ $status == failed && -n $verdicts ]]; then status=ok; fi
  printf '%s\n' "$verdicts" > "$out.verdicts"
  local proved
  proved=$(sed -nE 's/^\[statistics\] ContextualRewrite\.proved: ([0-9]+)$/\1/p' "$out.log")
  echo "$status ${proved:-0}" > "$out.status"
}

# The four runs of one program, and one line per VC generator comparing the two settings:
# `vcgen program status-off status-on goals proved changed`.
compare_one() {
  local program=$1 name vcgen
  shift
  name=$(basename "$program" .core.st)
  for vcgen in symexec wp; do
    local off=$work/runs/$name.$vcgen.off on=$work/runs/$name.$vcgen.on
    local phases_off=phases_off_$vcgen
    run_one "$program" "$vcgen" "${!phases_off}" "$off" "$@"
    run_one "$program" "$vcgen" "" "$on" "$@"
    local s_off s_on proved goals changed
    read -r s_off _ < "$off.status"
    read -r s_on proved < "$on.status"
    goals=$(grep -c . "$off.verdicts" || true)
    # The checks whose verdict line differs, counted once whether the line is missing, new, or
    # changed: the distinct `(<position>) [<label>]` of the lines only one run has.
    changed=$(diff "$off.verdicts" "$on.verdicts" |
      sed -nE 's/^[<>] (\([^)]*\) \[[^]]*\]): .*/\1/p' | sort -u | wc -l || true)
    if [[ $s_off != "$s_on" ]]; then changed=$(( changed + 1 )); fi
    echo "$vcgen $name $s_off $s_on $goals $proved $changed"
  done
}
export -f run_one compare_one
export bin work run_timeout phases_off_symexec phases_off_wp

find "$work/programs" -name '*.core.st' -print0 | sort -z |
  xargs -0 -P "$jobs" -I{} bash -c 'compare_one "$@"' _ {} ${extra[@]+"${extra[@]}"} \
  > "$work/results"

status=0
for vcgen in symexec wp; do
  awk -v vcgen="$vcgen" '$1 == vcgen {
      if ($3 != "ok" && $4 != "ok" && $3 == $4) { failed++; next }
      compared++; goals += $5; proved += $6; changed += $7; programs += ($7 > 0) }
    END { printf "--vcgen %s: %d programs compared (%d more failed or ran out of time " \
            "in both runs), %d checks, %d goals proved by the phase, %d verdicts changed " \
            "in %d programs\n",
            vcgen, compared, failed, goals, proved, changed, programs }' "$work/results"
done
changes=$(awk '$7 > 0' "$work/results" | sort)
if [[ -n $changes ]]; then
  status=1
  echo
  echo "Verdict changes (off, then on):"
  while read -r vcgen name s_off s_on _; do
    echo "--vcgen $vcgen $name: run $s_off, then $s_on"
    diff "$work/runs/$name.$vcgen.off.verdicts" "$work/runs/$name.$vcgen.on.verdicts" |
      grep '^[<>]' | sed 's/^/  /' || true
  done <<< "$changes"
fi
exit $status
