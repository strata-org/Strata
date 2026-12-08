#!/bin/sh
# Check to identify modules that inadvertently import all of Lean.
# We want to encourage only importing parts of Lean when needed.

LINT_DIR="${1:-.}"

# A single recursive grep, so its exit status covers every file: 0 when a line
# matches, 1 when none does, 2 on an error. Skip .lake/, where Lake keeps the
# sources of dependencies it fetches.
status=0
grep -r -n -E --include='*.lean' --exclude-dir=.lake '^import Lean$' "$LINT_DIR" || status=$?
case $status in
  0) echo "Error: the files above import all of Lean; import only the parts needed." >&2
     exit 1 ;;
  1) exit 0 ;;
  *) echo "Error: grep failed while scanning $LINT_DIR." >&2
     exit 2 ;;
esac
