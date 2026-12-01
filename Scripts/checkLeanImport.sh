#!/bin/sh
# Check to identify modules that inadvertently import all of Lean.
# We want to encourage only importing parts of Lean when needed.

LINT_DIR="${1:-.}"

# Skip .lake/, where Lake keeps the sources of dependencies it fetches.
! (find "$LINT_DIR" -name .lake -prune -o -name "*.lean" -type f -print0 | xargs -0 grep -E -n '^import Lean$')