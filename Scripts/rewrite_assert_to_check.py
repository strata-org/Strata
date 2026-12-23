# Copyright Strata Contributors
#
# SPDX-License-Identifier: Apache-2.0 OR MIT

"""Rewrite the written `assert` statements of test and corpus programs to `check`.

`check` is an assertion that is checked and is not assumed afterwards: the meaning a written
`assert` has had so far. The test and corpus programs are moved to `check`, so that their
results stay the same when the meaning of `assert` changes.

Scope: files under StrataTest/, StrataTestExtra/, StrataLaurel/Tests/, StrataCortex/Tests/ and
Examples/, except
the files listed in KEEP.
- `.st` files: every `assert` statement keyword of the program text.
- `.lean` files:
  - `#strata ... #end` blocks that open `program Core` or `program Laurel`: every `assert`
    statement keyword;
  - string literals: every `assert` statement keyword when the string holds a program (it
    mentions `procedure` or `program `), otherwise the labeled ones (`assert [l]: e`) and
    those at the start of a line or after `{` or `;`;
  - Lean code that builds statements: `Statement.assert`, `Cmd.assert`, `HasPassiveCmds.assert`
    (optionally qualified by `Core.` or `Imperative.`), `.cmd (.assert`, `.cmd (.cmd (.assert`,
    a command built with a literal or fresh label (`.assert "l" e md`, `.assert (← ..) e md`;
    not in the Cortex tests, whose commands are Cortex's own IR), and the Laurel node
    `.Assert c s`, which gets the `checkOnly` argument `true` (an existing `false` becomes
    `true`).
- In program text, a `// ^^^` annotation line that points into a rewritten line has its carets
  moved left by the length difference of the two keywords.

Not rewritten: comments and doc comments (so `#guard_msgs` goldens are left alone), labels such
as `[check]`, quoted names (`|assert|`), identifiers that contain `assert`, trace events, match
arms (lines that start with `|`), theorem statements, and the equation `Cmd.assert ... =
.event .assert ...`.

The rewrite is deterministic (files are visited in sorted order) and idempotent: a second run
changes nothing.

Usage, from the repository root:

    python3 Scripts/rewrite_assert_to_check.py [ROOT]           # rewrite in place
    python3 Scripts/rewrite_assert_to_check.py [ROOT] --check   # list the files it would change

ROOT defaults to the repository that holds this script.

Reproducing the rewrite commit ("chore: rewrite written asserts in tests and corpus to check")
from mainline 6e8a4a5bc, whose test and corpus files are those of the commit's parent:

    git worktree add --detach /tmp/rewrite-base 6e8a4a5bc
    python3 Scripts/rewrite_assert_to_check.py /tmp/rewrite-base
    git -C /tmp/rewrite-base diff > /tmp/rewrite.diff
    git diff HEAD~1 HEAD -- StrataTest StrataTestExtra StrataLaurel/Tests StrataCortex/Tests Examples \\
      | diff - /tmp/rewrite.diff && echo same

(with HEAD at the rewrite commit).
"""

import re
import sys
from pathlib import Path

DIRS = ["StrataTest", "StrataTestExtra", "StrataLaurel/Tests", "StrataCortex/Tests", "Examples"]

# Tests whose written `assert` is the point of the test, left as they are: the surface tests of
# `check` (an `assert` beside a `check`, an assertion labeled `check`) and the tests that pin the
# meaning of `assert` as checked, then assumed.
KEEP = {
    "StrataTest/Languages/Core/Tests/CheckOnlyRoundTripTest.lean",
    "StrataTest/Languages/Core/Tests/CheckIdentRoundTripTest.lean",
    "StrataLaurel/Tests/UnitTests/CheckOnlyRoundTripTest.lean",
    "StrataTest/DL/Imperative/AssertCheckAssumeTest.lean",
    "StrataTest/Languages/Core/Tests/AssertAssumedByLaterTest.lean",
    "StrataTest/Languages/Core/Tests/BugFindingQualifierTest.lean",
    "StrataTest/Languages/Core/Tests/CounterexampleAssumedAssertTest.lean",
    "StrataTest/Languages/Core/Tests/ReaskWithoutAssumedAssertsTest.lean",
    "StrataTest/Languages/Core/Tests/CheckMeaningTest.lean",
    "StrataTest/Languages/Core/Tests/InterpreterEvalTest.lean",
    "StrataTestExtra/Languages/Core/testdata/LeanVCGen/LeanVCGenCheckMeaning.core.st",
    # A message string that says `assert` in prose, not program text.
    "StrataTestExtra/Languages/Go/TestGen.lean",
}

OLD, NEW = "assert", "check"
SHIFT = len(OLD) - len(NEW)

# The statement keyword: not part of a name, a quoted name, a field or a string.
KW = re.compile(r"(?<![\w$|.(#'\"`\\])assert(?=[ \t\[(])")
LABELED = re.compile(r"(?<![\w$|.(#'\"`\\])assert(?=\s*\[)")
# A keyword at the start of a line or after `{` or `;`.
STMT = re.compile(r"(?m)(^[ \t]*|[{;][ \t]*)assert(?=[ \t\[(])")
# Lean code that builds an assert statement or command.
BUILD = re.compile(
    r"\b((?:Core\.|Imperative\.)?(?:Statement|Cmd|HasPassiveCmds)\.)assert\b(?!['_])"
    r"|(\.cmd \((?:\.cmd \()?\.)assert\b(?=\s)")
# A command built with a literal or fresh label: `.assert "l" e md`, `.assert (← ..) e md`.
LABELED_BUILD = re.compile(r"((?<![\w.])\.)assert(?= (?:\"|\(← ))")
# Cortex's own IR (Cortex.Cmd, Wire.Cmd) is not Core or Laurel program text.
CORTEX_DIRS = ("StrataCortex/Tests/", "StrataTest/Languages/Cortex/")
LAUREL_ASSERT = re.compile(r"(?<![\w.])\.Assert(?=[ \t])")


def segments(s):
    """Split Lean source into (kind, start, end) segments.

    Kinds: code, comment (line or block), doc, string (including raw strings), strata
    (a `#strata ... #end` block).
    """
    i, n, cs, out = 0, len(s), 0, []

    def push(k, a, b):
        if b > a:
            out.append((k, a, b))

    def word_start(p):
        return p == 0 or not (s[p - 1].isalnum() or s[p - 1] in "_.")

    while i < n:
        if s.startswith("/-", i):
            k = "doc" if s.startswith("/--", i) or s.startswith("/-!", i) else "comment"
            d, j = 1, i + 2
            while j < n and d > 0:
                if s.startswith("/-", j):
                    d, j = d + 1, j + 2
                elif s.startswith("-/", j):
                    d, j = d - 1, j + 2
                else:
                    j += 1
            push("code", cs, i)
            push(k, i, j)
            i = cs = j
            continue
        if s.startswith("--", i):
            j = s.find("\n", i)
            j = n if j < 0 else j
            push("code", cs, i)
            push("comment", i, j)
            i = cs = j
            continue
        m = re.match(r'r(#*)"', s[i:i + 10])
        if m and word_start(i):
            end = '"' + m.group(1)
            j = s.find(end, i + len(m.group(0)))
            j = n if j < 0 else j + len(end)
            push("code", cs, i)
            push("string", i, j)
            i = cs = j
            continue
        if (s.startswith("#strata", i) and i + 7 < n and s[i + 7] in " \t\n"
                and word_start(i)):
            m = re.compile(r"#end\b").search(s, i)
            j = n if not m else m.end()
            push("code", cs, i)
            push("strata", i, j)
            i = cs = j
            continue
        if s[i] == '"':
            j = i + 1
            while j < n and s[j] != '"':
                j += 2 if s[j] == "\\" else 1
            j += 1
            push("code", cs, i)
            push("string", i, j)
            i = cs = j
            continue
        if s[i] == "'" and i + 2 < n and (s[i + 2] == "'" or s[i + 1] == "\\"):
            j = s.find("'", i + 2 if s[i + 1] == "\\" else i + 1)
            if 0 < j and j - i < 8:
                i = j + 1
                continue
        i += 1
    push("code", cs, n)
    return out


def code_end(line):
    """Index where a `//` comment starts outside string literals, or the line length."""
    i, n, q = 0, len(line), False
    while i < n:
        c = line[i]
        if q:
            if c == "\\":
                i += 2
                continue
            if c == '"':
                q = False
        elif c == '"':
            q = True
        elif line.startswith("//", i):
            return i
        i += 1
    return n


def is_annotation(line):
    b = line.lstrip()
    return b.startswith("//") and "^" in b


def remap(col, starts):
    """Column `col` after each keyword at `starts` lost SHIFT characters."""
    return col - sum(SHIFT for k in starts if col >= k + len(OLD))


def rewrite_program(text):
    """Rewrite the statement keywords of program text and move the annotation carets."""
    lines = text.split("\n")
    count, starts = 0, {}
    for i, line in enumerate(lines):
        if line.lstrip().startswith("//"):
            continue
        cut = code_end(line)
        ks = [m.start() for m in KW.finditer(line[:cut])]
        if ks:
            lines[i] = KW.sub(NEW, line[:cut]) + line[cut:]
            starts[i] = ks
            count += len(ks)
    for i, line in enumerate(lines):
        if not is_annotation(line):
            continue
        t = i - 1
        while t >= 0 and (lines[t].lstrip().startswith("//") or not lines[t].strip()):
            t -= 1
        if t < 0 or t not in starts:
            continue
        lead = len(line) - len(line.lstrip())
        body = line[lead + 2:]
        j = body.find("^")
        k = j
        while k < len(body) and body[k] == "^":
            k += 1
        s, e = lead + 2 + j, lead + 2 + k
        ns, ne = remap(s, starts[t]), remap(e, starts[t])
        if (ns, ne) == (s, e) or ns < lead + 2:
            continue
        lines[i] = (line[:lead + 2] + body[:j][:ns - lead - 2].ljust(ns - lead - 2)
                    + "^" * (ne - ns) + body[k:])
    return "\n".join(lines), count


def rewrite_string(t):
    """A string literal: all keywords of a program, else those in statement position."""
    if "procedure" in t or "program " in t:
        return KW.subn(NEW, t)
    t, n1 = LABELED.subn(NEW, t)
    t, n2 = STMT.subn(lambda m: m.group(1) + NEW, t)
    return t, n1 + n2


def skip_arg(s, i):
    """End of the Lean argument that starts at `s[i]` (an atom or a bracketed term)."""
    pairs = {"(": ")", "⟨": "⟩", "[": "]", "{": "}"}
    if s[i] in pairs:
        depth, j = 0, i
        while j < len(s):
            if s[j] in pairs:
                depth += 1
            elif s[j] in pairs.values():
                depth -= 1
                if depth == 0:
                    return j + 1
            j += 1
        return -1
    j = i
    while j < len(s) and (s[j].isalnum() or s[j] in "_.'"):
        j += 1
    return j if j > i else -1


def rewrite_laurel_assert(line):
    """`.Assert c s` and `.Assert c s false` become `.Assert c s true`."""
    out, last, count = [], 0, 0
    for m in LAUREL_ASSERT.finditer(line):
        if m.start() < last:
            continue
        p, ok = m.end(), True
        for _ in range(2):
            while p < len(line) and line[p] in " \t":
                p += 1
            q = skip_arg(line, p) if p < len(line) else -1
            if q < 0:
                ok = False
                break
            p = q
        if not ok:
            continue
        rest = line[p:]
        if rest.startswith(" false") and not re.match(r" false[\w']", rest):
            out.append(line[last:p] + " true")
            last = p + len(" false")
            count += 1
        elif re.match(r"\s*([,)⟩\]}]|$)", rest):
            out.append(line[last:p] + " true")
            last = p
            count += 1
    out.append(line[last:])
    return "".join(out), count


def rewrite_code(t, cortex):
    lines = t.split("\n")
    count = 0
    for i, line in enumerate(lines):
        if (line.lstrip().startswith("|") or "theorem" in line
                or ".event .assert" in line):
            continue
        line, c1 = BUILD.subn(lambda m: next(g for g in m.groups() if g) + NEW, line)
        if not cortex:
            line, c3 = LABELED_BUILD.subn(lambda m: m.group(1) + NEW, line)
            c1 += c3
        line, c2 = rewrite_laurel_assert(line)
        lines[i] = line
        count += c1 + c2
    return "\n".join(lines), count


def rewrite_lean(s, cortex=False):
    out, total = [], 0
    for k, a, b in segments(s):
        t = s[a:b]
        n = 0
        if k == "strata":
            if "program Core" in t[:200] or "program Laurel" in t[:200]:
                t, n = rewrite_program(t)
        elif k == "string":
            t, n = rewrite_string(t)
        elif k == "code":
            # One character of lookahead, so that `.assert "l"` sees its string label.
            t, n = rewrite_code(t + s[b:b + 1], cortex)
            t = t[:len(t) - len(s[b:b + 1])]
        total += n
        out.append(t)
    return "".join(out), total


def rewrite_file(path, rel):
    s = path.read_text()
    if path.suffix == ".lean":
        return rewrite_lean(s, rel.startswith(CORTEX_DIRS))
    if path.name.endswith(".st"):
        return rewrite_program(s)
    return s, 0


def files(root):
    found = []
    for d in DIRS:
        base = root / d
        if base.is_dir():
            found += [p for p in base.rglob("*")
                      if p.is_file() and ".lake" not in p.parts
                      and p.relative_to(root).as_posix() not in KEEP
                      and (p.suffix == ".lean" or p.name.endswith(".st"))]
    return sorted(found)


def main():
    args = sys.argv[1:]
    dry = "--check" in args
    args = [a for a in args if a != "--check"]
    root = Path(args[0]) if args else Path(__file__).resolve().parent.parent
    changed = 0
    for p in files(root):
        new, n = rewrite_file(p, p.relative_to(root).as_posix())
        if n and new != p.read_text():
            changed += 1
            print(f"{p.relative_to(root).as_posix()}: {n}")
            if not dry:
                p.write_text(new)
    print(f"{changed} files {'would change' if dry else 'changed'}")
    sys.exit(1 if dry and changed else 0)


if __name__ == "__main__":
    main()
