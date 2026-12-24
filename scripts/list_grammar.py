# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""scripts/list_grammar.py: the one grammar of the proof lists
(scripts/main-theorems.txt, main-statements.txt, main-unproved.txt,
main-external.txt and, with three fields, main-proved.txt), applied by
every reader: scripts/main-theorems.sh runs this script on a list before
its own `read -r` loop, and scripts/tracker/externalrows.py (and so the
tracker's theorem-proofs.py) imports `read`.

A list is UTF-8 text whose lines end at `\\n` only. Each line holds only
spaces, tabs and printable characters that are not whitespace: a line
with any other character (the `\\r` of a CRLF line end, a non-breaking
space, a control character) is refused, comment lines included, so the
shell's field splitting (on spaces and tabs) and this reader's agree. A
line that is blank, or whose first field starts with `#`, is skipped;
every other line has exactly FIELDS fields, separated by runs of spaces
and tabs, and no two lines share their second field (the name).

  python3 -I scripts/list_grammar.py PATH FIELDS

Exit status 0 if the list is of this grammar, else 2, with the reason on
stderr. This script imports nothing but the standard library, so a copy
of scripts/ that holds main-theorems.sh needs only it beside it.
"""
import re
import sys

SEP = re.compile(r"[ \t]+")


def read(path, fields=2):
    """The lines of the list at `path`, each a tuple of its `fields`
    fields, in order; ValueError (or OSError) if it is not of the
    grammar."""
    with open(path, "rb") as f:
        raw = f.read()
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as e:
        raise ValueError(f"{path}: not UTF-8 ({e})") from e
    out = []
    for i, line in enumerate(text.split("\n"), 1):
        bad = [c for c in line if c not in " \t" and (c.isspace() or not c.isprintable())]
        if bad:
            raise ValueError(f"{path}:{i}: a line with the character {bad[0]!r}, which the lists' grammar refuses"
                             " (fields are separated by spaces and tabs; lines end at a line feed)")
        w = [x for x in SEP.split(line) if x]
        if not w or w[0].startswith("#"):
            continue
        if len(w) != fields:
            raise ValueError(f"{path}:{i}: malformed line (want {fields} fields): {line.rstrip()!r}")
        if any(x[1] == w[1] for x in out):
            raise ValueError(f"{path}:{i}: {w[1]} listed twice")
        out.append(tuple(w))
    return out


def main(argv):
    if len(argv) != 2 or argv[1] not in ("2", "3"):
        print("usage: list_grammar.py PATH 2|3", file=sys.stderr)
        return 2
    try:
        read(argv[0], int(argv[1]))
    except (OSError, ValueError) as e:
        print(f"list_grammar: {e}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
