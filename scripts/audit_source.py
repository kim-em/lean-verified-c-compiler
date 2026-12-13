"""Textual audit for forbidden constructs in Lean sources (PLAN.md, *Proofs*).

Lexes Lean well enough to ignore comments (nested block comments, line
comments), string literals (including raw strings; interpolated strings are
scanned inside their `{...}` holes), character literals, «quoted»
identifiers and `name literals, then looks for forbidden words in what is
left. The FFI-binding attribute's name is also searched for in the raw
source (RAW_FORBIDDEN), comments and strings included. Exits 1 if any is found, 2 if a file cannot be read.

Usage: python3 -I scripts/audit_source.py FILE...
"""
import re
import sys

# Lean identifier boundaries: identifiers may contain letters, digits, `_`,
# `'`, `!`, `?` and `.` (namespaces), so `extern'` and `sorry?` are names.
_L = r"(?<![\w'!?.])"
_R = r"(?![\w'!?])"
FORBIDDEN = [
    (_L + r"sorry" + _R, "sorry"),
    (_L + r"admit" + _R, "admit"),
    (_L + r"axiom" + _R, "axiom"),
    (_L + r"extern" + _R, "extern"),
    (_L + r"implemented_by" + _R, "implemented_by"),
]

IDENT = re.compile(r"[\w.'!?]")

# The FFI-binding attribute's name must not occur anywhere in a Lean file,
# comments, docstrings, strings and name literals included (PLAN.md,
# *Proofs*; PR 10's third review): it is matched in the raw source, as a
# word (`L.externs` and `external` are other words; `extern'` is not).
RAW_FORBIDDEN = [(r"(?<![A-Za-z0-9_])" + "ext" + r"ern(?![A-Za-z0-9_])", "ext" + "ern (anywhere)")]


def strip(src: str) -> str:
    out = []
    i, n = 0, len(src)

    def keep_newlines(text):
        out.append("\n" * text.count("\n"))

    def skip_string(i, interpolated):
        # src[i] == '"'; returns index after the closing quote.
        j = i + 1
        while j < n:
            c = src[j]
            if c == "\\":
                j += 2
                continue
            if c == '"':
                keep_newlines(src[i:j])
                return j + 1
            if interpolated and c == "{":
                keep_newlines(src[i:j])
                j = scan(j + 1, close="}")
                i = j - 1
                continue
            j += 1
        keep_newlines(src[i:j])
        return j

    def scan(i, close=None):
        depth = 0
        while i < n:
            c = src[i]
            if close and depth == 0 and c == close:
                return i + 1
            if src.startswith("/-", i):
                d, j = 1, i + 2
                while j < n and d:
                    if src.startswith("/-", j):
                        d, j = d + 1, j + 2
                    elif src.startswith("-/", j):
                        d, j = d - 1, j + 2
                    else:
                        j += 1
                keep_newlines(src[i:j])
                out.append(" ")  # a comment separates tokens
                i = j
                continue
            if src.startswith("--", i):
                j = src.find("\n", i)
                i = n if j < 0 else j
                continue
            m = re.match(r'r(#*)"', src[i:])
            if m and (i == 0 or not IDENT.match(src[i - 1])):
                end = '"' + m.group(1)
                j = src.find(end, i + len(m.group(0)))
                j = n if j < 0 else j + len(end)
                keep_newlines(src[i:j])
                i = j
                continue
            if c == '"':
                interp = i >= 2 and src[i - 1] == "!" and src[i - 2] in "sfm"
                i = skip_string(i, interp)
                continue
            if c == "'" and (i == 0 or not IDENT.match(src[i - 1])):
                m = re.match(r"'(\\.[^']*|[^\\'])'", src[i:])
                if m:
                    i += len(m.group(0))
                    continue
            if c == "«":  # «quoted identifier»
                j = src.find("»", i)
                i = n if j < 0 else j + 1
                continue
            if c == "`":
                m = re.match(r"`+[\w.'«»]+", src[i:])
                if m:
                    i += len(m.group(0))
                    continue
            if c in "({[":
                depth += 1
            elif c in ")}]" and depth > 0:
                depth -= 1
            out.append(c)
            i += 1
        return i

    scan(0)
    return "".join(out)


def main(paths):
    status = 0
    for p in paths:
        try:
            with open(p, encoding="utf-8") as f:
                src = f.read()
        except OSError as e:
            print(f"audit: cannot read {p}: {e}", file=sys.stderr)
            return 2
        for pat, what in RAW_FORBIDDEN:
            for m in re.finditer(pat, src):
                line = src.count("\n", 0, m.start()) + 1
                print(f"audit: {p}:{line}: {what}", file=sys.stderr)
                status = 1
        code = strip(src)
        for pat, what in FORBIDDEN:
            for m in re.finditer(pat, code):
                line = code.count("\n", 0, m.start()) + 1
                print(f"audit: {p}:{line}: {what}", file=sys.stderr)
                status = 1
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
