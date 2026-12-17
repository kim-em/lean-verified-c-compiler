# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""scripts/tracker/tomlsubset.py: a reader for the subset of TOML that the
tracker's tables use (programs.toml, unblockers.toml; docs/TRACKER.md).

The standard library's tomllib needs Python 3.11, and the tracker runs on
older systems (Amazon Linux 2023's Python is 3.9), so this reads what the
tables need and refuses everything else:
  - comments (# to the end of a line, outside strings) and blank lines;
  - [[name]]: a new table, appended to the array `name`;
  - key = value, where key is [A-Za-z0-9_-]+ and value is a basic string
    ("...", with the escapes \\\\ \\" \\n \\t \\uXXXX), an integer, true or
    false, or an array of these, which may span lines and end with a
    trailing comma.
A key repeated in one table, a key outside any [[table]], and anything
else is a TomlError. tests/tracker_test.py checks that it reads the
tables as tomllib does, where tomllib exists."""
import re


class TomlError(ValueError):
    pass


KEY = re.compile(r"[A-Za-z0-9_-]+")
INT = re.compile(r"[+-]?(0|[1-9](_?[0-9])*)")
ESCAPES = {"\\": "\\", '"': '"', "n": "\n", "t": "\t", "b": "\b", "f": "\f", "r": "\r"}


class _Reader:
    def __init__(self, text):
        self.s = text
        self.i = 0
        self.line = 1

    def err(self, msg):
        raise TomlError(f"line {self.line}: {msg}")

    def peek(self):
        return self.s[self.i] if self.i < len(self.s) else ""

    def skip_ws(self, newlines=False):
        while self.i < len(self.s):
            c = self.s[self.i]
            if c in " \t":
                self.i += 1
            elif c == "#":
                while self.i < len(self.s) and self.s[self.i] != "\n":
                    self.i += 1
            elif newlines and c in "\r\n":
                if c == "\n":
                    self.line += 1
                self.i += 1
            else:
                break

    def end_of_line(self):
        self.skip_ws()
        c = self.peek()
        if c == "\r":
            self.i += 1
            c = self.peek()
        if c == "\n":
            self.i += 1
            self.line += 1
        elif c:
            self.err(f"unexpected {c!r} at the end of a line")

    def string(self):
        self.i += 1
        out = []
        while True:
            c = self.peek()
            if not c or c == "\n":
                self.err("unterminated string")
            self.i += 1
            if c == '"':
                return "".join(out)
            if c == "\\":
                e = self.peek()
                self.i += 1
                if e in ESCAPES:
                    out.append(ESCAPES[e])
                elif e == "u" and re.fullmatch(r"[0-9A-Fa-f]{4}", self.s[self.i:self.i + 4]):
                    out.append(chr(int(self.s[self.i:self.i + 4], 16)))
                    self.i += 4
                else:
                    self.err(f"unsupported escape \\{e}")
            elif ord(c) < 0x20 and c != "\t":
                self.err("control character in a string")
            else:
                out.append(c)

    def value(self):
        c = self.peek()
        if c == '"':
            if self.s.startswith('"""', self.i):
                self.err("multi-line strings are not supported")
            return self.string()
        if c == "[":
            self.i += 1
            items = []
            while True:
                self.skip_ws(newlines=True)
                if self.peek() == "]":
                    self.i += 1
                    return items
                items.append(self.value())
                self.skip_ws(newlines=True)
                c = self.peek()
                if c == ",":
                    self.i += 1
                elif c == "]":
                    self.i += 1
                    return items
                else:
                    self.err("expected ',' or ']' in an array")
        for word, v in (("true", True), ("false", False)):
            if self.s.startswith(word, self.i) and not KEY.match(self.s[self.i + len(word):self.i + len(word) + 1]):
                self.i += len(word)
                return v
        m = INT.match(self.s, self.i)
        if m and not KEY.match(self.s[m.end():m.end() + 1] or " ") and self.s[m.end():m.end() + 1] != ".":
            self.i = m.end()
            return int(m.group(0).replace("_", ""))
        self.err("unsupported value")


def loads(text):
    """The tables of TEXT, as tomllib.loads would give them."""
    r = _Reader(text)
    doc, table = {}, None
    while True:
        r.skip_ws(newlines=True)
        if not r.peek():
            return doc
        if r.s.startswith("[[", r.i):
            m = re.compile(r"\[\[([A-Za-z0-9_-]+)\]\]").match(r.s, r.i)
            if not m:
                r.err("bad [[table]] header")
            r.i = m.end()
            arr = doc.setdefault(m.group(1), [])
            if not isinstance(arr, list):
                r.err(f"{m.group(1)} is not an array of tables")
            table = {}
            arr.append(table)
            r.end_of_line()
            continue
        if r.peek() == "[":
            r.err("only [[table]] headers are supported")
        m = KEY.match(r.s, r.i)
        if not m:
            r.err("expected a key")
        key = m.group(0)
        r.i = m.end()
        r.skip_ws()
        if r.peek() != "=":
            r.err("expected '='")
        r.i += 1
        r.skip_ws()
        if table is None:
            r.err(f"key {key} outside any [[table]]")
        if key in table:
            r.err(f"key {key} repeated")
        table[key] = r.value()
        r.end_of_line()


def load(path):
    with open(path, encoding="utf-8") as f:
        return loads(f.read())
