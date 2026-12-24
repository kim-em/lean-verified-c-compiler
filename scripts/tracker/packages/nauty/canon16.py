# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""scripts/tracker/packages/nauty/canon16.py: writes, to standard output,
canon16.h beside it, the two graphs of the nauty-canon16 row's driver
(canon16.c; its programs.toml row comes with its statements).

It takes them from dreadnaut-dense.dre beside it, the dense dreadnaut row's
input, so both rows use the same graphs: the 4 x 4 rook's graph and the
Shrikhande graph, the graph6 strings after the titles "the 4 x 4 rook's
graph:" and "the Shrikhande graph:". It decodes them as graph6 (nauty's
formats.txt), checks that each is strongly regular with parameters
(16, 6, 2, 2), that the rook's graph has a 4-clique and the Shrikhande graph
none, and writes each as nauty's packed graph at WORDSIZE 64 with m = 1:
row i one `setword` (an `unsigned long`), vertex j present at bit 63 - j
(nauty's bit[j]).

Usage: python3 -I canon16.py > canon16.h.new && mv canon16.h.new canon16.h
       python3 -I canon16.py --check   (exit 1 unless canon16.h is, byte for
                                        byte, what it writes)"""
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
TITLES = [("rook", "the 4 x 4 rook's graph:"), ("shrikhande", "the Shrikhande graph:")]


def graph6(s):
    if not s or any(not 63 <= ord(c) <= 126 for c in s):
        raise ValueError(f"graph6 {s!r}: a character outside graph6's 63 to 126")
    v = [ord(c) - 63 for c in s]
    n, bits = v[0], [(x >> (5 - i)) & 1 for x in v[1:] for i in range(6)]
    if not 0 < n < 63:
        raise ValueError(f"graph6 {s!r}: only 1 to 62 vertices are decoded")
    pairs = n * (n - 1) // 2
    if len(s) != 1 + (pairs + 5) // 6 or any(bits[pairs:]):
        raise ValueError(f"graph6 {s!r}: not {(pairs + 5) // 6} characters of adjacency with zero padding")
    adj = [[0] * n for _ in range(n)]
    k = 0
    for j in range(1, n):
        for i in range(j):
            adj[i][j] = adj[j][i] = bits[k]
            k += 1
    return n, adj


def from_dre(path):
    lines = open(path, encoding="utf-8").read().splitlines()
    out = {}
    for name, title in TITLES:
        k = next(i for i, l in enumerate(lines) if l == f'"dense nauty, {title}\\n"')
        g6 = lines[k + 1]
        if not (g6.startswith("(") and g6.endswith(")")):
            raise ValueError(f"{path}: the line after {title!r} is not one graph6 string in parentheses"
                             " (the graph is read from that one line, unwrapped)")
        out[name] = graph6(g6[1:-1])
    return out


def srg(n, adj):
    k = {sum(r) for r in adj}
    lam = {sum(a & b for a, b in zip(adj[i], adj[j])) for i in range(n) for j in range(n) if i != j and adj[i][j]}
    mu = {sum(a & b for a, b in zip(adj[i], adj[j])) for i in range(n) for j in range(n) if i != j and not adj[i][j]}
    return (n, k, lam, mu)


def k4s(n, adj):
    return sum(all(adj[a][b] for a, b in itertools.combinations(q, 2)) for q in itertools.combinations(range(n), 4))


def header():
    gs = from_dre(os.path.join(HERE, "dreadnaut-dense.dre"))
    want_k4 = {"rook": 8, "shrikhande": 0}
    text = ["/* SPDX-License-Identifier: Apache-2.0", "   Copyright (c) 2026 Lean FRO, LLC.",
            "   scripts/tracker/packages/nauty/canon16.h: the graphs of canon16.c, written",
            "   by canon16.py beside it from dreadnaut-dense.dre (which says what they",
            "   are); do not edit. Row i is a setword (WORDSIZE 64, m = 1) with vertex j",
            "   at bit 63 - j. Written for this repository; no code was copied. */"]
    for name, _ in TITLES:
        n, adj = gs[name]
        if srg(n, adj) != (16, {6}, {2}, {2}):
            raise ValueError(f"{name}: not srg(16, 6, 2, 2)")
        if k4s(n, adj) != want_k4[name]:
            raise ValueError(f"{name}: {k4s(n, adj)} 4-cliques, not {want_k4[name]}")
        words = [sum(1 << (63 - j) for j in range(n) if adj[i][j]) for i in range(n)]
        text.append(f"static graph {name}[16] = {{")
        text += ["    " + ", ".join(f"0x{w:016x}ul" for w in words[r:r + 4]) + ("," if r < 12 else "") for r in range(0, 16, 4)]
        text.append("};")
    return "\n".join(text) + "\n"


if __name__ == "__main__":
    h = header().encode("utf-8")
    if sys.argv[1:] == ["--check"]:
        with open(os.path.join(HERE, "canon16.h"), "rb") as f:
            sys.exit(0 if f.read() == h else 1)
    elif sys.argv[1:]:
        sys.exit("usage: canon16.py [--check]")
    sys.stdout.buffer.write(h)
