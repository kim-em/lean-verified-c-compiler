# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""scripts/tracker/packages/nauty/dreadnaut-sparse.py: writes, to standard
output, dreadnaut-sparse.dre beside it, the standard input of the tracker's
nauty-dreadnaut row (programs.toml; docs/TRACKER.md, Packages). Written from
nauty's documented dreadnaut commands and sparse6 format (formats.txt), not
from its code.

The script tests isomorphism of sparse graphs twice: with nauty on its
sparse representation (dreadnaut's sparse mode, `As`, nausparse.c) and with
Traces (`At`, traces.c). In each mode it reads, as sparse6, the 8 x 8 x 8
torus (512 vertices of degree 6), the same torus under another labelling,
and a twisted torus (the z wrap-around shifts x by one: also 6-regular, but
with a smaller automorphism group, so not isomorphic to the torus). For each
graph it computes the canonical labelling (`x`, repeated REPS times by
`M=REPS`, so that the run takes long enough to time) and prints the orbits
of the automorphism group (`o`) and a hash of the canonical graph (`z`); it
saves the first canonical graph (`@`) and compares each later one with it
(`#`: "h and h' are identical." for the relabelled torus, "different." for
the twisted one). Each `x` writes its statistics to /dev/null (`> /dev/null`
before it, `->` after), as they include the CPU time, which differs from run
to run; everything printed to standard output is fixed by the graphs.
Usage: python3 -I dreadnaut-sparse.py > dreadnaut-sparse.dre"""

K = 8
N = K ** 3
REPS = 200
WIDTH = 72


def edges(lab, twist):
    """The edges {u, v} (u < v) of the K x K x K torus, its vertex (x, y, z)
    numbered lab(x, y, z); with twist, the z wrap-around also shifts x by
    twist."""
    es = set()
    for x in range(K):
        for y in range(K):
            for z in range(K):
                up = (x, y, z + 1) if z + 1 < K else ((x + twist) % K, y, 0)
                v = lab(x, y, z)
                for c in (((x + 1) % K, y, z), (x, (y + 1) % K, z), up):
                    w = lab(*c)
                    es.add((min(v, w), max(v, w)))
    return es


def sparse6(n, es):
    """The sparse6 string of the graph on n vertices (63 <= n <= 258047,
    the four-byte size form) with the edges es, as formats.txt describes
    it."""
    assert 63 <= n <= 258047
    out = ":~" + "".join(chr(((n >> s) & 63) + 63) for s in (12, 6, 0))
    k = (n - 1).bit_length()
    bits = []

    def put(b, x):
        bits.append(b)
        bits.extend((x >> i) & 1 for i in range(k - 1, -1, -1))
    cur = 0
    for u, v in sorted(es, key=lambda e: (e[1], e[0])):
        if v == cur:
            put(0, u)
        elif v == cur + 1:
            cur = v
            put(1, u)
        else:
            cur = v
            put(1, v)
            put(0, u)
    # n is not a power of two at most 16, so no special case: pad with 1s.
    bits.extend([1] * (-len(bits) % 6))
    return out + "".join(chr(int("".join(map(str, bits[i:i + 6])), 2) + 63) for i in range(0, len(bits), 6))


def coded(es):
    """dreadnaut's `(` command with the graph, wrapped (dreadnaut skips the
    line breaks inside the parentheses)."""
    s = sparse6(N, es)
    return "(" + "\n".join(s[i:i + WIDTH] for i in range(0, len(s), WIDTH)) + ")"


def main():
    plain = lambda x, y, z: (x * K + y) * K + z  # noqa: E731
    # Another numbering: 7 is prime to N, so this is a bijection.
    other = lambda x, y, z: (7 * ((z * K + x) * K + y) + 3) % N  # noqa: E731
    graphs = [("the torus", edges(plain, 0), "@"),
              ("the torus, relabelled", edges(other, 0), "#"),
              ("the twisted torus", edges(plain, 1), "#")]
    out = ["! SPDX-License-Identifier: Apache-2.0",
           "! Copyright (c) 2026 Lean FRO, LLC.",
           "! scripts/tracker/packages/nauty/dreadnaut-sparse.dre: the standard input",
           "! of the tracker's nauty-dreadnaut row, written by dreadnaut-sparse.py",
           "! (which says what it does); do not edit."]
    for mode, name in (("As", "sparse nauty"), ("At", "Traces")):
        # c: compute the canonical labelling; -a, -m: no automorphisms or
        # level markers written; V=0: no Traces progress lines.
        out.append(f"{mode} c -a -m V=0 M={REPS}")
        for title, es, then in graphs:
            out.append(f'"{name}, {title}:\\n"')
            out.append(coded(es))
            out.append("> /dev/null x ->")
            out.append(f"o z {then}")
    out.append("q")
    print("\n".join(out))


if __name__ == "__main__":
    main()
