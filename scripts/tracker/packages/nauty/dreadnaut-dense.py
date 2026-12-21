# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""scripts/tracker/packages/nauty/dreadnaut-dense.py: writes, to standard
output, dreadnaut-dense.dre beside it, the standard input of the tracker's
nauty-dreadnaut-dense row (programs.toml; docs/TRACKER.md, Packages).
Written from nauty's documented dreadnaut commands and graph6 format
(formats.txt), not from its code.

The script tests isomorphism of dense strongly regular graphs with nauty on
its dense (packed-set) representation: dreadnaut's dense mode (`An`,
nauty.c with naugraph.c). It reads, as graph6, two families, each of three
graphs with the same parameters:

- the Paley graph on GF(121) (x ~ y when x - y is a nonzero square), a
  strongly regular graph with parameters (121, 60, 29, 30); the same graph
  under another labelling; and the Peisert graph on GF(121) (x ~ y when
  x - y is g^j with j = 0 or 1 mod 4, g a primitive element), which has
  the same parameters but is not isomorphic to it (Peisert, 2001: the two
  are isomorphic only on 9 vertices);
- the 4 x 4 rook's graph (two squares adjacent when they share a row or a
  column), a strongly regular graph with parameters (16, 6, 2, 2); the
  same graph relabelled; and the Shrikhande graph (Z4 x Z4, differences
  +-(1,0), +-(0,1), +-(1,1)), which has the same parameters but is not
  isomorphic to it.

The script checks each graph's parameters itself before it writes it. For
each graph dreadnaut computes the canonical labelling (`x`, repeated REPS
times by `M=REPS`, so that the run takes long enough to time) and prints
the orbits of the automorphism group (`o`) and a hash of the canonical
graph (`z`); it saves the first canonical graph of each family (`@`) and
compares each later one with it (`#`: "h and h' are identical." for the
relabelled copy, "different." for the other graph). Each `x` writes its
statistics to /dev/null (`> /dev/null` before it, `->` after), as they
include the CPU time, which differs from run to run; everything printed to
standard output is fixed by the graphs.

The release's dreadnaut is built with no defines, so MAXN is 0 (its arrays
are allocated to fit the graph) and WORDSIZE is nauty.h's default; 121
vertices is two setwords at WORDSIZE 64 and four at 32.
Usage: python3 -I dreadnaut-dense.py > dreadnaut-dense.dre"""

P = 11            # GF(121) = GF(11)[i] with i^2 = -1 (11 = 3 mod 4)
Q = P * P
REPS = 400
WIDTH = 72


def gf_mul(u, v):
    """The product in GF(121) of u and v, each numbered a * P + b for
    a + b i."""
    a, b = divmod(u, P)
    c, d = divmod(v, P)
    return ((a * c - b * d) % P) * P + (a * d + b * c) % P


def gf_sub(u, v):
    a, b = divmod(u, P)
    c, d = divmod(v, P)
    return ((a - c) % P) * P + (b - d) % P


ONE = P           # the element 1 (a = 1, b = 0)


def primitive():
    """The powers g^0, ..., g^119 of g, the least-numbered element of
    GF(121) of multiplicative order 120."""
    for g in range(1, Q):
        pw, x = [], ONE
        for _ in range(Q - 1):
            pw.append(x)
            x = gf_mul(x, g)
        if len(set(pw)) == Q - 1:
            assert x == ONE
            return pw
    raise AssertionError("GF(121) has no primitive element")


def power(x, e):
    y = ONE
    for _ in range(e):
        y = gf_mul(y, x)
    return y


def cayley_gf(conn):
    """The edges {u, v} (u < v) of the graph on GF(121) with u ~ v when
    u - v is in conn (closed under negation)."""
    return {(u, v) for u in range(Q) for v in range(u + 1, Q) if gf_sub(v, u) in conn}


def rook():
    sq = [(r, c) for r in range(4) for c in range(4)]
    return {(u, v) for u in range(16) for v in range(u + 1, 16)
            if sq[u][0] == sq[v][0] or sq[u][1] == sq[v][1]}


def shrikhande():
    diffs = {(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)}
    sq = [(r, c) for r in range(4) for c in range(4)]
    return {(u, v) for u in range(16) for v in range(u + 1, 16)
            if ((sq[v][0] - sq[u][0]) % 4, (sq[v][1] - sq[u][1]) % 4) in diffs}


def relabel(n, es, a, b):
    """es under the bijection v -> (a v + b) mod n (a prime to n)."""
    f = lambda v: (a * v + b) % n  # noqa: E731
    assert len({f(v) for v in range(n)}) == n
    return {(min(f(u), f(v)), max(f(u), f(v))) for u, v in es}


def srg_params(n, es):
    """(n, k, lambda, mu) of the graph, which must be strongly regular."""
    adj = [set() for _ in range(n)]
    for u, v in es:
        adj[u].add(v)
        adj[v].add(u)
    ks = {len(a) for a in adj}
    lams = {len(adj[u] & adj[v]) for u in range(n) for v in adj[u]}
    mus = {len(adj[u] & adj[v]) for u in range(n) for v in range(n) if v != u and v not in adj[u]}
    assert len(ks) == len(lams) == len(mus) == 1, "not strongly regular"
    return (n, ks.pop(), lams.pop(), mus.pop())


def bits6(bits):
    """R(x) of formats.txt: padded with 0s to a multiple of 6, each group of
    six plus 63."""
    bits = bits + [0] * (-len(bits) % 6)
    return "".join(chr(int("".join(map(str, bits[i:i + 6])), 2) + 63) for i in range(0, len(bits), 6))


def graph6(n, es):
    """The graph6 string, N(n) R(x), of the graph on n vertices (n at most
    258047) with the edges es, as formats.txt describes it."""
    assert 0 <= n <= 258047
    head = chr(n + 63) if n <= 62 else "~" + bits6([(n >> i) & 1 for i in range(17, -1, -1)])
    return head + bits6([1 if (i, j) in es else 0 for j in range(n) for i in range(j)])


def coded(n, es):
    """dreadnaut's `(` command with the graph, wrapped (dreadnaut skips the
    line breaks inside the parentheses)."""
    s = graph6(n, es)
    return "(" + "\n".join(s[i:i + WIDTH] for i in range(0, len(s), WIDTH)) + ")"


def main():
    pw = primitive()
    squares = {pw[j] for j in range(0, Q - 1, 2)}
    # The nonzero squares are the x with x^60 = 1.
    assert pw[0] == ONE and squares == {x for x in range(1, Q) if power(x, (Q - 1) // 2) == ONE}
    paley = cayley_gf(squares)
    peisert = cayley_gf({pw[j] for j in range(Q - 1) if j % 4 in (0, 1)})
    families = [
        ((121, 60, 29, 30),
         [("the Paley graph on GF(121)", Q, paley, "@"),
          # 7 is prime to 121, so this is a bijection.
          ("the Paley graph, relabelled", Q, relabel(Q, paley, 7, 3), "#"),
          ("the Peisert graph on GF(121)", Q, peisert, "#")]),
        ((16, 6, 2, 2),
         [("the 4 x 4 rook's graph", 16, rook(), "@"),
          ("the 4 x 4 rook's graph, relabelled", 16, relabel(16, rook(), 5, 3), "#"),
          ("the Shrikhande graph", 16, shrikhande(), "#")])]
    out = ["! SPDX-License-Identifier: Apache-2.0",
           "! Copyright (c) 2026 Lean FRO, LLC.",
           "! scripts/tracker/packages/nauty/dreadnaut-dense.dre: the standard input",
           "! of the tracker's nauty-dreadnaut-dense row, written by dreadnaut-dense.py",
           "! (which says what it does); do not edit.",
           # An: dense nauty; c: compute the canonical labelling; -a, -m: no
           # automorphisms or level markers written.
           f"An c -a -m M={REPS}"]
    for params, graphs in families:
        for title, n, es, then in graphs:
            assert srg_params(n, es) == params, title
            out.append(f'"dense nauty, {title}:\\n"')
            out.append(coded(n, es))
            out.append("> /dev/null x ->")
            out.append(f"o z {then}")
    out.append("q")
    print("\n".join(out))


if __name__ == "__main__":
    main()
