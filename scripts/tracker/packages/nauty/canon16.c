/* SPDX-License-Identifier: Apache-2.0
   Copyright (c) 2026 Lean FRO, LLC.

   scripts/tracker/packages/nauty/canon16.c: the driver of the tracker's
   nauty-canon16 row (its programs.toml row comes with its statements),
   written for this repository; no code was copied from nauty. Linked with
   nauty 2.9.3's nauty.c, nautil.c, naugraph.c and schreier.c and with
   rngstub.c (in place of naurng.c; its ran_nextran aborts), all built with -DWORDSIZE=64 -DHAVE_HWLZCNT=0 -DHAVE_HWPOPCNT=0 and no MAXN
   (MAXN 0: nauty's arrays are allocated with malloc, sized at run time,
   within nauty's own limits; a setword is an unsigned long, a row is SETWORDSNEEDED(n) of
   them; bit counts are nauty's table lookups).

   main computes nauty's dense canonical labelling (densenauty: nauty.c on
   packed sets, naugraph.c's refine1) of the 4 x 4 rook's graph and of the
   Shrikhande graph, both strongly regular with parameters (16, 6, 2, 2)
   (canon16.h, written by canon16.py from the dense dreadnaut row's input),
   compares the two canonical graphs word by word, and prints "identical"
   or "different" and a newline with putchar, and returns 0 (1, printing
   nothing, if nauty reports an error: stats.errstatus nonzero). It prints
   "different": the
   graphs are not isomorphic (the rook's graph has a 4-clique, a row, and the
   Shrikhande graph has none), and nauty's canonical graph is always the
   input relabelled, so non-isomorphic graphs get different ones.

   nauty_canon is densenauty with the default options of the dense mode
   (DEFAULTOPTIONS_GRAPH: no automorphism output, no vertex invariant,
   schreier off, tc_level 100) and getcanon set, writing the canonical
   labelling to lab and the canonical graph to h, and returning nauty's
   stats.errstatus (0: no error). nauty's general theorem
   is about the same call, made by canonio.c beside this file on a graph
   it reads (TrackerTheorems/NautyCanonIO/Canon.lean). */
#include <stdio.h>
#include "nauty.h"
#include "canon16.h"

int nauty_canon(graph *g, int *lab, int *ptn, int *orbits, graph *h, int n)
{
    static DEFAULTOPTIONS_GRAPH(options);
    statsblk stats;

    options.getcanon = TRUE;
    densenauty(g, lab, ptn, orbits, &options, &stats, SETWORDSNEEDED(n), n, h);
    return stats.errstatus;
}

static graph c1[16], c2[16];
static int lab[16], ptn[16], orbits[16];

int main(void)
{
    int i, same = 1;
    const char *s;

    if (nauty_canon(rook, lab, ptn, orbits, c1, 16) != 0) return 1;
    if (nauty_canon(shrikhande, lab, ptn, orbits, c2, 16) != 0) return 1;
    for (i = 0; i < 16; ++i)
        if (c1[i] != c2[i]) same = 0;
    for (s = same ? "identical" : "different"; *s; ++s) putchar(*s);
    putchar('\n');
    return 0;
}
