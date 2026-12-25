/* SPDX-License-Identifier: Apache-2.0
   Copyright (c) 2026 Lean FRO, LLC.

   scripts/tracker/packages/nauty/canonio.c: the driver of nauty's general
   theorem (TrackerTheorems/NautyCanonIO/Canon.lean), the tracker's
   nauty-canonio row (programs.toml), written for this repository; no code
   was copied from nauty. Linked after nauty 2.9.3's nauty.c,
   nautil.c, naugraph.c and schreier.c and our rngstub.c (in place of
   naurng.c; its ran_nextran aborts), all built with
   -DWORDSIZE=64 -DHAVE_HWLZCNT=0 -DHAVE_HWPOPCNT=0 and no MAXN (MAXN 0:
   nauty's arrays are allocated with malloc, sized at run time, within
   nauty's own limits).

   main reads a graph from stdin with getchar: its number of vertices n, 4
   bytes little-endian, then its packed adjacency matrix (nauty's dense
   format: row i is m = SETWORDSNEEDED(n) setwords, vertex j of the row at
   bit 63 - j mod 64 of word j / 64), each setword 8 bytes little-endian. It
   computes nauty's dense canonical labelling (densenauty with the default
   options of the dense mode, DEFAULTOPTIONS_GRAPH, and getcanon set) and
   writes with putchar the labelling (n ints, 4 bytes little-endian each)
   and then the canonical graph (in the input's format, without n). It
   returns 0; 1, writing nothing, when the input ends early, n is not in
   1 .. NMAX, an allocation fails or nauty reports an error (stats.errstatus
   nonzero); 1 too when a putchar returns EOF, writing nothing more. NMAX,
   2^23, is a bound under which a run's storage, counted generously, fits
   below the C model's address bound Mem.addrBound = 2^47
   (TrackerTheorems/NautyCanonIO/Canon.lean, The bound). */
#include <stdio.h>
#include <stdlib.h>
#include "nauty.h"

#define NMAX (1L << 23)

static int putbyte(unsigned long b)
{
    return putchar((int)(b & 0xff)) != EOF;
}

static int getbyte(unsigned long *b)
{
    int c = getchar();
    if (c == EOF) return 0;
    *b = (unsigned long)c;
    return 1;
}

int main(void)
{
    static DEFAULTOPTIONS_GRAPH(options);
    statsblk stats;
    unsigned long b, v;
    long n;
    size_t m, i;
    int k;
    graph *g, *h;
    int *lab, *ptn, *orbits;

    n = 0;
    for (k = 0; k < 4; ++k) {
        if (!getbyte(&b)) return 1;
        n |= (long)(b << (8 * k));
    }
    if (n < 1 || n > NMAX) return 1;
    m = SETWORDSNEEDED(n);
    g = malloc((size_t)n * m * sizeof(graph));
    h = malloc((size_t)n * m * sizeof(graph));
    lab = malloc((size_t)n * sizeof(int));
    ptn = malloc((size_t)n * sizeof(int));
    orbits = malloc((size_t)n * sizeof(int));
    if (!g || !h || !lab || !ptn || !orbits) return 1;
    for (i = 0; i < (size_t)n * m; ++i) {
        v = 0;
        for (k = 0; k < 8; ++k) {
            if (!getbyte(&b)) return 1;
            v |= b << (8 * k);
        }
        g[i] = v;
    }
    options.getcanon = TRUE;
    densenauty(g, lab, ptn, orbits, &options, &stats, (int)m, (int)n, h);
    if (stats.errstatus != 0) return 1;
    for (i = 0; i < (size_t)n; ++i)
        for (k = 0; k < 4; ++k)
            if (!putbyte((unsigned long)((unsigned)lab[i] >> (8 * k)))) return 1;
    for (i = 0; i < (size_t)n * m; ++i)
        for (k = 0; k < 8; ++k)
            if (!putbyte(h[i] >> (8 * k))) return 1;
    free(orbits);
    free(ptn);
    free(lab);
    free(h);
    free(g);
    return 0;
}
