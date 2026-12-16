/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   Driver for the preprocessing fixtures of tests/regalloc-corpus.sh
   (pp-gnu.c, iso/pp-iso.c, c17/trigraph.c, tri2.c): prints g(), line()
   and use(5), which keeps 3 * 5 in a register across both calls. */
#include <stdio.h>
int g(void);
int line(void);
int use(int);
int main(void) { printf("%d %d %d\n", g(), line(), use(5)); return 0; }
