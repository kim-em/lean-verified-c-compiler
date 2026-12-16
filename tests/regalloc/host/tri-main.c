/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   Driver for tests/regalloc/c17/trigraph.c (tests/regalloc-corpus.sh). */
#include <stdio.h>
int g(void);
int line(void);
int main(void) { printf("%d %d\n", g(), line()); return 0; }
