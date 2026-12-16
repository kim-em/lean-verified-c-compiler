/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   For tests/regalloc-corpus.sh, compiled with -std=c17 only. In C17 the
   trigraph ??/ is a backslash (translation phase 1, C17 5.2.1.1), so
   the // comment below ends in a backslash-newline and continues on the
   next line (phase 2): the first definition of g is part of the
   comment, and g() returns 2. In GNU mode trigraphs are ignored and the
   source would define g twice. The run checks g() and the __LINE__ of
   line 15, which the splice does not shift (C17 6.10.8.1: the physical
   line). */
// the next line is part of this comment ??/
int g(void) { return 1; }
int g(void) { return 2; }
int line(void) { return __LINE__; }
