/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   For tests/regalloc-corpus.sh, valid in both modes with different
   results: in C17 mode the trigraph ??/ is a backslash (5.2.1.1), so the
   comment continues on the next line and swallows `x = 2;`, and g()
   returns 1; in the default mode, gnu17, trigraphs are not replaced
   (as in GCC's gnu17; its ISO modes, -std=c11 and -std=c17 among them,
   replace them), and g() returns 2. The
   run checks both modes. line() is __LINE__, the presumed line number
   (C17 6.10.8.1), the same in both: 18. */
int g(void) {
  int x = 1;
  // a comment ??/
  x = 2;
  return x;
}
int line(void) { return __LINE__; }
int use(int x) { return x * 3 + (g() + line()); }
