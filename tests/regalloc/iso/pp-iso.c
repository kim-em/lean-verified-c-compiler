/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   For tests/regalloc-corpus.sh, in the default mode and with
   -std=c17: a source only the preprocessor reads right. The // comment
   below ends in a backslash immediately before the new line, which
   translation phase 2 (C17 5.1.1.2p1) splices to the next line, so the
   first definition of g is part of the comment and g() returns 2 (one
   definition, 6.9p5); and __LINE__, the presumed line number
   (6.10.8.1), counts the spliced line, so line() returns 15. The run
   checks both, in both modes. */
// the next line is part of this comment \
int g(void) { return 1; }
int g(void) { return 2; }
int line(void) { return __LINE__; }
int use(int x) { return x * 3 + (g() + line()); }
