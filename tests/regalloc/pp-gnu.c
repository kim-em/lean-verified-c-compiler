/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   For tests/regalloc-corpus.sh, in the driver's default (GNU) mode: a
   source only the preprocessor reads right. The // comment below ends
   in a backslash and a space, which the frontend, as GCC, splices to
   the next line (a GNU extension: C17 5.1.1.2p1 splices only a
   backslash immediately before the new line), so the first definition
   of g is part of the comment and g() returns 2; and __LINE__, the
   presumed line number (C17 6.10.8.1), counts the spliced line, so
   line() returns 16. The run checks both. iso/pp-iso.c is the ISO
   case. */
// the next line is part of this comment \ 
int g(void) { return 1; }
int g(void) { return 2; }
int line(void) { return __LINE__; }
int use(int x) { return g() + x * line(); }
