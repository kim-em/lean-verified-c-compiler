/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   For the allocator's corpus check (tests/regalloc-corpus.sh), also
   checked with -std=c17: a source only the preprocessor reads right.
   A predefined macro (C17 6.10.8.1), and a // comment ending in a
   backslash immediately before the new line, which translation phase 2
   (5.1.1.2p1) splices to the next line: the first definition of g is in
   the comment, so g is defined once (6.9p5). */
int line(void) { return __LINE__; }
// the next line is part of this comment \
int g(void) { return 1; }
int g(void) { return 2; }
int use(int x) { return g() + x * line(); }
