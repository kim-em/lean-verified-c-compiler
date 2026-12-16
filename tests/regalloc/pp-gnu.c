/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   For tests/regalloc-corpus.sh, in the default (GNU) mode and with
   -std=c17: a source only the preprocessor reads right. The // comment
   below ends in a backslash and a space. C17 5.1.1.2p1 splices only a
   backslash immediately followed by a new line; the frontend, as GCC,
   also splices across blanks between the backslash and the line's end,
   a GCC-compatible extension that it keeps under -std=c17 too
   (lean-c-frontend docs/PREPROCESSING.md, *Splices*). So the line is
   spliced in both modes: the first definition of g is part of the
   comment and g() returns 2; and __LINE__, the presumed line number
   (C17 6.10.8.1), counts the spliced line, so line() returns 20. The expected values are fixed in the
   script, from that documented extension, not taken from GCC, which only
   cross-checks them. iso/pp-iso.c is the standard splice, with no
   blank. */
// the next line is part of this comment \ 
int g(void) { return 1; }
int g(void) { return 2; }
int line(void) { return __LINE__; }
int use(int x) { return x * 3 + (g() + line()); }
