/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/trace-va.c: a release build's trace hook, a
 * variadic function that discards its arguments, called with trailing
 * arguments around the checksum it would trace (software tracker,
 * docs/TRACKER.md). Linked and run.
 *
 * Its variadic definition was the varargs-defs demo's construct
 * (trace.c, compiled alone); varargs-defs PR 1a admits variadic
 * definitions, so lean-cc compiles it. The hook reads no argument: the
 * varargs builtins (va_start, va_arg) are still refused, and are
 * vsum.c's, the demo now. Seven INTEGER arguments past the format put
 * two in the overflow area at the caller's stack pointer, and two
 * doubles go in vector registers.
 */
#include <stdio.h>

static int traced;

void trace(const char *fmt, ...) {
  (void)fmt;
  traced++;
}

static unsigned checksum(const unsigned char *p, unsigned long n) {
  unsigned s = 0;
  unsigned long i;
  for (i = 0; i < n; i++) {
    s = (s << 5) + s + p[i];
    trace("checksum: byte %lu is %u, sum %u\n", i, p[i], s);
  }
  return s;
}

int main(void) {
#ifdef TRACE_VA_REPEAT
  /* bench/run.py's bench-sized build: TRACE_VA_REPEAT repetitions. */
  for (long rep = 0; rep < TRACE_VA_REPEAT; rep++) {
#endif
  static const unsigned char msg[] = "variadic";
  unsigned s = checksum(msg, sizeof msg - 1);
  trace("%d %d %d %d %d %d %d %f %f\n", 1, 2, 3, 4, 5, 6, 7, 0.5, 1.5);
  trace("done");
  printf("checksum %u, %d trace calls\n", s, traced);
#ifdef TRACE_VA_REPEAT
  }
#endif
  return 0;
}
