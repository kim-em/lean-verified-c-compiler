/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/trace.c: a library unit's release-build trace
 * hook, a variadic function that discards its arguments, beside the
 * checksum it would trace (software tracker, docs/TRACKER.md). It is
 * compiled alone (-c), as a library's unit is.
 *
 * It was the varargs-defs demo, its only construct outside lean-cc's
 * intake the definition of a variadic function (C17 6.9.1, 6.7.6.3p9).
 * varargs-defs PR 1a admits variadic definitions, so lean-cc compiles
 * it; trace-va.c calls such a hook with trailing arguments, and vsum.c,
 * which reads them by va_arg, is the demo now.
 */
void trace(const char *fmt, ...) {
  (void)fmt;
}

unsigned checksum(const unsigned char *p, unsigned long n) {
  unsigned s = 0;
  unsigned long i;
  for (i = 0; i < n; i++)
    s = (s << 5) + s + p[i];
  return s;
}
