/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/trace-va.c: a library unit's trace hook, a
 * variadic function that formats its arguments into a buffer with
 * vsnprintf, beside the checksum it would trace (software tracker,
 * docs/TRACKER.md). It is compiled alone (-c), as a library's unit is.
 *
 * The varargs-defs demo: its only constructs outside lean-cc's intake
 * are va_start and va_end (C17 7.16.1.4, 7.16.1.3), which start and end
 * the list the variadic definition forwards to vsnprintf (the definition
 * itself is in since varargs-defs PR 1a; trace.c, which reads no
 * argument, compiles), so it needs no other unblocker.
 */
#include <stdarg.h>
#include <stdio.h>

static char trace_buf[256];

int trace(const char *fmt, ...) {
  va_list ap;
  int n;
  va_start(ap, fmt);
  n = vsnprintf(trace_buf, sizeof trace_buf, fmt, ap);
  va_end(ap);
  return n;
}

unsigned checksum(const unsigned char *p, unsigned long n) {
  unsigned s = 0;
  unsigned long i;
  for (i = 0; i < n; i++)
    s = (s << 5) + s + p[i];
  return s;
}
