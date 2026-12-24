/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/vcopy.c: a log line printed twice from one
 * variadic call, through a copy of its argument list (va_copy; software
 * tracker, docs/TRACKER.md).
 *
 * The varargs-defs demo until varargs-defs PR 3 admitted va_copy (C17
 * 7.16.1.2), which lean-cc now compiles; vpoints.c (a va_arg of a
 * structure pointer) is the demo now. The lists are passed to vprintf,
 * which reads them; the function itself reads no argument.
 */
#include <stdarg.h>
#include <stdio.h>

static void twice(const char *fmt, ...) {
  va_list ap, again;
  va_start(ap, fmt);
  va_copy(again, ap);
  vprintf(fmt, ap);
  vprintf(fmt, again);
  va_end(again);
  va_end(ap);
}

int main(void) {
  twice("%d %ld %s\n", 7, 11L, "ok");
  twice("%u\n", 3u);
  return 0;
}
