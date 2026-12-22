/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/hello.c: the classic first program
 * (software tracker, docs/TRACKER.md).
 */
#include <stdio.h>

int main(void) {
#ifdef HELLO_REPEAT
  /* bench/run.py's bench-sized build: HELLO_REPEAT repetitions. */
  for (long rep = 0; rep < HELLO_REPEAT; rep++) {
#endif
  printf("hello, world\n");
#ifdef HELLO_REPEAT
  }
#endif
  return 0;
}
