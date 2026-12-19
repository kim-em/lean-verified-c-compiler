/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE. */
/* Block-static fixture, unit B: its own block-scope static `next`, of
   the same name and in a function of the same name as unit A's.
   Compiled by lean-cc through the verified pipeline (tests/run.sh). */
static int step(void) {
  static int next = 70;
  static int *p = &next;
  *p = *p + 5;
  return next;
}

int step_b(void) { return step(); }
