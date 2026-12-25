/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/lights.c: a traffic-light controller as a
 * state machine over an enumerated type, run for a day of ticks (software
 * tracker, docs/TRACKER.md).
 *
 * The enums-abi demo until docs/design/ENUMS.md E3-ii admitted its
 * parameter of an enumerated type (C17 6.7.2.2; `duration`), which
 * lean-cc now compiles; levels.c (a named enumerated parameter of a
 * variadic definition) is the demo now. Objects of the type, and the
 * conversions from them, are in since E3-i. The type is multi-byte and
 * complete, so the parameter has an access and is not abi-domain. It
 * prints with putchar.
 */
#include <stdio.h>

enum light { RED, RED_AMBER, GREEN, AMBER };

static enum light state = RED;
static const char names[] = "RYGA";
static int timer = 0;

/* How long each light shows, in ticks. */
static int duration(enum light l) {
  return l == RED ? 30 : l == RED_AMBER ? 3 : l == GREEN ? 25 : 4;
}

static void tick(void) {
  if (++timer < duration(state))
    return;
  timer = 0;
  switch (state) {
  case RED: state = RED_AMBER; break;
  case RED_AMBER: state = GREEN; break;
  case GREEN: state = AMBER; break;
  case AMBER: state = RED; break;
  }
}

static void print_uint(unsigned long v) {
  if (v >= 10)
    print_uint(v / 10);
  putchar('0' + (int)(v % 10));
}

int main(void) {
  unsigned long counts[4] = { 0, 0, 0, 0 };
  int t;
  for (t = 0; t < 86400; t++) {
    if (t < 70)
      putchar(names[(int)state]);
    counts[(int)state]++;
    tick();
  }
  putchar('\n');
  for (t = 0; t < 4; t++) {
    print_uint(counts[t]);
    putchar(t == 3 ? '\n' : ' ');
  }
  return 0;
}
