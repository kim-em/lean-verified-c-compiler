/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/states.c: a vending-machine controller whose
 * global state starts at a named constant (software tracker,
 * docs/TRACKER.md).
 *
 * The driver demo: its only construct outside lean-cc's intake is the
 * static initialiser state = IDLE, an identifier in the initialiser of an
 * integer object with static storage, which the driver refuses before the
 * intake (the frontend folds such an initialiser without checking it; C17
 * 6.7.9p4 allows it), so it needs no other unblocker. Its constants are an
 * unnamed enumeration's (of type int, C17 6.7.2.2p3), so no object has an
 * enumerated type. It prints with putchar.
 */
#include <stdio.h>

enum { IDLE = 0, PAID = 1, VENDING = 2 };

static int state = IDLE;
static int credit, vended;

static void step(int coin) {
  if (state == IDLE && coin > 0) {
    credit = coin;
    state = PAID;
  } else if (state == PAID) {
    credit += coin;
    if (credit >= 120)
      state = VENDING;
  } else if (state == VENDING) {
    vended++;
    credit -= 120;
    state = credit > 0 ? PAID : IDLE;
  }
}

static void print_int(int v) {
  if (v >= 10)
    print_int(v / 10);
  putchar('0' + v % 10);
}

int main(void) {
  int i;
  for (i = 0; i < 1000; i++)
    step((i * 37) % 5 == 0 ? 0 : (i % 3 + 1) * 20);
  print_int(vended);
  putchar(' ');
  print_int(credit);
  putchar(' ');
  print_int(state);
  putchar('\n');
  return 0;
}
