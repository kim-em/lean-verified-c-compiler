/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/rpn.c: a reverse Polish calculator over a
 * fixed program of integer tokens, dispatching each operator through a
 * table of function pointers (software tracker, docs/TRACKER.md).
 *
 * It was the fn-ptr demo: its only construct outside lean-cc's intake was
 * pointers to functions, the table of them and its initialiser
 * (function-to-pointer conversion, C17 6.3.2.1p4) and the calls through
 * them (6.5.2.2), which fn-ptr F3a admits. Its tokens are integer codes,
 * and it prints with putchar.
 */
#include <stdio.h>

static long add(long a, long b) { return a + b; }
static long sub(long a, long b) { return a - b; }
static long mul(long a, long b) { return a * b; }
static long mod(long a, long b) { return b != 0 ? a % b : 0; }

/* The operators by code: token -1 is add, -2 sub, -3 mul, -4 mod. */
static long (*const ops[4])(long, long) = { add, sub, mul, mod };

static void print_long(long v) {
  if (v < 0) {
    putchar('-');
    v = -v;
  }
  if (v >= 10)
    print_long(v / 10);
  putchar('0' + (int)(v % 10));
}

/* A program of numbers (0 or more) and operator codes (below 0). */
static long eval(const long *prog, int len) {
  long stack[32];
  int sp = 0, i;
  for (i = 0; i < len; i++) {
    if (prog[i] >= 0) {
      stack[sp++] = prog[i];
    } else {
      long b = stack[--sp];
      long a = stack[--sp];
      stack[sp++] = ops[-prog[i] - 1](a, b);
    }
  }
  return stack[0];
}

/* (3 + 4) * (10 - 2) mod 9, then 7 - 12 - 100 * 3. */
static const long p1[] = { 3, 4, -1, 10, 2, -2, -3, 9, -4 };
static const long p2[] = { 7, 12, -2, 100, 3, -3, -2 };

int main(void) {
  long total = 0;
  int k;
  print_long(eval(p1, 9));
  putchar('\n');
  print_long(eval(p2, 7));
  putchar('\n');
  for (k = 1; k <= 1000; k++) {
    long p3[5];
    p3[0] = k;
    p3[1] = k;
    p3[2] = -3;
    p3[3] = 7;
    p3[4] = -4;
    total += eval(p3, 5);
  }
  print_long(total);
  putchar('\n');
  return 0;
}
