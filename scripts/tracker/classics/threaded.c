/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/threaded.c: a tiny register-machine
 * interpreter with token-threaded dispatch (numeric opcodes looked up in a
 * table of GNU label addresses, then a computed goto), the technique of CPython's and Lua's fast paths
 * (software tracker, docs/TRACKER.md).
 *
 * The computed-goto demo: its only construct outside lean-cc's intake is
 * label addresses (&&label) and goto *p, so it needs no other unblocker.
 * It prints with putchar.
 */
#include <stdio.h>

/* Opcodes, each followed by its operands: SET r v, ADD r s (r += s), MUL
   r s, DEC r, JNZ r target, HALT. */
#define SET 0
#define ADD 1
#define MUL 2
#define DEC 3
#define JNZ 4
#define HALT 5

/* r0 = n; r1 = 0; loop: r2 = r0; r2 *= r0; r1 += r2; r0--; if r0 goto
   loop: the sum of the squares 1 to n, in r1. */
static int prog[] = { SET, 0, 0, SET, 1, 0, SET, 2, 0, SET, 3, 0,
                      ADD, 2, 0, MUL, 2, 0, ADD, 1, 2, SET, 2, 0, DEC, 0, JNZ, 0, 12, HALT };

static long run(long n) {
  void *const ops[] = { &&op_set, &&op_add, &&op_mul, &&op_dec, &&op_jnz, &&op_halt };
  long r[4] = { 0, 0, 0, 0 };
  int pc = 0;
  prog[2] = (int)n;
  goto *ops[prog[pc]];
op_set:
  r[prog[pc + 1]] = prog[pc + 2];
  pc += 3;
  goto *ops[prog[pc]];
op_add:
  r[prog[pc + 1]] += r[prog[pc + 2]];
  pc += 3;
  goto *ops[prog[pc]];
op_mul:
  r[prog[pc + 1]] *= r[prog[pc + 2]];
  pc += 3;
  goto *ops[prog[pc]];
op_dec:
  r[prog[pc + 1]]--;
  pc += 2;
  goto *ops[prog[pc]];
op_jnz:
  pc = r[prog[pc + 1]] != 0 ? prog[pc + 2] : pc + 3;
  goto *ops[prog[pc]];
op_halt:
  return r[1];
}

static void print_long(long v) {
  if (v >= 10)
    print_long(v / 10);
  putchar('0' + (int)(v % 10));
}

int main(void) {
  long n;
  for (n = 1; n <= 1000; n *= 10) {
    print_long(run(n));
    putchar('\n');
  }
  return 0;
}
