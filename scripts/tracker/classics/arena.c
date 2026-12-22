/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/arena.c: a bump allocator over a static arena
 * that rounds each allocation's address up to its alignment through
 * uintptr_t, as small embedded allocators do (software tracker,
 * docs/TRACKER.md).
 *
 * It was the void-ptr demo (its only construct outside lean-cc's intake
 * was the conversions between pointers and uintptr_t, C17 6.3.2.3p5 and
 * p6, 7.20.1.4) until #440 PR 3b admitted them; revcast.c took over,
 * until #808 retired void-ptr. It prints with putchar, and reports offsets into the arena, not
 * addresses.
 */
#include <stdint.h>
#include <stdio.h>

/* Words, so that the arena is 8-aligned (C17 6.2.8): the offsets below
   are then the same on every run. */
static unsigned long arena_words[512];
static uintptr_t top;

/* Room for n bytes at an address that is a multiple of align (a power
   of two), or a null pointer if the arena is full. */
static unsigned char *alloc(uintptr_t n, uintptr_t align) {
  uintptr_t base = (uintptr_t)arena_words;
  uintptr_t at = (base + top + align - 1) & ~(align - 1);
  if (at - base > sizeof arena_words || n > sizeof arena_words - (at - base))
    return 0;
  top = at - base + n;
  return (unsigned char *)at;
}

static void print_uint(unsigned long v) {
  if (v >= 10)
    print_uint(v / 10);
  putchar('0' + (int)(v % 10));
}

/* Sizes and alignments (at most the arena's 8). */
static const unsigned char sizes[] = { 3, 8, 1, 16, 5, 2, 7, 32 };
static const unsigned char aligns[] = { 1, 8, 1, 8, 4, 2, 1, 8 };

int main(void) {
  int i, n = 0;
#ifdef ARENA_REPEAT
  /* bench/run.py's bench-sized build: ARENA_REPEAT repetitions. */
  for (long rep = 0; rep < ARENA_REPEAT; rep++) {
  top = 0;
#endif
  for (i = 0; i < 8; i++) {
    unsigned char *p = alloc(sizes[i], aligns[i]);
    print_uint((unsigned long)((uintptr_t)p - (uintptr_t)arena_words));
    putchar(i == 7 ? '\n' : ' ');
  }
  while (alloc(24, 8) != 0)
    n++;
  print_uint((unsigned long)n);
  putchar('\n');
#ifdef ARENA_REPEAT
  }
#endif
  return 0;
}
