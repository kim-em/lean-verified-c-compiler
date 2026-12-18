/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/hooks.c: a checksum with a weak default hook
 * for each block, which a program may override by defining its own
 * (software tracker, docs/TRACKER.md).
 *
 * The attributes demo: its only construct outside lean-cc's intake is a
 * weak definition (__attribute__((weak)), a symbol attribute), so it
 * needs no other unblocker. It prints with putchar.
 */
#include <stdio.h>

/* The default: no transformation. A strong definition elsewhere wins. */
__attribute__((weak)) unsigned block_hook(unsigned block) {
  return block;
}

static unsigned adler(const unsigned char *p, int n) {
  unsigned a = 1, b = 0;
  int i;
  for (i = 0; i < n; i++) {
    a = (a + p[i]) % 65521u;
    b = (b + a) % 65521u;
    if (i % 64 == 63)
      b = block_hook(b);
  }
  return b << 16 | a;
}

static unsigned char data[5000];
static const char hex[] = "0123456789abcdef";

int main(void) {
  unsigned h;
  int i, k;
  for (i = 0; i < 5000; i++)
    data[i] = (unsigned char)(i * 31 + i / 7);
  h = adler(data, 5000);
  for (k = 28; k >= 0; k -= 4)
    putchar(hex[(h >> k) & 15u]);
  putchar('\n');
  return 0;
}
