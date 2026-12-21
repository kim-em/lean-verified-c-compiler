/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/tagsort.c: insertion sort of tagged values
 * (a tag and a union of an int and an unsigned) by key, then a fingerprint
 * of the sorted values (software tracker, docs/TRACKER.md).
 *
 * The aggregates demo: its only construct outside lean-cc's intake is a
 * copy by assignment of a structure holding a union (C17 6.5.16.1;
 * the slice assigns no union, at any depth), so it needs no other
 * unblocker. It prints with putchar.
 */
#include <stdio.h>

struct item {
  int tag;
  union {
    int i;
    unsigned u;
  } v;
};

#define N 500
static struct item items[N];

static long key(const struct item *p) {
  return p->tag ? (long)p->v.u : (long)p->v.i;
}

static void put_unsigned(unsigned long n) {
  char buf[24];
  int i = 0;
  do {
    buf[i] = (char)('0' + n % 10u);
    i++;
    n /= 10u;
  } while (n != 0u);
  while (i > 0) {
    i--;
    putchar(buf[i]);
  }
}

int main(void) {
  unsigned long s = 12345u;
  for (int i = 0; i < N; i++) {
    s = s * 6364136223846793005u + 1442695040888963407u;
    items[i].tag = (int)((s >> 33) & 1u);
    if (items[i].tag)
      items[i].v.u = (unsigned)((s >> 40) % 100000u);
    else
      items[i].v.i = (int)((s >> 45) % 100000u);
  }
  for (int i = 1; i < N; i++) {
    struct item x;
    x = items[i];
    int j = i - 1;
    while (j >= 0 && key(&items[j]) > key(&x)) {
      items[j + 1] = items[j];
      j--;
    }
    items[j + 1] = x;
  }
  unsigned long h = 0u;
  int sorted = 1;
  for (int i = 0; i < N; i++) {
    h = h * 31u + (unsigned long)key(&items[i]) + (unsigned long)items[i].tag;
    if (i > 0 && key(&items[i - 1]) > key(&items[i]))
      sorted = 0;
  }
  put_unsigned(h);
  putchar('\n');
  putchar(sorted ? 'Y' : 'N');
  putchar('\n');
  return 0;
}
