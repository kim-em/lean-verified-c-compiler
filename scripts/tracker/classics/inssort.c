/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/inssort.c: insertion sort of (grade, score)
 * records by score, then a stability check and a fingerprint of the
 * sorted records (software tracker, docs/TRACKER.md).
 *
 * The aggregates demo: its only construct outside lean-cc's intake is a
 * copy by assignment of a structure with padding bytes (C17 6.5.16.1,
 * 6.2.6.1p6; the grade is one byte, followed by padding before the
 * score), so it needs no other unblocker. It prints with putchar.
 */
#include <stdio.h>

struct rec {
  unsigned char grade;
  unsigned score;
  unsigned serial;
};

#define N 2000
static struct rec recs[N];

static void put_unsigned(unsigned n) {
  char buf[12];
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
  unsigned seed = 12345u;
  unsigned sum = 0u;
  int i, j, stable = 1;
  for (i = 0; i < N; i++) {
    seed = seed * 1103515245u + 12345u;
    recs[i].grade = (unsigned char)('A' + (seed >> 16) % 5u);
    recs[i].score = (seed >> 8) % 100u;
    recs[i].serial = (unsigned)i;
  }
  for (i = 1; i < N; i++) {
    struct rec cur;
    cur = recs[i];
    j = i - 1;
    while (j >= 0 && recs[j].score > cur.score) {
      recs[j + 1] = recs[j];
      j--;
    }
    recs[j + 1] = cur;
  }
  for (i = 1; i < N; i++) {
    if (recs[i - 1].score == recs[i].score && recs[i - 1].serial > recs[i].serial)
      stable = 0;
  }
  for (i = 0; i < N; i++)
    sum = sum * 31u + recs[i].score * 7u + recs[i].grade + recs[i].serial;
  for (i = 0; i < N; i += 250) {
    put_unsigned(recs[i].score);
    putchar(recs[i].grade);
    putchar(' ');
  }
  putchar('\n');
  put_unsigned((unsigned)stable);
  putchar(' ');
  put_unsigned(sum);
  putchar('\n');
  return 0;
}
