/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/tentative.c: a letter-frequency tally, built with
 * -fcommon as pre-GCC-10 makefiles built old Unix code (software tracker,
 * docs/TRACKER.md).
 *
 * The former common demo: its only obstacle was the -fcommon option, which
 * lean-cc refused until Q7 PR 5 (docs/DRIVER.md; constcommon.c is the demo
 * now); its tentative definitions (C17 6.9.2) are the declarations -fcommon
 * is for. It prints with putchar.
 */
#include <stdio.h>

int tally[26];
int letters;

static const char text[] = "the quick brown fox jumps over the lazy dog and keeps on running";

static void print_int(int v) {
  if (v >= 10)
    print_int(v / 10);
  putchar('0' + v % 10);
}

int main(void) {
  int i;
  for (i = 0; text[i] != 0; i++) {
    if (text[i] >= 'a' && text[i] <= 'z') {
      tally[text[i] - 'a']++;
      letters++;
    }
  }
  for (i = 0; i < 26; i++)
    putchar('0' + tally[i] % 10);
  putchar('\n');
  print_int(letters);
  putchar('\n');
  return 0;
}
