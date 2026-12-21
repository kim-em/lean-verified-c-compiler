/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 * Released under the Apache License 2.0; see LICENSE and NOTICE.
 *
 * scripts/tracker/classics/bytetype.c: a tokenizer's character classes,
 * looked up in a byte table that an encoding structure extends, as
 * expat's SB_BYTE_TYPE does (software tracker, docs/TRACKER.md).
 *
 * The provenance demo: its only construct outside lean-cc's intake is a
 * byte member read through a type-changing pointer conversion written
 * inline, ((const struct normal_encoding *)enc)->type[...] (C17
 * 6.3.2.3p7, 6.5p7; slice.pun, until subobject provenance, decision 52),
 * so it needs no other unblocker. It took over from bytes.c once #361 P1
 * admitted byte views of integer variables. It prints with putchar.
 */
#include <stdio.h>

struct encoding { int min_bytes; };
struct normal_encoding { struct encoding enc; unsigned char type[256]; };

enum { BT_OTHER, BT_LETTER, BT_DIGIT, BT_SPACE, BT_PUNCT };

static struct normal_encoding latin;

static int byte_type(const struct encoding *enc, const char *p) {
  return ((const struct normal_encoding *)enc)->type[(unsigned char)*p];
}

static void init(void) {
  int c;
  latin.enc.min_bytes = 1;
  for (c = 0; c < 256; c++) {
    unsigned char t = BT_OTHER;
    if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_')
      t = BT_LETTER;
    else if (c >= '0' && c <= '9')
      t = BT_DIGIT;
    else if (c == ' ' || c == '\t' || c == '\n')
      t = BT_SPACE;
    else if (c == '<' || c == '>' || c == '=' || c == '/' || c == '"')
      t = BT_PUNCT;
    latin.type[c] = t;
  }
}

/* Counts the tokens of s (runs of one class; punctuation one byte each)
   and prints the class of each byte. */
static int scan(const struct encoding *enc, const char *s) {
  int n = 0, prev = -1;
  for (; *s; s++) {
    int t = byte_type(enc, s);
    putchar('0' + t);
    if (t == BT_PUNCT || t != prev)
      if (t != BT_SPACE)
        n++;
    prev = t;
  }
  putchar('\n');
  return n;
}

int main(void) {
  unsigned h = 0;
  int i, k;
  init();
  k = scan(&latin.enc, "<doc id=\"x42\">hello world</doc>");
  putchar('0' + k / 10);
  putchar('0' + k % 10);
  putchar('\n');
  for (i = 0; i < 100000; i++) {
    char b[2];
    b[0] = (char)(i * 131 + (i >> 3));
    b[1] = 0;
    h = h * 31u + (unsigned)byte_type(&latin.enc, b);
  }
  for (k = 28; k >= 0; k -= 4)
    putchar("0123456789abcdef"[(h >> k) & 15u]);
  putchar('\n');
  return 0;
}
