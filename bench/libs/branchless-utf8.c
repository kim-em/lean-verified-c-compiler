/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * bench/libs/branchless-utf8.c: the driver of the library workload
 * branchless-utf8 (docs/BENCHMARKS.md, Libraries; bench/libs/bench_lib.h).
 * Known answers: utf8_decode of one character of each length ("$", U+00A2,
 * U+20AC, U+10348) gives its code point and no error, and an overlong
 * encoding and a surrogate half give an error; each valid decode returns
 * the address after its character. Then BENCH_PASSES times: utf8_decode
 * over a valid UTF-8 text of about 54 KB (code points of every length
 * drawn from the buffer's bytes, followed by the zero bytes the decoder
 * may read past the end), each code point and error folded into a
 * checksum that runs across the passes, each decode required to return
 * the address after its character (else exit 1); after each pass one
 * ASCII character of the text, chosen by the checksum, is replaced by a
 * different ASCII character the checksum picks, so that each pass decodes
 * a different text.
 */
#include "bench_lib.h"
#include "utf8.h"

static unsigned char text[BENCH_BUF + 4];
static size_t ascii[BENCH_BUF];
/* Each character's length, in order. */
static unsigned char width[BENCH_BUF];

/* Appends the UTF-8 encoding of CP at P; returns the byte after it. */
static unsigned char *put(unsigned char *p, uint32_t cp)
{
  if (cp < 0x80) {
    *p++ = (unsigned char)cp;
  } else if (cp < 0x800) {
    *p++ = (unsigned char)(0xc0 | cp >> 6);
    *p++ = (unsigned char)(0x80 | (cp & 0x3f));
  } else if (cp < 0x10000) {
    *p++ = (unsigned char)(0xe0 | cp >> 12);
    *p++ = (unsigned char)(0x80 | (cp >> 6 & 0x3f));
    *p++ = (unsigned char)(0x80 | (cp & 0x3f));
  } else {
    *p++ = (unsigned char)(0xf0 | cp >> 18);
    *p++ = (unsigned char)(0x80 | (cp >> 12 & 0x3f));
    *p++ = (unsigned char)(0x80 | (cp >> 6 & 0x3f));
    *p++ = (unsigned char)(0x80 | (cp & 0x3f));
  }
  return p;
}

static void one(const char *what, const char *hex, size_t n, uint32_t want, int bad)
{
  unsigned char s[8] = {0}, *next;
  /* Sentinels the decoder must overwrite: a code point no vector has, and
   * an error flag of the opposite verdict. */
  uint32_t c = 0xfffffffful;
  int e = bad ? 0 : 1;
  bench_unhex(hex, s, n);
  next = utf8_decode(s, &c, &e);
  bench_require(what, bad ? e != 0 : (e == 0 && c == want && next == s + n));
}

int main(void)
{
  unsigned char *p = text, *end;
  unsigned long pass;
  uint32_t c, sum = 0;
  int e;
  size_t i, k, nascii = 0, nchars = 0;
  one("1 byte", "24", 1, 0x24, 0);
  one("2 bytes", "c2a2", 2, 0xa2, 0);
  one("3 bytes", "e282ac", 3, 0x20ac, 0);
  one("4 bytes", "f0908d88", 4, 0x10348, 0);
  one("overlong", "c080", 2, 0, 1);
  one("surrogate", "eda080", 3, 0, 1);
  if (bench_kat_verdict())
    return 1;
  bench_fill();
  /* Each code point from three of the buffer's bytes: the first picks the
   * length, the other two the value within that length's range (no
   * surrogates). */
  for (i = 0; i + 3 <= BENCH_BUF && p + 4 <= text + BENCH_BUF; i += 3) {
    uint32_t v = (uint32_t)bench_buf[i + 1] << 8 | bench_buf[i + 2], cp;
    switch (bench_buf[i] & 3) {
    case 0: cp = v % 0x80; break;
    case 1: cp = 0x80 + v % 0x780; break;
    case 2: cp = 0x800 + v % 0xf000; if (cp >= 0xd800) cp += 0x800; break;
    default: cp = 0x10000 + (v * 17u) % 0x100000; break;
    }
    if (cp == 0)
      cp = 1;
    if (cp < 0x80)
      ascii[nascii++] = (size_t)(p - text);
    end = put(p, cp);
    width[nchars++] = (unsigned char)(end - p);
    p = end;
  }
  end = p;
  for (pass = 0; pass < BENCH_PASSES; pass++) {
    for (p = text, k = 0; k < nchars; k++) {
      unsigned char *q = utf8_decode(p, &c, &e);
      if (q != p + width[k] || e != 0) {
        printf("pass %lu: utf8_decode of character %lu did not decode it\n", pass, (unsigned long)k);
        return 1;
      }
      p = q;
      sum = sum * 31u + c + (uint32_t)e;
    }
    /* A different ASCII character (1 to 127, not the current one). */
    i = ascii[sum % nascii];
    text[i] = (unsigned char)(1 + (text[i] + (sum >> 16) % 126) % 127);
  }
  memcpy(bench_buf, text, BENCH_BUF);
  {
    unsigned char d[4] = {(unsigned char)(sum >> 24), (unsigned char)(sum >> 16), (unsigned char)(sum >> 8),
                          (unsigned char)sum};
    bench_result(d, 4);
  }
  return 0;
}
