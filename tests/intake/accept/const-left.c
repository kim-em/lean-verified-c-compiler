/* A constant left operand (original work, Apache-2.0): comparisons,
   which the selector mirrors, against runtime operands on both sides of
   the sign boundary, signed and unsigned with the same bits, and the
   commutative operators, which it swaps. A failed check sets a bit of
   the exit status. */
#include <limits.h>

int lt_s(int x) { return 1 < x; }
int le_s(int x) { return 1 <= x; }
int gt_s(int x) { return 1 > x; }
int ge_s(int x) { return 1 >= x; }
int lt_u(unsigned x) { return 1u < x; }
int le_u(unsigned x) { return 1u <= x; }
int gt_u(unsigned x) { return 1u > x; }
int ge_u(unsigned x) { return 1u >= x; }
int eq_s(int x) { return 1 == x; }
int ne_u(unsigned x) { return 0u != x; }
int lt_sl(long x) { return 1L < x; }
int gt_ul(unsigned long x) { return 1UL > x; }
int lt_big(unsigned long x) { return 0x100000000UL < x; }
int ge_big(long x) { return 0x100000001L >= x; }

int main(void) {
  int bad = 0;
  int m1 = -1;
  unsigned um = UINT_MAX;
  long lm = LONG_MIN;
  unsigned long ulm = ULONG_MAX;
  if (lt_s(m1) || le_s(m1) || !gt_s(m1) || !ge_s(m1)) bad = bad | 1;
  if (!lt_u(um) || !le_u(um) || gt_u(um) || ge_u(um)) bad = bad | 2;
  if (lt_s(1) || !le_s(1) || gt_s(1) || !ge_s(1) || !lt_s(2) || !le_s(2) || gt_s(2) || ge_s(2)) bad = bad | 4;
  if (lt_u(1u) || !le_u(1u) || gt_u(1u) || !ge_u(1u) || lt_u(0u) || le_u(0u) || !gt_u(0u) || !ge_u(0u))
    bad = bad | 8;
  if (!eq_s(1) || eq_s(m1) || !ne_u(um) || ne_u(0u)) bad = bad | 16;
  if (lt_sl(lm) || !lt_sl(2L) || gt_ul(ulm) || !gt_ul(0UL)) bad = bad | 32;
  if (5 + m1 != 4 || 3 * m1 != -3 || (0xF0 & (m1 + 0x1FF)) != 0xF0) bad = bad | 64;
  if ((0x0Fu | (um - 0xFFu)) != UINT_MAX - 0xF0u || (1u ^ um) != UINT_MAX - 1u || 2L * (lm / 4) != lm / 2)
    bad = bad | 128;
  if (lt_big(0x100000000UL) || !lt_big(0x100000001UL) || lt_big(1UL) || !lt_big(ULONG_MAX)
      || !ge_big(0x100000001L) || ge_big(0x100000002L) || !ge_big(1L) || !ge_big(LONG_MIN) || ge_big(LONG_MAX))
    bad = bad | 32;
  return bad;
}
