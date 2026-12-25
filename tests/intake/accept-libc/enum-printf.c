/* In the slice since docs/design/ENUMS.md E5 (original work,
   Apache-2.0), linked with the C library only (tests/run.sh,
   accept-libc): enumerated values as trailing arguments of the C
   library's printf and snprintf. The default argument promotions (C17
   6.5.2.2p6, p7, 6.3.1.1p2) pass each at its compatible integer type, or
   at int for one narrower than int, as the frontend converts it:
   `unsigned int` for `enum u`, `int` for `enum s`, `unsigned long` for
   the GNU `enum w` (a constant outside int), and `int` for a GCC
   `packed` enumeration compatible with `unsigned short`; enumerated
   variables and constants cast to their enumerated types (GCC 11 gives
   a constant that fits int the type int), among the register and the
   stack arguments.
   calls (one name per call site): printf printf snprintf printf */
#include <stdio.h>

enum u { U1 = 1, UBIG = 0xFFFFFFF0u };
enum s { SNEG = -5, S7 = 7 };
enum w { W0 = 0, WHUGE = 1UL << 40 };
enum __attribute__((packed)) h { H300 = 300 };

int main(void) {
  char three[] = "%u %d %lu\n";
  char many[] = "%u %d %lu %d %d %d %d | %u %d %lu %d\n";
  char into[] = "%d/%u";
  char got[] = "snprintf wrote [%s], %d\n";
  char buf[16];
  enum u a = UBIG;
  enum s b = SNEG;
  enum w c = WHUGE;
  enum h d = H300;
  printf(three, a, b, c);
  printf(many, (enum u)U1, (enum s)S7, (enum w)W0, d, 1, 2, 3, a, b, c, d);
  int n = snprintf(buf, sizeof buf, into, b, a);
  printf(got, buf, n);
  return 0;
}
