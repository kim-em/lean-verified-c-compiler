/* GCC 14's typing of GNU enumerations with a constant outside the range
   of `int` (docs/design/ENUMS.md E3b, ruling 2; docs/C-SEMANTICS.md,
   *Enumerated types*), in the slice since E3b (original work,
   Apache-2.0). After the closing brace every constant of such an
   enumeration has the enumerated type, those that fit `int` too, so
   `sizeof LOW` is 8 and `LOW - 1 > 0` is 1; GCC 11 gives them `int`
   (4 and 0). The expected output, enum-wide-typing.stdout, is GCC 14.2's
   (-std=gnu17, -O0), so this file is compared with it, not with the
   host's gcc, which may be 11 (tests/run.sh, the gcc14 block). Prints
   with putchar only. */
int putchar(int c);

enum W { LOW = 0, HIGH = 1ULL << 40 };
enum O { OLOW = 0, OHIGH = 1ULL << 41 };
enum N { NA = 1 };
enum M { MA = -1, MB = 0x80000000u };
enum P { PA = 1, PB = sizeof(PA) + 0x100000000 };
enum Q { QA = 0xFFFFFFFFu };

static void put_u(unsigned long v) {
  char buf[20];
  int i = 0;
  do { buf[i++] = (char)('0' + v % 10); v /= 10; } while (v != 0);
  while (i > 0) putchar(buf[--i]);
}
static void put_l(long v) {
  if (v < 0) { putchar('-'); put_u(0UL - (unsigned long)v); } else put_u((unsigned long)v);
}
static void sp(void) { putchar(' '); }

int main(void) {
  put_u(sizeof LOW); sp();
  put_u(sizeof NA); sp();
  put_u(sizeof MA); sp();
  put_u(sizeof QA); sp();
  put_l(_Generic(LOW, enum W: 1, enum O: 2, default: 0)); sp();
  put_l(_Generic(OLOW, enum W: 1, enum O: 2, default: 0)); sp();
  put_l(_Generic(NA, int: 1, default: 0)); sp();
  put_l(_Generic(MA, enum M: 1, default: 0)); sp();
  put_l(_Generic(PA, enum P: 1, int: 2, default: 0)); sp();
  put_u(PB); sp();
  put_u(LOW - 1); sp();
  put_u(LOW - 1 > 0); sp();
  put_l(MA - 1); sp();
  put_u(QA + 1); sp();
  put_l(NA - 2); sp();
  unsigned long x = LOW;
  x -= 1;
  put_u(x > LOW); sp();
  put_u(-PA > 0);
  putchar('\n');
  return 0;
}
