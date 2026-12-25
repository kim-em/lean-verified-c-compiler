/* In the slice since docs/design/ENUMS.md E5 (original work,
   Apache-2.0): enumerated values through `...`, compared with gcc. An
   argument of enumerated type arrives after the default argument
   promotions (C17 6.5.2.2p6, p7, 6.3.1.1p2), which convert an
   enumerated value of a compatible type at least as wide as int to that
   type, its value preserved, as the frontend does:
   `unsigned int` for `enum u`, `int` for `enum s` (a negative constant),
   `unsigned long` for the GNU `enum w` (a constant outside int). Each is
   read back by va_arg at the enumerated type, and at its compatible
   type (6.7.2.2p4, 7.16.1.1p2), from the registers and from the stack;
   an enumerated named parameter of a variadic definition (placed as its
   compatible type), enumerated arguments of a call without a prototype
   to a definition whose parameters have their compatible types; and a
   GCC `packed` enumeration compatible with `unsigned short`, which the promotions give `int` (read at `int`; at its own
   type va_arg is undefined, 7.16.1.1p2, and the intake refuses it).
   Prints with putchar only; tests/intake/accept-libc/enum-printf.c
   passes such arguments to printf. */
#include <stdarg.h>
int putchar(int c);

enum u { U0 = 0, U1 = 1, UBIG = 0xFFFFFFF0u };
enum s { SNEG = -5, S7 = 7 };
enum w { W0 = 0, WHUGE = 1UL << 40 };
enum __attribute__((packed)) h { H0 = 0, H300 = 300 };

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
static void nl(void) { putchar('\n'); }

/* n triples (enum u, enum s, enum w), each read at the enumerated types. */
static long sum_enums(int n, ...) {
  va_list ap;
  va_start(ap, n);
  long acc = 0;
  for (int i = 0; i < n; i++) {
    enum u a = va_arg(ap, enum u);
    enum s b = va_arg(ap, enum s);
    enum w c = va_arg(ap, enum w);
    acc = acc * 3 + (long)(a == UBIG) + (long)b + (long)(c >> 40);
  }
  va_end(ap);
  return acc;
}

/* The same arguments read at the compatible types. */
static long sum_compat(int n, ...) {
  va_list ap;
  va_start(ap, n);
  long acc = 0;
  for (int i = 0; i < n; i++) {
    unsigned a = va_arg(ap, unsigned);
    int b = va_arg(ap, int);
    unsigned long c = va_arg(ap, unsigned long);
    acc = acc * 3 + (long)(a == 0xFFFFFFF0u) + (long)b + (long)(c >> 40);
  }
  va_end(ap);
  return acc;
}

/* A packed enumeration compatible with unsigned short arrives as int. */
static int short_enum(int n, ...) {
  va_list ap;
  va_start(ap, n);
  int r = va_arg(ap, int);
  va_end(ap);
  return r + n;
}

/* Enumerated named parameters before `...`: va_start's parameter, and one
   ahead of it, each placed as its compatible type. */
static long named(enum w first, enum s k, ...) {
  va_list ap;
  va_start(ap, k);
  enum u x = va_arg(ap, enum u);
  int y = va_arg(ap, int);
  va_end(ap);
  return (long)(first >> 40) * 1000 + (long)k * 100 + (long)(x == U1) * 10 + y;
}

/* An unprototyped call: the enumerated arguments are promoted to their
   compatible types, which the definition's parameters have. */
static long old();
static long old(x, y) unsigned x; int y; { return (long)(x == UBIG) * 10 + (long)y; }

int main(void) {
  enum u a = UBIG, a1 = U1;
  enum s b = SNEG, b7 = S7;
  enum w c = WHUGE, c0 = W0;
  put_l(sum_enums(1, a, b, c)); sp();
  put_l(sum_enums(3, a, b, c, a1, b7, c0, a, b7, c)); sp();
  put_l(sum_compat(3, a, b, c, a1, b7, c0, a, b7, c)); nl();
  put_l(named(c, b7, a1, 4)); sp();
  put_l(named(c0, b, (enum u)U0, -2)); nl();
  put_l(old(a, b)); sp();
  put_l(old(a1, b7)); nl();
  enum h hv = H300;
  put_l(short_enum(1, hv)); nl();
  return 0;
}
