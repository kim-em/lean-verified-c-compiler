/* In the slice: external functions without a prototype, K&R definitions
   and `T f()` definitions (C17 6.9.1p6, p7), called directly with as
   many arguments as they have parameters, of compatible types after the
   default argument promotions (6.5.2.2p6), and converted to the declared
   types on entry (6.9.1p10; original work, Apache-2.0). Another C unit
   may call them too, through a prototype the link checks against their
   promoted parameter types (6.7.6.3p15, 6.2.7p2:
   tests/fixtures/knr-proto), and the environment with or without a
   prototype, unchecked, its arguments at the promoted types
   (tests/run.sh, knr-proto link). */
int putchar(int c);

unsigned long powmod(b, e, m)
  unsigned long b;
  unsigned long e;
  unsigned long m;
{
  unsigned long r = 1;
  b %= m;
  while (e != 0) {
    if (e & 1)
      r = r * b % m;
    b = b * b % m;
    e >>= 1;
  }
  return r;
}

int seven() { return 7; }

long sub(a, b)
  long a;
  long b;
{
  return a - b;
}

int deref(p)
  int *p;
{
  return *p;
}

void print_ulong(v)
  unsigned long v;
{
  if (v >= 10)
    print_ulong(v / 10);
  putchar('0' + (int)(v % 10));
}

int main(void) {
  int v = 3;
  /* 3^200 mod 1000003, and swapped parameters of sub would negate it. */
  unsigned long r = powmod(3UL, 200UL, 1000003UL);
  print_ulong(r);
  putchar('\n');
  return seven() != 7 || sub(0x500000000L, 1L) != 0x4ffffffffL || deref(&v) != 3;
}
