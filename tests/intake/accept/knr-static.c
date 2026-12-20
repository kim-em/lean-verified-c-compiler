/* In the slice: static functions without a prototype, K&R definitions
   and `T f()` definitions, called directly with as many arguments as
   they have parameters, of compatible types after the default argument
   promotions (C17 6.5.2.2p6, 6.9.1p7, 6.9.1p10; original work,
   Apache-2.0). */
static int twice(x)
  int x;
{
  return x + x;
}

static int seven() { return 7; }

static long sub(a, b)
  long a;
  long b;
{
  return a - b;
}

static int deref(p)
  int *p;
{
  return *p;
}

static int isnull(p)
  int *p;
{
  return p == 0;
}

/* Called before its definition, through this declaration without a
   prototype: unprotoCallOk finds the later definition in the unit. */
static int late();

int main(void) {
  int v = 3;
  signed char c = -2;
  /* c is promoted to int (6.3.1.1p2); sub's result needs 64 bits, and
     swapped parameters would negate it. */
  long d = sub(0x500000000L, 1L);
  /* A typed null pointer is an int *, as the parameter (f(0) would pass
     an int: knr-int-zero.c). */
  return twice(c) != -4 || seven() != 7 || d != 0x4ffffffffL || deref(&v) != 3 || !isnull((int *)0)
    || late(3) != 3;
}

static int late(x)
  int x;
{
  return x;
}
