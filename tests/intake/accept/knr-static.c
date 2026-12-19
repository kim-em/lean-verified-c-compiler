/* In the slice: static functions without a prototype, K&R definitions
   and `T f()` definitions, called directly with as many arguments as
   they have parameters, of compatible types (C17 6.5.2.2p6, 6.9.1p7;
   original work, Apache-2.0). */
static int twice(x)
  int x;
{
  return x + x;
}

static int zero() { return 0; }

static long add(a, b)
  long a;
  long b;
{
  return a + b;
}

static int deref(p)
  int *p;
{
  return *p;
}

int main(void) {
  int v = 3;
  return twice(2) + zero() + (int)add(1L, 2L) + deref(&v) != 10;
}
