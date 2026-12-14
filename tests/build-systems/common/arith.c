/* The toy library, its first translation unit (original work,
   Apache-2.0). */
#include "config.h"
#include "mini.h"

int mini_calls;

static int absval(int x) { return x < 0 ? -x : x; }

int mini_gcd(int a, int b) {
  mini_calls++;
  a = absval(a);
  b = absval(b);
  while (b != 0) {
    int t = a % b;
    a = b;
    b = t;
  }
  return a;
}

int mini_pow(int base, int exp) {
  int r = 1;
  mini_calls++;
  while (exp > 0) {
    if (exp % 2 == 1) r = r * base;
    exp = exp / 2;
    if (exp > 0) base = base * base;
  }
  return r;
}
