/* The toy library's test program, run by `make check`, `ctest` and
   `meson test` (original work, Apache-2.0). Exit status 0 when every
   check holds, otherwise the number of failed checks. */
#include "config.h"
#include "mini.h"

int data[5] = {3, 1, 4, 1, 5};

int main(void) {
  int bad = 0;
  if (mini_gcd(84, -36) != 12) bad++;
  if (mini_gcd(17, 5) != 1) bad++;
  if (mini_pow(3, 5) != 243) bad++;
  if (mini_pow(2, 10) != 1024) bad++;
  if (mini_fib(20) != 6765) bad++;
  if (mini_sum(data, 5) != 14) bad++;
  if (mini_sum(data + 2, 2) != 5) bad++;
  if (mini_calls != 7) bad++;
#ifndef MINI_HAVE_PUTCHAR
  bad++; /* the configure-time probe must find putchar */
#endif
#ifdef MINI_HAVE_NO_SUCH_FUNCTION
  bad++; /* ... and must not find a function that does not exist */
#endif
  return bad;
}
