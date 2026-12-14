/* The toy library's demonstration program (original work, Apache-2.0):
   prints some values, one per line, through putchar when the
   configure-time probe found it. */
#include "config.h"
#include "mini.h"

#ifdef MINI_HAVE_PUTCHAR
int putchar(int c);

static void print_int(int n) {
  if (n < 0) {
    putchar(45);
    n = 0 - n;
  }
  if (n >= 10) print_int(n / 10);
  putchar(48 + n % 10);
}

static void line(int n) {
  print_int(n);
  putchar(10);
}
#else
static void line(int n) { (void)n; }
#endif

int squares[4] = {1, 4, 9, 16};

int main(void) {
  line(mini_gcd(1071, 462));
  line(mini_pow(-2, 7));
  line(mini_fib(30));
  line(mini_sum(squares, 4));
  line(mini_calls);
  return 0;
}
