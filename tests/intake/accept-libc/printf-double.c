/* In the slice since #868 (original work, Apache-2.0), linked with the C
   library only (tests/run.sh, accept-libc): calls of the C library's
   variadic printf, fprintf and snprintf with floating trailing arguments,
   a double, and a float promoted to double (C17 6.5.2.2p7), passed in
   %xmm0-%xmm7 with %al their number (psABI 3.2.3, 3.5.7): one, mixed
   with integer and pointer arguments, eight (the most the slice passes),
   and after integer arguments on the stack (the seventh and later of
   class INTEGER), as constants, variables and results of the caller's
   arithmetic.
   calls (one name per call site): printf printf printf printf fprintf snprintf printf printf */
#include <stdio.h>

static double half(double x) { return x / 2; }

int main(void) {
  char one[] = "%f\n";
  char mixed[] = "%d %.3f %s %ld %g %c\n";
  char eight[] = "%.1f %.1f %.1f %.1f %.1f %.1f %.1f %.1f\n";
  char stack[] = "%d %d %d %d %d %d %d %d | %.2f %.2f\n";
  char to[] = "stdout %e\n";
  char into[] = "%.4f|%5.1f";
  char got[] = "snprintf wrote [%s], %d\n";
  char word[] = "word";
  char buf[32];
  double d = 3.25;
  float f = 1.5f;
  long l = -9876543210L;
  int n;
  printf(one, d);
  printf(mixed, 7, half(d), word, l, f, 'x');
  printf(eight, 0.5, 1.5, 2.5, d, f, half(1.0), -0.25, 1e3);
  printf(stack, 1, 2, 3, 4, 5, 6, 7, 8, d, f);
  fprintf(stdout, to, half(d) * 1000);
  n = snprintf(buf, sizeof buf, into, half(f), -d);
  printf(got, buf, n);
  printf(one, -0.0);
  return 0;
}
