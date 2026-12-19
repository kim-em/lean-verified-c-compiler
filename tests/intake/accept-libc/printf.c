/* In the slice since the varargs calls slice (original work, Apache-2.0),
   linked with the C library only (tests/run.sh, accept-libc): calls of the
   C library's variadic printf, fprintf and snprintf through <stdio.h>, with
   formats in char arrays (string literals as expressions are a later
   slice), and trailing arguments of every integer type of the slice and
   pointers, after the default argument promotions (C17 6.5.2.2p7: char,
   short and _Bool become int), from none to the most the slice passes
   (six in all, every one in a register). snprintf writes into a local
   buffer, or, with size 0, a null one (C17 7.21.6.5p2: nothing is
   written), and its result, the number of characters it would have
   written, the terminating null not counted (C17 7.21.6.5p3), is printed.
   A last fprintf writes to stderr with no newline, before a printf.
   calls (one name per call site): printf printf printf printf printf fprintf snprintf printf snprintf printf snprintf printf fprintf printf */
#include <stdio.h>

static int twice(int x) { return 2 * x; }

int main(void) {
  char hello[] = "hello, world\n";
  char ints[] = "%d %i %u %x %o\n";
  char small[] = "%c %hhd %hhu %hd %hu\n";
  char wide[] = "%ld %lu %lld %llu %zu\n";
  char str[] = "[%s] [%5s] [%-3d] [%+d]\n";
  char to[] = "stdout %d %s\n";
  char into[] = "%d-%d-%d";
  char got[] = "snprintf wrote [%s], %d\n";
  char word[] = "word";
  char prog[] = "progress";
  char size[] = "snprintf would write %d\n";
  char buf[16];
  char ch = 'A';
  signed char sc = -5;
  unsigned char uc = 250;
  short sh = -1234;
  unsigned short us = 65000;
  _Bool b = 1;
  long l = -1234567890123L;
  unsigned long ul = 18446744073709551615UL;
  long long ll = -9000000000000000000LL;
  unsigned long long ull = 12345678901234567890ULL;
  int n;
  printf(hello);
  printf(ints, -42, twice(21), 4000000000u, 255u, 8u);
  printf(small, ch, sc, uc, sh, us);
  printf(wide, l, ul, ll, ull, sizeof buf);
  printf(str, word, word, 7, b);
  fprintf(stdout, to, twice(b), word);
  n = snprintf(buf, sizeof buf, into, 1, 22, 333);
  printf(got, buf, n);
  n = snprintf(buf, 4, into, 1, 22, 333);
  printf(got, buf, n);
  n = snprintf(0, 0, into, 1, 22, 333);
  printf(size, n);
  fprintf(stderr, prog);
  printf(hello);
  return 0;
}
