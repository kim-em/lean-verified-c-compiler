/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.
   Micro suite (docs/design/OPT.md, section 4.1): original work. */
int putchar(int c);

void print_ulong(unsigned long v) {
  char buf[24];
  int n = 0;
  do { buf[n] = (char)('0' + (int)(v % 10)); n = n + 1; v = v / 10; } while (v != 0);
  while (n > 0) { n = n - 1; putchar(buf[n]); }
  putchar('\n');
}

/* Unsigned division and branches. */
unsigned long steps(unsigned long n) {
  unsigned long s = 0;
  while (n != 1) {
    if (n % 2 == 0) n = n / 2; else n = 3 * n + 1;
    s = s + 1;
  }
  return s;
}

int main(void) {
  unsigned long best = 0, arg = 0;
  for (unsigned long n = 1; n < 1000000; n = n + 1) {
    unsigned long s = steps(n);
    if (s > best) { best = s; arg = n; }
  }
  print_ulong(arg);
  print_ulong(best);
  return 0;
}
