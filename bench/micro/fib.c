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

/* Recursive calls. */
long fib(long n) { if (n < 2) return n; return fib(n - 1) + fib(n - 2); }

int main(void) {
  print_ulong((unsigned long)fib(32));
  return 0;
}
