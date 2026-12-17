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

/* A byte array and nested loops. */
#define N 2000000
char composite[N];

int main(void) {
  unsigned long total = 0;
  for (int rep = 0; rep < 10; rep = rep + 1) {
    long count = 0;
    for (long i = 0; i < N; i = i + 1) composite[i] = 0;
    for (long i = 2; i < N; i = i + 1) {
      if (!composite[i]) {
        count = count + 1;
        for (long j = i + i; j < N; j = j + i) composite[j] = 1;
      }
    }
    total = total + (unsigned long)count;
  }
  print_ulong(total);
  return 0;
}
