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

/* Int arrays (one-dimensional, indexed by hand) and a triple loop. b's
   rows differ (i / N), so a lost row index changes the checksum. */
#define N 200
int a[N * N];
int b[N * N];
int c[N * N];

int main(void) {
  for (int i = 0; i < N * N; i = i + 1) { a[i] = i % 7 - 3; b[i] = (i % 5 + i / N) % 9 - 4; }
  for (int i = 0; i < N; i = i + 1)
    for (int j = 0; j < N; j = j + 1) {
      int s = 0;
      for (int k = 0; k < N; k = k + 1) s = s + a[i * N + k] * b[k * N + j];
      c[i * N + j] = s;
    }
  unsigned long h = 0;
  for (int i = 0; i < N * N; i = i + 1) h = h * 31 + (unsigned long)(unsigned int)c[i];
  print_ulong(h);
  return 0;
}
