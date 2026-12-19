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

/* Insertion sort of pseudo-random ints. */
#define N 20000
int v[N];

int main(void) {
  unsigned int x = 12345;
  for (int i = 0; i < N; i = i + 1) { x = x * 1103515245u + 12345u; v[i] = (int)(x >> 8); }
  for (int i = 1; i < N; i = i + 1) {
    int key = v[i];
    int j = i - 1;
    while (j >= 0 && v[j] > key) { v[j + 1] = v[j]; j = j - 1; }
    v[j + 1] = key;
  }
  unsigned long h = 0;
  for (int i = 0; i < N; i = i + 1) h = h * 31 + (unsigned long)(unsigned int)v[i];
  print_ulong(h);
  return 0;
}
