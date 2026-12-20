/* Original work, Apache-2.0. The address of a union member passed to a
   parameter the callee only dereferences (decision 72; docs/C-SEMANTICS.md,
   slice.union-addr; Slice.confinedParam): the callee's accesses through
   it are to the member's bytes (C17 6.5.2.3p3, 6.2.6.1p7), and no write
   in their full expressions may touch the union, so this is defined. */
union word { unsigned long n; unsigned char b[8]; };
static union word g;
static unsigned sum(const unsigned char *p, int k) {
  unsigned s = 0;
  while (k-- > 0)
    s = s * 31u + p[k];
  return s;
}
static unsigned at(const unsigned char *p, int k) { return *(p + k); }
int main(void) {
  union word w = { 0 };
  w.n = 0x0807060504030201UL;
  g.n = 0x1020304050607080UL;
  if (sum(w.b, 8) != sum(&w.b[0], 8) || at(w.b, 3) != 4 || at(&g.b[2], 1) != 0x50)
    return 1;
  return sum(g.b, 2) == 0x70u * 31u + 0x80u ? 0 : 2;
}
