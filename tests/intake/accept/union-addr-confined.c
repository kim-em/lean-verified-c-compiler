/* Original work, Apache-2.0. The address of a union member passed to a
   parameter the callee only dereferences (decision 72; docs/C-SEMANTICS.md,
   slice.union-addr; Slice.confinedParam): the callee's accesses through
   it are to the member's elements (C17 6.3.2.1p3, 6.5.2.1p2), reading
   the bytes `n` stored (6.5.2.3p3 and footnote 97), and every
   write in their full expressions is to an automatic object no pointer
   reaches. A call there may write the union: its body is indeterminately
   sequenced with the read (6.5.2.2p10), so this is defined, and `rd`
   returns the byte before or after the call's store. */
union word { unsigned long n; unsigned char b[8]; };
static union word g;
static unsigned sum(const unsigned char *p, int k) {
  unsigned s = 0;
  while (k-- > 0)
    s = s * 31u + p[k];
  return s;
}
static unsigned at(const unsigned char *p, int k) { return *(p + k); }
static unsigned clear(void) { g.n = 0; return 0u; }
static unsigned rd(const unsigned char *p) { return *p + clear(); }
int main(void) {
  union word w = { 0 };
  unsigned r;
  w.n = 0x0807060504030201UL;
  g.n = 0x1020304050607080UL;
  if (sum(w.b, 8) != 0xbbda6bfcu || sum(&w.b[0], 8) != 0xbbda6bfcu || at(w.b, 3) != 4 || at(&g.b[2], 1) != 0x50)
    return 1;
  if (sum(g.b, 8) != 0x706e8840u)
    return 2;
  r = rd(g.b);
  return (r == 0x80u || r == 0u) && g.n == 0 ? 0 : 3;
}
