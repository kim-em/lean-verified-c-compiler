/* Original work, Apache-2.0. Addresses of members of declared unions
   kept in pointers (decision 72; docs/C-SEMANTICS.md, slice.union-addr,
   c17-1519-1; Slice.unionAddr, C.rootedLv): the member's lvalue names
   it from a declared object (g.b[0], w.s, w.a decayed, and the static
   initialiser's g.b[1]), whose block has the union's declared layout.
   An access through such a pointer is not rooted, and on bytes two
   members share it is TouchKind.opaque, so it is not taken for an
   access to another member (6.2.5p20). The reads here read bytes the
   other member stored (6.5.2.3p3 and footnote 97), the bytes of
   x86-64's little-endian representation, as gcc -O0 (the harness's
   reference) produces them; every access is sequenced. The program
   prints "ok" only when every check passes (union-addr-rooted.stdout). */
int putchar(int c);
union u { unsigned i; unsigned char b[4]; } g;
static unsigned char *sp = &g.b[1];
struct S { int x; int y; };
union v { struct S s; int a[2]; };
int main(void) {
  unsigned char *q = &g.b[0];
  union v w = { { 1, 2 } };
  struct S *ps = &w.s;
  int *pa = w.a;
  g.i = 0x04030201u;
  if (*q != 1 || *sp != 2)
    return 1;
  *q = 9;
  *sp = 8;
  if (g.i != 0x04030809u)
    return 2;
  ps->y = 5;
  if (pa[1] != 5 || w.a[0] != 1)
    return 3;
  pa[0] = 7;
  if (ps->x != 7 || (&w.s)->x != 7)
    return 4;
  putchar('o');
  putchar('k');
  putchar('\n');
  return 0;
}
