/* In the slice since #440 PR 3b (original work, Apache-2.0): conversions
   between object pointers and integer types, both ways. A
   pointer-to-integer conversion gives the address and, of a pointer
   into an object, exposes it (C17 6.3.2.3p6; TS 6010), and an integer-to-pointer
   conversion of an address inside an exposed, live object gives a
   pointer to it (6.3.2.3p5, implementation-defined; TS 6010's
   PNVI-ae-udi, which the model takes: each interior address here has
   that object as its only candidate). The array has internal linkage,
   so it is not exposed at startup: the first conversion to an integer
   exposes it. */
int putchar(int c);

static int a[4] = {1, 2, 3, 4};
/* A static initializer from an integer constant: 6.3.2.3p5's mapping,
   a bare address here, which 6.6p10 lets the implementation accept. */
int *fixed = (int *)16;

int main(void) {
  /* A round trip through unsigned long. */
  unsigned long n = (unsigned long)&a[1];
  int *p = (int *)n;
  if (p != &a[1] || *p != 2) return 1;
  putchar('r');
  /* Integer arithmetic on the address, back to a pointer. */
  int *q = (int *)(n + sizeof(int));
  if (q != &a[2] || *q != 3) return 2;
  *q = 7;
  if (a[2] != 7) return 3;
  putchar('a');
  /* The alignment of the address, and a signed integer type. */
  if ((unsigned long)&a[0] % _Alignof(int) != 0) return 4;
  long s = (long)&a[3];
  if (*(int *)s != 4) return 5;
  putchar('s');
  /* void * both ways. */
  void *v = (void *)n;
  if ((int *)v != &a[1]) return 6;
  if ((unsigned long)v != n) return 7;
  putchar('v');
  if ((unsigned long)fixed != 16) return 8;
  putchar('k');
  /* A short holding -1 converts to the pointer whose address is all
     ones (the implementation's mapping sign-extends, as GCC's does). */
  short m = -1;
  if ((unsigned long)(int *)m != ~0UL) return 9;
  /* An unsigned short with its high bit set zero-extends. */
  unsigned short um = 0x8001;
  if ((unsigned long)(int *)um != 0x8001UL) return 13;
  /* A pointer whose address fits converts to unsigned char. */
  if ((unsigned char)(int *)200 != 200) return 14;
  putchar('x');
  /* A runtime zero converts (6.3.2.3p5, the implementation's mapping)
     to the null pointer, as the constant does
     (6.3.2.3p3), and a reconstructed one-past pointer compares equal to
     a + 4 (6.5.6p8, 6.5.9p6) without a dereference. */
  unsigned long z = 0;
  if ((int *)z != (int *)0) return 10;
  int *e = (int *)((unsigned long)a + 4 * sizeof(int));
  if (e != a + 4) return 11;
  /* An in-bounds step back through it reaches a[3]. */
  if (*(e - 1) != 4) return 12;
  putchar('e');
  putchar('\n');
  return 0;
}
