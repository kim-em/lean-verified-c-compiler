/* In the slice since milestone 4 (original work, Apache-2.0), linked with
   the C library only (tests/run.sh, accept-libc): the C library's memcpy
   through <string.h> (C17 7.24.2.1), whose source parameter is a
   const void *, the conversions of int * and struct pt * to void * and
   const void *, a const void * of the program's own, and a call with
   void * operands through a helper that forwards a length parameter.
   calls (one name per call site): memcpy memcpy memcpy memcpy memcpy */
#include <string.h>
int putchar(int c);

struct pt { int x; long y; char c; };
struct two { short a; short b; };

/* A const void * parameter: the first byte it points to. */
static int first_byte(const void *p) { return *(const unsigned char *)p; }

/* memcpy of a void * destination, a const void * source and a length
   parameter. */
static void *copy(void *d, const void *s, unsigned long n) { return memcpy(d, s, n); }

int main(void) {
  struct pt src = { 3, 4, 5 }, dst = { 0, 0, 0 };
  void *r = memcpy(&dst, &src, sizeof src);
  if (r != &dst || dst.x != 3 || dst.y != 4 || dst.c != 5) return 1;
  int a[4] = { 1, 2, 3, 4 }, b[4] = { 0, 0, 0, 0 };
  memcpy(b, a, sizeof a);
  if (b[0] != 1 || b[1] != 2 || b[2] != 3 || b[3] != 4) return 2;
  const void *cv = &src;
  if (cv != (const void *)&src) return 3;
  /* A member copy writes only its n bytes (C17 7.24.2.1p2): the other
     members keep their sentinels. */
  dst.x = 9; dst.y = 10; dst.c = 11;
  memcpy(&dst.x, cv, sizeof dst.x);
  if (dst.x != 3 || dst.y != 10 || dst.c != 11) return 4;
  /* A member copy followed directly by another member, from a source
     whose next member differs from it: an overlong copy overwrites it. */
  struct two w = { 9, 10 }, v = { 6, 99 };
  const void *vv = &v;
  memcpy(&w.a, vv, sizeof w.a);
  if (w.a != 6 || w.b != 10) return 5;
  /* A run-time length: three of the four ints, the fourth kept. */
  int c[4] = { 0, 0, 0, 8 };
  unsigned long n = 3 * sizeof c[0];
  if (copy(c, a, n) != (void *)c || c[0] != 1 || c[1] != 2 || c[2] != 3 || c[3] != 8) return 6;
  /* A run-time length of zero copies nothing. */
  int e[4] = { 5, 6, 7, 9 };
  if (copy(c, e, n - n) != (void *)c || c[0] != 1 || c[1] != 2 || c[2] != 3 || c[3] != 8) return 7;
  unsigned char one = 7;
  putchar('0' + first_byte(&one));
  putchar('0' + dst.x + b[3]);
  putchar('\n');
  return 0;
}
