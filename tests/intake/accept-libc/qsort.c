/* In the slice since fn-ptr F3b-i (original work, Apache-2.0), linked
   with the C library only (tests/run.sh, accept-libc): the C library's
   qsort (C17 7.22.5.2), whose comparison parameter is a pointer to a
   function, called with static comparison functions of the unit, which
   qsort calls back; once through a pointer parameter of the unit's own;
   once with a comparison that, on its first call, sorts another array,
   so the qsort calls nest (C17 7.22.5p3 forbids altering only the array
   being sorted; C17 leaves the library's reentrancy unguaranteed,
   7.1.4p4, and the fixture relies on the tested glibc's reentrant
   qsort); and once with no elements, which makes no comparison
   and leaves the array as it was (7.22.5p1), printed after it.
   calls (one name per call site): qsort qsort qsort qsort qsort printf printf printf printf printf printf printf */
#include <stdio.h>
#include <stdlib.h>

static int up(const void *a, const void *b) {
  int x = *(const int *)a, y = *(const int *)b;
  return (x > y) - (x < y);
}
static int down(const void *a, const void *b) { return up(b, a); }

static int w[3] = {1, 3, 2};
static int nested;
static int upn(const void *a, const void *b) {
  if (!nested) {
    nested = 1;
    qsort(w, 3, sizeof w[0], down);
  }
  return up(a, b);
}

static void sort(int *v, unsigned long n, int (*cmp)(const void *, const void *)) {
  qsort(v, n, sizeof v[0], cmp);
}

int main(void) {
  int v[8] = {5, -3, 9, 0, 9, 2, -7, 4};
  int i;
  qsort(v, 8, sizeof v[0], up);
  printf("%d", v[0]);
  for (i = 1; i < 8; i++) printf(" %d", v[i]);
  sort(v, 8, &down);
  for (i = 0; i < 8; i++) printf(" %d", v[i]);
  qsort(v, 8, sizeof v[0], upn);
  for (i = 0; i < 8; i++) printf(" %d", v[i]);
  printf(" %d %d %d", w[0], w[1], w[2]);
  qsort(v, 0, sizeof v[0], down);
  for (i = 0; i < 8; i++) printf(" %d", v[i]);
  printf("\n");
  return 0;
}
