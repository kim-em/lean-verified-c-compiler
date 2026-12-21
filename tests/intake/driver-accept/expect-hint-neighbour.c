/* Accepted (original work, Apache-2.0); issue #358: the neighbour of
   driver-reject/expect-hint.c, whose hint is an integer constant
   expression, which has no side effect for the pinned frontend to drop;
   exits 0 under GCC 11 and 14.
   expect-exit: 0 */
long h;
enum { LIKELY = 1 };
int main(void) {
  long x = 1;
  if (__builtin_expect(x, LIKELY)) h += 2;
  if (__builtin_expect(!!(h = h + 1), (long)sizeof(int) == 4)) h += 0;
  return h != 3;
}
