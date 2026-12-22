/* Original work, Apache-2.0; lean-c-frontend#494. An object pointer
   compared with a void * converts to the void * (C17 6.5.9p5), the
   comparison of musl's p == MAP_FAILED: the AST's conversion moved to the
   object pointer's side at #494, pinned here; the values are unchanged.
   The program exits 0. */
#define FAILED ((void *)-1)
int a[2];
static int eq(int *p, void *q) { return p == q; }
static int ne(void *q, int *p) { return q != p; }
int main(void) {
  int r = 0;
  if (!eq(a, (void *)a)) r |= 1;
  if (eq(a, (void *)(a + 1))) r |= 2;
  if (!ne((void *)(a + 1), a)) r |= 4;
  if (eq(a, FAILED)) r |= 8;
  return r;
}
