/* Outside the slice (original work, Apache-2.0); issue #862: as
   static-init-cond-fn.c, for a block-scope static.
   expect: slice.type */
static int f(int x) { return x; }
int main(void) { static int x; static int *p = &f ? &x : 0; return p != &x; }
