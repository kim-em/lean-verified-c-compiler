/* In the slice since fn-ptr F3b-i (original work, Apache-2.0); issue
   #862: as static-init-cond-fn.c, for a block-scope static. */
static int f(int x) { return x; }
int main(void) { static int x; static int *p = &f ? &x : 0; return p != &x; }
