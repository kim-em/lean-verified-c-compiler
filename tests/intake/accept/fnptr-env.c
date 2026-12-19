/* In the slice since fn-ptr F3b-i (original work, Apache-2.0): pointers
   to functions across the boundary with a foreign component
   (accept-env/fnptr-env.c, compiled by gcc). A pointer to a function of
   the unit passed as a parameter and as a variadic argument (6.5.2.2p7:
   no promotion changes it), and the foreign function calling it back; a
   pointer received back as a result and called; and the address of a
   foreign function the unit declares, passed out and called through. */
int putchar(int c);

int fapply(int (*f)(int), int x);
int fsumv(int n, ...);
int (*fkeep(int (*f)(int)))(int);
int fdec(int x);

static int inc(int x) { return x + 1; }
static int sq(int x) { return x * x; }

int main(void) {
  int (*k)(int) = fkeep(sq);
  int r = fapply(inc, 1) + fapply(fdec, 10) + fsumv(2, inc, 3, sq, 4) + k(5) + fkeep(&fdec)(3);
  r += fkeep(inc) == inc;
  putchar('0' + r / 10);
  putchar('0' + r % 10);
  putchar('\n');
  return 0;
}
