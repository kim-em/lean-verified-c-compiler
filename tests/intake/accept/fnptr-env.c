/* In the slice since fn-ptr F3b-i (original work, Apache-2.0): pointers
   to functions across the boundary with a foreign component
   (accept-env/fnptr-env.c, compiled by gcc). A pointer to a function of
   the unit passed as a parameter and as a variadic argument (6.5.2.2p7:
   no promotion changes it; also past the sixth argument, on the stack;
   and a function pointer as a seventh fixed parameter of the unit's
   `useven`, on the stack, passed by the foreign side's `fcall7` (its own
   `fdec`) and by the unit itself (its own `tri`): a foreign
   function with more than six fixed INTEGER parameters is refused at the
   link, Link.LinkError.arity, until abi-match C3, when the unit's call of
   a foreign seven-parameter function with a function pointer last can be
   tested here),
   and the foreign function calling it back; a pointer received back as a
   result and called; the address of a foreign function, received from
   the foreign side (the unit taking it itself is refused in a dynamic
   non-PIE link, [driver.fn-addr-nopie], fn-ptr F3a), passed out and called
   through (the unit also calls it directly, so the linked model has its
   block, C17 6.5.2.2p9); and a function of the unit
   taking a pointer to a function, called back by the foreign side with
   one (an incoming parameter), and one returning a pointer to a
   function, called back by the foreign side, which calls the result;
   and the null pointer across the boundary (C17 6.3.2.3p3, p4): passed
   out and received back as a result, and passed in to a function of the
   unit, which checks it before any call through it. */
int putchar(int c);

int fapply(int (*f)(int), int x);
int fsumv(int n, ...);
int flast22(int n, ...);
int (*fkeep(int (*f)(int)))(int);
int (*fgetdec(void))(int);
int fdec(int x);
int fcall7(int (*h)(int, int, int, int, int, int, int (*)(int)));
int fvia(int (*g)(int (*)(int), int), int (*f)(int), int x);
int fpick(int (*(*pick)(int))(int), int k, int x);
int fnull(int (*g)(int (*)(int)));

static int inc(int x) { return x + 1; }
static int sq(int x) { return x * x; }
static int cube(int x) { return x * x * x; }
static int tri(int x) { return 3 * x; }
static int useven(int a, int b, int c, int d, int e, int f, int (*g)(int)) { return g(a + 2 * b + 3 * c + 4 * d + 5 * e + 6 * f) + 1000; }
static int uapply(int (*f)(int), int x) { return f(x) + 100; }
static int (*upick(int k))(int) { return k ? sq : inc; }
static int unull(int (*f)(int)) { return f == 0 ? 7 : f(1); }

int main(void) {
  int (*k)(int) = fkeep(sq);
  int (*d)(int) = fgetdec();
  int r = fapply(inc, 1) * 10 + fapply(d, 10) - 18 + fsumv(2, inc, 3, sq, 4) - 24 + k(5) + fkeep(d)(3);
  r += fkeep(inc) == inc;
  r += fsumv(4, inc, 1, sq, 2, tri, 3, cube, 4) - 1009;
  /* A function pointer as the 22nd argument, the last the slice passes
     (Slice.checkVaArgs), on the stack. */
  r += flast22(20, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, inc) - 211;
  r += fdec(1);
  r += fcall7(useven) - 1090;
  r += useven(6, 5, 4, 3, 2, 1, tri) - 1168;
  r += fvia(uapply, sq, 3) - 109;
  r += fpick(upick, 1, 3) - 9 + fpick(upick, 0, 30) - 31;
  r += fkeep(0) == 0;
  r += fnull(unull) - 7;
  putchar('0' + r / 10);
  putchar('0' + r % 10);
  putchar('\n');
  return 0;
}
