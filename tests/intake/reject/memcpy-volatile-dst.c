/* Outside the slice: a copy to an object defined volatile (original
   work, Apache-2.0). The C semantics makes it undefined
   (RedUB.volCopy, C17 6.7.3p6; SemTestsVolCopyFrontend runs the
   frontend on such a call). The volatile array is in the slice (a static
   object, c-2c), so the only refusal is the operand's: a __builtin_memcpy
   operand converted from a pointer to a volatile object
   (Slice.checkMemcpyPtr; tests/run.sh checks its message).
   expect: slice.volatile */
volatile int v[1];
void f(void) {
  int s = 0;
  __builtin_memcpy((void *)v, &s, sizeof s);
}
