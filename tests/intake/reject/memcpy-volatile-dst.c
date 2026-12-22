/* Outside the slice: a copy to an object defined volatile (original
   work, Apache-2.0). The C semantics makes it undefined
   (RedUB.volCopy, C17 6.7.3p6; SemTestsVolCopyFrontend runs the
   frontend on this call); the slice keeps automatic volatile objects and
   pointers to volatile objects out (c-2c), so no accepted program
   reaches it.
   expect: slice.volatile */
void f(void) {
  volatile int v;
  int s = 0;
  __builtin_memcpy((void *)&v, &s, 4);
}
