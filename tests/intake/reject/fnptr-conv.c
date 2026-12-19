/* Outside the slice until fn-ptr F3b (original work, Apache-2.0): a
   conversion of a function designator's decay to a pointer to another
   function type (C17 6.3.2.3p8 allows it; a call at a type incompatible
   with the function's is undefined, 6.5.2.2p9). Its one cast is the one
   refusal; fnptr-conv-back.c converts a function pointer object back.
   expect: slice.conv */
static long inc(long x) { return x + 1; }
int main(void) {
  int (*p)(int) = (int (*)(int))inc;
  return p != 0 ? 0 : 1;
}
