/* Outside the slice, and still after fn-ptr F3b (original work,
   Apache-2.0): a pointer to a function as an operand of __builtin_memcpy,
   converted to 'const void *' as the source and cast to 'void *' as the
   destination, conversions C17 does not define (6.3.2.3p1, p8; J.5.7's
   common extension). A copy of the pointer's bytes passes '&f'.
   expect: slice.conv */
static int inc(int x) { return x + 1; }
int main(void) {
  unsigned char b[8];
  int (*f)(int) = inc;
  __builtin_memcpy(b, f, 8);
  __builtin_memcpy((void *)f, b, 8);
  return b[0] == 0;
}
