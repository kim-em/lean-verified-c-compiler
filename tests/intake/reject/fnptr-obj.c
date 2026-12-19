/* Outside the slice, and not lifted by fn-ptr F3b (original work,
   Apache-2.0): a conversion of a pointer to a function to a pointer to
   an object, which C17 does not define (6.3.2.3p8 converts function
   pointers only to each other; J.5.7's common extension).
   expect: slice.conv */
static int inc(int x) { return x + 1; }
int main(void) {
  int *p = (int *)inc;
  return p != 0 ? 0 : 1;
}
