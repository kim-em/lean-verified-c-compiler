/* Outside the slice (original work, Apache-2.0): a conversion of a
   pointer to a function to a pointer to an object, which C17 does not
   define (6.3.2.3p8 converts function pointers only to each other).
   expect: slice.conv */
static int inc(int x) { return x + 1; }
int main(void) {
  void *p = (void *)inc;
  return p != 0 ? 0 : 1;
}
