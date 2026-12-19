/* Outside the slice (original work, Apache-2.0): a pointer to a
   function as an operand of __builtin_memcpy, converted to
   'const void *', which C17 does not define (6.3.2.3p8 converts function
   pointers only to each other; the copy would read the function's
   bytes). Copying a function pointer object, '&f', is in the slice.
   expect: slice.conv */
static int inc(int x) { return x + 1; }
int main(void) {
  unsigned char b[8];
  int (*f)(int) = inc;
  __builtin_memcpy(b, f, 8);
  return b[0] == 0;
}
