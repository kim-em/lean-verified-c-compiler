/* Outside the slice (original work, Apache-2.0): a call, in an initialiser, passing a long for an int parameter of a function without a prototype (C17 6.5.2.2p6: the promoted argument type is not compatible with the parameter's, undefined; refused).
   expect: slice.call */
static int f(a) int a; { return a; }
int main(void) {
  int y = f(1L);
  return y != 1;
}
