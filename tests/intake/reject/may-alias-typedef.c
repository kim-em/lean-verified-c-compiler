/* Outside the slice (original work, Apache-2.0): GNU may_alias on a
   typedef, the type of a local pointer's target. The frontend keeps it
   (Quals.mayAlias, lean-c-frontend#480), and the intake refuses every
   type that has it (Slice.checkMayAlias): an access through it may access
   an object of any type, which the slice's type-based reasoning
   (Slice.sizeMayAlias) does not allow for.
   expect: slice.may-alias */
typedef short __attribute__((may_alias)) S;
int main(void) {
  int x = 0;
  S *p = (S *)&x;
  *p = 1;
  return x - 1;
}
