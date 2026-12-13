/* Outside the first slice (original work, Apache-2.0). A GNU range
   designator evaluates its expression once: lean-c-frontend holds it in a
   block-scope temporary, __range.N, assigned by the first store and read
   by the others. The semantics may perform the stores in any order, so a
   read could precede the assignment; a later slice can sequence the
   assigning store first.
   expect: slice1.range */
int next(void);
int f(void) {
  int a[4] = {[0 ... 3] = next()};
  return a[0] + a[3];
}
