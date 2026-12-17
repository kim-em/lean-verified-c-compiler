/* Outside the first slice (original work, Apache-2.0). A GNU range
   designator evaluates its expression once: lean-c-frontend holds it in a
   block-scope temporary, __range.N, assigned by the first store and read
   by the others. The intake refuses a range designator whose value has
   side effects or reads an object (slice.range; docs/C-SEMANTICS.md, GNU
   range designators).
   expect: slice.range */
int next(void);
int f(void) {
  int a[4] = {[0 ... 3] = next()};
  return a[0] + a[3];
}
