/* Outside the first slice (original work, Apache-2.0; decision 72):
   a GNU range designator whose value reads an object the initialiser
   before it writes through. seed(a + 1) sets p to &a[1] and a[1] to 1;
   GCC 11.5 evaluates *p + 1 once, so a[1] and a[2] are both 2, where
   evaluating it again for each store lets the first range store change
   what the second reads (a[2] would be 3). Refused (slice.range;
   docs/C-SEMANTICS.md, GNU range designators).
   expect: slice.range */
int *p;
int seed(int *q) { p = q; *q = 1; return 0; }
int f(void) {
  int a[3] = {[0] = seed(a + 1), [1 ... 2] = *p + 1};
  return a[2];
}
