/* Outside the first slice (original work, Apache-2.0; decision 72):
   a GNU range designator whose value reads an object the initialiser
   before it writes through. p starts at z, so *p is defined in every
   order C17 6.7.9p23 allows. seed(a + 1) sets p to &a[1] and a[1] to 1.
   Evaluated once, *p + 1 gives a[1] == a[2] == 2 with seed first (GCC
   11.5's order) or 1 with the value first. Evaluating it again for each
   store lets the first range store change what the second reads, so
   a[2] would be 3, which neither order allows. Refused (slice.range;
   docs/C-SEMANTICS.md, GNU range designators).
   expect: slice.range */
int z;
int *p = &z;
int seed(int *q) { p = q; *q = 1; return 0; }
int f(void) {
  int a[3] = {[0] = seed(a + 1), [1 ... 2] = *p + 1};
  return a[2];
}
