/* Outside the first slice (original work, Apache-2.0). A GNU range
   designator evaluates its expression once: lean-c-frontend holds it in a
   block-scope temporary, __range.N, assigned by the first store and read
   by the others. The intake refuses a range designator whose value is
   replicated (a generated __range temporary, or one value expression
   stored several times) and may have side effects or read an object; a
   one-element range makes one store and no temporary (slice.range;
   docs/C-SEMANTICS.md, GNU range designators). Here next() gives both
   checks' diagnostics at one position, so either passes this fixture;
   tests/lean/IntakeTests.lean (`range`, the same shape) requires both,
   and range-read.c and range-read-member.c test the replicated reads
   with no temporary.
   expect: slice.range */
int next(void);
int f(void) {
  int a[4] = {[0 ... 3] = next()};
  return a[0] + a[3];
}
