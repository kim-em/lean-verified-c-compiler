/* Outside the slice (original work, Apache-2.0); lean-c-frontend#400,
   issue #358. __builtin_expect whose hint has a side effect, of a value
   GCC does not fold: GCC evaluates the hint, then the value, and the
   pinned frontend keeps both, with the sequence points of a call, as a
   statement expression, which the slice refuses (the hint's store is not
   dropped). A side effect in the value alone: expect-sequenced.c.
   expect: slice.expr */
long hint;
int main(void) {
  long v = 0;
  (void)__builtin_expect(v, (hint = 1, 1L));
  return hint != 1;
}
