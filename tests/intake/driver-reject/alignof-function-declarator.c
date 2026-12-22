/* Original work, Apache-2.0; issues #980 and #1417. expect: driver.alignof-function
   GNU __alignof__ of a function whose aligned(32) attribute is inside a
   parenthesised declarator, where GCC ignores it: GCC 11 and 14 give 1
   for __alignof__(g) and 2 for __alignof__(*g) + __alignof__(*&g), and
   the pinned lean-c-frontend (d4fe3bf7) applies the attribute and folds
   them to 32 and 64 (lean-c-frontend#543). The driver refuses the query
   (Driver/GnuFold.lean) until the frontend's fix. With NEIGHBOUR defined
   (accept/alignof-function-declarator-neighbour.c) the declarator holds
   aligned(1), which the scan admits, and the same queries give 1 and 2
   in GCC and in the frontend.
   The program exits 0 when each query has GCC's value. */
#ifndef NEIGHBOUR
void (__attribute__((aligned(32))) g)(void);
#else
void (__attribute__((aligned(1))) g)(void);
#endif
int main(void) {
  return (__alignof__(g) != 1) | (__alignof__(*g) + __alignof__(*&g) != 2) << 1; /* trigger */
}
