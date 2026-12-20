/* In the slice (original work, Apache-2.0); issue #899. GNU __alignof__
   of an expression designating an object declared with an alignment
   other than its type's, which the unit does not otherwise use: the
   frontend folds it to GCC's value since lean-c-frontend#356 (before,
   __alignof__(*&a) was 8 for a raised and a lowered alignment). The
   host's GCC 11 gives 16, 16, 4, 4, 16 and 16, as the test compares. */
extern long a __attribute__((aligned(16)));
extern long b __attribute__((aligned(4)));
extern long c __attribute__((aligned(16)));
extern long c;
int main(void) {
  return __alignof__(a) == 16 && __alignof__(*&a) == 16 && __alignof__(b) == 4 &&
         __alignof__(*&b) == 4 && __alignof__(c) == 16 && __alignof__(*&c) == 16 ? 0 : 1;
}
