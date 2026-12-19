/* Outside the slice (original work, Apache-2.0); found in review of the
   #844 v10 bump. An external declaration with a lowered alignment that
   the unit refers to only in alignment queries: the queries are folded
   to constants that name nothing, and the pinned frontend gives
   `__alignof__(a)` 4 but `__alignof__(*&a)` 8, where GCC gives 4 to both,
   so `equal` would be 0 here and 1 under GCC. The slice refuses the
   declaration whether or not it is referred to (Slice.loweredAlign).
   expect: slice.align */
extern long a __attribute__((aligned(4)));
static int equal = __alignof__(a) == __alignof__(*&a);
int main(void) { return equal; }
