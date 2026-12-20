/* Outside the slice (original work, Apache-2.0): the driver's frontend
   profile (class alloca, lean-c-frontend#365) makes __has_builtin 0 for
   __builtin_alloca and its two aligned forms, so a program's fallback is
   taken. If any of the three queries answered 1, this unit would be only
   main, and accepted; with all three 0 it declares an over-aligned
   object, which the slice refuses.
   expect: slice.align */
#if !__has_builtin(__builtin_alloca) && !__has_builtin(__builtin_alloca_with_align) \
    && !__has_builtin(__builtin_alloca_with_align_and_max)
_Alignas(16) int fallback_taken;
#endif
int main(void) { return 0; }
