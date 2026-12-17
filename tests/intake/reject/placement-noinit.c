/* Outside the slice: a placement attribute the frontend drops (original
   work, Apache-2.0). GCC puts an uninitialised object declared noinit in
   .noinit; the pinned lean-c-frontend ignores the attribute with only a
   warning, so lean-cc would put it in .bss.
   expect: slice.placement-attribute */
int boot_count __attribute__((noinit));
int main(void) { return boot_count; }
