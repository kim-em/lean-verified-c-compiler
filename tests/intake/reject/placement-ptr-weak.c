/* Outside the slice: a symbol attribute the frontend drops after a
   pointer declarator's '*' (original work, Apache-2.0). GCC makes x a
   weak definition, which a strong definition in another unit overrides;
   the pinned lean-c-frontend keeps only 'aligned' there, so lean-cc
   would emit a strong one without a diagnostic.
   expect: slice.placement-attribute */
int * __attribute__((weak)) x;
int main(void) { return x == 0; }
