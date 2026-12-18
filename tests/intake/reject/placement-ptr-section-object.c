/* Outside the slice: a placement attribute the frontend drops after a
   pointer declarator's '*' (original work, Apache-2.0). GCC applies the
   section to the declaration and puts x in .bank; the pinned
   lean-c-frontend keeps only 'aligned' there, so lean-cc would put x in
   .bss without a diagnostic.
   expect: slice.placement-attribute */
int * __attribute__((section(".bank"))) x;
int main(void) { return x == 0; }
