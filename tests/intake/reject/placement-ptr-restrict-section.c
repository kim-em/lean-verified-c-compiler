/* Outside the slice: a placement attribute the frontend drops after a
   pointer declarator's '*' and a restrict qualifier (original work,
   Apache-2.0). GCC puts x in .bank; the pinned lean-c-frontend keeps only
   'aligned' there, so lean-cc would put x in .bss.
   expect: slice.placement-attribute */
int * restrict __attribute__((section(".bank"))) x;
int main(void) { return x == 0; }
