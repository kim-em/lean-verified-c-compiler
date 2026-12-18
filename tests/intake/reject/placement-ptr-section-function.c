/* Outside the slice: a placement attribute the frontend drops after a
   pointer declarator's '*' (original work, Apache-2.0). GCC puts the
   pointer-returning function in .text.bank; the pinned lean-c-frontend
   keeps only 'aligned' there, so lean-cc would put it in .text.
   expect: slice.placement-attribute */
int * __attribute__((section(".text.bank"))) pick(void) { return 0; }
int main(void) { return pick() == 0; }
