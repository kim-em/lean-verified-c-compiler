/* Outside the slice: a placement attribute the frontend drops after a
   pointer declarator's '*' (original work, Apache-2.0). GCC makes x a
   common symbol (.comm x,8,8), which a strong definition in another unit
   overrides; the pinned lean-c-frontend keeps only 'aligned' there (with
   a warning), so lean-cc would make it an ordinary .bss definition.
   expect: slice.placement-attribute */
int * __attribute__((common)) x;
int main(void) { return x == 0; }
