/* Outside the slice: a placement attribute the frontend drops (original
   work, Apache-2.0). GCC puts a function declared retain in a section of
   its own, .text.keep, flagged SHF_GNU_RETAIN, which --gc-sections keeps;
   the pinned lean-c-frontend discards the attribute, so lean-cc would put
   the function in .text.
   expect: slice.placement-attribute */
__attribute__((retain)) int keep(void) { return 0; }
int main(void) { return keep(); }
