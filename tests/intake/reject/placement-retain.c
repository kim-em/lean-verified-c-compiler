/* Outside the slice: a placement attribute the frontend drops (original
   work, Apache-2.0). GCC puts a function or object declared retain in a
   section of its own flagged SHF_GNU_RETAIN (.text.keep, .data.table),
   which --gc-sections keeps; the pinned lean-c-frontend ignores the
   attribute with only a warning, so lean-cc would put them in .text and
   .data.
   expect: slice.placement-attribute */
__attribute__((retain)) int keep(void) { return 0; }
int table[2] __attribute__((retain)) = { 1, 2 };
int main(void) { return keep() + table[0] - 1; }
