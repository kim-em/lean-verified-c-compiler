/* Outside the slice: a placement attribute the frontend drops (original
   work, Apache-2.0). GCC puts an object declared retain in a section of
   its own, .data.table, flagged SHF_GNU_RETAIN, which --gc-sections
   keeps; the pinned lean-c-frontend discards the attribute, so lean-cc
   would put the object in .data.
   expect: slice.placement-attribute */
int table[2] __attribute__((retain)) = { 1, 2 };
int main(void) { return table[0] - 1; }
