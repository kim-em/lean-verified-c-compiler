/* Outside the slice: a symbol attribute the frontend drops after a
   pointer declarator's '*' (original work, Apache-2.0). GCC makes ap an
   alias of target, defined in this unit; the pinned lean-c-frontend keeps
   only 'aligned' there, so lean-cc would leave ap an undefined
   reference.
   expect: slice.placement-attribute */
int *target;
extern int * __attribute__((alias("target"))) ap;
int main(void) { return ap == 0; }
