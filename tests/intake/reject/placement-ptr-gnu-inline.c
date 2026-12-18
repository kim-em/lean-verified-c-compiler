/* Outside the slice: a symbol attribute the frontend drops after a
   pointer declarator's '*' (original work, Apache-2.0). GCC makes the
   extern inline definition a GNU inline one, which emits no symbol (a
   call that stays out of line refers to an external definition); the
   pinned lean-c-frontend keeps
   only 'aligned' there.
   expect: slice.placement-attribute */
extern inline int * __attribute__((gnu_inline)) pick(void) { return 0; }
int main(void) { return 0; }
