/* Outside the slice (original work, Apache-2.0): an indirect call through a
   pointer to a qualified function type (C17 6.7.3p9 leaves a qualified
   function type undefined; GCC accepts it with a pedantic warning). The
   frontend's checker rejects the call too (kim-em/lean-c-frontend#384);
   the driver gives the slice's reason (fn-ptr F3a's ninth review).
   expect: slice.type */
typedef int FT(int);
const FT *p;
int main(void) { return p(1); }
