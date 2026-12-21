/* Outside the slice (original work, Apache-2.0): a GNU builtin's name
   declared in a system header (the line marker's flag 3), whose unused
   definitions Slice.prune removes: here an object the frontend's call of
   the builtin by its spelling leaves unreferenced. GCC calls keep and
   returns 0; the frontend byte-swaps (fn-ptr F3a's twenty-fourth review).
   Refused by the driver's check of the syntax tree and the
   intake's check of the AST (Slice.checkBuiltinNames).
   expect: slice.builtin (header) */
# 1 "vendor.h" 1 3
static unsigned keep(unsigned x) { return x; }
static unsigned (*__builtin_bswap32)(unsigned) = keep;
int main(void) { return __builtin_bswap32(1u) != 1u; }
