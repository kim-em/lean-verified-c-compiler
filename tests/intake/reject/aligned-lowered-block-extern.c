/* Outside the slice (original work, Apache-2.0): as
   aligned-lowered-extern.c, with the declaration at block scope.
   expect: slice.align */
int main(void) {
    extern long a __attribute__((aligned(4)));
    return (int)__alignof__(a) * 10 + (int)__alignof__(*&a);
}
