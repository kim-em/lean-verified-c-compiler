/* Outside the slice (original work, Apache-2.0): a call through a
   pointer to a function with 23 parameters. Bounds caps every call's
   function type at 22 parameters of class INTEGER (Bounds.maxParams,
   Slice.maxCallArgs since #776: six in registers, the rest on the
   stack), and the slice's own bound on a call's arguments is the same.
   The pointer is only declared, so the call is the node Bounds refuses.
   expect: bounds.params */
typedef int (*F23)(int, int, int, int, int, int, int, int, int, int, int, int, int, int, int, int, int, int, int, int, int, int, int);
extern F23 p;
int main(void) { return p(0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0); }
