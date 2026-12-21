/* Outside the slice (original work, Apache-2.0): an automatic structure
   initialised with a pointer to a variadic function, a function type
   outside the slice, in its member (Slice.checkInitStep,
   Slice.fnPtrMemberOk); a null member (`{0}`) is admitted
   (tests/intake/accept/fnptr-member-out.c).
   expect: slice.init */
typedef int (*V)(int, ...);
struct ops { V f; int k; };
int main(void) { V v = 0; struct ops o = { v, 0 }; return o.k; }
