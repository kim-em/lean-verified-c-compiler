/* Outside the slice (original work, Apache-2.0): a static initialiser
   storing pointers to a variadic function, a function type outside the
   slice, into a structure member that is an array of them (the check
   follows arrays, CType.fnPtrHeld; Slice.StaticInit.fnMember). A member
   array of an admitted function pointer type is initialised and called
   through, tests/intake/accept/fnptr-member-arr.c.
   expect: slice.init */
typedef int (*V)(int, ...);
int vinc(int x, ...);
struct S { V handlers[2]; long k; };
static struct S s = { { vinc, vinc }, 1L };
int main(void) { return s.k != 1L; }
