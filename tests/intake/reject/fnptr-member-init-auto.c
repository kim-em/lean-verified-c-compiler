/* Outside the slice (original work, Apache-2.0): an automatic structure
   initialised with a pointer to a function with a `long double` parameter, a function type
   outside the slice, in its member, refused by type at the variable and
   the value's lvalue conversion (F3b-i settled item 21); a null member
   (`{0}`) is admitted (tests/intake/accept/fnptr-member-out.c).
   expect: slice.type */
typedef int (*V)(int, long double);
struct ops { V f; int k; };
int main(void) { V v = 0; struct ops o = { v, 0 }; return o.k; }
