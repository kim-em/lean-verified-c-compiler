/* Outside the slice (original work, Apache-2.0): a static initialiser
   storing pointers to a function with a `long double` parameter, a function type outside the
   slice, into a structure member that is an array of them, refused by
   type at each function-to-pointer decay (F3b-i settled item 21). A
   member array of a function pointer type of the slice is initialised
   and called through, tests/intake/accept/fnptr-member-arr.c.
   expect: slice.type */
typedef int (*V)(int, long double);
int vinc(int x, long double y);
struct S { V handlers[2]; long k; };
static struct S s = { { vinc, vinc }, 1L };
int main(void) { return s.k != 1L; }
