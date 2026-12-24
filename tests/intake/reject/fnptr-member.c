/* Outside the slice (original work, Apache-2.0): a read of a structure
   member of type pointer to a function with a `long double` parameter, a function type outside
   the slice, refused by type at its lvalue conversion (F3b-i settled item
   21; a member of a function pointer type of the slice is read,
   tests/intake/accept/fnptr-member-access.c). The structure is in the
   slice, and its object, of static storage, null-initialised
   (tests/intake/accept/fnptr-member-out.c).
   expect: slice.type */
struct ops { int (*f)(int, long double); };
static struct ops o;
int main(void) { return o.f != 0; }
