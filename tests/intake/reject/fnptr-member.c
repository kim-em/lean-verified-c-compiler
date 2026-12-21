/* Outside the slice (original work, Apache-2.0): a read of a structure
   member of type pointer to a variadic function, a function type outside
   the slice (Slice.fnPtrMemberOk; a member of an admitted function
   pointer type is read, tests/intake/accept/fnptr-member-access.c). The
   structure is in the slice, and its object, of static storage,
   null-initialised (tests/intake/accept/fnptr-member-out.c).
   expect: slice.member */
struct ops { int (*f)(int, ...); };
static struct ops o;
int main(void) { return o.f != 0; }
