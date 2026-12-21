/* Outside the slice (original work, Apache-2.0): the address of a
   structure member of type pointer to a variadic function (`&o.f`), a
   function type outside the slice (Slice.fnPtrMemberOk): the access is
   refused, though the structure is in the slice.
   expect: slice.member */
typedef int (*V)(int, ...);
struct ops { V f; };
static struct ops o;
int main(void) { return &o.f == 0; }
