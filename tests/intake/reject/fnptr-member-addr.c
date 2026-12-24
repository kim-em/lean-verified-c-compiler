/* Outside the slice (original work, Apache-2.0): the address of a
   structure member of type pointer to a function with a `long double` parameter (`&o.f`), a
   function type outside the slice, refused by type at the `&` (F3b-i
   settled item 21); the structure is in the slice.
   expect: slice.type */
typedef int (*V)(int, long double);
struct ops { V f; };
static struct ops o;
int main(void) { return &o.f == 0; }
