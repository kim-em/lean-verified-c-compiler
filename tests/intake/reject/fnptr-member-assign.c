/* Outside the slice (original work, Apache-2.0): an assignment to a
   structure member of type pointer to a function with a `long double` parameter, a function
   type outside the slice, even of a null pointer, refused by type at the
   assignment (F3b-i settled item 21); the structure is in the slice.
   expect: slice.type */
struct ops { int (*f)(int, long double); int k; };
int main(void) { struct ops o = {0}; o.f = 0; return o.k; }
