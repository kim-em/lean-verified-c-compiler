/* Outside the slice (original work, Apache-2.0): a static initialiser
   storing a pointer to a function with a `long double` parameter, a function type outside the
   slice, into a member of a structure nested in another, refused by type
   at the function-to-pointer decay (F3b-i settled item 21).
   expect: slice.type */
int vinc(int x, long double y);
struct ops { int (*f)(int, long double); };
struct outer { int k; struct ops o; };
static struct outer x = { 1, { vinc } };
int main(void) { return x.k - 1; }
