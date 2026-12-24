/* Outside the slice (original work, Apache-2.0): a call through a
   structure member of type pointer to a function with a `long double` parameter, a function
   type outside the slice, the member reached through a pointer, refused
   by type at the called pointer and its lvalue conversion (F3b-i settled
   item 21).
   expect: slice.type */
struct ops { int (*f)(int, long double); };
int run(struct ops *p) { return p->f(1, 2); }
