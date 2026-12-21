/* Outside the slice (original work, Apache-2.0): a call through a
   structure member of type pointer to a variadic function, a function
   type outside the slice (Slice.fnPtrMemberOk), the member reached
   through a pointer.
   expect: slice.member */
struct ops { int (*f)(int, ...); };
int run(struct ops *p) { return p->f(1, 2); }
