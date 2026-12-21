/* Outside the slice (original work, Apache-2.0): an assignment to a
   structure member of type pointer to a variadic function, a function
   type outside the slice (Slice.fnPtrMemberOk), even of a null pointer.
   expect: slice.member */
struct ops { int (*f)(int, ...); int k; };
int main(void) { struct ops o = {0}; o.f = 0; return o.k; }
