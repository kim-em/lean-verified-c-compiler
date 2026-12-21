/* Outside the slice until fn-ptr F3b (original work, Apache-2.0): the
   access to a structure member holding a function pointer, through a
   pointer to a structure that is only declared here (no object of the
   structure type is defined, so the member access is the refusal).
   expect: slice.member */
typedef int (*F)(int);
struct S { F handlers[2]; };
extern struct S *q;
int run(void) { return q->handlers[1](1); }
