/* Outside the slice until fn-ptr F3b (original work, Apache-2.0): a
   static initialiser storing pointers to functions into a structure
   member that is an array of them (the check follows arrays,
   CType.fnPtrHeld; Slice.StaticInit.fnMember). The call through the
   member is refused too (slice.member);
   tests/intake/reject/fnptr-member-access.c checks the access alone.
   expect: slice.init */
typedef int (*F)(int);
struct S { F handlers[2]; };
static int inc(int x) { return x + 1; }
static struct S s = { { inc, inc } };
int main(void) { struct S *q = &s; return q->handlers[1](1) == 2 ? 0 : 1; }
