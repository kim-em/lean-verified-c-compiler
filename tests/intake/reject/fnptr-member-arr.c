/* Outside the slice until fn-ptr F3b (original work, Apache-2.0): a
   structure member that is an array of function pointers (the check
   follows arrays, CType.fnPtrHeld). The expectation is met by the
   object's own declaration; tests/intake/reject/fnptr-member-access.c
   checks the access through a pointer alone.
   expect: slice.type */
typedef int (*F)(int);
struct S { F handlers[2]; };
static int inc(int x) { return x + 1; }
static struct S s = { { inc, inc } };
int main(void) { struct S *q = &s; return q->handlers[1](1) == 2 ? 0 : 1; }
