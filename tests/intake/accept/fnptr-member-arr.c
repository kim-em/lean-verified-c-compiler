/* In the slice since fn-ptr F3b-i (original work, Apache-2.0): a
   structure member that is an array of function pointers, reached
   through a pointer to the structure (F3a's refusal, which followed
   arrays, CType.fnPtrHeld, is lifted: Slice.fnPtrMemberOk). */
typedef int (*F)(int);
struct S { F handlers[2]; };
static int inc(int x) { return x + 1; }
static struct S s = { { inc, inc } };
int main(void) { struct S *q = &s; return q->handlers[1](1) == 2 ? 0 : 1; }
