/* In the slice since fn-ptr F3b-i (original work, Apache-2.0): the
   access to a structure member holding a function pointer, through a
   pointer to the structure, in a function placed before any object of
   the structure type is defined (F3a refused this member access,
   slice.member; Slice.fnPtrMemberOk lifts it). */
typedef int (*F)(int);
struct S { F handlers[2]; };
static int run(struct S *q) { return q->handlers[1](1); }
static int one(int x) { return x; }
static int dec(int x) { return x - 1; }
static struct S t = { { one, dec } };
int main(void) { return run(&t); }
