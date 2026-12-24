/* slice.fnptr-twin across units since #1404 (original work, Apache-2.0):
   an untagged structure `{ char c; int i; }`, `i` at offset 4;
   twin-packed-call.c's is the same with `__attribute__((packed))`, `i`
   at offset 1. GNU layout attributes change offsets without changing the
   member names and types C17 6.2.7p1 compares, so the link check compares
   untagged twins without offsets (Slice.compKeys) and refuses the pair
   (docs/C-SEMANTICS.md, the home of an external definition). */
typedef struct { char c; int i; } A;
static int f(A *p) { (void)p; return 41; }
int (*get_f(void))(void) { return (int (*)(void))f; }
