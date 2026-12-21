/* fn-ptr F3b-ii, slice.fnptr-twin across units (original work,
   Apache-2.0): an untagged structure ending in a flexible array member,
   size 4; twin-flex-call.c's has `char d[8]` in its place, size 12.
   They are compatible (C17 6.2.7p1, 6.7.6.2p6), not under C.CompMatch,
   which asks for one size, so a call through a pointer converted between
   function types naming them is defined in C17 and not in the
   semantics; the link check refuses the pair. */
typedef struct { int n; char d[]; } A;
static int f(A *p) { (void)p; return 41; }
int (*get_f(void))(void) { return (int (*)(void))f; }
