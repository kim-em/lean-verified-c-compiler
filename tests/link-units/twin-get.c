/* fn-ptr F3b-ii, slice.fnptr-twin across units (original work,
   Apache-2.0): `f`, taking this unit's `struct S *`, returned as an
   `int (*)(void)`; twin-call.c converts it back to a function type
   naming its own, other `struct S` and calls it. A foreign definition of
   `f` with `struct S` incomplete (twin-foreign.c) is compatible with both
   (C17 6.2.7p1), so the call is defined (6.3.2.3p8, 6.5.2.2p9); the
   link check refuses the pair (Driver.CLinkCheck.twinUnitsOK). */
struct S { int a; };
int f(struct S *p);
int (*get_f(void))(void) { return (int (*)(void))f; }
