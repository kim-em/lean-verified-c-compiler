/* The struct case of #1404 across units (original work, Apache-2.0;
   decision 72), with ext-bind-twin-b.c: this unit calls the external `f`
   first, directly, with a pointer to its `struct S`, and returns `f` as an
   `int (*)(void)`; ext-bind-twin-b.c then calls it through a conversion
   to a function type naming its own, other `struct S`. The foreign `f`
   (twin-foreign.c) takes a pointer to a `struct S` it only declares,
   compatible with both (C17 6.2.7p1), so both calls are defined. Without
   a contract type the semantics reads `f`'s type in the first call's
   home, where the other `struct S` is not; the link check refuses the pair
   (Driver.CLinkCheck.twinUnitsOK, slice.fnptr-twin; docs/C-SEMANTICS.md,
   the home of an external definition). */
struct S { int a; };
int f(struct S *p);
int first(void) { struct S s = {1}; return f(&s) - 41; }
int (*get_f(void))(void) { return (int (*)(void))f; }
