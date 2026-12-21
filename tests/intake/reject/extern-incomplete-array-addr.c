/* Outside the slice (original work, Apache-2.0); issue #1107.
   The address of an object of incomplete array type, evaluated: `&a`
   does not decay (C17 6.3.2.1p3) but has type `int (*)[]`, which the
   slice refuses (slice.type), so no use of such an object reaches the
   semantics, which has none (C.DeclTypeOK).
   expect: slice.type */
extern int a[];
int main(void) { (void)&a; return 0; }
