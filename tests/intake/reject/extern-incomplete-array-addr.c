/* Outside the slice (original work, Apache-2.0); issues #1107, #1220.
   The address of an object of incomplete array type, evaluated: `&a`
   does not decay (C17 6.3.2.1p3) but has type `int (*)[]`, which the
   slice refuses (slice.type), as it refuses the address (slice.expr,
   #1220). Its decay (`a`, `a[i]`) is in the slice (#1207).
   expect: slice.type */
extern int a[];
int main(void) { (void)&a; return 0; }
