/* The foreign component of tests/intake/reject/fnptr-twin-tag.c
   (original work, Apache-2.0): `f` defined with a pointer to an
   incomplete `struct S`, compatible with both of that unit's `struct S`
   (C17 6.2.7p1). */
int puts(const char *s);
struct S;
void f(struct S *p) { puts(p ? "ok" : "null"); }
