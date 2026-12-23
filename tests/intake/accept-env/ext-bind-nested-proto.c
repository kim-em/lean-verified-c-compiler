/* The foreign component of accept/ext-bind-nested-proto.c (original
   work, Apache-2.0): `f`'s parameter is a pointer to a function type
   without a prototype, compatible with both of the unit's calls'
   parameter types. */
void f(void (*p)()) { (void)p; }
void (*getf(void))(void) { return (void (*)(void))f; }
