/* Outside the slice (original work, Apache-2.0): a definition whose
   parameter is declared as a pointer to a function type without a
   prototype, after a declaration that gives it a prototyped one. The
   two are compatible (C17 6.7.6.3p15) and the function's type is their
   composite (6.2.7p3), but the parameter's slice type differs from the
   type's (fn-ptr F3e).
   expect: slice.function */
void g(void (*cb)(int));
void g(void (*cb)()) { (void)cb; }
int main(void) { return 0; }
