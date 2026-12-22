/* Outside the slice (original work, Apache-2.0): a parameter of type
   pointer to a function with a `long double` parameter, a function type
   outside the slice (until fn-ptr F3d this fixture used a variadic one,
   now in the slice: tests/intake/accept/fnptr-va.c). The parameter is
   the only use of the type: the function is externally linked, returns a
   constant, is never called, and nothing constructs an argument for it
   or reads it, so the refusals are the parameter's, in the function type
   and as the parameter object.
   expect: slice.type */
int take(int (*p)(const char *, long double)) { return 0; }
int main(void) { return 0; }
