/* Outside the slice until a later fn-ptr step (original work,
   Apache-2.0): a parameter of type pointer to a variadic function (a call
   through a pointer to a variadic function is that step's, not F3b's).
   The parameter is the only use of the type: the function is externally
   linked, returns a constant, is never called, and nothing constructs an
   argument for it or reads it, so the refusals are the parameter's, in
   the function type and as the parameter object.
   expect: slice.type */
int take(int (*p)(const char *, ...)) { return 0; }
int main(void) { return 0; }
