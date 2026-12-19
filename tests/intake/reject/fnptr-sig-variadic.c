/* Outside the slice until a later fn-ptr step (original work,
   Apache-2.0): a parameter of type pointer to a variadic function (a call
   through a pointer to a variadic function is that step's, not F3b's).
   expect: slice.type */
int printf(const char *fmt, ...);
static int call(int (*p)(const char *, ...)) { return p(""); }
int main(void) { return call(printf); }
