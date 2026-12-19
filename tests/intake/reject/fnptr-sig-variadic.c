/* Outside the slice until varargs-calls (original work, Apache-2.0): a
   parameter of type pointer to a variadic function.
   expect: slice.type */
int printf(const char *fmt, ...);
static int call(int (*p)(const char *, ...)) { return p(""); }
int main(void) { return call(printf); }
