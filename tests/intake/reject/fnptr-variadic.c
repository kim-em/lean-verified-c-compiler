/* Outside the slice (original work, Apache-2.0): a pointer to a
   variadic function type, whose message names it (a call through one is
   a later fn-ptr stage's).
   expect: slice.type */
int printf(const char *fmt, ...);
int main(void) {
  int (*p)(const char *, ...) = printf;
  return p("") ;
}
