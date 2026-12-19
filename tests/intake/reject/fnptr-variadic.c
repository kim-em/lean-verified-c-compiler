/* Outside the slice until varargs-calls (original work, Apache-2.0): a
   pointer to a variadic function.
   expect: slice.type */
int printf(const char *fmt, ...);
int main(void) {
  int (*p)(const char *, ...) = printf;
  return p("") ;
}
