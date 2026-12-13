/* PR 21's first review: an unused declaration of an object of a type
   without a size in the slice (double) takes no part in the program
   (it gets no startup block and is not lowered), so Typed1 and
   compileUnit accept the unit. */
extern double unused;
int main(void) { return 0; }
