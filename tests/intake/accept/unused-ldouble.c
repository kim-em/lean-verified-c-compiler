/* PR 21's first review: an unused declaration of an object of a type
   without a size in the slice (long double; double has one since the
   floats slice) takes no part in the program (it gets no startup block
   and is not lowered), so Typed and compileUnit accept the unit. */
extern long double unused;
int main(void) { return 0; }
