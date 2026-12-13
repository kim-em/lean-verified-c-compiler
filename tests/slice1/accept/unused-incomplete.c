/* PR 21's first review: an unused declaration of an array of unknown
   length (an incomplete type, C17 6.7.6.2p4) takes no part in the
   program, so Typed1 and compileUnit accept the unit. */
extern int unused[];
int main(void) { return 0; }
