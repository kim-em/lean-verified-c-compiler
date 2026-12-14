/* In the first slice (original work, Apache-2.0): a static forward
   declaration, a use, then the definition; the frontend gives one
   function with its body, which checkStaticDecl accepts. */
static int g(void);
int f(void) { return g(); }
static int g(void) { return 1; }
