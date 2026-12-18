/* As hvref-f.h, with an unused static object holding x's address. */
__attribute__((visibility("hidden"))) extern int x;
static int *uncalled = &x;
