/* A file-scope static foo, the only foo of the link of refstatic.c
   (#245). */
static int foo = 3;
int *sfoo_get(void) { return &foo; }
