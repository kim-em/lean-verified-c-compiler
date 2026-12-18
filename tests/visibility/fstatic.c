/* A foreign object with a file-scope static named inner, as
   picinner.c's hidden function (#245): two local symbols of the name
   once the linker makes the hidden one local. */
static int inner(int x) { return x - 1; }
int fget(void) { return inner(1); }
