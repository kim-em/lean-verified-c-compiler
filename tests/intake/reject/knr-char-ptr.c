/* Outside the slice (original work, Apache-2.0): a call passing a char * for an unsigned char * parameter of a function without a prototype (an exception of C17 6.5.2.2p6, both being pointers to character types: defined, refused).
   expect: slice.call */
static int f(p) unsigned char *p; { return *p; }
int main(void) { char c = 0; return f(&c); }
