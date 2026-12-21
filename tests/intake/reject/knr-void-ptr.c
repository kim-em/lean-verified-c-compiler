/* Outside the slice (original work, Apache-2.0): a call passing a char * for a void * parameter of a function without a prototype (an exception of C17 6.5.2.2p6: defined, refused).
   expect: slice.call */
static int f(p) void *p; { return p == 0; }
int main(void) { char c = 0; return f(&c); }
