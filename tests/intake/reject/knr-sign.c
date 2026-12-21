/* Outside the slice (original work, Apache-2.0): a call passing an int for an unsigned int parameter of a function without a prototype (an exception of C17 6.5.2.2p6, the value being representable in both: defined, refused).
   expect: slice.call */
static unsigned f(a) unsigned a; { return a; }
int main(void) { return (int)f(1); }
