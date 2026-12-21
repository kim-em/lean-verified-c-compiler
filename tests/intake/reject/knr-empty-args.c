/* Outside the slice (original work, Apache-2.0): a call with an argument of a function defined with an empty parameter list (C17 6.5.2.2p6: undefined).
   expect: slice.call */
static int f() { return 0; }
int main(void) { return f(1); }
