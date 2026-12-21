/* Outside the slice (original work, Apache-2.0): a call of a function without a prototype with another number of arguments (C17 6.5.2.2p6: undefined).
   expect: slice.call */
static int f(a, b) int a; int b; { return a + b; }
int main(void) { return f(1); }
