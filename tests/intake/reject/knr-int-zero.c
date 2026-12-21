/* Outside the slice (original work, Apache-2.0): a call passing the integer constant 0 for an int * parameter of a function without a prototype (C17 6.5.2.2p6: the promoted argument type int is not compatible with int *, undefined; no prototype converts it to a null pointer; refused).
   expect: slice.call */
static int isnull(p) int *p; { return p == 0; }
int main(void) { return !isnull(0); }
