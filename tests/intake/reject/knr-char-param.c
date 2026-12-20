/* Outside the slice (original work, Apache-2.0): a static K&R definition with a char parameter, which the default argument promotions change (C17 6.5.2.2p6 compares a call's promoted argument with the promoted parameter type, and 6.9.1p10 converts it on entry: defined; refused, the slice keeping parameters the promotions leave unchanged).
   expect: slice.function */
static int f(x) char x; { return x; }
int main(void) { return f(3) != 3; }
