/* Outside the slice (original work, Apache-2.0): volatile parameters of
   K&R definitions whose types the default argument promotions change
   (C17 6.5.2.2p6: a volatile char or short is received as an int). C17
   converts the argument on entry (6.9.1p10), so the program is defined;
   refused, a completeness limit, as a K&R char parameter is
   (knr-char-param.c). A volatile int one is in the slice
   (accept/volatile-param-knr.c).
   expect: slice.function */
static int f(c) volatile char c; { return c; }
static int g(s) volatile short s; { return s; }
int main(void) { return 0; }
