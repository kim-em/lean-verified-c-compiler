/* Refused (original work, Apache-2.0), a regression fixture of #752:
   an automatic int named
   `__builtin_constant_p`, called. GCC refuses it (the called object is not a function, C17 6.5.2.2p1), and
   so does LeanCFrontend 650ee909, which took it as a call of the builtin
   before lean-c-frontend#477.
   expect: expr.call (frontend) */
int main(void) { int __builtin_constant_p = 0; return __builtin_constant_p(1); }
