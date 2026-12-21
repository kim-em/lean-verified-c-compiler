/* Refused (original work, Apache-2.0), a regression fixture of #752:
   a block-scope enumeration constant named as
   a GNU builtin, called. GCC refuses it (the called object is not a function, C17 6.5.2.2p1), and
   so does LeanCFrontend 650ee909, which took it as a call of the builtin
   before lean-c-frontend#477.
   expect: expr.call (frontend) */
int main(void) { enum { __builtin_popcount = 0 }; return __builtin_popcount(3); }
