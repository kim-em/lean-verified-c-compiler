/* Rejected by the frontend (original work, Apache-2.0); issue #752,
   lean-c-frontend#477. GCC 14 parses __builtin_complex as a keyword, so
   it cannot be declared; the pinned frontend refuses the declarator, as
   GCC does.
   expect: parse.expected (frontend) */
double (*__builtin_complex)(double, double);
int main(void) { return 0; }
