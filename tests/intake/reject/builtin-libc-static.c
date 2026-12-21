/* Rejected by the frontend (original work, Apache-2.0); lean-c-frontend
   #372 and #477. A static function with a libc builtin's C name, in
   scope at a call of the builtin: GCC 14 calls it at -O0 and the C
   library's strlen at -O2, so the pinned frontend refuses the call.
   expect: unsupported.builtin (frontend) */
static unsigned long strlen(const char *s) { return 97; }
int main(void) { return __builtin_strlen("ab") != 2; }
