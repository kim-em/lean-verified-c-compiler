/* A system header with an unused static function that calls h
   (round 11 of PR #469). gcc -O0 emits it, and its call of h goes through
   R_X86_64_PLT32, so a PIE makes h's hidden definition local. Here h is
   declared hidden. */
extern int h(void) __attribute__((visibility("hidden")));
static int unused(void) { return h(); }
