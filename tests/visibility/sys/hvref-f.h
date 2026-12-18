/* A system header with an unused static function that reads a hidden
   declaration (round 9 of PR #469): gcc -O0 emits it, and x's hidden
   undefined symbol with it. */
__attribute__((visibility("hidden"))) extern int x;
static int uncalled(void) { return x; }
