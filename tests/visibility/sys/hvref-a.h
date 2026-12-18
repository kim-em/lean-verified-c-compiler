/* An unused static function whose assembly calls h (round 13 of PR #469):
   gcc -O0 emits it with an R_X86_64_PLT32 relocation against h. */
static void dead(void) { __asm__("call h"); }
