/* An unused static function GCC optimises under a pragma (round 11 of PR
   #469): GCC lowers its printf_unlocked of a constant string to a call
   of puts_unlocked, a name the source does not write. */
#pragma GCC push_options
#pragma GCC optimize ("O2")
extern int printf_unlocked(const char *, ...);
static int unused(void) { printf_unlocked("hello\n"); return 0; }
#pragma GCC pop_options
