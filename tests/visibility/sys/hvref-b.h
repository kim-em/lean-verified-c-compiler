/* An unused static function that calls h through a static inline helper
   (round 12 of PR #469). gcc -O0 emits both, and the helper's call of h
   goes through R_X86_64_PLT32. */
extern int h(void);
static inline int bridge(void) { return h(); }
static int dead(void) { return bridge(); }
