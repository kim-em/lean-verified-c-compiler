/* A static function defined before its first inline declaration (round
   14 of PR #469): gcc -O0 emits the body, with its call of h. */
extern int h(void);
static int dead(void) { return h(); }
static inline int dead(void);
