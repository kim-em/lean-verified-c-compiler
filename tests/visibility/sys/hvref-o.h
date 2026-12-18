/* An unused static object holding the address of a static inline helper
   that calls h (round 12 of PR #469). gcc -O0 emits both. */
extern int h(void);
static inline int bridge(void) { return h(); }
static int (*dead)(void) = bridge;
