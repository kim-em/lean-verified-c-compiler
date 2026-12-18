/* The control (round 11 of PR #469): the same helper, static inline,
   which gcc -O0 does not emit unused. */
extern int h(void);
static inline int unused(void) { return h(); }
