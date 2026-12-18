/* The control: a block-scope static of an unused static inline function
   (round 14 of PR #469). gcc -O0 emits neither. */
extern int h(void);
static inline int dead(void) { static int (*p)(void) = h; return p(); }
