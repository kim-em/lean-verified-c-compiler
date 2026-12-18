/* The control: the inline declaration before the definition (round 14 of
   PR #469). gcc -O0 does not emit the unused body. */
extern int h(void);
static inline int dead(void);
static inline int dead(void) { return h(); }
