/* As hvref-l.h, with assembly calling h (round 14 of PR #469). */
static void dead(void) { __asm__("call h"); }
static inline void dead(void);
